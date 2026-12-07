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
public import Papers.arxiv_2410_05567.SubgaussianConcentration
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Sub-Gaussian Matrix Singular Value and Quadratic-Form Concentration (Lemmas S.8--S.10)

Spectral concentration for sub-Gaussian matrices $Z \in \mathbb{R}^{n \times d}$ (Lemma S.8),
inverse Gram eigenvalue bounds (Lemma S.9), quadratic-form concentration for
$\widetilde{v}^\top Z Z^\top \widetilde{v}$ (Lemma S.10), and a Rademacher-product witness for the
unrestricted-supremum erratum in line 1737 of `arXiv:2410.05567v1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
  RealInnerProductSpace

namespace Papers.arxiv_2410_05567

/-! ### 1. Shared Helpers, Sphere-Net Discretization, and Vershynin Lemma 5.36 -/

private lemma dotProduct_self_eq_norm_sq {d : ℕ} (t : Fin d → ℝ) :
    t ⬝ᵥ t = ‖WithLp.toLp 2 t‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma dotProduct_mulVec_eq_inner {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inv_log_two_le_two : (Real.log 2)⁻¹ ≤ 2 := by
  have h12 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).1 h12).trans_eq (by norm_num)
  exact (inv_le_comm₀ (Real.log_pos one_lt_two) zero_lt_two).2
    (by linarith [Real.log_le_log (Real.exp_pos _) h1, Real.log_exp (1 / 2 : ℝ)])

private lemma log_nine_le_three : Real.log 9 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hp := pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ)) 6
  rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith

private lemma integral_sq_of_var_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (hmean : ∫ ω, Y ω ∂P = 0)
    (hvar : Var[Y; P] = 1) :
    Integrable Y P ∧ Integrable (fun ω ↦ Y ω ^ 2) P ∧ ∫ ω, Y ω ^ 2 ∂P = 1 := by
  have hm := memLp_two_of_variance_ne_zero hY.aestronglyMeasurable (by rw [hvar]; exact one_ne_zero)
  have hv := variance_eq_sub hm; rw [hvar, hmean, zero_pow two_ne_zero, sub_zero] at hv
  exact ⟨hm.integrable one_le_two, hm.integrable_sq, by simpa [Pi.pow_apply] using hv.symm⟩

private lemma integral_sum_mul_sq_eq_of_iIndepFun {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hint1 : ∀ i, Integrable (X i) P) (hint_sq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hsq : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) (a : ι → ℝ) :
    ∫ ω, (∑ i : ι, a i * X i ω) ^ 2 ∂P = ∑ i : ι, a i ^ 2 := by
  have hint (i k : ι) : Integrable (fun ω ↦ X i ω * X k ω) P := by
    by_cases h : i = k
    · subst h; simpa only [← sq] using hint_sq i
    · exact (hindep.indepFun h).integrable_mul (hint1 i) (hint1 k)
  have hexp (ω : Ω) : (∑ i, a i * X i ω) ^ 2 = ∑ i, ∑ k, (a i * a k) * (X i ω * X k ω) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    (hint i k).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hint i k).const_mul _, Finset.sum_eq_single i]
  · rw [integral_const_mul]; simpa [sq] using congrArg (a i * a i * ·) (hsq i)
  · intro k _ hki
    rw [integral_const_mul, (hindep.indepFun hki.symm).integral_fun_mul_eq_mul_integral
      (hint1 i).aestronglyMeasurable (hint1 k).aestronglyMeasurable, hmean i, zero_mul, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma eLuxemburgNorm_sum_mul_le_of_iIndepFun {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i)) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hpsi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (X i) P ≤ ENNReal.ofReal K)
    {a : ι → ℝ} (ha : ∑ i : ι, a i ^ 2 = 1) : eLuxemburgNorm (expPowerYoung 2)
      (fun ω ↦ ∑ i : ι, a i * X i ω) P ≤ ENNReal.ofReal (Real.sqrt 48 * K) := by
  have hnorm (i : ι) :
      eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ a i * X i ω) P ≤ ENNReal.ofReal (|a i| * K) := by
    rw [show (fun ω ↦ a i * X i ω) = a i • X i from rfl,
      eLuxemburgNorm_const_smul_of_map_zero (expPowerYoung_zero two_pos) (a i),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hpsi2 i) zero_le
  refine (eLuxemburgNorm_expPowerYoung_two_sum_le_of_iIndepFun (s := Finset.univ)
    (hindep.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const.mul measurable_id)
    (fun i _ ↦ (measurable_const.mul (hmeas i)).aestronglyMeasurable) (fun i _ ↦ by
      dsimp only [Function.comp_apply]; rw [integral_const_mul, hmean i, mul_zero])
    (fun _ _ ↦ by positivity) (fun i _ ↦ hnorm i)).trans_eq ?_
  simp_rw [mul_pow, sq_abs, ← Finset.sum_mul, ha, one_mul]
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hK]

private lemma sq_sub_one_mean_and_psi1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hU : Measurable U)
    (hpsi2 : eLuxemburgNorm (expPowerYoung 2) U P ≤ ENNReal.ofReal K) (hsq : ∫ ω, U ω ^ 2 ∂P = 1) :
    ∫ ω, (U ω ^ 2 - 1) ∂P = 0 ∧
      eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ U ω ^ 2 - 1) P ≤ ENNReal.ofReal (K ^ 2 + 2) := by
  have hmem := (rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two hU.aestronglyMeasurable two_pos
    (hpsi2.trans_lt ENNReal.ofReal_lt_top).ne).1
  have hmean : ∫ ω, (U ω ^ 2 - 1) ∂P = 0 := by
    rw [integral_sub (by simpa using hmem : MemLp U (2 : ℕ) P).integrable_sq (integrable_const 1),
      hsq, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have hsq1 := (eLuxemburgNorm_expPowerYoung_one_sq_le hU.aestronglyMeasurable).trans
    (pow_le_pow_left' hpsi2 2); rw [← ENNReal.ofReal_pow hK] at hsq1
  exact ⟨hmean, (eLuxemburgNorm_expPowerYoung_one_sub_const_le
    ((hU.pow_const 2).aestronglyMeasurable) 1).trans ((add_le_add hsq1 (ENNReal.ofReal_le_ofReal
    (by simpa [abs_one] using inv_log_two_le_two))).trans_eq
    (ENNReal.ofReal_add (sq_nonneg K) zero_le_two).symm)⟩

private lemma iIndepFun_rows_of_iIndepFun_entries {ι κ Ω : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → κ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hindep : iIndepFun (fun p : ι × κ ↦ X p.1 p.2) P) :
    iIndepFun (fun i ω j ↦ X i j ω) P := by
  have : Fintype ι := Fintype.ofFinite ι; have : Fintype κ := Fintype.ofFinite κ
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (Measurable.of_eval fun j ↦ hX i j).aemeasurable]
  let e : (ι × κ → ℝ) ≃ᵐ (ι → κ → ℝ) :=
    { toFun := fun f i j ↦ f (i, j), invFun := fun g p ↦ g p.1 p.2, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
        measurable_pi_apply _
      measurable_invFun := Measurable.of_eval fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hrow (i : ι) : P.map (fun ω (j : κ) ↦ X i j ω) = Measure.pi (fun j ↦ P.map (X i j)) :=
    (hindep.precomp (Prod.mk_right_injective i)).map_fun_eq_pi_map fun j ↦ (hX i j).aemeasurable
  have hmap : P.map (fun ω (p : ι × κ) ↦ X p.1 p.2 ω) =
      Measure.pi (fun p : ι × κ ↦ P.map (X p.1 p.2)) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun (p : ι × κ) ↦ (hX p.1 p.2).aemeasurable).1 hindep
  have hsymm : (Measure.pi (fun i ↦ P.map (fun ω (j : κ) ↦ X i j ω))).map e.symm =
      Measure.pi (fun p : ι × κ ↦ P.map (X p.1 p.2)) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), show e.symm ⁻¹'
      (Set.univ.pi s) = Set.univ.pi (fun i ↦ Set.univ.pi (fun j ↦ s (i, j))) from by ext g; simp
      [e], Measure.pi_pi]; simp_rw [hrow, Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : ι × κ ↦ P.map (X p.1 p.2) (s p))).symm
  rw [show (fun ω i j ↦ X i j ω) = e ∘ (fun ω (p : ι × κ) ↦ X p.1 p.2 ω) from rfl, ← Measure.map_map
    e.measurable (Measurable.of_eval fun (p : ι × κ) ↦ hX p.1 p.2), hmap, ← hsymm,
    Measure.map_map e.measurable e.symm.measurable,
    show (⇑e ∘ ⇑e.symm) = id from funext fun _ ↦ rfl, Measure.map_id]

/-- Vershynin Lemma 5.36: $|z^2 - 1| \le \max(\delta, \delta^2)$ implies $|z - 1| \le \delta$
for $z, \delta \ge 0$. -/
private theorem abs_sub_one_le_of_abs_sq_sub_one_le_max {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ)
    (h : |z ^ 2 - 1| ≤ max δ (δ ^ 2)) : |z - 1| ≤ δ := by
  have hfac : |z ^ 2 - 1| = |z - 1| * (z + 1) := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ z + 1)]
  have h1 : |z - 1| ≤ |z ^ 2 - 1| := hfac ▸ le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have h2 : |z - 1| ^ 2 ≤ |z ^ 2 - 1| := by
    rw [hfac, sq]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  by_contra hlt; rw [not_le] at hlt; have hlt2 : δ ^ 2 < |z - 1| ^ 2 := by nlinarith
  rcases le_total δ (δ ^ 2) with hm | hm <;>
    [rw [max_eq_right hm] at h; rw [max_eq_left hm] at h] <;> linarith

/-- Symmetric $(1/4)$-sphere-net quadratic discretization for real Hermitian matrices. -/
theorem spectralNorm_le_two_mul_sup'_quad_of_isCover_sphere {d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hN : N.Nonempty) (hNsub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hcover : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (N : Set (EuclideanSpace ℝ (Fin d)))) :
    Matrix.spectralNorm A ≤ 2 * N.sup' hN (fun u ↦ |u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)|) := by
  have hne : NeZero d := ⟨by omega⟩
  have hspec : ∃ i : Fin d, Matrix.spectralNorm A = |hA.eigenvalues i| := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, hA.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    obtain ⟨i1, hi1⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨i2, hi2⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    rcases le_total |hA.minEigenvalue| |hA.maxEigenvalue| with hle | hle
    · exact ⟨i2, by rw [hi2, max_eq_right hle]⟩
    · exact ⟨i1, by rw [hi1, max_eq_left hle]⟩
  obtain ⟨i, hi_eq⟩ := hspec; let x₀ := hA.eigenvectorBasis i
  have hx₀_norm : ‖x₀‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hx₀_quad : x₀.ofLp ⬝ᵥ (A *ᵥ x₀.ofLp) = hA.eigenvalues i := by
    rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      (by simpa [hx₀_norm] using dotProduct_self_eq_norm_sq x₀.ofLp : x₀.ofLp ⬝ᵥ x₀.ofLp = 1),
      mul_one]
  obtain ⟨u, hu_set, hxu⟩ := hcover.exists_norm_sub_le (mem_sphere_zero_iff_norm.2 hx₀_norm)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 (hNsub hu_set)
  have hqd (a b : EuclideanSpace ℝ (Fin d)) :
      |a.ofLp ⬝ᵥ (A *ᵥ b.ofLp)| ≤ Matrix.spectralNorm A * ‖a‖ * ‖b‖ := by
    rw [dotProduct_mulVec_eq_inner]
    exact (abs_real_inner_le_norm a _).trans ((mul_le_mul_of_nonneg_left
      (Matrix.norm_toEuclideanLin_le_spectralNorm A b) (norm_nonneg a)).trans_eq (by ring))
  have hdiff : hA.eigenvalues i - u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) =
      (x₀ - u).ofLp ⬝ᵥ (A *ᵥ x₀.ofLp) + u.ofLp ⬝ᵥ (A *ᵥ (x₀ - u).ofLp) := by
    rw [← hx₀_quad, show (x₀ - u).ofLp = x₀.ofLp - u.ofLp from rfl, sub_dotProduct,
      Matrix.mulVec_sub, dotProduct_sub]; ring
  have hxu' : ‖x₀ - u‖ ≤ (1 / 4 : ℝ) := by simpa using hxu
  have hsn := Matrix.spectralNorm_nonneg A
  have hb1 : |(x₀ - u).ofLp ⬝ᵥ (A *ᵥ x₀.ofLp)| ≤ Matrix.spectralNorm A * (1 / 4) * 1 :=
    (hqd (x₀ - u) x₀).trans (by rw [hx₀_norm]; gcongr)
  have hb2 : |u.ofLp ⬝ᵥ (A *ᵥ (x₀ - u).ofLp)| ≤ Matrix.spectralNorm A * 1 * (1 / 4) :=
    (hqd u (x₀ - u)).trans (by rw [hu_norm]; gcongr)
  have htri := abs_sub_abs_le_abs_sub (hA.eigenvalues i) (u.ofLp ⬝ᵥ (A *ᵥ u.ofLp))
  have hsup := Finset.le_sup' (fun v : EuclideanSpace ℝ (Fin d) ↦ |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)|)
    (Finset.mem_coe.1 hu_set)
  rw [← hi_eq, hdiff] at htri
  linarith [abs_add_le ((x₀ - u).ofLp ⬝ᵥ (A *ᵥ x₀.ofLp)) (u.ofLp ⬝ᵥ (A *ᵥ (x₀ - u).ofLp))]

/-! ### 2. Lemma S.8 Erratum Witness on Rademacher Product Measure -/

/-- For $d \ge 1$ and $z(\omega) = \omega$ under $\mathbb{P} = \bigotimes_{j=1}^d \mathrm{Rad}$,
$z$ is centered and isotropic with bounded unit-sphere $\psi_2$-Orlicz norm, yet
$\sup_{t \in \mathbb{R}^d} \|t^\top z\|_{\psi_2} = +\infty$ (Lemma S.8 erratum witness). -/
theorem not_bddAbove_orliczPsi2_inner_univ {d : ℕ} (hd : 1 ≤ d) :
    let P : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let z : (Fin d → ℝ) → Fin d → ℝ := fun ω j ↦ ω j
    (∀ t : Fin d → ℝ, ∫ ω, t ⬝ᵥ z ω ∂P = 0) ∧
      (∀ t : Fin d → ℝ, ∫ ω, (t ⬝ᵥ z ω) ^ 2 ∂P = t ⬝ᵥ t) ∧
      (∃ K > 0, ∀ t : Fin d → ℝ, ‖WithLp.toLp 2 t‖ = 1 →
        eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ t ⬝ᵥ z ω) P ≤ ENNReal.ofReal K) ∧
      ¬ BddAbove (Set.range fun t : Fin d → ℝ ↦
        ProbabilityTheory.orliczPsiNorm 2 (fun ω ↦ t ⬝ᵥ z ω) P) := by
  dsimp only
  let P : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let z : (Fin d → ℝ) → Fin d → ℝ := fun ω j ↦ ω j
  have hmp (j : Fin d) := measurePreserving_eval (fun _ ↦ TauCeti.Probability.rademacherMeasure) j
  have hint1 (j : Fin d) : Integrable (fun ω : Fin d → ℝ ↦ ω j) P :=
    (hmp j).integrable_comp_of_integrable (TauCeti.Probability.integrable_rademacherMeasure id)
  have hint_sq (j : Fin d) : Integrable (fun ω : Fin d → ℝ ↦ ω j ^ 2) P :=
    (hmp j).integrable_comp_of_integrable (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  have hmean_c (j : Fin d) : ∫ ω : Fin d → ℝ, ω j ∂P = 0 := by
    have h := integral_map (μ := P) (φ := Function.eval j) (f := id)
      (measurable_pi_apply j).aemeasurable continuous_id.aestronglyMeasurable
    dsimp only [id_eq] at h
    rw [(hmp j).map_eq, TauCeti.Probability.integral_id_rademacherMeasure] at h; exact h.symm
  have hsq_c (j : Fin d) : ∫ ω : Fin d → ℝ, ω j ^ 2 ∂P = 1 := by
    have h := integral_map (μ := P) (φ := Function.eval j) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_pi_apply j).aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [(hmp j).map_eq, TauCeti.Probability.integral_pow_rademacherMeasure 2] at h
    simpa using h.symm
  have hindep : iIndepFun (fun j (ω : Fin d → ℝ) ↦ ω j) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcoord (j : Fin d) : eLuxemburgNorm (expPowerYoung 2) (fun ω : Fin d → ℝ ↦ ω j) P ≤
      ENNReal.ofReal (Real.sqrt 6) := by
    have habs : ∀ᵐ ω ∂P, |ω j| ≤ 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hmp j).map_eq] with ω hω; rcases hω with h1 | h1 <;> simp [h1]
    simpa using eLuxemburgNorm_expPowerYoung_two_le_of_hasSubgaussianMGF
      (hasSubgaussianMGF_of_abs_le_one_of_integral_eq_zero (measurable_pi_apply j).aemeasurable
        habs (hmean_c j))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ⟨Real.sqrt 48 * Real.sqrt 6, by positivity, fun t ht ↦
      eLuxemburgNorm_sum_mul_le_of_iIndepFun (Real.sqrt_nonneg 6) hindep measurable_pi_apply
        hmean_c hcoord (by simpa [dotProduct, sq, ht] using dotProduct_self_eq_norm_sq t)⟩, ?_⟩
  · simp only [dotProduct]; rw [integral_finsetSum Finset.univ fun j _ ↦ (hint1 j).const_mul _]
    simp [integral_const_mul, hmean_c]
  · simpa only [dotProduct, sq] using
      integral_sum_mul_sq_eq_of_iIndepFun hindep hint1 hint_sq hmean_c hsq_c t
  · let i0 : Fin d := ⟨0, hd⟩
    have hi0_pos : 0 < ProbabilityTheory.orliczPsiNorm 2 (fun ω : Fin d → ℝ ↦ ω i0) P := by
      refine lt_of_le_of_ne (orliczPsiNorm_nonneg 2 _ P) fun h0 ↦ ?_
      have hfin := ((hcoord i0).trans_lt ENNReal.ofReal_lt_top).ne; rw [orliczPsiNorm_def] at h0
      have hae0 := (eLuxemburgNorm_eq_zero_iff_ae_eq_zero (isYoungFunction_expPowerYoung one_le_two)
        (measurable_pi_apply i0).aestronglyMeasurable).1
        ((ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right hfin)
      have hint0 : ∫ ω : Fin d → ℝ, ω i0 ^ 2 ∂P = 0 := by
        rw [integral_congr_ae (show (fun ω : Fin d → ℝ ↦ ω i0 ^ 2) =ᵐ[P] fun _ ↦ 0 from
          hae0.mono fun ω hω ↦ by dsimp only [Pi.zero_apply] at hω; simp [hω]), integral_zero]
      linarith [hsq_c i0]
    rintro ⟨B, hB⟩
    let c : ℝ := (|B| + 1) / ProbabilityTheory.orliczPsiNorm 2 (fun ω : Fin d → ℝ ↦ ω i0) P
    have hle : ProbabilityTheory.orliczPsiNorm 2 (fun ω ↦ (c • basisVec d i0) ⬝ᵥ z ω) P ≤ B :=
      hB ⟨c • basisVec d i0, rfl⟩
    rw [show (fun ω : Fin d → ℝ ↦ (c • basisVec d i0) ⬝ᵥ z ω) = c • (fun ω : Fin d → ℝ ↦ ω i0) by
      ext ω; simp only [z, smul_dotProduct, dotProduct_basisVec_left, Pi.smul_apply, smul_eq_mul],
      orliczPsiNorm_const_smul two_pos c, abs_of_pos (by positivity : 0 < c),
      div_mul_cancel₀ _ hi0_pos.ne'] at hle
    linarith [le_abs_self B]

/-- Existential witness form of `not_bddAbove_orliczPsi2_inner_univ`. -/
theorem exists_isotropic_not_bddAbove_psi2_inner {d : ℕ} (hd : 1 ≤ d) :
    ∃ (P : Measure (Fin d → ℝ)) (_ : IsProbabilityMeasure P) (z : (Fin d → ℝ) → Fin d → ℝ),
      Measurable z ∧ (∀ t : Fin d → ℝ, ∫ ω, t ⬝ᵥ z ω ∂P = 0) ∧
      (∀ t : Fin d → ℝ, ∫ ω, (t ⬝ᵥ z ω) ^ 2 ∂P = t ⬝ᵥ t) ∧
      (∃ K > 0, ∀ t : Fin d → ℝ, ‖WithLp.toLp 2 t‖ = 1 →
        ProbabilityTheory.orliczPsiNorm 2 (fun ω ↦ t ⬝ᵥ z ω) P ≤ K) ∧
      ¬ BddAbove (Set.range fun t : Fin d → ℝ ↦
        ProbabilityTheory.orliczPsiNorm 2 (fun ω ↦ t ⬝ᵥ z ω) P) := by
  obtain ⟨hmean, hiso, ⟨K, hK, hsph⟩, hunbdd⟩ := not_bddAbove_orliczPsi2_inner_univ hd
  exact ⟨_, inferInstance, fun ω j ↦ ω j, measurable_id, hmean, hiso,
    ⟨K, hK, fun t ht ↦ ((eLuxemburgNorm_expPowerYoung_le_ofReal_iff hK.le).1 (hsph t ht)).2⟩,
    hunbdd⟩

/-- Shared-carrier counterexample to the literal unrestricted-supremum vector $\psi_2$-norm display
$\sup_{t \in \mathbb{R}^d} \|t^\top z\|_{\psi_2} < \infty$ in Lemma S.8
(`\label{lemma: concentration of matrix singular values}`, `ArxivVersionFinal.tex:L1732-1741`):
by 1-homogeneity, any centered isotropic random vector $z$ on $\mathbb{R}^d$ ($d \ge 1$) has
unbounded $\|t^\top z\|_{\psi_2}$ over $\mathbb{R}^d$, whereas the unit-sphere restriction
$\|t\|_2 = 1$ holds and suffices for matrix singular-value concentration. -/
theorem counterexample_unrestricted_vector_psi2 {d : ℕ} (hd : 1 ≤ d) :
    ∃ (P : Measure (Fin d → ℝ)) (_ : IsProbabilityMeasure P) (z : (Fin d → ℝ) → Fin d → ℝ),
      Measurable z ∧ (∀ t : Fin d → ℝ, ∫ ω, t ⬝ᵥ z ω ∂P = 0) ∧
      (∀ t : Fin d → ℝ, ∫ ω, (t ⬝ᵥ z ω) ^ 2 ∂P = t ⬝ᵥ t) ∧
      (∃ K > 0, ∀ t : Fin d → ℝ, ‖WithLp.toLp 2 t‖ = 1 →
        ProbabilityTheory.orliczPsiNorm 2 (fun ω ↦ t ⬝ᵥ z ω) P ≤ K) ∧
      ¬ BddAbove (Set.range fun t : Fin d → ℝ ↦
        ProbabilityTheory.orliczPsiNorm 2 (fun ω ↦ t ⬝ᵥ z ω) P) :=
  exists_isotropic_not_bddAbove_psi2_inner hd

/-! ### 3. Constants and Matrix Singular-Value Concentration (Lemma S.8) -/

/-- Linear constant $\widetilde{C}(K) = 24(K^2 + 2)$ for row-isotropic concentration. -/
def rowSingValConst (K : ℝ) : ℝ := 24 * (K ^ 2 + 2)
lemma rowSingValConst_def (K : ℝ) : rowSingValConst K = 24 * (K ^ 2 + 2) := rfl
lemma rowSingValConst_pos (K : ℝ) : 0 < rowSingValConst K := by rw [rowSingValConst_def]; positivity

/-- Exponential constant $\widetilde{c}_1(K) = (144(K^2 + 2)^2)^{-1}$ for row concentration. -/
noncomputable def rowSingValExpConst (K : ℝ) : ℝ := (144 * (K ^ 2 + 2) ^ 2)⁻¹
lemma rowSingValExpConst_def (K : ℝ) : rowSingValExpConst K = (144 * (K ^ 2 + 2) ^ 2)⁻¹ := rfl
lemma rowSingValExpConst_pos (K : ℝ) : 0 < rowSingValExpConst K := by
  rw [rowSingValExpConst_def]; positivity

/-- Linear constant $\widetilde{C}(K_z) = 24(48 K_z^2 + 2)$ for entrywise-independent $Z$. -/
noncomputable def matSingValConst (K_z : ℝ) : ℝ := rowSingValConst (Real.sqrt 48 * K_z)
lemma matSingValConst_def (K_z : ℝ) :
    matSingValConst K_z = rowSingValConst (Real.sqrt 48 * K_z) := rfl
lemma matSingValConst_pos (K_z : ℝ) : 0 < matSingValConst K_z := rowSingValConst_pos _

/-- Exponential constant $\widetilde{c}_1(K_z)$ for entrywise-independent $Z$. -/
noncomputable def matSingValExpConst (K_z : ℝ) : ℝ := rowSingValExpConst (Real.sqrt 48 * K_z)
lemma matSingValExpConst_def (K_z : ℝ) :
    matSingValExpConst K_z = rowSingValExpConst (Real.sqrt 48 * K_z) := rfl
lemma matSingValExpConst_pos (K_z : ℝ) : 0 < matSingValExpConst K_z := rowSingValExpConst_pos _

private lemma abs_singVal_div_sqrt_sq_sub_one_le_spectralNorm {n d : ℕ} [NeZero d] (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin d) ℝ) :
    (|(singValMin M / Real.sqrt n) ^ 2 - 1| ≤
        Matrix.spectralNorm ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix M - 1) ∧
      |(singValMax M / Real.sqrt n) ^ 2 - 1| ≤
        Matrix.spectralNorm ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix M - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hG : (ProbabilityTheory.gramMatrix M).PosSemidef := ProbabilityTheory.gramMatrix_posSemidef M
  let A : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix M - 1
  have heig (i : Fin d) (hi0 : 0 ≤ hG.isHermitian.eigenvalues i) :
      |(Real.sqrt (hG.isHermitian.eigenvalues i) / Real.sqrt n) ^ 2 - 1| ≤
        Matrix.spectralNorm A := by
    let v := hG.isHermitian.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hG.isHermitian.eigenvectorBasis.norm_eq_one i
    have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by simpa [hv] using dotProduct_self_eq_norm_sq v.ofLp
    have hdot : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) =
        (Real.sqrt (hG.isHermitian.eigenvalues i) / Real.sqrt n) ^ 2 - 1 := by
      dsimp only [A]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hG.isHermitian.mulVec_eigenvectorBasis i, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hvv, mul_one, div_pow, Real.sq_sqrt hi0, Real.sq_sqrt hn_pos.le,
        inv_mul_eq_div]
    rw [← hdot, dotProduct_mulVec_eq_inner]
    exact (abs_real_inner_le_norm v _).trans
      (by simpa [hv] using Matrix.norm_toEuclideanLin_le_spectralNorm A v)
  obtain ⟨imin, himin⟩ := hG.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨imax, himax⟩ := hG.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hmin_nn := hG.isHermitian.posSemidef_iff_minEigenvalue_nonneg.1 hG
  rw [singValMin_def, singValMax_def]
  exact ⟨by simpa [himin] using heig imin (himin ▸ hmin_nn),
    by simpa [himax] using
      heig imax (himax ▸ hmin_nn.trans hG.isHermitian.minEigenvalue_le_maxEigenvalue)⟩

/-- **Row-isotropic sub-Gaussian matrix singular value concentration (Lemma S.8, part 1)**. -/
theorem singularValues_concentration_of_indepRows {n d : ℕ} [NeZero d] (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Matrix (Fin n) (Fin d) ℝ} {K : ℝ} (hK : 0 < K) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun i ω ↦ Z ω i) P)
    (hZ_iso : ∀ i (t : Fin d → ℝ), ∫ ω, (t ⬝ᵥ Z ω i) ^ 2 ∂P = t ⬝ᵥ t)
    (hZ_psi2 : ∀ i (t : Fin d → ℝ), ‖WithLp.toLp 2 t‖ = 1 →
      eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ t ⬝ᵥ Z ω i) P ≤ ENNReal.ofReal K)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | ¬ (Real.sqrt n - rowSingValConst K * Real.sqrt d - α ≤ singValMin (Z ω) ∧
        singValMax (Z ω) ≤ Real.sqrt n + rowSingValConst K * Real.sqrt d + α)} ≤
      2 * Real.exp (-rowSingValExpConst K * α ^ 2) := by
  classical
  have hd1 := NeZero.pos d; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn_pos := Real.sqrt_pos.2 hn_pos; let C := rowSingValConst K; let K1 := K ^ 2 + 2
  have hK1_pos : 0 < K1 := by dsimp only [K1]; linarith [sq_nonneg K]
  let δ := C * Real.sqrt ((d : ℝ) / n) + α / Real.sqrt n
  have hδ : 0 ≤ δ := by have hC := rowSingValConst_pos K; positivity
  have hδ_mul : δ * Real.sqrt n = C * Real.sqrt d + α := by
    dsimp only [δ]; rw [add_mul, div_mul_cancel₀ _ hsn_pos.ne', mul_assoc,
      ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn_pos.ne']
  let M := max δ (δ ^ 2); let A (ω : Ω) := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (Z ω) - 1
  have hsub_ev : {ω | ¬ (Real.sqrt n - C * Real.sqrt d - α ≤ singValMin (Z ω) ∧
      singValMax (Z ω) ≤ Real.sqrt n + C * Real.sqrt d + α)} ⊆
      {ω | M < Matrix.spectralNorm (A ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra hle; rw [not_lt] at hle
    have hbd := abs_singVal_div_sqrt_sq_sub_one_le_spectralNorm hn (Z ω)
    have hlin {s : ℝ} (hs : 0 ≤ s) (hb : |(s / Real.sqrt n) ^ 2 - 1| ≤ M) :
        |s - Real.sqrt n| ≤ C * Real.sqrt d + α := by
      have hm := mul_le_mul_of_nonneg_right
        (abs_sub_one_le_of_abs_sq_sub_one_le_max (div_nonneg hs hsn_pos.le) hδ hb) hsn_pos.le
      rw [show s - Real.sqrt n = (s / Real.sqrt n - 1) * Real.sqrt n by
        rw [sub_mul, div_mul_cancel₀ _ hsn_pos.ne', one_mul], abs_mul, abs_of_pos hsn_pos]
      linarith [hδ_mul]
    have h1 := abs_le.1 (hlin (singValMin_nonneg _) (hbd.1.trans hle))
    have h2 := abs_le.1 (hlin ((singValMin_nonneg _).trans (singValMin_le_singValMax _))
      (hbd.2.trans hle))
    exact hω ⟨by linarith, by linarith⟩
  obtain ⟨N, hNsub, hNcov, hNcard⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hN_ne : N.Nonempty := Finset.coe_nonempty.1 (hNcov.nonempty
    ⟨EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩)
  have hsub_net : {ω | M < Matrix.spectralNorm (A ω)} ⊆
      ⋃ u ∈ N, {ω | M / 2 ≤ |u.ofLp ⬝ᵥ (A ω *ᵥ u.ofLp)|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    have hA_herm : (A ω).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_smul, ProbabilityTheory.gramMatrix_transpose, Matrix.transpose_one]
    have hsp := spectralNorm_le_two_mul_sup'_quad_of_isCover_sphere hd1 hA_herm hN_ne hNsub hNcov
    obtain ⟨u, hu, _⟩ := Finset.exists_mem_eq_sup' hN_ne
      (fun v : EuclideanSpace ℝ (Fin d) ↦ |v.ofLp ⬝ᵥ (A ω *ᵥ v.ofLp)|)
    exact ⟨u, hu, by linarith⟩
  have hterm (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ N) :
      P.real {ω | M / 2 ≤ |u.ofLp ⬝ᵥ (A ω *ᵥ u.ofLp)|} ≤
        2 * Real.exp (-(1 / 36 : ℝ) * (n * δ ^ 2 / (4 * K1 ^ 2))) := by
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 (hNsub hu)
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      simpa [hu_norm] using dotProduct_self_eq_norm_sq u.ofLp
    let X : Fin n → Ω → ℝ := fun i ω ↦ (u.ofLp ⬝ᵥ Z ω i) ^ 2 - 1
    have hU_meas (i : Fin n) : Measurable (fun ω ↦ u.ofLp ⬝ᵥ Z ω i) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul hZ_meas.eval_matrix
    have hX_mp (i : Fin n) := sq_sub_one_mean_and_psi1 hK.le (hU_meas i)
      (hZ_psi2 i u.ofLp hu_norm) (by rw [hZ_iso i u.ofLp, hu_dot])
    have hquad_eq (ω : Ω) : u.ofLp ⬝ᵥ (A ω *ᵥ u.ofLp) = (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := by
      have heq (i : Fin n) : (Z ω *ᵥ u.ofLp) i = u.ofLp ⬝ᵥ Z ω i := by
        simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [A, X, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hu_dot, ProbabilityTheory.dotProduct_gramMatrix_mulVec, heq,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_pos.ne']
    rw [show {ω | M / 2 ≤ |u.ofLp ⬝ᵥ (A ω *ᵥ u.ofLp)|} = {ω | (n : ℝ) * (M / 2) ≤ |∑ i, X i ω|}
      by ext ω; simp only [Set.mem_ofPred_eq]; rw [hquad_eq, abs_mul, abs_inv,
        abs_of_pos hn_pos, inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm]]
    have hs_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine (bernstein_orliczPsi1_abs_sum_ge_le hs_ne
      (hZ_indep.comp (fun _ (v : Fin d → ℝ) ↦ (u.ofLp ⬝ᵥ v) ^ 2 - 1) fun _ ↦
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_pi_apply j)).pow_const 2 |>.sub measurable_const)
      (fun i _ ↦ ((hU_meas i).pow_const 2 |>.sub measurable_const).aestronglyMeasurable)
      (fun i _ ↦ (hX_mp i).1) (fun _ _ ↦ hK1_pos) (fun i _ ↦ (hX_mp i).2)
      (mul_nonneg hn_pos.le (div_nonneg (le_max_of_le_left hδ) zero_le_two))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by norm_num)))
        zero_le_two)
    rw [show ∑ _i : Fin n, K1 ^ 2 = (n : ℝ) * K1 ^ 2 by simp [Finset.sum_const, nsmul_eq_mul],
      Finset.sup'_const hs_ne K1]
    refine le_min ?_ ?_
    · rw [mul_pow, show ((n : ℝ) ^ 2 * (M / 2) ^ 2) / ((n : ℝ) * K1 ^ 2) =
          (n : ℝ) * M ^ 2 / (4 * K1 ^ 2) by field_simp [hn_pos.ne', hK1_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hδ (le_max_left δ (δ ^ 2)) 2) hn_pos.le) (by positivity)
    · rw [show (n : ℝ) * (M / 2) / K1 = (n : ℝ) * M / (2 * K1) by field_simp [hK1_pos.ne']]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (le_max_right δ (δ ^ 2))
        hn_pos.le) (by positivity) (by dsimp only [K1]; nlinarith [sq_nonneg K])
  have h2 := ((measureReal_mono hsub_ev (measure_ne_top P _)).trans
    (measureReal_mono hsub_net (measure_ne_top P _))).trans
    ((measureReal_biUnion_finset_le N _).trans (Finset.sum_le_sum hterm))
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hdiv : (d : ℝ) * Real.log 9 + rowSingValExpConst K * α ^ 2 ≤
      (n : ℝ) * δ ^ 2 / (144 * K1 ^ 2) := by
    have hsq : C ^ 2 * (d : ℝ) + α ^ 2 ≤ (C * Real.sqrt d + α) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      nlinarith [mul_nonneg (mul_nonneg (rowSingValConst_pos K).le (Real.sqrt_nonneg d)) hα]
    have hC4 : C ^ 2 * (d : ℝ) / (144 * K1 ^ 2) = 4 * (d : ℝ) := by
      dsimp only [C, K1]; rw [rowSingValConst_def]; field_simp [hK1_pos.ne']; ring
    rw [mul_comm (n : ℝ), ← Real.sq_sqrt hn_pos.le, ← mul_pow, hδ_mul, rowSingValExpConst_def]
    have h1 := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 144 * K1 ^ 2)
    rw [add_div, hC4, div_eq_inv_mul] at h1
    have h3 : (d : ℝ) * Real.log 9 ≤ 3 * (d : ℝ) := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right log_nine_le_three (Nat.cast_nonneg d)
    change (d : ℝ) * Real.log 9 + (144 * K1 ^ 2)⁻¹ * α ^ 2 ≤ _
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hN9 : (N.card : ℝ) ≤ (9 : ℝ) ^ d := hNcard.trans_eq (congrArg (· ^ d) (by norm_num))
  refine h2.trans ((mul_le_mul_of_nonneg_right hN9 (by positivity)).trans ?_)
  rw [mul_left_comm ((9 : ℝ) ^ d) 2, ← Real.rpow_natCast (9 : ℝ) d,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9), mul_comm (Real.log 9),
    show -(1 / 36 : ℝ) * ((n : ℝ) * δ ^ 2 / (4 * K1 ^ 2)) =
      -((n : ℝ) * δ ^ 2 / (144 * K1 ^ 2)) by field_simp; ring, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two

/-- **Entrywise-independent sub-Gaussian matrix singular value concentration
(Lemma S.8, part 2)**. -/
theorem singularValues_concentration_of_indepEntries {n d : ℕ} [NeZero d] (hn : 1 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    {K_z : ℝ} (hKz : 0 < K_z) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0) (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | ¬ (Real.sqrt n - matSingValConst K_z * Real.sqrt d - α ≤ singValMin (Z ω) ∧
        singValMax (Z ω) ≤ Real.sqrt n + matSingValConst K_z * Real.sqrt d + α)} ≤
      2 * Real.exp (-matSingValExpConst K_z * α ^ 2) := by
  have hrow_iso (i : Fin n) (t : Fin d → ℝ) : ∫ ω, (t ⬝ᵥ Z ω i) ^ 2 ∂P = t ⬝ᵥ t := by
    have hvp (j : Fin d) := integral_sq_of_var_one (hZ_meas.eval_matrix (i := i) (j := j))
      (hZ_mean i j) (hZ_var i j)
    simpa only [dotProduct, sq] using integral_sum_mul_sq_eq_of_iIndepFun
      (hZ_indep.precomp (Prod.mk_right_injective i)) (fun j ↦ (hvp j).1) (fun j ↦ (hvp j).2.1)
      (hZ_mean i) (fun j ↦ (hvp j).2.2) t
  have hrow_psi2 (i : Fin n) (t : Fin d → ℝ) (ht : ‖WithLp.toLp 2 t‖ = 1) :
      eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ t ⬝ᵥ Z ω i) P ≤
        ENNReal.ofReal (Real.sqrt 48 * K_z) :=
    eLuxemburgNorm_sum_mul_le_of_iIndepFun hKz.le (hZ_indep.precomp (Prod.mk_right_injective i))
      (fun _ ↦ hZ_meas.eval_matrix) (hZ_mean i) (hZ_psi2 i)
      (by simpa [dotProduct, sq, ht] using dotProduct_self_eq_norm_sq t)
  exact singularValues_concentration_of_indepRows hn (by positivity) hZ_meas
    (iIndepFun_rows_of_iIndepFun_entries (fun _ _ ↦ hZ_meas.eval_matrix) hZ_indep)
    hrow_iso hrow_psi2 hα

/-! ### 4. Inverse Gram Eigenvalue Concentration (Lemma S.9) -/

/-- For any $M \in \mathbb{R}^{n \times d}$, $(M^\top M)^{-1}$ is Hermitian (symmetric). -/
lemma isHermitian_inv_gramMatrix {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    (ProbabilityTheory.gramMatrix M)⁻¹.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    ProbabilityTheory.gramMatrix_transpose]

/-- **Lemma S.9, part (i)**: $\mathbb{P}(\lambda_{\max}((Z^\top Z)^{-1}) >
(\sqrt{n} - \widetilde{C}(K_z)\sqrt{d} - \alpha)^{-2}) \le
2 \exp(-\widetilde{c}_1(K_z)\alpha^2)$. -/
theorem prob_maxEigenvalue_inv_gramMatrix_gt {n d : ℕ} [NeZero d] (hn : 1 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    {K_z : ℝ} (hKz : 0 < K_z) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0) (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    (hZ_nonsing : P {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα_lt : α < Real.sqrt n - matSingValConst K_z * Real.sqrt d) :
    P.real {ω | (Real.sqrt n - matSingValConst K_z * Real.sqrt d - α) ^ (-2 : ℝ) <
        (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue} ≤
      2 * Real.exp (-matSingValExpConst K_z * α ^ 2) := by
  let L := Real.sqrt n - matSingValConst K_z * Real.sqrt d - α
  have hL_pos : 0 < L := sub_pos.2 hα_lt
  have hsub : {ω | L ^ (-2 : ℝ) < (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue} ⊆
      {ω | ¬ (L ≤ singValMin (Z ω) ∧
          singValMax (Z ω) ≤ Real.sqrt n + matSingValConst K_z * Real.sqrt d + α)} ∪
        {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hunit : IsUnit (ProbabilityTheory.gramMatrix (Z ω))
    · left
      have hpd := (ProbabilityTheory.gramMatrix_posSemidef (Z ω)).posDef_iff_isUnit.2 hunit
      rw [hpd.maxEigenvalue_inv, Real.rpow_neg hL_pos.le,
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hω
      have hlt_sq := (inv_lt_inv₀ (sq_pos_of_pos hL_pos) hpd.minEigenvalue_pos).1 hω
      rw [singValMin_def, ← Real.sqrt_sq hL_pos.le]
      intro ⟨hge, _⟩; linarith [Real.sqrt_lt_sqrt hpd.minEigenvalue_pos.le hlt_sq]
    · exact Or.inr hunit
  have hnull : P.real {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} = 0 := by
    simp [Measure.real, hZ_nonsing]
  have hconc := singularValues_concentration_of_indepEntries hn hKz hZ_meas hZ_indep hZ_mean hZ_var
    hZ_psi2 hα0
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

/-- **Lemma S.9, part (ii)**: $\mathbb{P}(\lambda_{\min}((Z^\top Z)^{-1}) <
(\sqrt{n} + \widetilde{C}(K_z)\sqrt{d} + \alpha)^{-2}) \le
2 \exp(-\widetilde{c}_1(K_z)\alpha^2)$. -/
theorem prob_minEigenvalue_inv_gramMatrix_lt {n d : ℕ} [NeZero d] (hn : 1 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    {K_z : ℝ} (hKz : 0 < K_z) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0) (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    (hZ_nonsing : P {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} = 0)
    {α : ℝ} (hα0 : 0 ≤ α) :
    P.real {ω | (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue <
        (Real.sqrt n + matSingValConst K_z * Real.sqrt d + α) ^ (-2 : ℝ)} ≤
      2 * Real.exp (-matSingValExpConst K_z * α ^ 2) := by
  let U := Real.sqrt n + matSingValConst K_z * Real.sqrt d + α
  have hU_pos : 0 < U := by
    have hsn := Real.sqrt_pos.2 (Nat.cast_pos.2 hn); have hC := matSingValConst_pos K_z; positivity
  have hsub : {ω | (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue < U ^ (-2 : ℝ)} ⊆
      {ω | ¬ (Real.sqrt n - matSingValConst K_z * Real.sqrt d - α ≤ singValMin (Z ω) ∧
          singValMax (Z ω) ≤ U)} ∪ {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hunit : IsUnit (ProbabilityTheory.gramMatrix (Z ω))
    · left
      have hpd := (ProbabilityTheory.gramMatrix_posSemidef (Z ω)).posDef_iff_isUnit.2 hunit
      have hmax_pos : 0 < hpd.isHermitian.maxEigenvalue :=
        hpd.minEigenvalue_pos.trans_le hpd.isHermitian.minEigenvalue_le_maxEigenvalue
      rw [hpd.minEigenvalue_inv, Real.rpow_neg hU_pos.le,
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hω
      have hsq_lt := (inv_lt_inv₀ hmax_pos (sq_pos_of_pos hU_pos)).1 hω
      rw [singValMax_def, ← Real.sqrt_sq hU_pos.le]
      intro ⟨_, hle⟩; linarith [Real.sqrt_lt_sqrt (sq_nonneg U) hsq_lt]
    · exact Or.inr hunit
  have hnull : P.real {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} = 0 := by
    simp [Measure.real, hZ_nonsing]
  have hconc := singularValues_concentration_of_indepEntries hn hKz hZ_meas hZ_indep hZ_mean hZ_var
    hZ_psi2 hα0
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

/-! ### 5. Quadratic-Form Concentration for $\widetilde{v}^\top Z Z^\top \widetilde{v}$ (S.10) -/

/-- Bernstein rate constant $\widetilde{c}_2(K_z) = (36(48 K_z^2 + 2)^2)^{-1}$. -/
noncomputable def vtZZtvExpConst (K_z : ℝ) : ℝ := (36 * (48 * K_z ^ 2 + 2) ^ 2)⁻¹
lemma vtZZtvExpConst_def (K_z : ℝ) : vtZZtvExpConst K_z = (36 * (48 * K_z ^ 2 + 2) ^ 2)⁻¹ := rfl
lemma vtZZtvExpConst_pos (K_z : ℝ) : 0 < vtZZtvExpConst K_z := by
  rw [vtZZtvExpConst_def]; positivity

private lemma quadForm_Z_mul_transpose_const_bounds {n d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    {K_z : ℝ} (hKz : 0 < K_z) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0) (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    {u : Fin n → ℝ} (hu : ‖WithLp.toLp 2 u‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    P.real {ω | (d : ℝ) + κ < u ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ u)} ≤
        Real.exp (-vtZZtvExpConst K_z * min (κ ^ 2 / (d : ℝ)) κ) ∧
      P.real {ω | u ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ u) < (d : ℝ) - κ} ≤
        Real.exp (-vtZZtvExpConst K_z * min (κ ^ 2 / (d : ℝ)) κ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hu_sq : ∑ i : Fin n, u i ^ 2 = 1 := by
    simpa [dotProduct, sq, hu] using dotProduct_self_eq_norm_sq u
  let U : Fin d → Ω → ℝ := fun j ω ↦ u ⬝ᵥ (fun i ↦ Z ω i j)
  let Y : Fin d → Ω → ℝ := fun j ω ↦ U j ω ^ 2 - 1
  have hU_meas (j : Fin d) : Measurable (U j) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul hZ_meas.eval_matrix
  have hY_meas (j : Fin d) : AEStronglyMeasurable (Y j) P :=
    ((hU_meas j).pow_const 2 |>.sub measurable_const).aestronglyMeasurable
  have hY_indep : iIndepFun Y P :=
    (iIndepFun_rows_of_iIndepFun_entries (fun _ _ ↦ hZ_meas.eval_matrix)
      (hZ_indep.precomp (g := Prod.swap) Prod.swap_injective)).comp
      (fun _ (col : Fin n → ℝ) ↦ (u ⬝ᵥ col) ^ 2 - 1) fun _ ↦
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (measurable_pi_apply i)).pow_const 2 |>.sub measurable_const
  let K1 := 48 * K_z ^ 2 + 2
  have hK1_pos : 0 < K1 := by dsimp only [K1]; linarith [sq_nonneg K_z]
  have hY_mp (j : Fin d) : ∫ ω, Y j ω ∂P = 0 ∧
      eLuxemburgNorm (expPowerYoung 1) (Y j) P ≤ ENNReal.ofReal K1 := by
    have hvp (i : Fin n) := integral_sq_of_var_one (hZ_meas.eval_matrix (i := i) (j := j))
      (hZ_mean i j) (hZ_var i j)
    have hEU2 : ∫ ω, U j ω ^ 2 ∂P = 1 := by
      simpa only [U, dotProduct, hu_sq] using integral_sum_mul_sq_eq_of_iIndepFun
        (hZ_indep.precomp (Prod.mk_left_injective j)) (fun i ↦ (hvp i).1)
        (fun i ↦ (hvp i).2.1) (fun i ↦ hZ_mean i j) (fun i ↦ (hvp i).2.2) u
    have hU_psi2 := eLuxemburgNorm_sum_mul_le_of_iIndepFun hKz.le
      (hZ_indep.precomp (Prod.mk_left_injective j)) (fun _ ↦ hZ_meas.eval_matrix)
      (fun i ↦ hZ_mean i j) (fun i ↦ hZ_psi2 i j) hu_sq
    simpa only [K1, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 48)] using
      sq_sub_one_mean_and_psi1 (by positivity) (hU_meas j) hU_psi2 hEU2
  have hquad_eq (ω : Ω) : u ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ u) - (d : ℝ) = ∑ j : Fin d, Y j ω := by
    have hmul : u ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ u) = ∑ j : Fin d, U j ω ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, U, sq]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hmul]
  have hs_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hrate : -(1 / 36 : ℝ) * min (κ ^ 2 / (∑ _j : Fin d, K1 ^ 2))
      (κ / Finset.univ.sup' hs_ne (fun _ : Fin d ↦ K1)) ≤
      -vtZZtvExpConst K_z * min (κ ^ 2 / (d : ℝ)) κ := by
    rw [show ∑ _j : Fin d, K1 ^ 2 = (d : ℝ) * K1 ^ 2 by simp [Finset.sum_const, nsmul_eq_mul],
      Finset.sup'_const hs_ne K1, vtZZtvExpConst_def,
      show (36 * (48 * K_z ^ 2 + 2) ^ 2)⁻¹ = (36 * K1 ^ 2)⁻¹ from rfl]
    have hK1_sq : K1 ≤ K1 ^ 2 := by dsimp only [K1]; nlinarith [sq_nonneg K_z]
    have hmin : (K1 ^ 2)⁻¹ * min (κ ^ 2 / (d : ℝ)) κ ≤ min (κ ^ 2 / ((d : ℝ) * K1 ^ 2)) (κ / K1) :=
      le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
          (by field_simp [hd_pos.ne', hK1_pos.ne']))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
          (by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left hκ hK1_pos hK1_sq))
    refine (mul_le_mul_of_nonpos_left hmin (by norm_num : -(1 / 36 : ℝ) ≤ 0)).trans_eq ?_
    rw [mul_inv]; ring
  exact ⟨(measureReal_mono (fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hquad_eq ω]) (measure_ne_top P _)).trans
      ((bernstein_orliczPsi1_sum_ge_le hs_ne hY_indep (fun j _ ↦ hY_meas j)
        (fun j _ ↦ (hY_mp j).1) (fun _ _ ↦ hK1_pos) (fun j _ ↦ (hY_mp j).2) hκ).trans
        (Real.exp_le_exp.2 hrate)),
    (measureReal_mono (fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hquad_eq ω]) (measure_ne_top P _)).trans
      ((bernstein_orliczPsi1_sum_le_neg_le hs_ne hY_indep (fun j _ ↦ hY_meas j)
        (fun j _ ↦ (hY_mp j).1) (fun _ _ ↦ hK1_pos) (fun j _ ↦ (hY_mp j).2) hκ).trans
        (Real.exp_le_exp.2 hrate))⟩

private lemma tonelli_indep_sphere_bound {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ} (hZ_meas : Measurable Z)
    {v_tilde : Ω → Fin n → ℝ} (hv_meas : AEMeasurable v_tilde P)
    (hv_norm : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v_tilde ω)‖ = 1) (hZv : IndepFun Z v_tilde P)
    {E : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ)} (hE_meas : MeasurableSet E)
    {r : ℝ} (hr : 0 ≤ r)
    (hconst : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ = 1 → P.real {ω | (u, Z ω) ∈ E} ≤ r) :
    P.real {ω | (v_tilde ω, Z ω) ∈ E} ≤ r := by
  let μv := P.map v_tilde; let μZ := P.map Z
  have hμv_prob : IsProbabilityMeasure μv :=
    (Measure.isProbabilityMeasure_map_iff hv_meas).2 inferInstance
  have hae_u : ∀ᵐ u ∂μv, ‖WithLp.toLp 2 u‖ = 1 :=
    (ae_map_iff hv_meas (measurableSet_eq_fun (continuous_norm.comp
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ))).measurable
      measurable_const)).2 hv_norm
  have hmeas_le : P {ω | (v_tilde ω, Z ω) ∈ E} ≤ ENNReal.ofReal r := by
    change P ((fun ω ↦ (v_tilde ω, Z ω)) ⁻¹' E) ≤ ENNReal.ofReal r
    rw [← Measure.map_apply_of_aemeasurable (hv_meas.prodMk hZ_meas.aemeasurable) hE_meas,
      hZv.symm.map_prod_eq_prod_map_map hv_meas hZ_meas.aemeasurable, Measure.prod_apply hE_meas]
    refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, hμv_prob.measure_univ, mul_one])
    filter_upwards [hae_u] with u hu
    rw [show μZ (Prod.mk u ⁻¹' E) = P {ω | (u, Z ω) ∈ E} from Measure.map_apply hZ_meas
      (hE_meas.preimage (measurable_const.prodMk measurable_id)),
      ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hconst u hu)
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq (ENNReal.toReal_ofReal hr)

private lemma measurable_quadForm_prod {n d : ℕ} : Measurable
    (fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ ↦ p.1 ⬝ᵥ ((p.2 * (p.2)ᵀ) *ᵥ p.1)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (Matrix.measurable_apply.comp measurable_snd).mul
          (Matrix.measurable_apply.comp measurable_snd)).mul
        ((measurable_pi_apply j).comp measurable_fst))

/-- **Lemma S.10 (upper tail)**: $\mathbb{P}(\widetilde{v}^\top Z Z^\top \widetilde{v} > d + \kappa)
\le \exp(-\widetilde{c}_2(K_z) \min(\kappa^2 / d, \kappa))$. -/
theorem prob_quadForm_Z_mul_transpose_gt {n d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ} {K_z : ℝ}
    (hKz : 0 < K_z) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0) (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    {v_tilde : Ω → Fin n → ℝ} (hv_meas : AEMeasurable v_tilde P)
    (hv_norm : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v_tilde ω)‖ = 1) (hZv : IndepFun Z v_tilde P)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    P.real {ω | (d : ℝ) + κ < v_tilde ω ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ v_tilde ω)} ≤
      Real.exp (-vtZZtvExpConst K_z * min (κ ^ 2 / (d : ℝ)) κ) :=
  tonelli_indep_sphere_bound hZ_meas hv_meas hv_norm hZv
    (measurableSet_lt measurable_const measurable_quadForm_prod) (Real.exp_pos _).le fun _ hu ↦
    (quadForm_Z_mul_transpose_const_bounds hd hKz hZ_meas hZ_indep hZ_mean hZ_var hZ_psi2 hu hκ).1

/-- **Lemma S.10 (lower tail)**: $\mathbb{P}(\widetilde{v}^\top Z Z^\top \widetilde{v} < d - \kappa)
\le \exp(-\widetilde{c}_2(K_z) \min(\kappa^2 / d, \kappa))$. -/
theorem prob_quadForm_Z_mul_transpose_lt {n d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ} {K_z : ℝ}
    (hKz : 0 < K_z) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0) (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    {v_tilde : Ω → Fin n → ℝ} (hv_meas : AEMeasurable v_tilde P)
    (hv_norm : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v_tilde ω)‖ = 1) (hZv : IndepFun Z v_tilde P)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    P.real {ω | v_tilde ω ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ v_tilde ω) < (d : ℝ) - κ} ≤
      Real.exp (-vtZZtvExpConst K_z * min (κ ^ 2 / (d : ℝ)) κ) :=
  tonelli_indep_sphere_bound hZ_meas hv_meas hv_norm hZv
    (measurableSet_lt measurable_quadForm_prod measurable_const) (Real.exp_pos _).le fun _ hu ↦
    (quadForm_Z_mul_transpose_const_bounds hd hKz hZ_meas hZ_indep hZ_mean hZ_var hZ_psi2 hu hκ).2

/-! ### 6. Convenience Specializations to `RegularityConditions` -/

section RegularitySpecializations

variable {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
  {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}

/-- Specialization of `prob_maxEigenvalue_inv_gramMatrix_gt` to `RegularityConditions`. -/
theorem RegularityConditions.prob_maxEigenvalue_inv_gramMatrix_gt
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) {n : ℕ} [NeZero (d n)]
    (hn : n₀ ≤ n) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_lt : α < Real.sqrt n - matSingValConst K_z * Real.sqrt (d n)) :
    (P n).real {ω | (Real.sqrt n - matSingValConst K_z * Real.sqrt (d n) - α) ^ (-2 : ℝ) <
        (isHermitian_inv_gramMatrix (Z n ω)).maxEigenvalue} ≤
      2 * Real.exp (-matSingValExpConst K_z * α ^ 2) :=
  have : IsProbabilityMeasure (P n) := h.prob n hn
  Papers.arxiv_2410_05567.prob_maxEigenvalue_inv_gramMatrix_gt (h.n₀_pos.trans hn) h.K_z_pos
    (h.Z_meas n hn) (h.Z_indep n hn) (h.Z_mean n hn) (h.Z_var n hn) (h.Z_psi2 n hn)
    (h.gramZ_nonsing_ae n hn) hα0 hα_lt

/-- Specialization of `prob_minEigenvalue_inv_gramMatrix_lt` to `RegularityConditions`. -/
theorem RegularityConditions.prob_minEigenvalue_inv_gramMatrix_lt
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) {n : ℕ} [NeZero (d n)]
    (hn : n₀ ≤ n) {α : ℝ} (hα0 : 0 ≤ α) :
    (P n).real {ω | (isHermitian_inv_gramMatrix (Z n ω)).minEigenvalue <
        (Real.sqrt n + matSingValConst K_z * Real.sqrt (d n) + α) ^ (-2 : ℝ)} ≤
      2 * Real.exp (-matSingValExpConst K_z * α ^ 2) :=
  have : IsProbabilityMeasure (P n) := h.prob n hn
  Papers.arxiv_2410_05567.prob_minEigenvalue_inv_gramMatrix_lt (h.n₀_pos.trans hn) h.K_z_pos
    (h.Z_meas n hn) (h.Z_indep n hn) (h.Z_mean n hn) (h.Z_var n hn) (h.Z_psi2 n hn)
    (h.gramZ_nonsing_ae n hn) hα0

/-- Specialization of `prob_quadForm_Z_mul_transpose_gt` to `RegularityConditions`. -/
theorem RegularityConditions.prob_quadForm_Z_mul_transpose_gt
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) {n : ℕ} (hn : n₀ ≤ n)
    {v_tilde : Ω n → Fin n → ℝ} (hv_meas : AEMeasurable v_tilde (P n))
    (hv_norm : ∀ᵐ ω ∂(P n), ‖WithLp.toLp 2 (v_tilde ω)‖ = 1)
    (hZv : IndepFun (Z n) v_tilde (P n)) {κ : ℝ} (hκ : 0 ≤ κ) :
    (P n).real {ω | (d n : ℝ) + κ < v_tilde ω ⬝ᵥ ((Z n ω * (Z n ω)ᵀ) *ᵥ v_tilde ω)} ≤
      Real.exp (-vtZZtvExpConst K_z * min (κ ^ 2 / (d n : ℝ)) κ) :=
  have : IsProbabilityMeasure (P n) := h.prob n hn
  Papers.arxiv_2410_05567.prob_quadForm_Z_mul_transpose_gt (h.d_pos n hn) h.K_z_pos
    (h.Z_meas n hn) (h.Z_indep n hn) (h.Z_mean n hn) (h.Z_var n hn) (h.Z_psi2 n hn)
    hv_meas hv_norm hZv hκ

/-- Specialization of `prob_quadForm_Z_mul_transpose_lt` to `RegularityConditions`. -/
theorem RegularityConditions.prob_quadForm_Z_mul_transpose_lt
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) {n : ℕ} (hn : n₀ ≤ n)
    {v_tilde : Ω n → Fin n → ℝ} (hv_meas : AEMeasurable v_tilde (P n))
    (hv_norm : ∀ᵐ ω ∂(P n), ‖WithLp.toLp 2 (v_tilde ω)‖ = 1)
    (hZv : IndepFun (Z n) v_tilde (P n)) {κ : ℝ} (hκ : 0 ≤ κ) :
    (P n).real {ω | v_tilde ω ⬝ᵥ ((Z n ω * (Z n ω)ᵀ) *ᵥ v_tilde ω) < (d n : ℝ) - κ} ≤
      Real.exp (-vtZZtvExpConst K_z * min (κ ^ 2 / (d n : ℝ)) κ) :=
  have : IsProbabilityMeasure (P n) := h.prob n hn
  Papers.arxiv_2410_05567.prob_quadForm_Z_mul_transpose_lt (h.d_pos n hn) h.K_z_pos
    (h.Z_meas n hn) (h.Z_indep n hn) (h.Z_mean n hn) (h.Z_var n hn) (h.Z_psi2 n hn)
    hv_meas hv_norm hZv hκ

end RegularitySpecializations

end Papers.arxiv_2410_05567
