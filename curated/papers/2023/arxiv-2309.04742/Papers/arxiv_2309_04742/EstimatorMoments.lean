module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04742.IPSExistence
public import Papers.arxiv_2309_04742.MeanFieldFlow

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Moments.Covariance

/-!
# Gaussian Moment Bounds and $L^p$ Integrability for ALDI Estimators

Moment, matrix-norm, and empirical-statistic helpers, the Section C.2 Gaussian quadratic
exponential MGF and asymptotic limit lemmas, single-particle Gaussian moment-transfer bounds, and
$L^p(\Omega)$ integrability (`MemLp`) of the mean-field estimators, IPS empirical covariance, and
$\Delta_s$ for Diksha Bhandari, Jakiw Pidstrigach, and Sebastian Reich, *Affine Invariant ensemble
transform methods to improve predictive uncertainty in neural networks* (`arXiv:2309.04742v1`),
under standard Lean axioms.

## Source correspondence

- `journal.tex` (`arXiv:2309.04742v1`): Section 3.2
  (`prop:apriori_moment_bound`, lines 651–656), Section C.2 (lines 1558–1636), and Section C.3
  (`prop:convergence_estimators`, lines 1802–1949).

## Formalization notes

See `Papers/arxiv_2309_04742/Errata.lean` and `Papers/arxiv_2309_04742/README.md` for Item 7
(`line 1824`), where the outer $L^p(\Omega)$ norm omitted in the print display is present in
`ips_cov_matOpNorm_moment_le`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev piGauss {D : ℕ} (m₀ : Vec D) (P₀ : Mat D) (J : ℕ) :=
  Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀
private abbrev stdG (D : ℕ) := stdGaussian (Vec D)

/-! ### 1. General Moment, Matrix, and Empirical-Statistic Helpers -/

section Helpers

theorem continuous_finset_sum_aux {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuous_matFrobNorm_comp {X m n : Type*} [TopologicalSpace X] [Fintype m]
    [Fintype n] (f : X → Matrix m n ℝ) (hf : ∀ i k, Continuous (fun x ↦ f x i k)) :
    Continuous (fun x ↦ matFrobNorm (f x)) := by
  rw [show (fun x ↦ matFrobNorm (f x)) = fun x ↦ Real.sqrt (∑ i, ∑ k, f x i k ^ 2) from
    funext fun x ↦ by rw [← matFrobNorm_sq_eq_sum (f x), Real.sqrt_sq (matFrobNorm_nonneg _)]]
  exact Real.continuous_sqrt.comp (continuous_finset_sum_aux Finset.univ fun i _ ↦
    continuous_finset_sum_aux Finset.univ fun k _ ↦ (hf i k).pow 2)

private lemma continuous_matOpNorm_comp {X m n : Type*} [TopologicalSpace X] [Fintype m]
    [Fintype n] [DecidableEq n] (f : X → Matrix m n ℝ)
    (hf : ∀ i k, Continuous (fun x ↦ f x i k)) : Continuous (fun x ↦ matOpNorm (f x)) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun x ↦ matFrobNorm (f x - f x₀)) (𝓝 x₀) (𝓝 0) := by
    simpa only [sub_self, matFrobNorm_zero] using ((continuous_matFrobNorm_comp (fun x ↦ f x - f x₀)
      fun i k ↦ (hf i k).sub continuous_const).continuousAt (x := x₀)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _)
    fun x ↦ ?_
  have h1 := matOpNorm_add_le (f x - f x₀) (f x₀); rw [sub_add_cancel] at h1
  have h2 := matOpNorm_add_le (f x₀ - f x) (f x)
  rw [sub_add_cancel, show f x₀ - f x = -(f x - f x₀) by abel, matOpNorm_neg] at h2
  have := matOpNorm_le_matFrobNorm (f x - f x₀); rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma memLp_matOpNorm_of_frob {Ω m n : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {μ : Measure Ω}
    {f : Ω → Matrix m n ℝ} {p : ℝ≥0∞} (hf : ∀ i k, Continuous (fun ω ↦ f ω i k))
    (hfr : MemLp (fun ω ↦ matFrobNorm (f ω)) p μ) : MemLp (fun ω ↦ matOpNorm (f ω)) p μ :=
  hfr.mono (continuous_matOpNorm_comp f hf).aestronglyMeasurable (.of_forall fun _ ↦ by
    rw [Real.norm_of_nonneg (matOpNorm_nonneg _), Real.norm_of_nonneg (matFrobNorm_nonneg _)]
    exact matOpNorm_le_matFrobNorm _)

theorem rvLpNorm_matOpNorm_le_frob {Ω m n : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {μ : Measure Ω} {p : ℝ}
    (hp : 0 < p) {f : Ω → Matrix m n ℝ} (hf : ∀ i k, Continuous (fun ω ↦ f ω i k))
    (hfr : MemLp (fun ω ↦ matFrobNorm (f ω)) (ENNReal.ofReal p) μ) :
    rvLpNorm μ p (fun ω ↦ matOpNorm (f ω)) ≤ rvLpNorm μ p (fun ω ↦ matFrobNorm (f ω)) :=
  rvLpNorm_mono hp (continuous_matOpNorm_comp f hf).aestronglyMeasurable hfr (.of_forall fun _ ↦ by
    rw [abs_of_nonneg (matOpNorm_nonneg _), abs_of_nonneg (matFrobNorm_nonneg _)]
    exact matOpNorm_le_matFrobNorm _)

theorem continuous_logisticProb_aux {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) :
    Continuous (logisticProb Φ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨1 / 4 * matFrobNorm Φ, mul_nonneg (by norm_num)
    (matFrobNorm_nonneg _)⟩) fun θ₁ θ₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact norm_logisticProb_sub_le Φ θ₁ θ₂).continuous

theorem continuous_logisticWeightMat_entry {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (i k : Fin N) : Continuous (fun θ ↦ logisticWeightMat Φ θ i k) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨1 / 4 * matFrobNorm Φ, mul_nonneg (by norm_num)
    (matFrobNorm_nonneg _)⟩) fun θ₁ θ₂ ↦ by rw [Real.dist_eq, dist_eq_norm]; exact
      (abs_apply_le_matFrobNorm _ i k).trans (matFrobNorm_logisticWeightMat_sub_le Φ θ₁ θ₂)
    ).continuous

private lemma continuous_empMean_aux {D J : ℕ} : Continuous (empMean (D := D) (J := J)) := by
  rw [funext empMean_eq_smul_sum]; exact (continuous_const (y := (J : ℝ)⁻¹)).smul
    (continuous_finset_sum_aux Finset.univ fun j _ ↦ continuous_apply j)

theorem continuous_empCov_entry {D J : ℕ} (i k : Fin D) :
    Continuous (fun θ : Fin J → EuclideanSpace ℝ (Fin D) ↦ empCov θ i k) := by
  rw [show (fun θ : Fin J → Vec D ↦ empCov θ i k) = fun θ ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
      (EuclideanSpace.proj (𝕜 := ℝ) i (θ j - empMean θ)) *
        (EuclideanSpace.proj (𝕜 := ℝ) k (θ j - empMean θ)) from funext fun θ ↦ by
      simp [empCov_eq_smul_sum_vecMulVec, Matrix.sum_apply, Matrix.vecMulVec_apply]]
  refine continuous_const.mul (continuous_finset_sum_aux Finset.univ fun j _ ↦ ?_)
  have hs := (continuous_apply j).sub (continuous_empMean_aux (D := D) (J := J))
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hs).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hs)

theorem matFrobNorm_vecMulVec_self {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    matFrobNorm (Matrix.vecMulVec v.ofLp v.ofLp) = ‖v‖ ^ 2 := by
  refine (sq_eq_sq₀ (matFrobNorm_nonneg _) (sq_nonneg ‖v‖)).mp ?_; rw [matFrobNorm_sq_eq_sum]
  rw [show ∑ i : Fin D, ∑ k : Fin D, (Matrix.vecMulVec v.ofLp v.ofLp i k) ^ 2 =
      (∑ i : Fin D, v i ^ 2) ^ 2 by
    simp_rw [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]]
  congr 1; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

theorem matFrobNorm_le_sum_abs {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A ≤ ∑ i : m, ∑ k : n, |A i k| := by
  rw [← Real.sqrt_sq (matFrobNorm_nonneg A), matFrobNorm_sq_eq_sum]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [show ∑ i : m, ∑ k : n, A i k ^ 2 = ∑ ik : m × n, |A ik.1 ik.2| ^ 2 from by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm,
    (Fintype.sum_prod_type (fun ik : m × n ↦ |A ik.1 ik.2|)).symm, sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun ik _ ↦ (sq _).trans_le <| mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun ik' : m × n ↦ |A ik'.1 ik'.2|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ ik)) (abs_nonneg _)

theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) :=
    fun {x y} hx hxy ↦ by
      have hsq : Real.sqrt y ≤ Real.sqrt x + Real.sqrt (y - x) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt (sub_nonneg.mpr hxy)]
          nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg (y - x)]⟩
      linarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact hle ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hb hba

theorem empMean_sub_const {D J : ℕ} (hJ : 0 < J) (θ : Fin J → EuclideanSpace ℝ (Fin D))
    (c : EuclideanSpace ℝ (Fin D)) :
    empMean (fun j ↦ θ j - c) = empMean θ - c := by
  rw [empMean_eq_smul_sum, empMean_eq_smul_sum, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne'), one_smul]

theorem empCov_sub_const {D J : ℕ} (hJ : 0 < J) (θ : Fin J → EuclideanSpace ℝ (Fin D))
    (c : EuclideanSpace ℝ (Fin D)) :
    empCov (fun j ↦ θ j - c) = empCov θ := by
  ext i k; simp only [empCov_eq_smul_sum_vecMulVec, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, PiLp.sub_apply, empMean_sub_const hJ, smul_eq_mul, one_div]
  exact congrArg ((J : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem empCov_sub_eq_avg_vecMulVec_sub {D J : ℕ} (hJ : 0 < J)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) : empCov θ - P = ((J : ℝ)⁻¹) • ∑ j : Fin J,
      (Matrix.vecMulVec (θ j - m).ofLp (θ j - m).ofLp - P) -
        Matrix.vecMulVec (empMean θ - m).ofLp (empMean θ - m).ofLp := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hub : ∀ i : Fin D, ∑ j : Fin J, ((θ j).ofLp i - m.ofLp i) =
      (J : ℝ) * ((empMean θ).ofLp i - m.ofLp i) := fun i ↦ by
    have hs : ∑ j : Fin J, (θ j - m) = (J : ℝ) • (empMean θ - m) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, empMean_eq_smul_sum, smul_sub, smul_smul, mul_inv_cancel₀ hJ0,
        one_smul]
    simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun x : Vec D ↦ x i) hs
  rw [← empCov_sub_const hJ θ m, empCov_eq_smul_sum_vecMulVec, empMean_sub_const hJ]; ext i k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    WithLp.ofLp_sub, Pi.sub_apply, smul_eq_mul, one_div]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : ∑ j : Fin J, ((θ j).ofLp i - m.ofLp i - ((empMean θ).ofLp i - m.ofLp i)) *
      ((θ j).ofLp k - m.ofLp k - ((empMean θ).ofLp k - m.ofLp k)) =
      (∑ j : Fin J, ((θ j).ofLp i - m.ofLp i) * ((θ j).ofLp k - m.ofLp k)) -
        (∑ j : Fin J, ((θ j).ofLp i - m.ofLp i)) * ((empMean θ).ofLp k - m.ofLp k) -
        ((empMean θ).ofLp i - m.ofLp i) * (∑ j : Fin J, ((θ j).ofLp k - m.ofLp k)) +
        (J : ℝ) * (((empMean θ).ofLp i - m.ofLp i) * ((empMean θ).ofLp k - m.ofLp k)) := by
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h1, hub i, hub k]; field_simp [hJ0]; ring

theorem memLp_finset_sum_fun' {ι Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (s : Finset ι) {p : ℝ≥0∞} {X : ι → Ω → E} (hX : ∀ i ∈ s, MemLp (X i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) p P :=
  (memLp_finsetSum' s hX).ae_eq (.of_forall fun ω ↦ Finset.sum_apply ω s X)

theorem memLp_sq_of_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ}
    (hq : 0 < q) {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal (2 * q)) P) :
    MemLp (fun ω ↦ X ω ^ 2) (ENNReal.ofReal q) P := by
  rw [memLp_iff, show (fun ω ↦ X ω ^ 2) = fun ω ↦ ‖X ω‖ ^ (2 : ℝ) from funext fun ω ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs], eLpNorm_norm_rpow X hX.aestronglyMeasurable
    zero_lt_two, ← ENNReal.ofReal_mul hq.le, mul_comm q 2]
  exact ENNReal.rpow_lt_top_of_nonneg zero_le_two hX.eLpNorm_ne_top

theorem rvLpNorm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} (hq : 0 < q)
    (X : Ω → ℝ) : rvLpNorm P q (fun ω ↦ X ω ^ 2) = rvLpNorm P (2 * q) X ^ 2 := by
  rw [rvLpNorm_def, rvLpNorm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _), show (1 / (2 * q)) * ((2 : ℕ) : ℝ) = 1 / q by
    push_cast; field_simp [hq.ne']]
  exact congrArg (· ^ (1 / q)) (integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (X ω), ← Real.rpow_natCast |X ω| 2,
      ← Real.rpow_mul (abs_nonneg _)]; norm_num))

theorem memLp_sqrt_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {q : ℝ} {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal q) P) :
    MemLp (fun ω ↦ Real.sqrt (X ω)) (ENNReal.ofReal q) P := by
  refine ((memLp_const (1 : ℝ)).add hX.norm).mono
    (Real.continuous_sqrt.comp_aestronglyMeasurable hX.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (add_nonneg zero_le_one (norm_nonneg _)), Real.norm_eq_abs]
  rcases le_or_gt (X ω) 1 with hx | hx
  · linarith [Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩, abs_nonneg (X ω)]
  · linarith [Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩, le_abs_self (X ω)]

theorem rvLpNorm_sqrt_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ}
    (hq : 0 < q) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    rvLpNorm P q (fun ω ↦ Real.sqrt (X ω)) = Real.sqrt (rvLpNorm P (q / 2) X) := by
  rw [rvLpNorm_def, rvLpNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _), show (1 / (q / 2)) * (1 / 2 : ℝ) = 1 / q by
    field_simp [hq.ne']]
  exact congrArg (· ^ (1 / q)) (integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hX ω), abs_of_nonneg (hX ω)]; ring_nf))

theorem rvLpNorm_const_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c) :
    rvLpNorm P q (fun _ ↦ c) = c := by
  rw [rvLpNorm_def, integral_const, probReal_univ, one_smul, abs_of_nonneg hc,
    ← Real.rpow_mul hc, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem rvLpNorm_le_mul_add_const_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p A M₀ C₀ r : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hM₀ : 0 ≤ M₀)
    (hr : 0 ≤ r) {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X P) (hY : MemLp Y (ENNReal.ofReal p) P)
    (hpt : ∀ ω, |X ω| ≤ A * (|Y ω| + M₀)) (hYb : rvLpNorm P p Y ≤ C₀ * r) :
    rvLpNorm P p X ≤ (A * max C₀ M₀) * (1 + r) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmono := rvLpNorm_mono hp0 hX ((hY.norm.add (memLp_const M₀)).const_mul A)
    (.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hA (add_nonneg (abs_nonneg _) hM₀))]
      exact hpt ω)
  rw [rvLpNorm_const_mul P hp0, abs_of_nonneg hA] at hmono
  have htri := (rvLpNorm_add_le hp hY.norm (memLp_const M₀ : MemLp (fun _ ↦ M₀) _ P)).trans
    (add_le_add ((show rvLpNorm P p (fun ω ↦ ‖Y ω‖) = rvLpNorm P p Y by simp [rvLpNorm_def]) ▸ hYb)
      (rvLpNorm_const_nonneg P hp0 hM₀).le)
  exact (hmono.trans (mul_le_mul_of_nonneg_left htri hA)).trans <| (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) (le_max_right _ _)) hA).trans_eq
    (by ring)

end Helpers

/-! ### 2. Section C.2 Gaussian Quadratic Exponential MGF and Limit -/

section GaussianMGF

/-- Exponential quadratic integrability `exp (t * x^2)` under `N(0, 1)` for `t < 1 / 2`. -/
theorem integrable_exp_mul_sq_gaussianReal {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
  have hint := (integrable_exp_neg_mul_sq (sub_pos.mpr ht)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_norm, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  simp_rw [show ∀ x : ℝ, (gaussianPDF 0 1 * fun a ↦ ENNReal.ofReal ‖Real.exp (t * a ^ 2)‖) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2)) from fun x ↦
    by simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one,
      sub_zero, Real.norm_of_nonneg (Real.exp_nonneg _)]; rw [← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← Real.exp_add]; congr 3; ring]
  have hf := hint.hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hf
  simpa only [Real.norm_of_nonneg (by positivity :
    0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * _ ^ 2))] using hf

/-- **Gaussian quadratic exponential MGF**: `∫ exp (t * x^2) dN(0, 1) = (1 - 2 * t)^(-1 / 2)`
for `t < 1 / 2` (`Section C.2`, `journal.tex:1603–1612`). -/
theorem integral_exp_mul_sq_gaussianReal {t : ℝ} (ht : t < 1 / 2) :
    ∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * t) ^ (-1 / 2 : ℝ) := by
  have h2t : 0 < 1 - 2 * t := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)) = fun x ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) from funext fun x ↦ by
      rw [smul_eq_mul, gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
    integral_const_mul, integral_gaussian (1 / 2 - t), ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity), show (2 * Real.pi)⁻¹ * (Real.pi / (1 / 2 - t)) = (1 - 2 * t)⁻¹
      by field_simp [Real.pi_ne_zero],
    Real.sqrt_eq_rpow, Real.inv_rpow h2t.le, ← Real.rpow_neg h2t.le]; norm_num

private lemma exp_avg_sq_eq_prod {J : ℕ} (α : ℝ) (ω : Fin J → ℝ) :
    Real.exp (α * ((1 / (J : ℝ)) * ∑ j : Fin J, ω j ^ 2)) =
      ∏ j : Fin J, Real.exp ((α / (J : ℝ)) * ω j ^ 2) := by
  rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum]
  exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Integrability of `exp (α * (1 / J) * ∑_j Z_j^2)` under i.i.d. `N(0, 1)^J` when `2 * α < J`. -/
theorem integrable_exp_avg_sq_pi_gaussianReal {J : ℕ} (hJ : 0 < J) {α : ℝ}
    (hα : 2 * α < (J : ℝ)) :
    Integrable (fun ω : Fin J → ℝ ↦ Real.exp (α * ((1 / (J : ℝ)) * ∑ j : Fin J, ω j ^ 2)))
      (Measure.pi fun _ : Fin J ↦ gaussianReal 0 1) := by
  have ht : α / (J : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hJ) two_pos]; linarith
  have hind : ProbabilityTheory.iIndepFun (fun j (ω : Fin J → ℝ) ↦ ENNReal.ofReal
      (Real.exp ((α / (J : ℝ)) * ω j ^ 2))) (Measure.pi fun _ : Fin J ↦ gaussianReal 0 1) :=
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ x ↦ ENNReal.ofReal (Real.exp ((α / (J : ℝ)) * x ^ 2))) (fun _ ↦ by fun_prop)
  simp_rw [exp_avg_sq_eq_prod]; refine ⟨(continuous_finset_prod_aux Finset.univ fun j _ ↦
    Real.continuous_exp.comp (continuous_const.mul ((continuous_apply j).pow 2))
    ).aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_norm]
  simp_rw [show ∀ ω : Fin J → ℝ, ENNReal.ofReal ‖∏ j : Fin J, Real.exp ((α / (J : ℝ)) * ω j ^ 2)‖ =
    ∏ j : Fin J, ENNReal.ofReal (Real.exp ((α / (J : ℝ)) * ω j ^ 2)) from fun ω ↦ by rw
      [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]]
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind (fun _ ↦ by fun_prop)]
  refine ENNReal.prod_lt_top fun j _ ↦ ?_
  have hcomp := (MeasureTheory.measurePreserving_eval (fun _ : Fin J ↦ gaussianReal 0 1)
    j).integrable_comp_of_integrable (integrable_exp_mul_sq_gaussianReal ht)
  simpa [hasFiniteIntegral_iff_norm, Real.norm_of_nonneg (Real.exp_nonneg _)] using
    hcomp.hasFiniteIntegral

/-- **Product Gaussian quadratic exponential MGF** (`Section C.2`, `journal.tex:1600–1612`):
for `2 * α < J`, `∫ exp (α * (1 / J) * ∑_j Z_j^2) dN(0, 1)^J = (1 - 2 * α / J)^(-J / 2)`. -/
theorem integral_exp_avg_sq_pi_gaussianReal {J : ℕ} (hJ : 0 < J) {α : ℝ}
    (hα : 2 * α < (J : ℝ)) :
    ∫ ω : Fin J → ℝ, Real.exp (α * ((1 / (J : ℝ)) * ∑ j : Fin J, ω j ^ 2))
        ∂(Measure.pi fun _ : Fin J ↦ gaussianReal 0 1) =
      (1 - 2 * α / (J : ℝ)) ^ (-(J : ℝ) / 2) := by
  have hJ0 : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have ht : α / (J : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hJ0 two_pos]; linarith
  have hbase : 0 < 1 - 2 * α / (J : ℝ) := by rw [sub_pos, div_lt_one hJ0]; exact hα
  let ℙ₀ : Measure (Fin J → ℝ) := Measure.pi fun _ : Fin J ↦ gaussianReal 0 1
  have hind : ProbabilityTheory.iIndepFun (fun j (ω : Fin J → ℝ) ↦ ω j) ℙ₀ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  simp_rw [exp_avg_sq_eq_prod]; rw [hind.integral_fun_prod_comp (f := fun _ x ↦
    Real.exp ((α / (J : ℝ)) * x ^ 2)) (fun j ↦ (measurable_pi_apply j).aemeasurable)
    fun _ ↦ by fun_prop]
  have hfac : ∀ j : Fin J, ∫ ω : Fin J → ℝ, Real.exp ((α / (J : ℝ)) * ω j ^ 2) ∂ℙ₀ =
      (1 - 2 * α / (J : ℝ)) ^ (-1 / 2 : ℝ) := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin J ↦ gaussianReal 0 1) j
    have hi := integral_map (μ := ℙ₀) hmp.measurable.aemeasurable
      (f := fun x : ℝ ↦ Real.exp ((α / (J : ℝ)) * x ^ 2)) (by fun_prop)
    rw [hmp.map_eq] at hi; rw [← hi, integral_exp_mul_sq_gaussianReal ht,
      show 2 * (α / (J : ℝ)) = 2 * α / (J : ℝ) by ring]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast _ J, ← Real.rpow_mul hbase.le]; congr 1; ring

/-- **Section C.2 exponential limit** (`journal.tex:1613–1628`):
`(1 - 2 * α / J)^(-J / 2) → exp α` as `J → ∞`. -/
theorem tendsto_one_sub_two_mul_div_rpow_exp (α : ℝ) :
    Tendsto (fun J : ℕ ↦ (1 - 2 * α / (J : ℝ)) ^ (-(J : ℝ) / 2)) atTop (𝓝 (Real.exp α)) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · simp
  · have hpos : ∀ᶠ J : ℕ in atTop, 0 < 1 - 2 * α / (J : ℝ) := by
      filter_upwards [eventually_gt_atTop (Nat.ceil (2 * |α|) + 1)] with J hJ
      have hJ_gt : 2 * |α| < (J : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_lt hJ)
      have hJ0 : (0 : ℝ) < J := (by positivity : (0 : ℝ) ≤ 2 * |α|).trans_lt hJ_gt
      have hdiv : 2 * α / (J : ℝ) < 1 :=
        (div_lt_one hJ0).mpr ((le_abs_self (2 * α)).trans_lt (by simpa [abs_mul] using hJ_gt))
      linarith
    have hlog_deriv : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 + t)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.log_one, sub_zero, smul_eq_mul, inv_one] using
        (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
    have hh : Tendsto (fun J : ℕ ↦ -2 * α / (J : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_div_atTop_nhds_zero_nat (-2 * α)) <| by
          filter_upwards [eventually_gt_atTop 0] with J hJ
          exact div_ne_zero (mul_ne_zero (by norm_num) hα0) (Nat.cast_ne_zero.mpr hJ.ne')
    have hlim_arg : Tendsto (fun J : ℕ ↦ (-(J : ℝ) / 2) * Real.log (1 - 2 * α / (J : ℝ)))
        atTop (𝓝 α) := by
      have hmul := (hlog_deriv.comp hh).const_mul α; rw [mul_one] at hmul; refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with J hJ
      have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'; dsimp only [Function.comp_def]
      rw [show 1 + (-2 * α / (J : ℝ)) = 1 - 2 * α / (J : ℝ) by ring, ← mul_assoc,
        show α * (-2 * α / (J : ℝ))⁻¹ = -(J : ℝ) / 2 by field_simp [hα0, hJ0]]
    refine hlim_arg.rexp.congr' ?_
    filter_upwards [hpos] with J hJ; rw [Real.rpow_def_of_pos hJ, mul_comm]

end GaussianMGF

/-! ### 3. Single-Particle Gaussian Representation, Independence, and Moment Transfers -/

section SingleParticleGaussian

variable {D N J : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}

/-- The `L^q` norm of `‖z‖` under the standard Gaussian measure on `EuclideanSpace ℝ (Fin D)`. -/
def stdGaussianNormLp (D : ℕ) (q : ℝ) : ℝ :=
  rvLpNorm (stdGaussian (EuclideanSpace ℝ (Fin D))) q (fun z ↦ ‖z‖)

theorem stdGaussianNormLp_def (D : ℕ) (q : ℝ) :
    stdGaussianNormLp D q = rvLpNorm (stdGaussian (EuclideanSpace ℝ (Fin D))) q (fun z ↦ ‖z‖) :=
  by rfl

private lemma measurePreserving_aldiMeanFieldFlow_eval (hPprior : P_prior.PosDef)
    (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (j : Fin J) :
    MeasurePreserving (fun ω : Fin J → Vec D ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))
      (piGauss m₀ P₀ J) (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) :=
  (measurePreserving_aldiMeanFieldFlow Φ d m_prior hPprior m₀ hP₀ hs).comp
    (MeasureTheory.measurePreserving_eval (fun _ : Fin J ↦ multivariateGaussian m₀ P₀) j)

theorem matOpNorm_meanFieldCov_le_exp_max (hPprior : P_prior.PosDef) (hP₀ : P₀.PosSemidef)
    {s T : ℝ} (hs : s ∈ Set.Icc 0 T) :
    matOpNorm (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) ≤ Real.exp (max T 0) * matFrobNorm P₀ :=
  (matOpNorm_meanFieldCov_le Φ d m_prior hPprior m₀ hP₀ hs.1).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hs.2.trans (le_max_left T 0))) (matFrobNorm_nonneg P₀))

private lemma norm_toEuclideanLin_sqrt_meanFieldCov_le (hPprior : P_prior.PosDef)
    (hP₀ : P₀.PosSemidef) {s T : ℝ} (hs : s ∈ Set.Icc 0 T) (z : Vec D) :
    ‖(CFC.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)).toEuclideanLin z‖ ≤
      Real.sqrt (Real.exp (max T 0) * matFrobNorm P₀) * ‖z‖ := by
  set P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s; let S := CFC.sqrt P_s
  have hP_psd := posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s
  have hP_symm : P_s.IsSymm := hP_psd.isHermitian.isSymm
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P_s)).isHermitian.isSymm
  have hSS : S * S = P_s := CFC.sqrt_mul_sqrt_self P_s hP_psd.nonneg
  have hinner : ‖S.toEuclideanLin z‖ ^ 2 = ⟪P_s.toEuclideanLin z, z⟫ := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hsum : ∑ i : Fin D, (∑ j : Fin D, S i j * z.ofLp j) * (∑ k : Fin D, S i k * z.ofLp k) =
        ∑ k : Fin D, (∑ j : Fin D, (∑ i : Fin D, S j i * S i k) * z.ofLp j) * z.ofLp k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [hS_symm.apply j i]; ring
    rw [hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← Matrix.mul_apply, hSS]; rw [mul_comm]
    exact congrArg (z.ofLp k * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [hP_symm.apply j k])
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (matFrobNorm_nonneg P₀)), hinner]
  exact (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le P_s z)
    (norm_nonneg z)).trans <| by
      rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right
        (matOpNorm_meanFieldCov_le_exp_max Φ d m_prior m₀ hPprior hP₀ hs) (sq_nonneg _)

private lemma memLp_and_rvLpNorm_comp_eta_of_dom (hPprior : P_prior.PosDef) (hP₀ : P₀.PosSemidef)
    {s q : ℝ} (hq : 0 < q) (hs : 0 ≤ s) {g maj : Vec D → ℝ} (hg_cont : Continuous g)
    (hmaj_lp : MemLp maj (ENNReal.ofReal q) (stdG D))
    (hmaj_bd : ∀ z, |g (meanFieldMean Φ d m_prior P_prior m₀ P₀ s +
      (CFC.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)).toEuclideanLin z)| ≤ |maj z|)
    (j : Fin J) :
    MemLp (fun ω ↦ g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
        (ENNReal.ofReal q) (piGauss m₀ P₀ J) ∧ rvLpNorm (piGauss m₀ P₀ J) q
        (fun ω ↦ g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) ≤
          rvLpNorm (stdG D) q maj := by
  let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
  let h : Vec D → ℝ := fun z ↦ g (m_s + (CFC.sqrt P_s).toEuclideanLin z)
  have hh_cont : Continuous h := hg_cont.comp (continuous_const.add
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P_s)).continuous)
  have hh_lp : MemLp h (ENNReal.ofReal q) (stdG D) := hmaj_lp.mono hh_cont.aestronglyMeasurable
    (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hmaj_bd z)
  have hmp2 : MeasurePreserving (fun z ↦ m_s + (CFC.sqrt P_s).toEuclideanLin z)
      (stdG D) (multivariateGaussian m_s P_s) := ⟨by fun_prop, rfl⟩
  have hmp1 := measurePreserving_aldiMeanFieldFlow_eval (J := J) Φ d m_prior m₀ hPprior hP₀ hs j
  rw [meanFieldMeasure_def] at hmp1
  have hμs : MemLp g (ENNReal.ofReal q) (multivariateGaussian m_s P_s) := by
    rw [show multivariateGaussian m_s P_s =
      (stdG D).map (fun z ↦ m_s + (CFC.sqrt P_s).toEuclideanLin z) from hmp2.map_eq.symm]
    exact (memLp_map_measure_iff hg_cont.aestronglyMeasurable
      hmp2.measurable.aemeasurable).mpr hh_lp
  have hPJ : MemLp (fun ω ↦ g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
      (ENNReal.ofReal q) (piGauss m₀ P₀ J) := hμs.comp_measurePreserving hmp1
  refine ⟨hPJ, ?_⟩; rw [rvLpNorm_eq_toReal_eLpNorm hq hPJ]
  change (eLpNorm (g ∘ fun ω ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))
      (ENNReal.ofReal q) (piGauss m₀ P₀ J)).toReal ≤ _
  rw [eLpNorm_comp_measurePreserving hg_cont.aestronglyMeasurable hmp1,
    ← eLpNorm_comp_measurePreserving hg_cont.aestronglyMeasurable hmp2]
  change (eLpNorm h (ENNReal.ofReal q) (stdG D)).toReal ≤ _
  rw [← rvLpNorm_eq_toReal_eLpNorm hq hh_lp]
  exact rvLpNorm_mono hq hh_cont.aestronglyMeasurable hmaj_lp (.of_forall hmaj_bd)

theorem memLp_and_rvLpNorm_comp_eta_of_linear_growth (hPprior : P_prior.PosDef)
    (hP₀ : P₀.PosSemidef) {s T q A B : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : s ∈ Set.Icc 0 T) {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ x, |g x| ≤ A + B * ‖x - meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖) (j : Fin J) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
        (ENNReal.ofReal q) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) q
        (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) ≤
          A + B * Real.sqrt (Real.exp (max T 0) * matFrobNorm P₀) * stdGaussianNormLp D q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let K := B * Real.sqrt (Real.exp (max T 0) * matFrobNorm P₀); have hK : 0 ≤ K := by positivity
  let cA : Vec D → ℝ := fun _ ↦ A
  have hnorm_lp : MemLp (fun z : Vec D ↦ ‖z‖) (ENNReal.ofReal q) (stdG D) :=
    (IsGaussian.memLp_id (stdG D) (ENNReal.ofReal q) ENNReal.ofReal_ne_top).norm
  have hdom := memLp_and_rvLpNorm_comp_eta_of_dom (J := J) Φ d m_prior m₀ hPprior hP₀ hq0 hs.1
    hg_cont (maj := fun z ↦ cA z + K * ‖z‖) ((memLp_const A).add (hnorm_lp.const_mul K))
    (fun z ↦ by
      have h1 := hg_bd (meanFieldMean Φ d m_prior P_prior m₀ P₀ s +
        (CFC.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)).toEuclideanLin z)
      rw [add_sub_cancel_left] at h1; dsimp only [cA]
      rw [abs_of_nonneg (add_nonneg hA (mul_nonneg hK (norm_nonneg z)))]
      exact h1.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
        (norm_toEuclideanLin_sqrt_meanFieldCov_le Φ d m_prior m₀ hPprior hP₀ hs z) hB).trans_eq
        (by ring)))) j
  refine ⟨hdom.1, hdom.2.trans ((rvLpNorm_add_le hq (memLp_const A : MemLp cA _ _)
    (hnorm_lp.const_mul K)).trans ?_)⟩
  rw [rvLpNorm_const_nonneg (stdG D) hq0 hA, rvLpNorm_const_mul (stdG D) hq0 K,
    abs_of_nonneg hK, stdGaussianNormLp_def]

theorem memLp_and_rvLpNorm_comp_eta_of_quadratic_growth (hPprior : P_prior.PosDef)
    (hP₀ : P₀.PosSemidef) {s T q A B : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : s ∈ Set.Icc 0 T) {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ x, |g x| ≤ A + B * ‖x - meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ ^ 2) (j : Fin J) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
        (ENNReal.ofReal q) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) q
        (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) ≤
          A + B * (Real.exp (max T 0) * matFrobNorm P₀) * stdGaussianNormLp D (2 * q) ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let BP := Real.exp (max T 0) * matFrobNorm P₀
  have hBP : 0 ≤ BP := mul_nonneg (Real.exp_pos _).le (matFrobNorm_nonneg P₀)
  let K := B * BP; have hK : 0 ≤ K := mul_nonneg hB hBP; let cA : Vec D → ℝ := fun _ ↦ A
  have hnorm2_lp : MemLp (fun z : Vec D ↦ ‖z‖ ^ 2) (ENNReal.ofReal q) (stdG D) :=
    memLp_sq_of_memLp_two_mul hq0
      (IsGaussian.memLp_id (stdG D) (ENNReal.ofReal (2 * q)) ENNReal.ofReal_ne_top).norm
  have hdom := memLp_and_rvLpNorm_comp_eta_of_dom (J := J) Φ d m_prior m₀ hPprior hP₀ hq0 hs.1
    hg_cont (maj := fun z ↦ cA z + K * ‖z‖ ^ 2) ((memLp_const A).add (hnorm2_lp.const_mul K))
    (fun z ↦ by
      have h1 := hg_bd (meanFieldMean Φ d m_prior P_prior m₀ P₀ s +
        (CFC.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)).toEuclideanLin z)
      rw [add_sub_cancel_left] at h1; have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_toEuclideanLin_sqrt_meanFieldCov_le Φ d m_prior m₀ hPprior hP₀ hs z) 2
      rw [mul_pow, Real.sq_sqrt hBP] at h2; dsimp only [cA]
      rw [abs_of_nonneg (add_nonneg hA (mul_nonneg hK (sq_nonneg ‖z‖)))]
      exact h1.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left h2 hB).trans_eq (by ring)))) j
  refine ⟨hdom.1, hdom.2.trans ((rvLpNorm_add_le hq (memLp_const A : MemLp cA _ _)
    (hnorm2_lp.const_mul K)).trans ?_)⟩
  rw [rvLpNorm_const_nonneg (stdG D) hq0 hA, rvLpNorm_const_mul (stdG D) hq0 K, abs_of_nonneg hK,
    rvLpNorm_sq_eq hq0 (fun z : Vec D ↦ ‖z‖), stdGaussianNormLp_def]

theorem iIndepFun_comp_eta {β : Type*} [MeasurableSpace β]
    (P_prior P₀ : Matrix (Fin D) (Fin D) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin D) → β)
    (hg : Measurable g) :
    ProbabilityTheory.iIndepFun (fun (j : Fin J) (ω : Fin J → EuclideanSpace ℝ (Fin D)) ↦
      g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
      (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) :=
  (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
    (fun _ x ↦ g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s x))
    (fun _ ↦ hg.comp (measurable_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s))

theorem integral_comp_eta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hPprior : P_prior.PosDef) (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (j : Fin J)
    {g : EuclideanSpace ℝ (Fin D) → E} (hg : Continuous g) :
    ∫ ω : Fin J → EuclideanSpace ℝ (Fin D),
        g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))
        ∂(Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) =
      ∫ x, g x ∂(meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) := by
  have hmp := measurePreserving_aldiMeanFieldFlow_eval (J := J) Φ d m_prior m₀ hPprior hP₀ hs j
  have hi := integral_map (μ := piGauss m₀ P₀ J) hmp.measurable.aemeasurable (f := g)
    hg.aestronglyMeasurable
  rw [hmp.map_eq] at hi; exact hi.symm

end SingleParticleGaussian

/-! ### 4. $L^p$ Integrability (`MemLp`) of All Estimators and $\Delta_s$ -/

section EstimatorMemLpBounded

variable {D N J : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
  (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)

private lemma continuous_eta_ensemble (s : ℝ) :
    Continuous (fun ω : Fin J → Vec D ↦
      fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) :=
  continuous_pi fun j ↦ (continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp
    (continuous_apply j)

theorem continuous_empCov_eta_sub (s : ℝ) (P : Matrix (Fin D) (Fin D) ℝ) (i k : Fin D) :
    Continuous (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
      (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - P) i k) :=
  ((continuous_empCov_entry i k).comp (continuous_eta_ensemble Φ d m_prior P_prior m₀ P₀ s)
    ).sub continuous_const

/-- `MemLp` of `‖measureExp (empMeasure (η_s ω)) (logisticProb Φ) - measureExp μ_s ...‖`. -/
theorem memLp_norm_measureExp_logisticProb_sub (p s : ℝ) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        ‖measureExp (empMeasure (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
            (logisticProb Φ) -
          measureExp (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) (logisticProb Φ)‖)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
  let y_s := measureExp μ_s (logisticProb Φ)
  let η : (Fin J → Vec D) → Fin J → Vec D :=
    fun ω j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
  have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦
      ‖measureExp (empMeasure (η ω)) (logisticProb Φ) - y_s‖) (piGauss m₀ P₀ J) :=
    (((continuous_finset_sum_aux Finset.univ fun j _ ↦ (continuous_logisticProb_aux Φ).comp
      ((continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp
        (continuous_apply j))).const_smul (J : ℝ)⁻¹).sub (continuous_const (y := y_s))
      |>.norm.congr fun ω ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_def]; rw [measureExp_empMeasure]
      ).aestronglyMeasurable
  refine MemLp.of_bound hsm (2 * Real.sqrt N) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), measureExp_empMeasure]
  have h1 : ‖((J : ℝ)⁻¹) • ∑ j : Fin J, logisticProb Φ (η ω j)‖ ≤ Real.sqrt N := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp [Real.sqrt_nonneg]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ norm_logisticProb_le Φ _)) (by positivity)).trans_eq
        (by simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hJ.ne' : (J : ℝ) ≠ 0)])
  have h2 : ‖y_s‖ ≤ Real.sqrt N := by
    rw [show y_s = ∫ x, logisticProb Φ x ∂μ_s from measureExp_def _ _]
    exact (norm_integral_le_of_norm_le_const (.of_forall (norm_logisticProb_le Φ))).trans_eq
      (by simp)
  linarith [norm_sub_le (((J : ℝ)⁻¹) • ∑ j : Fin J, logisticProb Φ (η ω j)) y_s]

/-- `MemLp` of `matOpNorm (measureExpMat (empMeasure (η_s ω)) (logisticWeightMat Φ) - ...)`. -/
theorem memLp_matOpNorm_measureExpMat_logisticWeightMat_sub (p s : ℝ) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        matOpNorm (measureExpMat
            (empMeasure (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
            (logisticWeightMat Φ) -
          measureExpMat (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) (logisticWeightMat Φ)))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
  let η : (Fin J → Vec D) → Fin J → Vec D :=
    fun ω j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
  have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦ matOpNorm (measureExpMat
      (empMeasure (η ω)) (logisticWeightMat Φ) - measureExpMat μ_s (logisticWeightMat Φ)))
      (piGauss m₀ P₀ J) :=
    ((continuous_matOpNorm_comp (fun ω ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J,
        logisticWeightMat Φ (η ω j) - measureExpMat μ_s (logisticWeightMat Φ))
      fun i k ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        exact (continuous_const.mul (continuous_finset_sum_aux Finset.univ fun j _ ↦
          (continuous_logisticWeightMat_entry Φ i k).comp
            ((continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp (continuous_apply j)))
          ).sub continuous_const).congr fun ω ↦ by rw [measureExpMat_empMeasure]
      ).aestronglyMeasurable
  refine MemLp.of_bound hsm (1 / 2 : ℝ) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (matOpNorm_nonneg _)]
  have h1 : matOpNorm (measureExpMat (empMeasure (η ω)) (logisticWeightMat Φ)) ≤ 1 / 4 := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp [measureExpMat_empMeasure]
    · have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
      have : IsProbabilityMeasure (empMeasure (η ω)) := by rw [empMeasure_def]; infer_instance
      exact matOpNorm_measureExpMat_logisticWeightMat_le Φ _
  linarith [h1, matOpNorm_measureExpMat_logisticWeightMat_le Φ μ_s,
    matOpNorm_sub_le (measureExpMat (empMeasure (η ω)) (logisticWeightMat Φ))
      (measureExpMat μ_s (logisticWeightMat Φ))]

end EstimatorMemLpBounded

section EstimatorMemLp

variable {D N J : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}
  (hP₀ : P₀.PosSemidef)

include hPprior hP₀

private lemma memLp_trace_empCov_meanField (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → Vec D ↦
        (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace)
      (ENNReal.ofReal p) (piGauss m₀ P₀ J) := by
  let ℙJ := piGauss m₀ P₀ J; let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  have havg : MemLp (fun ω ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
      ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) - m_s‖ ^ 2)
      (ENNReal.ofReal (max p 1)) ℙJ :=
    (memLp_finset_sum_fun' Finset.univ fun j _ ↦
      (memLp_and_rvLpNorm_comp_eta_of_quadratic_growth (J := J) Φ d m_prior m₀ hPprior hP₀
        (le_max_right p 1) (le_refl 0) zero_le_one ⟨hs, le_rfl⟩ (g := fun x ↦ ‖x - m_s‖ ^ 2)
        (by fun_prop) (fun x ↦ by rw [abs_of_nonneg (sq_nonneg _), zero_add, one_mul]) j).1
      ).const_mul _
  have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦
      (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace) ℙJ :=
    (continuous_finset_sum_aux Finset.univ fun i _ ↦ (continuous_empCov_entry i i).comp
      (continuous_eta_ensemble (J := J) Φ d m_prior P_prior m₀ P₀ s)).aestronglyMeasurable
  refine (havg.mono hsm (.of_forall fun ω ↦ ?_)).mono_exponent
    (ENNReal.ofReal_le_ofReal (le_max_left p 1))
  rw [Real.norm_of_nonneg (posSemidef_empCov _).trace_nonneg,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rw [trace_empCov_eq]; simp
  · rw [← empCov_sub_const hJ _ m_s, avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov hJ]
    linarith [sq_nonneg
      ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) - m_s)‖]

/-- `MemLp` of `‖empMean (η_s ω) - m_s‖` for all exponents `p : ℝ` and `0 ≤ s`. -/
theorem memLp_norm_empMean_sub_meanFieldMean (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [empMean_eq_smul_sum]
  · let ℙJ := piGauss m₀ P₀ J; let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
    have hsum : MemLp (fun ω ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
        ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) - m_s‖)
        (ENNReal.ofReal (max p 1)) ℙJ :=
      (memLp_finset_sum_fun' Finset.univ fun j _ ↦
        (memLp_and_rvLpNorm_comp_eta_of_linear_growth (J := J) Φ d m_prior m₀ hPprior hP₀
          (le_max_right p 1) (le_refl 0) zero_le_one ⟨hs, le_rfl⟩ (g := fun x ↦ ‖x - m_s‖)
          (by fun_prop) (fun x ↦ by rw [abs_of_nonneg (norm_nonneg _), zero_add, one_mul]) j).1
        ).const_mul _
    have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦
        ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - m_s‖) ℙJ :=
      ((continuous_empMean_aux.comp (continuous_eta_ensemble (J := J)
        Φ d m_prior P_prior m₀ P₀ s)).sub continuous_const).norm.aestronglyMeasurable
    refine (hsum.mono hsm (.of_forall fun ω ↦ ?_)).mono_exponent
      (ENNReal.ofReal_le_ofReal (le_max_left p 1))
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)), ← empMean_sub_const hJ _ m_s,
      empMean_eq_smul_sum, norm_smul, Real.norm_of_nonneg (by positivity), one_div]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- `MemLp` of `Real.sqrt (empCov (η_s ω)).trace` for all exponents `p : ℝ` and `0 ≤ s`. -/
theorem memLp_sqrt_trace_empCov_meanField (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        Real.sqrt (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) :=
  memLp_sqrt_of_memLp (memLp_trace_empCov_meanField Φ d m_prior hPprior m₀ hP₀ p hs)

/-- `MemLp` of `Real.sqrt (empCov (η_s ω)).trace - Real.sqrt P_s.trace` for all `p : ℝ`. -/
theorem memLp_sqrt_trace_empCov_sub (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        Real.sqrt (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
          Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) :=
  (memLp_sqrt_trace_empCov_meanField Φ d m_prior hPprior m₀ hP₀ p hs).sub (memLp_const _)

/-- `MemLp` of `matFrobNorm (empCov (η_s ω) - P_s)` for all exponents `p : ℝ` and `0 ≤ s`. -/
theorem memLp_matFrobNorm_empCov_sub (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        matFrobNorm (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          meanFieldCov Φ d m_prior P_prior m₀ P₀ s))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
  have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦
      matFrobNorm (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - P_s))
      (piGauss m₀ P₀ J) :=
    (continuous_matFrobNorm_comp _ (continuous_empCov_eta_sub Φ d m_prior P_prior m₀ P₀ s P_s)
      ).aestronglyMeasurable
  refine ((memLp_trace_empCov_meanField (J := J)
    Φ d m_prior hPprior m₀ hP₀ p hs).add (memLp_const (matFrobNorm P_s))).mono hsm
      (.of_forall fun ω ↦ ?_)
  open scoped Matrix.Norms.Frobenius in
  have htri : matFrobNorm (empCov (fun j ↦
      aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - P_s) ≤
      matFrobNorm (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) +
        matFrobNorm P_s := by simp only [matFrobNorm_def]; exact norm_sub_le _ _
  have hfrob := matFrobNorm_le_trace_of_posSemidef (posSemidef_empCov (fun j ↦
    aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
  rw [Pi.add_apply, Real.norm_of_nonneg (matFrobNorm_nonneg _), Real.norm_of_nonneg
    (add_nonneg (posSemidef_empCov _).trace_nonneg (matFrobNorm_nonneg P_s))]; linarith

/-- `MemLp` of `matOpNorm (empCov (η_s ω) - P_s)` for all exponents `p : ℝ` and `0 ≤ s`. -/
theorem memLp_matOpNorm_empCov_sub (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        matOpNorm (empCov (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          meanFieldCov Φ d m_prior P_prior m₀ P₀ s))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) :=
  memLp_matOpNorm_of_frob (continuous_empCov_eta_sub Φ d m_prior P_prior m₀ P₀ s
    (meanFieldCov Φ d m_prior P_prior m₀ P₀ s))
    (memLp_matFrobNorm_empCov_sub Φ d m_prior hPprior m₀ hP₀ p hs)

/-- `MemLp` of `Real.sqrt (empCov (aldiFlow ... s ω)).trace` for `0 < J` and `0 ≤ s`. -/
theorem memLp_sqrt_trace_empCov_aldiFlow (hJ : 0 < J) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        Real.sqrt (empCov (aldiFlow Φ d m_prior P_prior s ω)).trace)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦
      Real.sqrt (empCov (aldiFlow Φ d m_prior P_prior s ω)).trace) (piGauss m₀ P₀ J) :=
    (Real.continuous_sqrt.comp (continuous_finset_sum_aux Finset.univ fun i _ ↦
      (continuous_empCov_entry i i).comp
        (continuous_aldiFlow hJ Φ d m_prior hPprior hs))).aestronglyMeasurable
  have h0 := (memLp_sqrt_trace_empCov_meanField (J := J)
    Φ d m_prior hPprior m₀ hP₀ (max p 1) le_rfl).const_mul (Real.sqrt (Real.exp s))
  refine (h0.mono hsm (.of_forall fun ω ↦ ?_)).mono_exponent
    (ENNReal.ofReal_le_ofReal (le_max_left p 1))
  simp only [aldiMeanFieldFlow_zero, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (Real.exp_pos s).le]
  exact Real.sqrt_le_sqrt (trace_empCov_aldiFlow_le hJ Φ d m_prior hPprior ω hs)

/-- `MemLp` of `matFrobNorm (empCov (aldiFlow ... s ω))` for `0 < J` and `0 ≤ s`. -/
theorem memLp_matFrobNorm_empCov_aldiFlow (hJ : 0 < J) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        matFrobNorm (empCov (aldiFlow Φ d m_prior P_prior s ω)))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦
      matFrobNorm (empCov (aldiFlow Φ d m_prior P_prior s ω))) (piGauss m₀ P₀ J) :=
    (continuous_matFrobNorm_comp (fun ω ↦ empCov (aldiFlow Φ d m_prior P_prior s ω))
      fun i k ↦ (continuous_empCov_entry i k).comp
        (continuous_aldiFlow hJ Φ d m_prior hPprior hs)).aestronglyMeasurable
  have hsub := memLp_matFrobNorm_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ (max p 1) le_rfl
  simp only [meanFieldCov_zero] at hsub
  refine (((hsub.add (memLp_const (matFrobNorm P₀))).const_mul (Real.exp s)).mono hsm
    (.of_forall fun ω ↦ ?_)).mono_exponent (ENNReal.ofReal_le_ofReal (le_max_left p 1))
  open scoped Matrix.Norms.Frobenius in
  have htri : matFrobNorm (empCov ω) ≤ matFrobNorm (empCov ω - P₀) + matFrobNorm P₀ := by
    simpa only [matFrobNorm_def, sub_add_cancel] using norm_add_le (empCov ω - P₀) P₀
  simp only [aldiMeanFieldFlow_zero, Pi.add_apply, Real.norm_of_nonneg (matFrobNorm_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos s).le
      (add_nonneg (matFrobNorm_nonneg _) (matFrobNorm_nonneg _)))]
  exact (matFrobNorm_empCov_aldiFlow_le hJ Φ d m_prior hPprior ω hs).trans
    (mul_le_mul_of_nonneg_left htri (Real.exp_pos s).le)

/-- `MemLp` of `matOpNorm (empCov (aldiFlow ... s ω))` for `0 < J` and `0 ≤ s`. -/
theorem memLp_matOpNorm_empCov_aldiFlow (hJ : 0 < J) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        matOpNorm (empCov (aldiFlow Φ d m_prior P_prior s ω)))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) :=
  memLp_matOpNorm_of_frob
    (fun i k ↦ (continuous_empCov_entry i k).comp (continuous_aldiFlow hJ Φ d m_prior hPprior hs))
    (memLp_matFrobNorm_empCov_aldiFlow Φ d m_prior hPprior m₀ hP₀ hJ p hs)

theorem avg_eta_norm_sq_memLp_and_bound (hJ : 0 < J) {p T : ℝ} (hp : 1 ≤ p)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (max T 0)) :
    let B_m := meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ (max T 0)
    let M_sq := 2 * B_m ^ 2 + 2 * (Real.exp (max T 0) * matFrobNorm P₀) *
      stdGaussianNormLp D (2 * p) ^ 2
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
        ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ t (ω j)‖ ^ 2)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
          ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ t (ω j)‖ ^ 2) ≤ M_sq := by
  intro B_m M_sq; have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hT' : 0 ≤ max T 0 := le_max_right T 0
  let ℙJ := piGauss m₀ P₀ J; let m_t := meanFieldMean Φ d m_prior P_prior m₀ P₀ t
  have hm_le : ‖m_t‖ ≤ B_m := norm_meanFieldMean_le Φ d m_prior hPprior m₀ hP₀ ht
  have hBm : 0 ≤ B_m := (norm_nonneg m_t).trans hm_le
  have hj_bd : ∀ j : Fin J, MemLp (fun ω : Fin J → Vec D ↦
        ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ t (ω j)‖ ^ 2) (ENNReal.ofReal p) ℙJ ∧
      rvLpNorm ℙJ p (fun ω : Fin J → Vec D ↦
        ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ t (ω j)‖ ^ 2) ≤ M_sq := fun j ↦ by
    have h := memLp_and_rvLpNorm_comp_eta_of_quadratic_growth (J := J) Φ d m_prior m₀ hPprior hP₀
      hp (A := 2 * B_m ^ 2) (by positivity) zero_le_two ht (g := fun x ↦ ‖x‖ ^ 2) (by fun_prop)
      (fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg ‖x‖)]
        have h0 : ‖x‖ ≤ ‖x - m_t‖ + ‖m_t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - m_t) m_t
        have := pow_le_pow_left₀ (norm_nonneg _) (h0.trans (add_le_add le_rfl hm_le)) 2
        nlinarith [sq_nonneg (‖x - m_t‖ - B_m)]) j
    simpa only [max_eq_left hT', M_sq] using h
  refine ⟨(memLp_finset_sum_fun' Finset.univ fun j _ ↦ (hj_bd j).1).const_mul _, ?_⟩
  rw [rvLpNorm_const_mul ℙJ hp0, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((rvLpNorm_finset_sum_le Finset.univ hp fun j _ ↦
    (hj_bd j).1).trans (Finset.sum_le_sum fun j _ ↦ (hj_bd j).2)) (by positivity)).trans_eq ?_
  simp [Finset.sum_const, Fintype.card_fin,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hJ.ne')]

omit hP₀ in
theorem avg_diff_sq_le_apriori (hJ : 0 < J) {s T : ℝ} (hs : s ∈ Set.Icc 0 (max T 0))
    (ω : Fin J → EuclideanSpace ℝ (Fin D)) :
    (1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s ω j -
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2 ≤
      2 * aldiAprioriConst Φ d m_prior P_prior (max T 0) * ((1 / (J : ℝ)) *
          ∑ j : Fin J, ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ 0 (ω j)‖ ^ 2) +
      2 * ((1 / (J : ℝ)) * ∑ j : Fin J,
        ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2) := by
  have hpt : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      ‖aldiFlow Φ d m_prior P_prior s ω j -
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2 ≤
        2 * ‖aldiFlow Φ d m_prior P_prior s ω j‖ ^ 2 +
          2 * ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2 := fun j _ ↦ by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (aldiFlow Φ d m_prior P_prior s ω j)
      (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) 2
    nlinarith [sq_nonneg (‖aldiFlow Φ d m_prior P_prior s ω j‖ -
      ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖)]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hflow := avg_norm_sq_aldiFlow_le hJ Φ d m_prior hPprior ω hs
  simp_rw [aldiMeanFieldFlow_zero]
  linarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (J : ℝ))]

/-- `MemLp` of `(1 / J) * ∑_j ‖θ_s^j - η_s^j‖^2` (`Δ_s^2`) for `0 < J` and `0 ≤ s`. -/
theorem memLp_avg_norm_sq_aldiFlow_sub_meanField (hJ : 0 < J) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        (1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s ω j -
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  have h0 := (avg_eta_norm_sq_memLp_and_bound (J := J) Φ d m_prior hPprior m₀ hP₀ hJ
    (le_max_right p 1) (T := s) ⟨le_rfl, le_max_right s 0⟩).1
  have hs' := (avg_eta_norm_sq_memLp_and_bound (J := J) Φ d m_prior hPprior m₀ hP₀ hJ
    (le_max_right p 1) (T := s) ⟨hs, le_max_left s 0⟩).1
  have hsm : AEStronglyMeasurable (fun ω : Fin J → Vec D ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
      ‖aldiFlow Φ d m_prior P_prior s ω j -
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
      (piGauss m₀ P₀ J) :=
    ((continuous_const (y := (1 / (J : ℝ)))).mul (continuous_finset_sum_aux Finset.univ fun j _ ↦
      (((continuous_apply j).comp (continuous_aldiFlow hJ Φ d m_prior hPprior hs)).sub
        ((continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp
          (continuous_apply j))).norm.pow 2)).aestronglyMeasurable
  let K_ap := aldiAprioriConst Φ d m_prior P_prior (max s 0)
  have hKap : 0 ≤ K_ap := (aldiAprioriConst_pos Φ d m_prior P_prior (max s 0)).le
  refine (((h0.const_mul (2 * K_ap)).add (hs'.const_mul 2)).mono hsm
    (.of_forall fun ω ↦ ?_)).mono_exponent (ENNReal.ofReal_le_ofReal (le_max_left p 1))
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact avg_diff_sq_le_apriori Φ d m_prior hPprior m₀ hJ ⟨hs, le_max_left s 0⟩ ω

/-- `MemLp` of `Δ_s = √((1 / J) * ∑_j ‖θ_s^j - η_s^j‖^2)` for `0 < J` and `0 ≤ s`. -/
theorem memLp_rms_aldiFlow_sub_meanField (hJ : 0 < J) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s ω j -
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) :=
  memLp_sqrt_of_memLp (memLp_avg_norm_sq_aldiFlow_sub_meanField Φ d m_prior hPprior m₀ hP₀ hJ p hs)

end EstimatorMemLp


end Papers.arxiv_2309_04742
