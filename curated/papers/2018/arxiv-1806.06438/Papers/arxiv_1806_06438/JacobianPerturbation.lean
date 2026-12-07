module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Van Veen, Ajil Jalal, Mahdi
   Soltanolkotabi, Eric Price, Sriram Vishwanath, Alexandros G. Dimakis, "Compressed Sensing
   with Deep Image Prior and Learned Regularization", arXiv:1806.06438 (v4),
   https://arxiv.org/abs/1806.06438. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianSparseSubmatrix
public import Papers.arxiv_1806_06438.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Probability.GaussianTail.ChiSquaredTail
import PaperLib.Probability.RandomMatrix.GaussianNormMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Jacobian Perturbation Analysis for Overparameterized Deep Image Prior

Formalizes the ReLU activation sign-change lemmas and Jacobian perturbation bounds of
Van Veen, Jalal, Soltanolkotabi, Price, Vishwanath, and Dimakis (*Compressed Sensing with Deep
Image Prior and Learned Regularization*, `arXiv:1806.06438v4`, 2018, updated 2020,
`proofs.tex:59-67, 195-259`):

* `Papers.arxiv_1806_06438.absOrderStat`, `signChangeSet`, `pertLogThreshold`,
  `pertPaperThreshold`: the `m`-th smallest entry in absolute value, the post-activation
  sign-change index set, and the logarithmic and paper perturbation thresholds.
* `Papers.arxiv_1806_06438.oymak_lemma_c2`: Lemma D.3 (Oymak Lemma C.2), deterministic bound
  `(signChangeSet z W W₀).card ≤ 2 * m` (`proofs.tex:235-243`).
* `Papers.arxiv_1806_06438.oymak_lemma_c3`: Lemma D.4 (Oymak Lemma C.3), Gaussian lower tail bound
  on `absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖z‖₂` (`proofs.tex:244-248`).
* `Papers.arxiv_1806_06438.lemma_signch_uniform`, `lemma_signch`: Lemma D.2, uniform and
  pointwise `2 * ⌈(2 d R)^{2/3}⌉` sign-change bounds in an `R`-spectral-norm ball
  (`proofs.tex:221-226, 233-259`).
* `Papers.arxiv_1806_06438.not_proofs_gordon_naive`: counterexample refuting the naive Gordon
  bound without the `√s` offset (Eq. (14), `proofs.tex:213, 216-219`) at `n = 1, d = 16, s = 16`.
* `Papers.arxiv_1806_06438.not_lemma_pert_unguarded`: counterexample refuting the unguarded
  literal Lemma C.2 (`proofs.tex:59-67`) at `n = 1, d = 432, k = 1, ν = 1, z = ![1], R = 2`.
* `Papers.arxiv_1806_06438.lemma_pert`, `lemma_pert_of_regime`: repaired Lemma C.2 with
  logarithmic and paper thresholds in the valid overparameterization regime
  (`proofs.tex:59-67, 195-232`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_1806_06438

/-! ### 1. Order Statistics, Sign-Change Sets, and Perturbation Thresholds -/

section Definitions

/-- The `m`-th smallest coordinate of `v : Fin d → ℝ` in absolute value (`proofs.tex:234`). -/
def absOrderStat {d : ℕ} (m : ℕ) (hm0 : 0 < m) (hmd : m ≤ d) (v : Fin d → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmd⟩ fun ℓ ↦ |v ℓ|

theorem absOrderStat_def {d : ℕ} (m : ℕ) (hm0 : 0 < m) (hmd : m ≤ d) (v : Fin d → ℝ) :
    absOrderStat m hm0 hmd v =
      TauCeti.orderStatistic ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmd⟩
        fun ℓ ↦ |v ℓ| := by
  rfl

@[simp]
theorem absOrderStat_nonneg {d : ℕ} (m : ℕ) (hm0 : 0 < m) (hmd : m ≤ d) (v : Fin d → ℝ) :
    0 ≤ absOrderStat m hm0 hmd v := by
  rw [absOrderStat_def, TauCeti.orderStatistic_def]
  exact abs_nonneg _

theorem absOrderStat_lt_iff {d : ℕ} (m : ℕ) (hm0 : 0 < m) (hmd : m ≤ d)
    (v : Fin d → ℝ) (t : ℝ) :
    absOrderStat m hm0 hmd v < t ↔ m ≤ (Finset.univ.filter fun ℓ ↦ |v ℓ| < t).card := by
  rw [absOrderStat_def, TauCeti.orderStatistic_lt_iff]
  dsimp only
  omega

theorem absOrderStat_le_iff {d : ℕ} (m : ℕ) (hm0 : 0 < m) (hmd : m ≤ d)
    (v : Fin d → ℝ) (t : ℝ) :
    absOrderStat m hm0 hmd v ≤ t ↔ m ≤ (Finset.univ.filter fun ℓ ↦ |v ℓ| ≤ t).card := by
  rw [absOrderStat_def, TauCeti.orderStatistic_le_iff]
  dsimp only
  omega

theorem absOrderStat_smul {d : ℕ} (m : ℕ) (hm0 : 0 < m) (hmd : m ≤ d)
    (c : ℝ) (v : Fin d → ℝ) :
    absOrderStat m hm0 hmd (c • v) = |c| * absOrderStat m hm0 hmd v := by
  rw [absOrderStat_def, absOrderStat_def]
  have hfun : (fun ℓ ↦ |(c • v) ℓ|) = (fun x : ℝ ↦ |c| * x) ∘ fun ℓ ↦ |v ℓ| := by
    ext ℓ; simp [abs_mul]
  rw [hfun]
  exact TauCeti.orderStatistic_comp_of_monotone (fun x : ℝ ↦ |c| * x)
    (monotone_mul_left_of_nonneg (abs_nonneg c))
    ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmd⟩ (fun ℓ ↦ |v ℓ|)

/-- Set of hidden units `ℓ ∈ Fin d` whose ReLU subderivative changes between `W₀` and `W`
(`proofs.tex:209, 221`). -/
def signChangeSet {d k : ℕ} (z : Fin k → ℝ) (W W₀ : Matrix (Fin d) (Fin k) ℝ) :
    Finset (Fin d) :=
  Finset.univ.filter fun ℓ ↦ reluDeriv ((W *ᵥ z) ℓ) ≠ reluDeriv ((W₀ *ᵥ z) ℓ)

theorem signChangeSet_def {d k : ℕ} (z : Fin k → ℝ) (W W₀ : Matrix (Fin d) (Fin k) ℝ) :
    signChangeSet z W W₀ =
      Finset.univ.filter fun ℓ ↦ reluDeriv ((W *ᵥ z) ℓ) ≠ reluDeriv ((W₀ *ᵥ z) ℓ) := by
  rfl

@[simp]
theorem mem_signChangeSet_iff {d k : ℕ} (z : Fin k → ℝ)
    (W W₀ : Matrix (Fin d) (Fin k) ℝ) (ℓ : Fin d) :
    ℓ ∈ signChangeSet z W W₀ ↔ reluDeriv ((W *ᵥ z) ℓ) ≠ reluDeriv ((W₀ *ᵥ z) ℓ) := by
  simp [signChangeSet]

@[simp]
theorem signChangeSet_self {d k : ℕ} (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    signChangeSet z W W = ∅ := by
  ext ℓ; simp

/-- Logarithmic-regime Jacobian perturbation factor
`2√n + √(2 s log(d/s) + √(8/π) s √(log(d/s)))` where `s = 2 ⌈(2 d R)^{2/3}⌉`. -/
def pertLogThreshold (n d : ℕ) (R : ℝ) : ℝ :=
  let s : ℕ := 2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))
  2 * Real.sqrt n +
    Real.sqrt (2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) +
      Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ))))

theorem pertLogThreshold_def (n d : ℕ) (R : ℝ) :
    pertLogThreshold n d R =
      let s : ℕ := 2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))
      2 * Real.sqrt n +
        Real.sqrt (2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) +
          Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ)))) := by
  rfl

/-- Paper Jacobian perturbation factor
`2√n + √(6 (2 d R)^{2/3} log(d / (3 (2 d R)^{2/3})))` (Lemma C.2, `proofs.tex:61-64`). -/
def pertPaperThreshold (n d : ℕ) (R : ℝ) : ℝ :=
  2 * Real.sqrt n +
    Real.sqrt (6 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) *
      Real.log ((d : ℝ) / (3 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))))

theorem pertPaperThreshold_def (n d : ℕ) (R : ℝ) :
    pertPaperThreshold n d R =
      2 * Real.sqrt n +
        Real.sqrt (6 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) *
          Real.log ((d : ℝ) / (3 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)))) := by
  rfl

end Definitions

/-! ### 2. Lemmas D.2, D.3, and D.4: Local Sign-Change Bounds (`proofs.tex:221-259`) -/

section SignChanges

private lemma abs_le_abs_sub_of_reluDeriv_ne {a b : ℝ} (hne : reluDeriv a ≠ reluDeriv b) :
    |b| ≤ |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exfalso; apply hne; rw [reluDeriv_of_nonneg ha, reluDeriv_of_nonneg hb]
  · push Not at hb
    rw [abs_of_neg hb, abs_of_pos (by linarith)]
    linarith
  · push Not at ha
    rw [abs_of_nonneg hb, abs_of_neg (by linarith)]
    linarith
  · exfalso; apply hne
    push Not at ha hb
    rw [reluDeriv_of_neg ha, reluDeriv_of_neg hb]

/-- **Lemma D.3 (Oymak Lemma C.2)** (`proofs.tex:235-243`): if
`‖W - W₀‖ ≤ √m * |W₀ z|_{m-} / ‖z‖₂`, then the number of ReLU activation sign changes
`|(signChangeSet z W W₀)|` is at most `2 m`. -/
theorem oymak_lemma_c2 {d k : ℕ} {m : ℕ} (hm0 : 0 < m) (hmd : m ≤ d)
    (z : Fin k → ℝ) (W W₀ : Matrix (Fin d) (Fin k) ℝ)
    (hW : Matrix.spectralNorm (W - W₀) ≤
      Real.sqrt m * absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖) :
    (signChangeSet z W W₀).card ≤ 2 * m := by
  set τ : ℝ := absOrderStat m hm0 hmd (W₀ *ᵥ z)
  by_cases hdeg : τ ≤ 0 ∨ z = 0
  · have hrhs : Real.sqrt m * τ / ‖WithLp.toLp 2 z‖ ≤ 0 := by
      rcases hdeg with hτ | rfl
      · have hτ0 : τ = 0 := le_antisymm hτ (absOrderStat_nonneg m hm0 hmd (W₀ *ᵥ z))
        simp [hτ0]
      · simp
    have hnorm0 : Matrix.spectralNorm (W - W₀) = 0 :=
      le_antisymm (hW.trans hrhs) (Matrix.spectralNorm_nonneg (W - W₀))
    have hW_eq : W = W₀ := sub_eq_zero.mp ((Matrix.spectralNorm_eq_zero_iff (W - W₀)).mp hnorm0)
    subst hW_eq
    simp
  · push Not at hdeg
    rcases hdeg with ⟨hτ_pos, hz_ne⟩
    have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
      rw [norm_pos_iff]
      exact fun h0 ↦ hz_ne (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
    let S₁ : Finset (Fin d) := (signChangeSet z W W₀).filter fun ℓ ↦ |(W₀ *ᵥ z) ℓ| < τ
    let S₂ : Finset (Fin d) := (signChangeSet z W W₀).filter fun ℓ ↦ τ ≤ |(W₀ *ᵥ z) ℓ|
    have hcard_split : (signChangeSet z W W₀).card = S₁.card + S₂.card := by
      simpa [S₁, S₂, not_lt] using
        (Finset.card_filter_add_card_filter_not (s := signChangeSet z W W₀)
          (p := fun ℓ ↦ |(W₀ *ᵥ z) ℓ| < τ)).symm
    have hS₁_le : S₁.card ≤ m - 1 := by
      have hsub : S₁ ⊆ Finset.univ.filter fun ℓ ↦ |(W₀ *ᵥ z) ℓ| < τ :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hnot : ¬ (m ≤ (Finset.univ.filter fun ℓ ↦ |(W₀ *ᵥ z) ℓ| < τ).card) := by
        rw [← absOrderStat_lt_iff m hm0 hmd (W₀ *ᵥ z) τ]
        exact lt_irrefl τ
      have hlt : (Finset.univ.filter fun ℓ ↦ |(W₀ *ᵥ z) ℓ| < τ).card < m := lt_of_not_ge hnot
      exact (Finset.card_le_card hsub).trans (Nat.le_pred_of_lt hlt)
    have hS₂_le : S₂.card ≤ m := by
      have hτ_sq : ∀ ℓ ∈ S₂, τ ^ 2 ≤ ((W - W₀) *ᵥ z) ℓ ^ 2 := by
        intro ℓ hℓ
        rw [Finset.mem_filter, mem_signChangeSet_iff] at hℓ
        have h1 : τ ≤ |((W - W₀) *ᵥ z) ℓ| := by
          have hsub_mul : ((W - W₀) *ᵥ z) ℓ = (W *ᵥ z) ℓ - (W₀ *ᵥ z) ℓ := by
            simp [Matrix.sub_mulVec]
          rw [hsub_mul]
          exact hℓ.2.trans (abs_le_abs_sub_of_reluDeriv_ne hℓ.1)
        have h2 := pow_le_pow_left₀ hτ_pos.le h1 2
        simpa [sq_abs] using h2
      have hsum_le : (S₂.card : ℝ) * τ ^ 2 ≤
          ‖(W - W₀).toEuclideanLin (WithLp.toLp 2 z)‖ ^ 2 := by
        calc (S₂.card : ℝ) * τ ^ 2
            = ∑ _ℓ ∈ S₂, τ ^ 2 := by simp [nsmul_eq_mul]
          _ ≤ ∑ ℓ ∈ S₂, ((W - W₀) *ᵥ z) ℓ ^ 2 := Finset.sum_le_sum hτ_sq
          _ ≤ ∑ ℓ : Fin d, ((W - W₀) *ᵥ z) ℓ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₂)
                fun _ _ _ ↦ sq_nonneg _
          _ = ‖(W - W₀).toEuclideanLin (WithLp.toLp 2 z)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp only [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
      have hop_le : ‖(W - W₀).toEuclideanLin (WithLp.toLp 2 z)‖ ^ 2 ≤
          (m : ℝ) * τ ^ 2 := by
        have h1 : ‖(W - W₀).toEuclideanLin (WithLp.toLp 2 z)‖ ≤ Real.sqrt m * τ := by
          calc ‖(W - W₀).toEuclideanLin (WithLp.toLp 2 z)‖
              ≤ Matrix.spectralNorm (W - W₀) * ‖WithLp.toLp 2 z‖ :=
                Matrix.norm_toEuclideanLin_le_spectralNorm (W - W₀) (WithLp.toLp 2 z)
            _ ≤ (Real.sqrt m * τ / ‖WithLp.toLp 2 z‖) * ‖WithLp.toLp 2 z‖ :=
                mul_le_mul_of_nonneg_right hW (norm_nonneg _)
            _ = Real.sqrt m * τ := div_mul_cancel₀ _ hz_pos.ne'
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at h2
        exact h2
      have hτ_sq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
      have hcard_real : (S₂.card : ℝ) ≤ (m : ℝ) :=
        le_of_mul_le_mul_right (hsum_le.trans hop_le) hτ_sq_pos
      exact_mod_cast hcard_real
    omega

private lemma measurePreserving_mulVec_unit_stdGaussianMatrix {d k : ℕ}
    (u : Fin k → ℝ) (hu : ‖WithLp.toLp 2 u‖ = 1) :
    MeasurePreserving (fun W₀ : Matrix (Fin d) (Fin k) ℝ ↦ W₀ *ᵥ u)
      (stdGaussianMatrix d k) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let R : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun j _ ↦ u j
  have hR : Rᵀ * R = 1 := by
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b, Matrix.mul_apply, Matrix.one_apply_eq]
    have hnorm1 : ∑ j : Fin k, u j ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simpa [R, sq] using hnorm1
  have hmp1 := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := d) hR
  have hmp2 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d 1
  have hmp3 := measurePreserving_piCongrLeft (fun _ : Fin d ↦ gaussianReal 0 1)
    (Equiv.prodUnique (Fin d) (Fin 1))
  have hcomp := (hmp3.comp hmp2).comp hmp1
  convert hcomp using 1
  funext W₀ ℓ
  simp [R, Matrix.mulVec, dotProduct, Matrix.mul_apply, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply]

/-- Small-ball anti-concentration for a 1D standard Gaussian: `ℙ(|X| < δ) ≤ δ` for `0 ≤ δ`
(since the standard Gaussian density is at most `1 / √(2π) ≤ 1 / 2`). -/
private lemma stdGaussianReal_abs_lt_le {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal 0 1).real {x : ℝ | |x| < δ} ≤ δ := by
  have hset : {x : ℝ | |x| < δ} = Set.Ioo (-δ) δ := by
    ext x; simp only [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
  rw [Measure.real, hset, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
      fun x _ ↦ gaussianPDFReal_nonneg _ _ x)]
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ (2 : ℝ)⁻¹ := fun x ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      have h1 : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h1
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt
  have hvol : volume.real (Set.Ioo (-δ) δ) = 2 * δ := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  calc ∫ x in Set.Ioo (-δ) δ, gaussianPDFReal 0 1 x
      ≤ ∫ _x in Set.Ioo (-δ) δ, (2 : ℝ)⁻¹ :=
        setIntegral_mono_on ((integrable_gaussianPDFReal _ _).integrableOn)
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun x _ ↦ hpdf_le x
    _ = (2 * δ) * (2 : ℝ)⁻¹ := by rw [setIntegral_const, smul_eq_mul, hvol]
    _ = δ := by ring

/-- **Lemma D.4 (Oymak Lemma C.3)** (`proofs.tex:244-248`): for `z ≠ 0` and `0 < m ≤ d`,
`ℙ_{W₀ ~ N(0, I)}(|W₀ z|_{m-} / ‖z‖₂ ≥ m / (2 d)) ≥ 1 - exp (-m / 6)`. -/
theorem oymak_lemma_c3 {d k : ℕ} {m : ℕ} (hm0 : 0 < m) (hmd : m ≤ d)
    {z : Fin k → ℝ} (hz : z ≠ 0) :
    (stdGaussianMatrix d k).real
        {W₀ : Matrix (Fin d) (Fin k) ℝ |
          (m : ℝ) / (2 * (d : ℝ)) ≤
            absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖} ≥
      1 - Real.exp (-(m : ℝ) / 6) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hm0 hmd
  have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hz (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
  let c : ℝ := (‖WithLp.toLp 2 z‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hz_pos
  let u : Fin k → ℝ := c • z
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    have hu_lp : WithLp.toLp 2 u = c • WithLp.toLp 2 z := by
      ext j; simp [u]
    rw [hu_lp, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, inv_mul_cancel₀ hz_pos.ne']
  have hmp := measurePreserving_mulVec_unit_stdGaussianMatrix (d := d) u hu_norm
  let μg : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let t : ℝ := (m : ℝ) / (2 * (d : ℝ))
  have ht_nonneg : 0 ≤ t := by positivity
  have hdiv_eq : ∀ W₀ : Matrix (Fin d) (Fin k) ℝ,
      absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖ =
        absOrderStat m hm0 hmd (W₀ *ᵥ u) := by
    intro W₀
    have hmulVec : W₀ *ᵥ u = c • (W₀ *ᵥ z) := by
      simp [u, Matrix.mulVec_smul]
    rw [hmulVec, absOrderStat_smul, abs_of_pos hc_pos, div_eq_inv_mul]
  let E_good : Set (Fin d → ℝ) := {g : Fin d → ℝ | t ≤ absOrderStat m hm0 hmd g}
  let E_bad : Set (Fin d → ℝ) := {g : Fin d → ℝ | absOrderStat m hm0 hmd g < t}
  have hmeas_ord : Measurable (absOrderStat m hm0 hmd) :=
    (TauCeti.measurable_orderStatistic
      ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmd⟩).comp
      (measurable_pi_iff.mpr fun ℓ ↦ continuous_abs.measurable.comp (measurable_pi_apply ℓ))
  have hE_good_meas : MeasurableSet E_good := measurableSet_le measurable_const hmeas_ord
  have hE_bad_meas : MeasurableSet E_bad := measurableSet_lt hmeas_ord measurable_const
  have hcomp_eq : E_goodᶜ = E_bad := by
    ext g; simp [E_good, E_bad, not_le]
  have hprob_good_eq :
      (stdGaussianMatrix d k).real
          {W₀ : Matrix (Fin d) (Fin k) ℝ |
            t ≤ absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖} =
        μg.real E_good := by
    have hpre : {W₀ : Matrix (Fin d) (Fin k) ℝ |
          t ≤ absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖} =
        (fun W₀ ↦ W₀ *ᵥ u) ⁻¹' E_good := by
      ext W₀
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_good, hdiv_eq]
    rw [hpre, hmp.measureReal_preimage hE_good_meas.nullMeasurableSet]
  let φ : (Fin d → ℝ) → ℝ := fun g ↦ ∏ ℓ : Fin d, (if |g ℓ| < t then (2 : ℝ) else 1)
  have hφ_nonneg : ∀ g : Fin d → ℝ, 0 ≤ φ g := fun g ↦
    Finset.prod_nonneg fun ℓ _ ↦ by split_ifs <;> norm_num
  have hφ_meas : Measurable φ := by
    refine Finset.measurable_prod Finset.univ fun ℓ _ ↦ ?_
    exact Measurable.ite
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply ℓ)) measurable_const)
      measurable_const measurable_const
  have hφ_int : Integrable φ μg := by
    have hbound : ∀ g : Fin d → ℝ, ‖φ g‖ ≤ (2 : ℝ) ^ d := fun g ↦ by
      rw [Real.norm_of_nonneg (hφ_nonneg g)]
      have hprod_le : ∀ s : Finset (Fin d),
          ∏ ℓ ∈ s, (if |g ℓ| < t then (2 : ℝ) else 1) ≤ (2 : ℝ) ^ s.card := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          refine mul_le_mul (by split_ifs <;> norm_num) ih
            (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (by norm_num)
      simpa [φ] using hprod_le Finset.univ
    exact Integrable.of_bound hφ_meas.aestronglyMeasurable ((2 : ℝ) ^ d)
      (ae_of_all _ hbound)
  have hmarkov_sub : E_bad ⊆ {g : Fin d → ℝ | (2 : ℝ) ^ m ≤ φ g} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, E_bad, absOrderStat_lt_iff] at hg
    let A : Finset (Fin d) := Finset.univ.filter fun ℓ ↦ |g ℓ| < t
    have hprod_eq : φ g = (2 : ℝ) ^ A.card := by
      dsimp only [φ]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ ↦ |g ℓ| < t)
        (fun ℓ ↦ if |g ℓ| < t then (2 : ℝ) else 1)]
      have h1 : ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ |g ℓ| < t),
          (if |g ℓ| < t then (2 : ℝ) else 1) = (2 : ℝ) ^ A.card := by
        rw [Finset.prod_congr rfl (fun ℓ hℓ ↦ ite_eq_left_iff.mpr fun hn ↦
          absurd (Finset.mem_filter.mp hℓ).2 hn)]
        simp [A]
      have h2 : ∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ |g ℓ| < t),
          (if |g ℓ| < t then (2 : ℝ) else 1) = 1 := by
        rw [Finset.prod_congr rfl (fun ℓ hℓ ↦ ite_eq_right_iff.mpr fun hp ↦
          absurd hp (Finset.mem_filter.mp hℓ).2)]
        simp
      rw [h1, h2, mul_one]
    simp only [Set.mem_ofPred_eq, hprod_eq]
    exact pow_le_pow_right₀ (by norm_num) hg
  have hint_prod : ∫ g, φ g ∂μg =
      (1 + (gaussianReal 0 1).real {x : ℝ | |x| < t}) ^ d := by
    have hpi := MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin d) (x : ℝ) ↦ if |x| < t then (2 : ℝ) else 1)
      (μ := fun _ : Fin d ↦ gaussianReal 0 1)
    have hfactor : ∫ x : ℝ, (if |x| < t then (2 : ℝ) else 1) ∂gaussianReal 0 1 =
        1 + (gaussianReal 0 1).real {x : ℝ | |x| < t} := by
      have hsplit : (fun x : ℝ ↦ if |x| < t then (2 : ℝ) else 1) =
          fun x ↦ 1 + Set.indicator {x : ℝ | |x| < t} (fun _ ↦ (1 : ℝ)) x := by
        ext x
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> norm_num
      have hset_m : MeasurableSet {x : ℝ | |x| < t} :=
        measurableSet_lt continuous_abs.measurable measurable_const
      rw [hsplit, integral_add (integrable_const 1)
          ((integrable_const (1 : ℝ)).indicator hset_m),
        integral_const, probReal_univ, one_smul, integral_indicator hset_m,
        setIntegral_const, smul_eq_mul, mul_one]
    simpa [φ, hfactor] using hpi
  have h1p_le : 1 + (gaussianReal 0 1).real {x : ℝ | |x| < t} ≤ Real.exp t := by
    have hsb := stdGaussianReal_abs_lt_le ht_nonneg
    have hexp := Real.add_one_le_exp t
    rw [add_comm] at hexp
    exact (add_le_add_right hsb 1).trans hexp
  have hbad_le : μg.real E_bad ≤ Real.exp (-(m : ℝ) / 6) := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hφ_nonneg) hφ_int ((2 : ℝ) ^ m)
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmeas_le : μg.real E_bad ≤ (2 : ℝ)⁻¹ ^ m * ∫ g, φ g ∂μg := by
      calc μg.real E_bad
          ≤ μg.real {g : Fin d → ℝ | (2 : ℝ) ^ m ≤ φ g} := measureReal_mono hmarkov_sub
        _ ≤ (∫ g, φ g ∂μg) / (2 : ℝ) ^ m := (le_div_iff₀' h2m_pos).mpr hmark
        _ = (2 : ℝ)⁻¹ ^ m * ∫ g, φ g ∂μg := by rw [div_eq_inv_mul, inv_pow]
    have hpow_le : (1 + (gaussianReal 0 1).real {x : ℝ | |x| < t}) ^ d ≤
        Real.exp ((m : ℝ) / 2) := by
      calc (1 + (gaussianReal 0 1).real {x : ℝ | |x| < t}) ^ d
          ≤ (Real.exp t) ^ d := pow_le_pow_left₀ (by positivity) h1p_le d
        _ = Real.exp ((d : ℝ) * t) := by rw [← Real.exp_nat_mul]
        _ = Real.exp ((m : ℝ) / 2) := by
            congr 1
            dsimp only [t]
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            field_simp [hd_ne]
    have h2m_exp : (2 : ℝ)⁻¹ ^ m = Real.exp (-(m : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.log_inv]
      ring_nf
    have hexp_prod : Real.exp (-(m : ℝ) * Real.log 2) * Real.exp ((m : ℝ) / 2) ≤
        Real.exp (-(m : ℝ) / 6) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    calc μg.real E_bad
        ≤ (2 : ℝ)⁻¹ ^ m * (1 + (gaussianReal 0 1).real {x : ℝ | |x| < t}) ^ d := by
          rw [← hint_prod]; exact hmeas_le
      _ ≤ (2 : ℝ)⁻¹ ^ m * Real.exp ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = Real.exp (-(m : ℝ) * Real.log 2) * Real.exp ((m : ℝ) / 2) := by rw [h2m_exp]
      _ ≤ Real.exp (-(m : ℝ) / 6) := hexp_prod
  have hcomp_prob := measureReal_compl (μ := μg) hE_good_meas
  rw [hcomp_eq, probReal_univ] at hcomp_prob
  rw [hprob_good_eq]
  linarith

private lemma exists_measurable_signch_event {d k : ℕ} (z : Fin k → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ E : Set (Matrix (Fin d) (Fin k) ℝ),
      MeasurableSet E ∧
      (∀ W₀ ∈ E, ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (W - W₀) ≤ R →
        (signChangeSet z W W₀).card ≤ 2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))) ∧
      (stdGaussianMatrix d k).real E ≥
        1 - Real.exp (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6) := by
  by_cases hdeg : d = 0 ∨ z = 0 ∨ R = 0
  · refine ⟨Set.univ, MeasurableSet.univ, fun W₀ _ W hW ↦ ?_, ?_⟩
    · have hempty : signChangeSet z W W₀ = ∅ := by
        rcases hdeg with rfl | rfl | rfl
        · exact Finset.eq_empty_of_forall_notMem fun ℓ ↦ Fin.elim0 ℓ
        · ext ℓ; simp [signChangeSet]
        · have h0 : Matrix.spectralNorm (W - W₀) = 0 :=
            le_antisymm hW (Matrix.spectralNorm_nonneg _)
          have hW_eq : W = W₀ :=
            sub_eq_zero.mp ((Matrix.spectralNorm_eq_zero_iff (W - W₀)).mp h0)
          subst hW_eq; simp
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · rw [probReal_univ]
      linarith [Real.exp_pos (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6)]
  · push Not at hdeg
    rcases hdeg with ⟨hd0, hz0, hR0⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    set M : ℝ := (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
    set m : ℕ := Nat.ceil M
    have hm0 : 0 < m := Nat.ceil_pos.mpr hM_pos
    by_cases hmd : m ≤ d
    · let E : Set (Matrix (Fin d) (Fin k) ℝ) :=
        {W₀ : Matrix (Fin d) (Fin k) ℝ |
          (m : ℝ) / (2 * (d : ℝ)) ≤
            absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖}
      have hmulVec_cont : Continuous (fun W₀ : Matrix (Fin d) (Fin k) ℝ ↦ W₀ *ᵥ z) := by
        fun_prop
      have hmeas_ord : Measurable (absOrderStat m hm0 hmd) :=
        (TauCeti.measurable_orderStatistic
          ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmd⟩).comp
          (measurable_pi_iff.mpr fun ℓ ↦ continuous_abs.measurable.comp (measurable_pi_apply ℓ))
      have hE_meas : MeasurableSet E :=
        measurableSet_le measurable_const
          ((hmeas_ord.comp hmulVec_cont.measurable).div_const _)
      have hpow : 2 * (d : ℝ) * R ≤ Real.sqrt m * (m : ℝ) := by
        have h1 : M ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hM_pos.le (Nat.le_ceil M) (by norm_num)
        have hM_eq : M ^ (3 / 2 : ℝ) = 2 * (d : ℝ) * R := by
          dsimp only [M]
          rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
            Real.rpow_one]
        have hm_eq : (m : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt m * (m : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (Nat.cast_pos.mpr hm0),
            Real.rpow_one, ← Real.sqrt_eq_rpow]
        linarith
      have hR_le : R ≤ Real.sqrt m * ((m : ℝ) / (2 * (d : ℝ))) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        linarith
      refine ⟨E, hE_meas, fun W₀ hW₀ W hW ↦ ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, E] at hW₀
        have hW' : Matrix.spectralNorm (W - W₀) ≤
            Real.sqrt m * absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖ := by
          calc Matrix.spectralNorm (W - W₀)
              ≤ R := hW
            _ ≤ Real.sqrt m * ((m : ℝ) / (2 * (d : ℝ))) := hR_le
            _ ≤ Real.sqrt m * (absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖) :=
                mul_le_mul_of_nonneg_left hW₀ (Real.sqrt_nonneg _)
            _ = Real.sqrt m * absOrderStat m hm0 hmd (W₀ *ᵥ z) / ‖WithLp.toLp 2 z‖ := by ring
        exact oymak_lemma_c2 hm0 hmd z W W₀ hW'
      · have hc3 := oymak_lemma_c3 (k := k) hm0 hmd hz0
        have hexp : Real.exp (-(m : ℝ) / 6) ≤ Real.exp (-M / 6) :=
          Real.exp_le_exp.mpr (by linarith [Nat.le_ceil M])
        exact hc3.trans' (by linarith)
    · have hdm : d ≤ 2 * m := by omega
      refine ⟨Set.univ, MeasurableSet.univ, fun W₀ _ W _ ↦ ?_, ?_⟩
      · exact (Finset.card_filter_le _ _).trans (by simpa using hdm)
      · rw [probReal_univ]
        linarith [Real.exp_pos (-M / 6)]

/-- **Lemma D.2 (uniform)** (`proofs.tex:221-226, 233-259`): with probability at least
`1 - exp(-(2 d R)^{2/3} / 6)` over `W₀ ~ stdGaussianMatrix d k`, every `W` with `‖W - W₀‖₂ ≤ R`
has at most `2 ⌈(2 d R)^{2/3}⌉` ReLU activation sign changes. -/
theorem lemma_signch_uniform {d k : ℕ} (z : Fin k → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (stdGaussianMatrix d k).real
        {W₀ : Matrix (Fin d) (Fin k) ℝ |
          ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (W - W₀) ≤ R →
            (signChangeSet z W W₀).card ≤
              2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))} ≥
      1 - Real.exp (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6) := by
  obtain ⟨E, _, hsub, hprob⟩ := exists_measurable_signch_event (d := d) z hR
  exact hprob.trans (measureReal_mono hsub)

/-- **Lemma D.2 (pointwise)** (`proofs.tex:221-226, 233-259`): for any fixed `W`, with probability
at least `1 - exp(-(2 d R)^{2/3} / 6)` over `W₀ ~ stdGaussianMatrix d k`, `‖W - W₀‖₂ ≤ R` implies
at most `2 ⌈(2 d R)^{2/3}⌉` ReLU activation sign changes. -/
theorem lemma_signch {d k : ℕ} (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    (stdGaussianMatrix d k).real
        {W₀ : Matrix (Fin d) (Fin k) ℝ |
          Matrix.spectralNorm (W - W₀) ≤ R →
            (signChangeSet z W W₀).card ≤
              2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))} ≥
      1 - Real.exp (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6) := by
  refine (lemma_signch_uniform z hR).trans (measureReal_mono fun W₀ hW₀ hR₀ ↦ hW₀ W hR₀)

end SignChanges

/-! ### 3. Counterexamples to Unguarded Bounds (`proofs.tex:59-67, 213-219`) -/

section Counterexamples

private lemma continuous_sparseSubmatrixOpNorm (n d s : ℕ) :
    Continuous (fun V : Matrix (Fin n) (Fin d) ℝ ↦ Matrix.sparseSubmatrixOpNorm V s) := by
  have hcomp : (fun V : Matrix (Fin n) (Fin d) ℝ ↦ Matrix.sparseSubmatrixOpNorm V s) =
      (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦
        Matrix.sparseSubmatrixOpNorm (Matrix.of fun i j ↦ x.ofLp (i, j)) s) ∘
      (fun V : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin d ↦ V p.1 p.2) :=
    rfl
  rw [hcomp]
  exact (Matrix.lipschitzWith_sparseSubmatrixOpNorm s).continuous.comp (by fun_prop)

/-- Counterexample refuting the naive Gordon submatrix bound without the `√s` offset
(Eq. (14), `proofs.tex:213, 216-219`) at `n = 1, d = 16, s = 16`. -/
theorem not_proofs_gordon_naive :
    2 * Real.sqrt 1 + Real.sqrt (2 * (16 : ℝ) * Real.log ((16 : ℝ) / (16 : ℝ))) = 2 ∧
    ¬ ((stdGaussianMatrix 1 16).real
        {V : Matrix (Fin 1) (Fin 16) ℝ |
          Matrix.sparseSubmatrixOpNorm V 16 ≤
            2 * Real.sqrt 1 +
              Real.sqrt (2 * (16 : ℝ) * Real.log ((16 : ℝ) / (16 : ℝ)))} ≥
      1 - Real.exp (-(1 : ℝ) / 2)) := by
  obtain ⟨hval, hgt, _⟩ := ProbabilityTheory.not_measureReal_sparseSubmatrixOpNorm_gt_naive_le
  refine ⟨hval, ?_⟩
  rw [hval] at hgt ⊢
  have hmeas : MeasurableSet
      {V : Matrix (Fin 1) (Fin 16) ℝ | Matrix.sparseSubmatrixOpNorm V 16 ≤ 2} :=
    measurableSet_le (continuous_sparseSubmatrixOpNorm 1 16 16).measurable measurable_const
  have hcompl : {V : Matrix (Fin 1) (Fin 16) ℝ | 2 < Matrix.sparseSubmatrixOpNorm V 16} =
      {V : Matrix (Fin 1) (Fin 16) ℝ | Matrix.sparseSubmatrixOpNorm V 16 ≤ 2}ᶜ := by
    ext V; simp [not_le]
  have hprob := measureReal_compl (μ := stdGaussianMatrix 1 16) hmeas
  rw [← hcompl, probReal_univ] at hprob
  linarith

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at h
  exact h.symm

private lemma gaussianReal_Ioo_quarter_ge :
    (3 / 20 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := by
  let I : Set ℝ := Set.Ioo (-1 / 4 : ℝ) (1 / 4)
  have happ := ProbabilityTheory.gaussianReal_apply_eq_integral (0 : ℝ) (v := (1 : ℝ≥0))
    one_ne_zero I
  have hnonneg : 0 ≤ ∫ x in I, gaussianPDFReal 0 (1 : ℝ≥0) x :=
    setIntegral_nonneg measurableSet_Ioo fun x _ ↦ gaussianPDFReal_nonneg 0 1 x
  have hreal : (gaussianReal 0 1).real I = ∫ x in I, gaussianPDFReal 0 (1 : ℝ≥0) x := by
    rw [Measure.real, happ, ENNReal.toReal_ofReal hnonneg]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 26 / 10 := by
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 < (26 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [Real.pi_lt_d2]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hinv_sqrt : (10 / 26 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show (10 / 26 : ℝ) = (26 / 10 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hsqrt_pos hsqrt_lt.le
  have hexp_pow : Real.exp (1 / 32 : ℝ) ^ 32 < (26 / 25 : ℝ) ^ 32 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hexp_lt : Real.exp (1 / 32 : ℝ) < 26 / 25 :=
    lt_of_pow_lt_pow_left₀ 32 (by norm_num) hexp_pow
  have hexp_inv : (25 / 26 : ℝ) ≤ Real.exp (-1 / 32 : ℝ) := by
    rw [show (-1 / 32 : ℝ) = -(1 / 32) by ring, Real.exp_neg,
      show (25 / 26 : ℝ) = (26 / 25 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (Real.exp_pos _) hexp_lt.le
  have hpt : ∀ x ∈ I, (3 / 10 : ℝ) ≤ gaussianPDFReal 0 (1 : ℝ≥0) x := fun x hx ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hx_sq : -1 / 32 ≤ -x ^ 2 / 2 := by
      have h1 : -1 / 4 < x := hx.1
      have h2 : x < 1 / 4 := hx.2
      nlinarith
    have hexp_x : (25 / 26 : ℝ) ≤ Real.exp (-x ^ 2 / 2) :=
      hexp_inv.trans (Real.exp_le_exp.mpr hx_sq)
    have hmul : (10 / 26 : ℝ) * (25 / 26) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
      mul_le_mul hinv_sqrt hexp_x (by norm_num) (by positivity)
    linarith
  have hint_c : IntegrableOn (fun _ : ℝ ↦ (3 / 10 : ℝ)) I volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_p : IntegrableOn (gaussianPDFReal 0 (1 : ℝ≥0)) I volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hmono := setIntegral_mono_on hint_c hint_p measurableSet_Ioo hpt
  have hconst_int : ∫ _ in I, (3 / 10 : ℝ) = 3 / 20 := by
    dsimp only [I]
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul]
    norm_num
  exact hconst_int ▸ hreal ▸ hmono

private lemma stdGaussianMatrix_good_cols_prob_lt :
    (stdGaussianMatrix 432 1).real
        {W₀ : Matrix (Fin 432) (Fin 1) ℝ |
          (Finset.univ.filter fun ℓ : Fin 432 ↦ |W₀ ℓ 0| < 1 / 4).card < 25} <
      1 / 14 := by
  let I : Set ℝ := Set.Ioo (-1 / 4 : ℝ) (1 / 4)
  let p : ℝ := (gaussianReal 0 1).real I
  have hp_lo : 3 / 20 ≤ p := gaussianReal_Ioo_quarter_ge
  have hp_hi : p ≤ 1 := measureReal_le_one
  have hp_nn : 0 ≤ p := measureReal_nonneg
  let μg : Measure (Fin 432 → ℝ) := Measure.pi fun _ : Fin 432 ↦ gaussianReal 0 1
  let Y : Fin 432 → (Fin 432 → ℝ) → ℝ := fun ℓ g ↦ I.indicator (fun _ ↦ (1 : ℝ)) (g ℓ) - p
  let S : (Fin 432 → ℝ) → ℝ := fun g ↦ ∑ ℓ : Fin 432, Y ℓ g
  have hY_meas (ℓ : Fin 432) : Measurable (Y ℓ) :=
    ((measurable_const.indicator measurableSet_Ioo).comp (measurable_pi_apply ℓ)).sub
      measurable_const
  have hY_bd (ℓ : Fin 432) (g : Fin 432 → ℝ) : ‖Y ℓ g‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    have h1 : |I.indicator (fun _ ↦ (1 : ℝ)) (g ℓ)| ≤ 1 := by
      by_cases hx : g ℓ ∈ I <;> simp [hx]
    have h2 : |p| ≤ 1 := abs_le.mpr ⟨by linarith, hp_hi⟩
    exact (abs_sub _ _).trans (by linarith)
  have hY_prod_int (ℓ₁ ℓ₂ : Fin 432) : Integrable (fun g ↦ Y ℓ₁ g * Y ℓ₂ g) μg :=
    Integrable.of_bound ((hY_meas ℓ₁).mul (hY_meas ℓ₂)).aestronglyMeasurable 4
      (ae_of_all _ fun g ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hY_bd ℓ₁ g) (hY_bd ℓ₂ g) (norm_nonneg _) (by norm_num)).trans_eq
          (by norm_num))
  have hS_sq_int : Integrable (fun g ↦ S g ^ 2) μg := by
    have hsum_eq : (fun g ↦ S g ^ 2) = fun g ↦ ∑ ℓ₁ : Fin 432, ∑ ℓ₂ : Fin 432, Y ℓ₁ g * Y ℓ₂ g :=
      funext fun g ↦ by
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun ℓ₁ _ ↦
      integrable_finsetSum Finset.univ fun ℓ₂ _ ↦ hY_prod_int ℓ₁ ℓ₂
  have hp_def : (gaussianReal 0 1).real (Set.Ioo (-1 / 4) (1 / 4)) = p := rfl
  have hx_mean : ∫ x : ℝ, (I.indicator (fun _ ↦ (1 : ℝ)) x - p) ∂gaussianReal 0 1 = 0 := by
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo) (integrable_const p),
      integral_indicator measurableSet_Ioo, setIntegral_const, integral_const, probReal_univ]
    simp only [smul_eq_mul, mul_one, hp_def]
    ring
  have hY_sq (ℓ : Fin 432) : ∫ g, Y ℓ g * Y ℓ g ∂μg = p * (1 - p) := by
    have hmp := measurePreserving_eval (fun _ : Fin 432 ↦ gaussianReal (0 : ℝ) 1) ℓ
    have h1 := integral_comp_mp hmp (g := fun x : ℝ ↦ (I.indicator (fun _ ↦ (1 : ℝ)) x - p) ^ 2)
      ((by fun_prop : Continuous _).aestronglyMeasurable.indicator measurableSet_Ioo |>.sub
        aestronglyMeasurable_const |>.pow 2)
    have hsq_eq : (fun g : Fin 432 → ℝ ↦ Y ℓ g * Y ℓ g) =
        fun g ↦ (I.indicator (fun _ ↦ (1 : ℝ)) (g ℓ) - p) ^ 2 :=
      funext fun g ↦ (sq (Y ℓ g)).symm
    rw [hsq_eq, h1]
    have hpoly : (fun x : ℝ ↦ (I.indicator (fun _ ↦ (1 : ℝ)) x - p) ^ 2) =
        fun x ↦ (1 - 2 * p) * I.indicator (fun _ ↦ (1 : ℝ)) x + p ^ 2 := by
      ext x
      by_cases hx : x ∈ I <;> simp [hx]
      ring
    rw [hpoly, integral_add
        (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul (1 - 2 * p))
        (integrable_const (p ^ 2)),
      integral_const_mul, integral_indicator measurableSet_Ioo, setIntegral_const,
      integral_const, probReal_univ]
    simp only [smul_eq_mul, mul_one, hp_def]
    ring
  have hY_cross (ℓ₁ ℓ₂ : Fin 432) (hne : ℓ₁ ≠ ℓ₂) : ∫ g, Y ℓ₁ g * Y ℓ₂ g ∂μg = 0 := by
    let ψ : Fin 432 → ℝ → ℝ := fun i x ↦
      if i = ℓ₁ then I.indicator (fun _ ↦ (1 : ℝ)) x - p
      else if i = ℓ₂ then I.indicator (fun _ ↦ (1 : ℝ)) x - p
      else 1
    have hprod_eq : ∀ g : Fin 432 → ℝ, Y ℓ₁ g * Y ℓ₂ g = ∏ i : Fin 432, ψ i (g i) := fun g ↦ by
      rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ) (i := ℓ₁)
        (fun i ↦ ψ i (g i)) (fun nh ↦ absurd (Finset.mem_univ ℓ₁) nh)]
      have hmem₂ : ℓ₂ ∈ Finset.univ \ {ℓ₁} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne.symm]⟩
      rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ \ {ℓ₁}) (i := ℓ₂)
        (fun i ↦ ψ i (g i)) (fun nh ↦ absurd hmem₂ nh)]
      have hrest : ∏ i ∈ (Finset.univ \ {ℓ₁}) \ {ℓ₂}, ψ i (g i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi
          dsimp only [ψ]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi.1.2 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hi.2 h)]
      simp [ψ, hne.symm, hrest, Y]
    simp_rw [hprod_eq]
    rw [MeasureTheory.integral_fintype_prod_eq_prod ψ (μ := fun _ : Fin 432 ↦ gaussianReal 0 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ₁) ?_
    simpa [ψ] using hx_mean
  have hvar_le : ∫ g, S g ^ 2 ∂μg ≤ 108 := by
    have hsum_eq : (fun g ↦ S g ^ 2) = fun g ↦ ∑ ℓ₁ : Fin 432, ∑ ℓ₂ : Fin 432, Y ℓ₁ g * Y ℓ₂ g :=
      funext fun g ↦ by
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    rw [hsum_eq, integral_finsetSum Finset.univ fun ℓ₁ _ ↦
      integrable_finsetSum Finset.univ fun ℓ₂ _ ↦ hY_prod_int ℓ₁ ℓ₂]
    have hdiag : ∑ ℓ₁ : Fin 432, ∫ g, ∑ ℓ₂ : Fin 432, Y ℓ₁ g * Y ℓ₂ g ∂μg =
        432 * (p * (1 - p)) := by
      refine (Finset.sum_congr (g := fun _ : Fin 432 ↦ p * (1 - p)) rfl fun ℓ₁ _ ↦ ?_).trans ?_
      · rw [integral_finsetSum Finset.univ fun ℓ₂ _ ↦ hY_prod_int ℓ₁ ℓ₂,
          Finset.sum_eq_single ℓ₁ (fun ℓ₂ _ hne ↦ hY_cross ℓ₁ ℓ₂ hne.symm)
            (fun h ↦ absurd (Finset.mem_univ ℓ₁) h),
          hY_sq ℓ₁]
      · simp
    rw [hdiag]
    nlinarith [sq_nonneg (2 * p - 1)]
  let B : Set (Fin 432 → ℝ) :=
    {g : Fin 432 → ℝ | (Finset.univ.filter fun ℓ : Fin 432 ↦ |g ℓ| < 1 / 4).card < 25}
  have hB_sub : B ⊆ {g : Fin 432 → ℝ | (408 / 10 : ℝ) ^ 2 ≤ S g ^ 2} := fun g hg ↦ by
    simp only [Set.mem_ofPred_eq, B] at hg
    have hcard_le : ((Finset.univ.filter fun ℓ : Fin 432 ↦ |g ℓ| < 1 / 4).card : ℝ) ≤ 24 := by
      exact_mod_cast Nat.le_pred_of_lt hg
    have hsum_ind : ∑ ℓ : Fin 432, I.indicator (fun _ ↦ (1 : ℝ)) (g ℓ) =
        ((Finset.univ.filter fun ℓ : Fin 432 ↦ |g ℓ| < 1 / 4).card : ℝ) := by
      have hite : ∀ ℓ : Fin 432,
          I.indicator (fun _ ↦ (1 : ℝ)) (g ℓ) = if |g ℓ| < 1 / 4 then (1 : ℝ) else 0 := fun ℓ ↦ by
        by_cases h : |g ℓ| < 1 / 4
        · have hm : g ℓ ∈ I := by
            obtain ⟨h1, h2⟩ := abs_lt.mp h
            exact ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem hm, ite_eq_left_iff.mpr fun nh ↦ absurd h nh]
        · have hm : g ℓ ∉ I :=
            fun hmem ↦ h (abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
          rw [Set.indicator_of_notMem hm, ite_eq_right_iff.mpr fun ph ↦ absurd ph h]
      simp_rw [hite, Finset.sum_boole]
    have hS_eq : S g =
        ((Finset.univ.filter fun ℓ : Fin 432 ↦ |g ℓ| < 1 / 4).card : ℝ) - 432 * p := by
      simp only [S, Y, Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hS_pos : (408 / 10 : ℝ) ≤ -S g := by linarith
    calc (408 / 10 : ℝ) ^ 2
        ≤ (-S g) ^ 2 := pow_le_pow_left₀ (by norm_num) hS_pos 2
      _ = S g ^ 2 := neg_sq (S g)
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g ↦ sq_nonneg (S g))
    hS_sq_int ((408 / 10 : ℝ) ^ 2)
  have hB_lt : μg.real B < 1 / 14 := by
    have h1 : (408 / 10 : ℝ) ^ 2 * μg.real B ≤ 108 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hB_sub) (by positivity)).trans
        (hmark.trans hvar_le)
    linarith
  have hu_norm : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  have hmp := measurePreserving_mulVec_unit_stdGaussianMatrix (d := 432) (![1] : Fin 1 → ℝ) hu_norm
  have hB_meas : MeasurableSet B := by
    have hmeas_card : Measurable (fun g : Fin 432 → ℝ ↦
        (Finset.univ.filter fun ℓ : Fin 432 ↦ |g ℓ| < 1 / 4).card) := by
      have hsum : (fun g : Fin 432 → ℝ ↦
          (Finset.univ.filter fun ℓ : Fin 432 ↦ |g ℓ| < 1 / 4).card) =
          fun g ↦ ∑ ℓ : Fin 432, (if |g ℓ| < 1 / 4 then 1 else 0) := by
        ext g; simp [Finset.sum_boole]
      rw [hsum]
      refine Finset.measurable_sum Finset.univ fun ℓ _ ↦ Measurable.ite ?_
        measurable_const measurable_const
      exact measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply ℓ))
        measurable_const
    exact measurableSet_lt hmeas_card measurable_const
  have hpre : {W₀ : Matrix (Fin 432) (Fin 1) ℝ |
        (Finset.univ.filter fun ℓ : Fin 432 ↦ |W₀ ℓ 0| < 1 / 4).card < 25} =
      (fun W₀ : Matrix (Fin 432) (Fin 1) ℝ ↦ W₀ *ᵥ ![1]) ⁻¹' B := by
    ext W₀
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
    have hmul : ∀ ℓ : Fin 432, (W₀ *ᵥ ![1]) ℓ = W₀ ℓ 0 := fun ℓ ↦ by
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hmul]
  rw [hpre, hmp.measureReal_preimage hB_meas.nullMeasurableSet]
  exact hB_lt

private lemma stdGaussianMatrix_sub_norm_le_two_prob_lt (S₀ : Finset (Fin 432))
    (hS₀ : S₀.card = 25) :
    (stdGaussianMatrix 1 432).real
        {V : Matrix (Fin 1) (Fin 432) ℝ | Real.sqrt (∑ ℓ ∈ S₀, (V 0 ℓ) ^ 2) ≤ 2} <
      1 / 40 := by
  let e : Fin 25 ≃ S₀ := (S₀.orderIsoOfFin hS₀).toEquiv
  let M : Matrix (Fin 432) (Fin 25) ℝ := Matrix.of fun ℓ i ↦ if ℓ = (e i).1 then 1 else 0
  have hM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hij (e.injective (Subtype.ext h.symm)))
  have hmp1 := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := 1) hM
  let toRow : Matrix (Fin 1) (Fin 25) ℝ → EuclideanSpace ℝ (Fin 25) :=
    fun U ↦ WithLp.toLp 2 (U 0)
  have hmp2 : MeasurePreserving toRow (stdGaussianMatrix 1 25)
      (stdGaussian (EuclideanSpace ℝ (Fin 25))) := by
    have hpi : MeasurePreserving (fun f : Fin 1 × Fin 25 → ℝ ↦ fun j : Fin 25 ↦ f (0, j))
        (Measure.pi fun _ : Fin 1 × Fin 25 ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin 25 ↦ gaussianReal 0 1) := by
      convert measurePreserving_piCongrLeft (fun _ : Fin 25 ↦ gaussianReal 0 1)
        (Equiv.uniqueProd (Fin 25) (Fin 1)) using 1
      funext f j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    exact (⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩ : MeasurePreserving
      (WithLp.toLp 2 : (Fin 25 → ℝ) → EuclideanSpace ℝ (Fin 25)) _ _).comp
      (hpi.comp (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 25))
  let φ : Matrix (Fin 1) (Fin 432) ℝ → EuclideanSpace ℝ (Fin 25) := toRow ∘ (fun V ↦ V * M)
  have hmp : MeasurePreserving φ (stdGaussianMatrix 1 432)
      (stdGaussian (EuclideanSpace ℝ (Fin 25))) := hmp2.comp hmp1
  have hnorm_eq : ∀ V : Matrix (Fin 1) (Fin 432) ℝ,
      ‖φ V‖ = Real.sqrt (∑ ℓ ∈ S₀, (V 0 ℓ) ^ 2) := fun V ↦ by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [φ, Function.comp_apply, toRow, Real.norm_eq_abs, sq_abs,
      Matrix.mul_apply, M, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_coe_sort S₀ (fun ℓ ↦ (V 0 ℓ) ^ 2)]
    exact Fintype.sum_equiv e (fun i ↦ (V 0 (e i).1) ^ 2) (fun ℓ ↦ (V 0 ℓ.1) ^ 2)
      fun _ ↦ rfl
  have hmeas_g : MeasurableSet {g : EuclideanSpace ℝ (Fin 25) | ‖g‖ ≤ 2} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hpre : {V : Matrix (Fin 1) (Fin 432) ℝ | Real.sqrt (∑ ℓ ∈ S₀, (V 0 ℓ) ^ 2) ≤ 2} =
      φ ⁻¹' {g : EuclideanSpace ℝ (Fin 25) | ‖g‖ ≤ 2} := by
    ext V; simp [hnorm_eq V]
  rw [hpre, hmp.measureReal_preimage hmeas_g.nullMeasurableSet]
  set a₂₅ : ℝ := ∫ g : EuclideanSpace ℝ (Fin 25), ‖g‖ ∂stdGaussian _
  have ha₂₅_ge := ProbabilityTheory.integral_norm_stdGaussian_fin_ge 25
  norm_num at ha₂₅_ge
  have hsqrt26 : Real.sqrt 26 < 250 / 49 := by
    have hsq : Real.sqrt 26 ^ 2 < (250 / 49 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 26]
  have ha₂₅_gt : 49 / 10 < a₂₅ := by
    have hdiv : (49 / 10 : ℝ) < 25 / Real.sqrt 26 :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    linarith
  set ε : ℝ := a₂₅ - 2
  have hε_gt : 29 / 10 < ε := by linarith
  have hset_eq : {g : EuclideanSpace ℝ (Fin 25) | ‖g‖ ≤ 2} =
      {g : EuclideanSpace ℝ (Fin 25) | ‖g‖ - a₂₅ ≤ -ε} := by
    ext g; simp only [Set.mem_ofPred_eq, ε]; constructor <;> intro h <;> linarith
  rw [hset_eq]
  have hconc := ProbabilityTheory.measureReal_integral_sub_norm_ge_le_stdGaussian
    (E := EuclideanSpace ℝ (Fin 25)) (ε := ε) (by linarith)
  have hexp_lt : Real.exp (-ε ^ 2 / 2) < 1 / 40 := by
    have h1 : Real.exp (-ε ^ 2 / 2) < Real.exp (-4) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 4 := by
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    have h2 : Real.exp (-4) < 1 / 40 := by
      rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)
    linarith
  exact hconc.trans_lt hexp_lt

private lemma exists_pert_of_subset (V : Matrix (Fin 1) (Fin 432) ℝ)
    (W₀ : Matrix (Fin 432) (Fin 1) ℝ) (S₀ : Finset (Fin 432))
    (hS₀_sub : ∀ ℓ ∈ S₀, |W₀ ℓ 0| < 1 / 4) (hS₀_card : S₀.card = 25) :
    ∃ W : Matrix (Fin 432) (Fin 1) ℝ,
      Matrix.spectralNorm (W - W₀) ≤ 2 ∧
      ∑ ℓ ∈ S₀, (V 0 ℓ) ^ 2 ≤
        Matrix.spectralNorm (dipJacobian V ![1] W - dipJacobian V ![1] W₀) ^ 2 := by
  let W : Matrix (Fin 432) (Fin 1) ℝ :=
    Matrix.of fun ℓ _ ↦ if ℓ ∈ S₀ then (if 0 ≤ W₀ ℓ 0 then -(1 / 20 : ℝ) else 0) else W₀ ℓ 0
  refine ⟨W, ?_, ?_⟩
  · have h1 : Matrix.spectralNorm (W - W₀) ≤ ‖WithLp.toLp 2 (vecMat (W - W₀))‖ := by
      have h := opVecNorm_le_euclidean (vecMat (W - W₀))
      rwa [opVecNorm_apply, unvecMat_vecMat] at h
    have h2 : ‖WithLp.toLp 2 (vecMat (W - W₀))‖ ≤ 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_two, norm_toLp_vecMat_sq]
      have hsum_single :
          ∑ ℓ : Fin 432, ∑ j : Fin 1, (W - W₀) ℓ j ^ 2 =
            ∑ ℓ : Fin 432, (W ℓ 0 - W₀ ℓ 0) ^ 2 :=
        Finset.sum_congr rfl fun ℓ _ ↦ by simp
      rw [hsum_single]
      have hsplit : ∑ ℓ : Fin 432, (W ℓ 0 - W₀ ℓ 0) ^ 2 =
          ∑ ℓ ∈ S₀, (W ℓ 0 - W₀ ℓ 0) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ S₀)]
        intro ℓ _ hℓ
        dsimp only [W]
        rw [Matrix.of_apply, ite_eq_right_iff.mpr fun ph ↦ absurd ph hℓ, sub_self,
          zero_pow two_ne_zero]
      rw [hsplit]
      have hterm : ∀ ℓ ∈ S₀, (W ℓ 0 - W₀ ℓ 0) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := fun ℓ hℓ ↦ by
        obtain ⟨hlo, hhi⟩ := abs_lt.mp (hS₀_sub ℓ hℓ)
        by_cases h0 : 0 ≤ W₀ ℓ 0
        · have hdiff : W ℓ 0 - W₀ ℓ 0 = -(1 / 20 : ℝ) - W₀ ℓ 0 := by
            dsimp only [W]
            rw [Matrix.of_apply, ite_eq_left_iff.mpr fun nh ↦ absurd hℓ nh,
              ite_eq_left_iff.mpr fun nh ↦ absurd h0 nh]
          rw [hdiff]
          nlinarith
        · have hdiff : W ℓ 0 - W₀ ℓ 0 = -W₀ ℓ 0 := by
            dsimp only [W]
            rw [Matrix.of_apply, ite_eq_left_iff.mpr fun nh ↦ absurd hℓ nh,
              ite_eq_right_iff.mpr fun ph ↦ absurd ph h0, zero_sub]
          rw [hdiff]
          nlinarith
      calc ∑ ℓ ∈ S₀, (W ℓ 0 - W₀ ℓ 0) ^ 2
          ≤ ∑ _ℓ ∈ S₀, (3 / 10 : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = (S₀.card : ℝ) * (3 / 10 : ℝ) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ 2 ^ 2 := by rw [hS₀_card]; norm_num
    exact h1.trans h2
  · let J : Matrix (Fin 1) (Fin (432 * 1)) ℝ := dipJacobian V ![1] W - dipJacobian V ![1] W₀
    have hgram : (J * Jᵀ) 0 0 = ∑ ℓ ∈ S₀, (V 0 ℓ) ^ 2 := by
      rw [dipJacobian_sub_mul_transpose, Matrix.smul_apply, smul_eq_mul]
      have hdot : (![1] : Fin 1 → ℝ) ⬝ᵥ ![1] = 1 := by simp [dotProduct]
      rw [hdot, one_mul, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      have hterm : ∀ ℓ : Fin 432,
          V 0 ℓ * (reluDeriv ((W *ᵥ ![1]) ℓ) - reluDeriv ((W₀ *ᵥ ![1]) ℓ)) ^ 2 * V 0 ℓ =
            if ℓ ∈ S₀ then (V 0 ℓ) ^ 2 else 0 := fun ℓ ↦ by
        have hW1 : (W *ᵥ ![1]) ℓ = W ℓ 0 := by simp [Matrix.mulVec, dotProduct]
        have hW01 : (W₀ *ᵥ ![1]) ℓ = W₀ ℓ 0 := by simp [Matrix.mulVec, dotProduct]
        rw [hW1, hW01]
        by_cases hℓ : ℓ ∈ S₀
        · by_cases h0 : 0 ≤ W₀ ℓ 0
          · have hWneg : W ℓ 0 < 0 := by
              dsimp only [W]
              rw [Matrix.of_apply, ite_eq_left_iff.mpr fun nh ↦ absurd hℓ nh,
                ite_eq_left_iff.mpr fun nh ↦ absurd h0 nh]
              norm_num
            rw [ite_eq_left_iff.mpr fun nh ↦ absurd hℓ nh, reluDeriv_of_nonneg h0,
              reluDeriv_of_neg hWneg]
            ring
          · push Not at h0
            have hWpos : 0 ≤ W ℓ 0 := by
              dsimp only [W]
              rw [Matrix.of_apply, ite_eq_left_iff.mpr fun nh ↦ absurd hℓ nh,
                ite_eq_right_iff.mpr fun ph ↦ absurd ph h0.not_ge]
            rw [ite_eq_left_iff.mpr fun nh ↦ absurd hℓ nh, reluDeriv_of_neg h0,
              reluDeriv_of_nonneg hWpos]
            ring
        · have hWeq : W ℓ 0 = W₀ ℓ 0 := by
            dsimp only [W]
            rw [Matrix.of_apply, ite_eq_right_iff.mpr fun ph ↦ absurd ph hℓ]
          rw [ite_eq_right_iff.mpr fun ph ↦ absurd ph hℓ, hWeq, sub_self, zero_pow two_ne_zero,
            mul_zero, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ S₀)]
      · exact Finset.sum_congr rfl fun ℓ hℓ ↦ ite_eq_left_iff.mpr fun nh ↦ absurd hℓ nh
      · intro ℓ _ hℓ
        exact ite_eq_right_iff.mpr fun ph ↦ absurd ph hℓ
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
    have hlin : (J * Jᵀ).toEuclideanLin e₀ = ((J * Jᵀ) 0 0) • e₀ := by
      ext i
      rw [Fin.eq_zero i]
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e₀]
    have h1 : (J * Jᵀ) 0 0 ≤ ‖(J * Jᵀ).toEuclideanLin e₀‖ := by
      rw [hlin, norm_smul, he₀, Real.norm_eq_abs]
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) le_rfl)
    have h2 : ‖(J * Jᵀ).toEuclideanLin e₀‖ ≤ Matrix.spectralNorm (J * Jᵀ) := by
      rw [Matrix.spectralNorm_def]
      simpa [he₀] using (J * Jᵀ).toEuclideanLin.toContinuousLinearMap.le_opNorm e₀
    rw [Matrix.spectralNorm_mul_transpose_self J] at h2
    exact hgram ▸ (h1.trans h2)

/-- Counterexample refuting the unguarded literal Lemma C.2 (`proofs.tex:59-67`) at
`n = 1, d = 432, k = 1, ν = 1, z = ![1], R = 2` with zero totalization (`2 d R = 1728 = 12^3`,
`d / (3 (2 d R)^{2/3}) = 1`, `pertPaperThreshold 1 432 2 = 2`). -/
theorem not_lemma_pert_unguarded :
    pertPaperThreshold 1 432 2 = 2 ∧
    ¬ (((scaledGaussianMatrix 1 432 1).prod (stdGaussianMatrix 432 1)).real
        {p : Matrix (Fin 1) (Fin 432) ℝ × Matrix (Fin 432) (Fin 1) ℝ |
          ∀ W : Matrix (Fin 432) (Fin 1) ℝ, Matrix.spectralNorm (W - p.2) ≤ 2 →
            Matrix.spectralNorm (dipJacobian p.1 ![1] W - dipJacobian p.1 ![1] p.2) ≤
              1 * ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ * pertPaperThreshold 1 432 2} ≥
      1 - Real.exp (-(1 : ℝ) / 2) - Real.exp (-((2 * (432 : ℝ) * 2) ^ (2 / 3 : ℝ)) / 6)) := by
  have h1728 : (2 * ((432 : ℕ) : ℝ) * 2) ^ (2 / 3 : ℝ) = 144 := by
    rw [show (2 * ((432 : ℕ) : ℝ) * 2) = (12 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hthresh : pertPaperThreshold 1 432 2 = 2 := by
    rw [pertPaperThreshold_def, h1728]
    norm_num
  refine ⟨hthresh, ?_⟩
  have hz_norm : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [scaledGaussianMatrix_one, hthresh, hz_norm, one_mul, one_mul]
  let μV : Measure (Matrix (Fin 1) (Fin 432) ℝ) := stdGaussianMatrix 1 432
  let μW : Measure (Matrix (Fin 432) (Fin 1) ℝ) := stdGaussianMatrix 432 1
  let E_good : Set (Matrix (Fin 1) (Fin 432) ℝ × Matrix (Fin 432) (Fin 1) ℝ) :=
    {p | ∀ W : Matrix (Fin 432) (Fin 1) ℝ, Matrix.spectralNorm (W - p.2) ≤ 2 →
      Matrix.spectralNorm (dipJacobian p.1 ![1] W - dipJacobian p.1 ![1] p.2) ≤ 2}
  let b : Matrix (Fin 432) (Fin 1) ℝ → (Fin 432 → Bool) :=
    fun W₀ ℓ ↦ decide (|W₀ ℓ 0| < 1 / 4)
  let T : (Fin 432 → Bool) → Finset (Fin 432) :=
    fun b₀ ↦ Finset.univ.filter fun ℓ ↦ b₀ ℓ = true
  let chooseSub : (Fin 432 → Bool) → Finset (Fin 432) :=
    fun b₀ ↦ if h : 25 ≤ (T b₀).card then (Finset.exists_subset_card_eq h).choose else ∅
  have hchoose_sub (b₀ : Fin 432 → Bool) (h : 25 ≤ (T b₀).card) : chooseSub b₀ ⊆ T b₀ := by
    simp only [chooseSub, h, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq h).choose_spec.1
  have hchoose_card (b₀ : Fin 432 → Bool) (h : 25 ≤ (T b₀).card) : (chooseSub b₀).card = 25 := by
    simp only [chooseSub, h, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq h).choose_spec.2
  let F : (Fin 432 → Bool) → Set (Matrix (Fin 432) (Fin 1) ℝ) := fun b₀ ↦ {W₀ | b W₀ = b₀}
  let B : Finset (Fin 432) → Set (Matrix (Fin 1) (Fin 432) ℝ) :=
    fun S₀ ↦ {V | Real.sqrt (∑ ℓ ∈ S₀, (V 0 ℓ) ^ 2) ≤ 2}
  let A_bad : Set (Matrix (Fin 432) (Fin 1) ℝ) :=
    {W₀ | (Finset.univ.filter fun ℓ : Fin 432 ↦ |W₀ ℓ 0| < 1 / 4).card < 25}
  let Idx : Type := {b₀ : Fin 432 → Bool // 25 ≤ (T b₀).card}
  have hE_sub : E_good ⊆
      (Set.univ ×ˢ A_bad) ∪ ⋃ i : Idx, (B (chooseSub i.1) ×ˢ F i.1) := by
    rintro ⟨V, W₀⟩ hVW₀
    simp only [Set.mem_ofPred_eq, E_good] at hVW₀
    have hTb : T (b W₀) = Finset.univ.filter fun ℓ : Fin 432 ↦ |W₀ ℓ 0| < 1 / 4 := by
      ext ℓ; simp [T, b]
    by_cases h25 : 25 ≤ (T (b W₀)).card
    · right
      refine Set.mem_iUnion.mpr ⟨⟨b W₀, h25⟩, Set.mem_prod.mpr ⟨?_, rfl⟩⟩
      have hS₀_sub : ∀ ℓ ∈ chooseSub (b W₀), |W₀ ℓ 0| < 1 / 4 := fun ℓ hℓ ↦ by
        have hm := Finset.mem_filter.mp (hchoose_sub (b W₀) h25 hℓ)
        simpa [b] using hm.2
      obtain ⟨W, hW_norm, hJ_sq⟩ :=
        exists_pert_of_subset V W₀ (chooseSub (b W₀)) hS₀_sub (hchoose_card (b W₀) h25)
      have hJ_norm := hVW₀ W hW_norm
      have hJ_sq_le : Matrix.spectralNorm (dipJacobian V ![1] W - dipJacobian V ![1] W₀) ^ 2 ≤
          2 ^ 2 :=
        pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hJ_norm 2
      simp only [Set.mem_ofPred_eq, B]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_two, hJ_sq.trans hJ_sq_le⟩
    · left
      refine Set.mem_prod.mpr ⟨Set.mem_univ _, ?_⟩
      simp only [Set.mem_ofPred_eq, A_bad]
      rw [← hTb]
      exact lt_of_not_ge h25
  have hF_meas (b₀ : Fin 432 → Bool) : MeasurableSet (F b₀) := by
    have heq : F b₀ = ⋂ ℓ : Fin 432, {W₀ : Matrix (Fin 432) (Fin 1) ℝ | b W₀ ℓ = b₀ ℓ} := by
      ext W₀; simp [F, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun ℓ ↦ ?_
    have hmeas_entry : Measurable (fun W₀ : Matrix (Fin 432) (Fin 1) ℝ ↦ |W₀ ℓ 0|) :=
      continuous_abs.measurable.comp (Matrix.measurable_apply (i := ℓ) (j := 0))
    cases hb : b₀ ℓ
    · have hs : {W₀ : Matrix (Fin 432) (Fin 1) ℝ | b W₀ ℓ = false} =
          {W₀ : Matrix (Fin 432) (Fin 1) ℝ | |W₀ ℓ 0| < 1 / 4}ᶜ := by
        ext W₀; simp [b]
      rw [hs]
      exact (measurableSet_lt hmeas_entry measurable_const).compl
    · have hs : {W₀ : Matrix (Fin 432) (Fin 1) ℝ | b W₀ ℓ = true} =
          {W₀ : Matrix (Fin 432) (Fin 1) ℝ | |W₀ ℓ 0| < 1 / 4} := by
        ext W₀; simp [b]
      rw [hs]
      exact measurableSet_lt hmeas_entry measurable_const
  have hF_disj : Pairwise (fun i j : Idx ↦ Disjoint (F i.1) (F j.1)) := fun i j hne ↦
    Set.disjoint_left.mpr fun W₀ h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hsum_F_le : (∑' i : Idx, μW (F i.1)) ≤ 1 := by
    rw [← MeasureTheory.measure_iUnion hF_disj fun i ↦ hF_meas i.1]
    exact prob_le_one
  have hbad_lt : μW A_bad < ENNReal.ofReal (1 / 14) := by
    have hlt := stdGaussianMatrix_good_cols_prob_lt
    change μW.real A_bad < 1 / 14 at hlt
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μW A_bad)).mpr hlt
  have hterm_le : ∀ i : Idx,
      (μV.prod μW) (B (chooseSub i.1) ×ˢ F i.1) ≤ ENNReal.ofReal (1 / 40) * μW (F i.1) := by
    intro i
    rw [Measure.prod_prod]
    have hV_lt : μV.real (B (chooseSub i.1)) < 1 / 40 :=
      stdGaussianMatrix_sub_norm_le_two_prob_lt (chooseSub i.1) (hchoose_card i.1 i.2)
    have hV_enn : μV (B (chooseSub i.1)) ≤ ENNReal.ofReal (1 / 40) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μV _) (by norm_num)).mpr hV_lt.le
    exact mul_le_mul_of_nonneg_right hV_enn (by simp)
  have hE_enn_lt : (μV.prod μW) E_good < ENNReal.ofReal (1 / 14) + ENNReal.ofReal (1 / 40) := by
    have h1 : (μV.prod μW) E_good ≤
        (μV.prod μW) (Set.univ ×ˢ A_bad) +
          (μV.prod μW) (⋃ i : Idx, (B (chooseSub i.1) ×ˢ F i.1)) :=
      (measure_mono hE_sub).trans (measure_union_le _ _)
    have h2 : (μV.prod μW) (Set.univ ×ˢ A_bad) = μW A_bad := by
      rw [Measure.prod_prod, measure_univ, one_mul]
    have h3 : (μV.prod μW) (⋃ i : Idx, (B (chooseSub i.1) ×ˢ F i.1)) ≤
        ∑' i : Idx, (μV.prod μW) (B (chooseSub i.1) ×ˢ F i.1) :=
      measure_iUnion_le _
    have h4 : (∑' i : Idx, (μV.prod μW) (B (chooseSub i.1) ×ˢ F i.1)) ≤
        ENNReal.ofReal (1 / 40) := by
      calc (∑' i : Idx, (μV.prod μW) (B (chooseSub i.1) ×ˢ F i.1))
          ≤ ∑' i : Idx, ENNReal.ofReal (1 / 40) * μW (F i.1) := tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (1 / 40) * ∑' i : Idx, μW (F i.1) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (1 / 40) * 1 := mul_le_mul_of_nonneg_left hsum_F_le (by simp)
        _ = ENNReal.ofReal (1 / 40) := mul_one _
    calc (μV.prod μW) E_good
        ≤ (μV.prod μW) (Set.univ ×ˢ A_bad) +
            (μV.prod μW) (⋃ i : Idx, (B (chooseSub i.1) ×ˢ F i.1)) := h1
      _ ≤ μW A_bad + ENNReal.ofReal (1 / 40) := add_le_add h2.le (h3.trans h4)
      _ < ENNReal.ofReal (1 / 14) + ENNReal.ofReal (1 / 40) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hbad_lt
  have hE_lt : (μV.prod μW).real E_good < 1 / 10 := by
    have hsum_enn : ENNReal.ofReal (1 / 14) + ENNReal.ofReal (1 / 40) =
        ENNReal.ofReal (1 / 14 + 1 / 40) :=
      (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
    rw [hsum_enn] at hE_enn_lt
    have hreal_lt : (μV.prod μW).real E_good < 1 / 14 + 1 / 40 :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hE_enn_lt
    linarith
  have hexp_half : Real.exp (-(1 : ℝ) / 2) < 5 / 8 := by
    have hsq : (8 / 5 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_gt_d9]
    have hlt : (8 / 5 : ℝ) < Real.exp (1 / 2) := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hexp_24 : Real.exp (-((2 * (432 : ℝ) * 2) ^ (2 / 3 : ℝ)) / 6) < 1 / 10 := by
    have h1728' : (2 * (432 : ℝ) * 2) ^ (2 / 3 : ℝ) = 144 := by
      simpa using h1728
    rw [h1728']
    have hlt1 : Real.exp (-144 / 6 : ℝ) < Real.exp (-4) := Real.exp_lt_exp.mpr (by norm_num)
    have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 4 := by
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    have hlt2 : Real.exp (-4) < 1 / 10 := by
      rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)
    linarith
  change ¬ ((μV.prod μW).real E_good ≥
    1 - Real.exp (-(1 : ℝ) / 2) - Real.exp (-((2 * (432 : ℝ) * 2) ^ (2 / 3 : ℝ)) / 6))
  linarith

end Counterexamples

/-! ### 4. Repaired Lemma C.2 and Overparameterized Regime Specialization (`proofs.tex:59-67`) -/

section RepairedLemmaPert

/-- Repaired Lemma C.2 (`proofs.tex:59-67, 195-232`): when `s = 2 ⌈(2 d R)^{2/3}⌉ ≥ 1` and
`exp(1 / 2) * s ≤ d`, with probability at least
`1 - exp(-n / 2) - exp(-(2 d R)^{2/3} / 6)` over `(V, W₀) ~ N(0, ν² I) × N(0, I)`, every `W`
with `‖W - W₀‖₂ ≤ R` satisfies `‖J(W) - J(W₀)‖₂ ≤ ν ‖z‖₂ pertLogThreshold n d R`. -/
theorem lemma_pert {n d k : ℕ} {ν R : ℝ} (hν : 0 ≤ ν) (hR : 0 ≤ R) (z : Fin k → ℝ)
    (hs1 : 1 ≤ 2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)))
    (hexp : Real.exp (1 / 2) * ((2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) : ℕ) : ℝ) ≤
      (d : ℝ)) :
    ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
        {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
          ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (W - p.2) ≤ R →
            Matrix.spectralNorm (dipJacobian p.1 z W - dipJacobian p.1 z p.2) ≤
              ν * ‖WithLp.toLp 2 z‖ * pertLogThreshold n d R} ≥
      1 - Real.exp (-(n : ℝ) / 2) - Real.exp (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6) := by
  set s : ℕ := 2 * Nat.ceil ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))
  set T : ℝ := pertLogThreshold n d R
  have hT_eq : T = 2 * Real.sqrt n +
      Real.sqrt (2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) +
        Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ)))) :=
    pertLogThreshold_def n d R
  have htail := ProbabilityTheory.measureReal_sparseSubmatrixOpNorm_gt_log_le
    (n := n) (d := d) (s := s) hs1 hexp
  rw [← hT_eq] at htail
  let E_G : Set (Matrix (Fin n) (Fin d) ℝ) := {G | Matrix.sparseSubmatrixOpNorm G s ≤ T}
  have hEG_meas : MeasurableSet E_G :=
    measurableSet_le (continuous_sparseSubmatrixOpNorm n d s).measurable measurable_const
  have hEG_compl :
      {G : Matrix (Fin n) (Fin d) ℝ | T < Matrix.sparseSubmatrixOpNorm G s} = E_Gᶜ := by
    ext G; simp [E_G, not_le]
  have hEG_prob : 1 - Real.exp (-(n : ℝ) / 2) ≤ (stdGaussianMatrix n d).real E_G := by
    have hcomp := measureReal_compl (μ := stdGaussianMatrix n d) hEG_meas
    rw [← hEG_compl, probReal_univ] at hcomp
    linarith
  let E_V : Set (Matrix (Fin n) (Fin d) ℝ) := {V | Matrix.sparseSubmatrixOpNorm V s ≤ ν * T}
  have hEV_meas : MeasurableSet E_V :=
    measurableSet_le (continuous_sparseSubmatrixOpNorm n d s).measurable measurable_const
  have hEV_prob : 1 - Real.exp (-(n : ℝ) / 2) ≤ (scaledGaussianMatrix n d ν).real E_V := by
    have hpre : E_G ⊆ (fun G : Matrix (Fin n) (Fin d) ℝ ↦ ν • G) ⁻¹' E_V := fun G hG ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_V, E_G, Matrix.sparseSubmatrixOpNorm_smul,
        abs_of_nonneg hν] at hG ⊢
      exact mul_le_mul_of_nonneg_left hG hν
    have hmap : (scaledGaussianMatrix n d ν).real E_V =
        (stdGaussianMatrix n d).real ((fun G : Matrix (Fin n) (Fin d) ℝ ↦ ν • G) ⁻¹' E_V) := by
      rw [scaledGaussianMatrix_def, Measure.real, Measure.real,
        Measure.map_apply (continuous_const_smul ν).measurable hEV_meas]
    exact hEG_prob.trans (hmap ▸ measureReal_mono hpre)
  obtain ⟨E_W, _, hEW_prop, hEW_prob⟩ := exists_measurable_signch_event (d := d) z hR
  let E_target : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (W - p.2) ≤ R →
      Matrix.spectralNorm (dipJacobian p.1 z W - dipJacobian p.1 z p.2) ≤
        ν * ‖WithLp.toLp 2 z‖ * T}
  have hsub : E_V ×ˢ E_W ⊆ E_target := by
    rintro ⟨V, W₀⟩ ⟨hV, hW₀⟩ W hW
    simp only [Set.mem_ofPred_eq, E_V] at hV
    have hcard : (signChangeSet z W W₀).card ≤ s := hEW_prop W₀ hW₀ W hW
    let mask : Fin d → ℝ := fun ℓ ↦ reluDeriv ((W *ᵥ z) ℓ) - reluDeriv ((W₀ *ᵥ z) ℓ)
    have hsupp : {ℓ : Fin d | mask ℓ ≠ 0}.ncard ≤ s := by
      have heq : {ℓ : Fin d | mask ℓ ≠ 0} = (signChangeSet z W W₀ : Set (Fin d)) := by
        ext ℓ
        simp [mask, sub_ne_zero]
      rw [heq, Set.ncard_coe_finset]
      exact hcard
    have hmask_bd : ∀ ℓ : Fin d, |mask ℓ| ≤ 1 := fun ℓ ↦ abs_reluDeriv_sub_le_one _ _
    have hdiag_le : Matrix.spectralNorm (V * Matrix.diagonal mask) ≤
        Matrix.sparseSubmatrixOpNorm V s := by
      rw [Matrix.spectralNorm_def]
      exact Matrix.opNorm_mul_diagonal_le_sparseSubmatrixOpNorm V mask hsupp hmask_bd
    calc Matrix.spectralNorm (dipJacobian V z W - dipJacobian V z W₀)
        ≤ ‖WithLp.toLp 2 z‖ * Matrix.spectralNorm (V * Matrix.diagonal mask) :=
          dipJacobian_sub_opNorm_le V z W W₀
      _ ≤ ‖WithLp.toLp 2 z‖ * (ν * T) :=
          mul_le_mul_of_nonneg_left (hdiag_le.trans hV) (norm_nonneg _)
      _ = ν * ‖WithLp.toLp 2 z‖ * T := by ring
  let μ := (scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)
  have hprod : μ.real (E_V ×ˢ E_W) =
      (scaledGaussianMatrix n d ν).real E_V * (stdGaussianMatrix d k).real E_W := by
    simp [μ, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have h1 : (scaledGaussianMatrix n d ν).real E_V ≤ 1 := measureReal_le_one
  have h2 : (stdGaussianMatrix d k).real E_W ≤ 1 := measureReal_le_one
  have hunion : 1 - Real.exp (-(n : ℝ) / 2) - Real.exp (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6) ≤
      μ.real (E_V ×ˢ E_W) := by
    rw [hprod]
    nlinarith
  exact hunion.trans (measureReal_mono hsub)

/-- In the overparameterized regime `100 ≤ (2 d R)^{2/3}` and `1500 (2 d R)^{2/3} ≤ d`, the
logarithmic perturbation threshold is bounded above by the paper perturbation threshold. -/
theorem pertLogThreshold_le_pertPaperThreshold (n d : ℕ) {R : ℝ}
    (hM_lo : (100 : ℝ) ≤ (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))
    (hM_hi : 1500 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) ≤ (d : ℝ)) :
    pertLogThreshold n d R ≤ pertPaperThreshold n d R := by
  set M : ℝ := (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)
  set s : ℕ := 2 * Nat.ceil M
  have hM_pos : 0 < M := by linarith
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hs_cast : (s : ℝ) = 2 * (Nat.ceil M : ℝ) := by push_cast [s]; rfl
  have hs_ge : 2 * M ≤ (s : ℝ) := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    linarith
  have hs_pos : 0 < (s : ℝ) := by linarith
  have hs_le : (s : ℝ) ≤ (101 / 50 : ℝ) * M := by
    have hlt : (Nat.ceil M : ℝ) < M + 1 := Nat.ceil_lt_add_one hM_pos.le
    linarith
  set L : ℝ := Real.log ((d : ℝ) / (3 * M))
  have hL_ge : 6 ≤ L := by
    have hexp1 : Real.exp 1 < 14 / 5 := by linarith [Real.exp_one_lt_d9]
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : Real.exp 1 ^ 6 < (14 / 5 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
    have h500 : (500 : ℝ) ≤ (d : ℝ) / (3 * M) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * M)).mpr (by linarith)
    have hexp6_lt : Real.exp 6 < (d : ℝ) / (3 * M) := by
      have hnum : (14 / 5 : ℝ) ^ 6 < 500 := by norm_num
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 6) hexp6_lt
    rw [Real.log_exp] at hlog
    exact hlog.le
  have hlog_ds_le : Real.log ((d : ℝ) / (s : ℝ)) ≤ (13 / 12 : ℝ) * L := by
    have hdiv_eq : (d : ℝ) / (s : ℝ) = ((d : ℝ) / (3 * M)) * ((3 * M) / (s : ℝ)) := by
      field_simp [hs_pos.ne', hM_pos.ne']
    rw [hdiv_eq, Real.log_mul (by positivity) (by positivity)]
    have hratio_le : (3 * M) / (s : ℝ) ≤ 3 / 2 := by
      rw [div_le_iff₀ hs_pos]
      linarith
    have hlog_ratio : Real.log ((3 * M) / (s : ℝ)) ≤ 1 / 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    linarith
  have hlog_ds_nn : 0 ≤ Real.log ((d : ℝ) / (s : ℝ)) :=
    Real.log_nonneg ((one_le_div hs_pos).mpr (by linarith))
  have hsqrt_log_le : Real.sqrt (Real.log ((d : ℝ) / (s : ℝ))) ≤ L / 2 := by
    have hsq : Real.log ((d : ℝ) / (s : ℝ)) ≤ (L / 2) ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  have hsqrt_pi_le : Real.sqrt (8 / Real.pi) ≤ 8 / 5 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hdiv : 8 / Real.pi ≤ (8 / 5 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hdiv⟩
  have hterm1 : 2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) ≤
      2 * ((101 / 50 : ℝ) * M) * ((13 / 12 : ℝ) * L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs_le zero_le_two) hlog_ds_le hlog_ds_nn
      (by positivity)
  have hterm2 : Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ))) ≤
      (8 / 5 : ℝ) * ((101 / 50 : ℝ) * M) * (L / 2) :=
    mul_le_mul (mul_le_mul hsqrt_pi_le hs_le hs_pos.le (by norm_num)) hsqrt_log_le
      (Real.sqrt_nonneg _) (by positivity)
  have hsum_le :
      2 * (s : ℝ) * Real.log ((d : ℝ) / (s : ℝ)) +
        Real.sqrt (8 / Real.pi) * (s : ℝ) * Real.sqrt (Real.log ((d : ℝ) / (s : ℝ))) ≤
      6 * M * L := by
    have hML : 0 ≤ M * L := mul_nonneg hM_pos.le (by linarith)
    nlinarith
  rw [pertLogThreshold_def, pertPaperThreshold_def]
  exact add_le_add_right (Real.sqrt_le_sqrt hsum_le) _

/-- Repaired Lemma C.2 with the paper threshold `pertPaperThreshold` in the valid
overparameterization regime `100 ≤ (2 d R)^{2/3}` and `1500 (2 d R)^{2/3} ≤ d`
(`proofs.tex:59-67, 195-232`). -/
theorem lemma_pert_of_regime {n d k : ℕ} {ν R : ℝ} (hν : 0 ≤ ν) (hR : 0 ≤ R)
    (z : Fin k → ℝ)
    (hM_lo : (100 : ℝ) ≤ (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))
    (hM_hi : 1500 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) ≤ (d : ℝ)) :
    ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
        {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
          ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (W - p.2) ≤ R →
            Matrix.spectralNorm (dipJacobian p.1 z W - dipJacobian p.1 z p.2) ≤
              ν * ‖WithLp.toLp 2 z‖ * pertPaperThreshold n d R} ≥
      1 - Real.exp (-(n : ℝ) / 2) - Real.exp (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6) := by
  set M : ℝ := (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)
  set s : ℕ := 2 * Nat.ceil M
  have hM_pos : 0 < M := by linarith
  have hs1 : 1 ≤ s := by
    have h1 : 1 ≤ Nat.ceil M := Nat.ceil_pos.mpr hM_pos
    omega
  have hexp : Real.exp (1 / 2) * (s : ℝ) ≤ (d : ℝ) := by
    have hceil : (Nat.ceil M : ℝ) < M + 1 := Nat.ceil_lt_add_one hM_pos.le
    have hs_cast : (s : ℝ) = 2 * (Nat.ceil M : ℝ) := by push_cast [s]; rfl
    have hs_le : (s : ℝ) ≤ (101 / 50 : ℝ) * M := by linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    nlinarith
  have hpert := lemma_pert (n := n) (d := d) (k := k) hν hR z hs1 hexp
  have hthresh := pertLogThreshold_le_pertPaperThreshold n d hM_lo hM_hi
  refine hpert.trans (measureReal_mono fun p hp W hW ↦ (hp W hW).trans ?_)
  exact mul_le_mul_of_nonneg_left hthresh (mul_nonneg hν (norm_nonneg _))

end RepairedLemmaPert

end Papers.arxiv_1806_06438
