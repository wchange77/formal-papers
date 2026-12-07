module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10759.SadmBounds
public import Papers.arxiv_2106_10759.ModelBasedOpt
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.HansonWright.Orlicz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stochastic ADMM Expectation, Concentration, and Mini-Batch Convergence

This module completes the probabilistic convergence analysis of single-sample and mini-batch SADM
(Theorem `` and Corollary ``) for Moharrer, Kamran, Yeh,
and Ioannidis, *Robust Regression via Model Based Methods* (`arXiv:2106.10759v1`), under standard
Lean axioms.

## Main declarations

- `abs_sadmAvgObj_sub_sadmSampleObj_le`, `sadmNoiseBound`, `abs_sadmSampleDelta_le`,
  `sadmSampleDelta_sq_le`, `abs_sadmBatchDelta_le`, `sadmBatchDelta_sq_le`: sample-loss deviation
  and martingale difference noise bounds $\sigma$.
- `sadmSampleDelta_integral_eq_zero`, `sadm_expected_residual_le`,
  `sadm_residual_tail_le_exp_neg_sq_div_four`, `sadmTheoremK1`, `sadm_theorem1_tail_bound`,
  `sadm_theorem1_convergence`: zero-mean martingale step, $O(\log T / T)$ expected residual,
  Chernoff tail bounds, and Theorem 1.
- `sadmBatch_expected_residual_le`, `sadmBatch_theorem1_convergence`: mini-batch counterparts.
- `sadm_exists_iters_tol_prob`, `sadm_theorem1_nonvacuous`: MBO accuracy linkage (`main.tex`,
  line 589) and joint non-vacuity witness.

## Source correspondence & formalization notes

- Theorem 1 (``): `main.tex`, lines 573--589; `suppl.tex`, lines 96--189.
- Mini-batch SADM (``): `suppl.tex`, lines 245--261.
- Repaired `` restores $\sigma$ inside $M\sigma/\sqrt{T}$; repaired
  `` uses sum constant $k_1$ and $k_2 = \sigma$.
-/

public section

namespace Papers.arxiv_2106_10759

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### Difference and Variance Bounds (`suppl.tex`, lines 114--143) -/

private theorem linearizedSampleLoss_le_bound {p MF MD : ℝ} {d m N : ℕ}
    (hp : 1 ≤ p) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θ : EuclideanSpace ℝ (Fin d)} (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθ : θ ∈ C) (hF : ∀ r : Fin N, |F θk x r| ≤ MF)
    (hJac : ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F x θk r j| ≤ MD) :
    linearizedSampleLoss p F θk x θ ≤
      (N : ℝ) ^ (1 / p) * MF + (N : ℝ) ^ (1 / p) * Real.sqrt d * MD * Metric.diam C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [linearizedSampleLoss_apply]
  have hadd := lpNorm_add_le hp (F θk x) (fderiv ℝ (fun θ' ↦ F θ' x) θk (θ - θk))
  have h1 : lpNorm p (F θk x) ≤ (N : ℝ) ^ (1 / p) * MF := lpNorm_le_rpow_card_mul hp0 hMF hF
  have hrow : ∀ r : Fin N,
      |(fderiv ℝ (fun θ' ↦ F θ' x) θk (θ - θk)) r| ≤ Real.sqrt d * MD * Metric.diam C := by
    intro r; rw [fderiv_apply_eq_sum_jacobianEntry]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j : Fin d ↦ |jacobianEntry F x θk r j|) (fun j : Fin d ↦ |(θ - θk) j|)
    have hsum_abs : |∑ j : Fin d, jacobianEntry F x θk r j * (θ - θk) j| ≤
        ∑ j : Fin d, |jacobianEntry F x θk r j| * |(θ - θk) j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    have hA : Real.sqrt (∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2) ≤ Real.sqrt d * MD := by
      calc Real.sqrt (∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2)
          ≤ Real.sqrt (∑ _j : Fin d, MD ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ sq_le_sq'
              (by linarith [abs_nonneg (jacobianEntry F x θk r j), hJac r j]) (hJac r j))
        _ = Real.sqrt ((d : ℝ) * MD ^ 2) := by simp
        _ = Real.sqrt d * MD := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hMD]
    have hB : Real.sqrt (∑ j : Fin d, |(θ - θk) j| ^ 2) = ‖θ - θk‖ := by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
    have hdiam : ‖θ - θk‖ ≤ Metric.diam C := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hC_bdd hθ hθk
    calc |∑ j : Fin d, jacobianEntry F x θk r j * (θ - θk) j|
        ≤ Real.sqrt (∑ j : Fin d, |jacobianEntry F x θk r j| ^ 2) *
            Real.sqrt (∑ j : Fin d, |(θ - θk) j| ^ 2) := hsum_abs.trans hcs
      _ ≤ (Real.sqrt d * MD) * Metric.diam C := by
          rw [hB]; exact mul_le_mul hA hdiam (norm_nonneg _) (by positivity)
      _ = Real.sqrt d * MD * Metric.diam C := by ring
  have h2 : lpNorm p (fderiv ℝ (fun θ' ↦ F θ' x) θk (θ - θk)) ≤
      (N : ℝ) ^ (1 / p) * (Real.sqrt d * MD * Metric.diam C) :=
    lpNorm_le_rpow_card_mul hp0 (by have := Metric.diam_nonneg (s := C); positivity) hrow
  linarith

/-- Sample-loss deviation bound $|F^{(k)}(\theta) - F^{(k)}(\theta; x_i)| \le
N^{1/p} M_F + N^{1/p}\sqrt{d}\,M_D D_{\mathcal{C}}$ (``). -/
theorem abs_sadmAvgObj_sub_sadmSampleObj_le {p h MF MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θ : EuclideanSpace ℝ (Fin d)} (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθ : θ ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (i : Fin n) :
    |sadmAvgObj p h F x θk θ - sadmSampleObj p h F θk (x i) θ| ≤
      (N : ℝ) ^ (1 / p) * MF + (N : ℝ) ^ (1 / p) * Real.sqrt d * MD * Metric.diam C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  set B : ℝ := (N : ℝ) ^ (1 / p) * MF + (N : ℝ) ^ (1 / p) * Real.sqrt d * MD * Metric.diam C
  have hL_nn : ∀ j : Fin n, 0 ≤ linearizedSampleLoss p F θk (x j) θ := fun j ↦ by
    rw [linearizedSampleLoss_apply]; exact lpNorm_nonneg hp0 _
  have hL_le : ∀ j : Fin n, linearizedSampleLoss p F θk (x j) θ ≤ B := fun j ↦
    linearizedSampleLoss_le_bound hp hMF hMD hC_bdd hθk hθ (hF j) (hJac j)
  have havg_nn : 0 ≤ (1 / (n : ℝ)) * ∑ j : Fin n, linearizedSampleLoss p F θk (x j) θ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hL_nn j)
  have havg_le : (1 / (n : ℝ)) * ∑ j : Fin n, linearizedSampleLoss p F θk (x j) θ ≤ B := by
    calc (1 / (n : ℝ)) * ∑ j : Fin n, linearizedSampleLoss p F θk (x j) θ
        ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hL_le j) (by positivity)
      _ = (1 / (n : ℝ)) * ((n : ℝ) * B) := by simp
      _ = B := by field_simp [hn']
  have hdiff : sadmAvgObj p h F x θk θ - sadmSampleObj p h F θk (x i) θ =
      (1 / (n : ℝ)) * ∑ j : Fin n, linearizedSampleLoss p F θk (x j) θ -
        linearizedSampleLoss p F θk (x i) θ := by
    simp only [sadmAvgObj_apply, sadmSampleObj_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn']; ring
  rw [hdiff]; exact abs_sub_le_iff.mpr ⟨by linarith [hL_nn i], by linarith [hL_le i]⟩

/-- Sub-Gaussian noise parameter
$\sigma = 2(N^{1/p} M_F + N^{1/p}\sqrt{d}\,M_D D_{\mathcal{C}})$ (`suppl.tex`, lines 135--137). -/
noncomputable def sadmNoiseBound (p : ℝ) (N d : ℕ) (MF MD diamC : ℝ) : ℝ :=
  2 * ((N : ℝ) ^ (1 / p) * MF + (N : ℝ) ^ (1 / p) * Real.sqrt d * MD * diamC)

theorem sadmNoiseBound_def (p : ℝ) (N d : ℕ) (MF MD diamC : ℝ) :
    sadmNoiseBound p N d MF MD diamC =
      2 * ((N : ℝ) ^ (1 / p) * MF + (N : ℝ) ^ (1 / p) * Real.sqrt d * MD * diamC) := by rfl

theorem sadmNoiseBound_nonneg {p : ℝ} (N d : ℕ) {MF MD diamC : ℝ}
    (hMF : 0 ≤ MF) (hMD : 0 ≤ MD) (hdiam : 0 ≤ diamC) :
    0 ≤ sadmNoiseBound p N d MF MD diamC := by rw [sadmNoiseBound_def]; positivity

theorem abs_sadmSampleDelta_le {p h MF MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θStar θ : EuclideanSpace ℝ (Fin d)} (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθS : θStar ∈ C) (hθ : θ ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (i : Fin n) :
    |sadmSampleDelta p h F θk θStar θ x i| ≤ sadmNoiseBound p N d MF MD (Metric.diam C) := by
  rw [sadmSampleDelta_def, sadmNoiseBound_def]
  have h1 := abs_sadmAvgObj_sub_sadmSampleObj_le (h := h) hp hMF hMD hC_bdd hθk hθ hF hJac i
  have h2 := abs_sadmAvgObj_sub_sadmSampleObj_le (h := h) hp hMF hMD hC_bdd hθk hθS hF hJac i
  exact (abs_sub _ _).trans (by linarith)

theorem sadmSampleDelta_sq_le {p h MF MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θStar θ : EuclideanSpace ℝ (Fin d)} (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθS : θStar ∈ C) (hθ : θ ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (i : Fin n) :
    (sadmSampleDelta p h F θk θStar θ x i) ^ 2 ≤
      (sadmNoiseBound p N d MF MD (Metric.diam C)) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_sadmSampleDelta_le (h := h) hp hMF hMD hC_bdd hθk hθS hθ hF hJac i) 2

theorem abs_sadmBatchDelta_le {p h MF MD : ℝ} {d m N n J : ℕ}
    (hp : 1 ≤ p) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD) (hJ : 0 < J)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θStar θ : EuclideanSpace ℝ (Fin d)} (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθS : θStar ∈ C) (hθ : θ ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (batch : Fin J → Fin n) :
    |sadmBatchDelta p h F θk θStar θ x batch| ≤
      sadmNoiseBound p N d MF MD (Metric.diam C) := by
  have hJ' : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [sadmBatchDelta_eq_avg hJ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (J : ℝ))]
  calc (1 / (J : ℝ)) * |∑ j : Fin J, sadmSampleDelta p h F θk θStar θ x (batch j)|
      ≤ (1 / (J : ℝ)) * ∑ j : Fin J, |sadmSampleDelta p h F θk θStar θ x (batch j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (J : ℝ)) * ∑ _j : Fin J, sadmNoiseBound p N d MF MD (Metric.diam C) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          abs_sadmSampleDelta_le hp hMF hMD hC_bdd hθk hθS hθ hF hJac (batch j)) (by positivity)
    _ = sadmNoiseBound p N d MF MD (Metric.diam C) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; field_simp [hJ']

theorem sadmBatchDelta_sq_le {p h MF MD : ℝ} {d m N n J : ℕ}
    (hp : 1 ≤ p) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD) (hJ : 0 < J)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {θk θStar θ : EuclideanSpace ℝ (Fin d)} (hC_bdd : Bornology.IsBounded C)
    (hθk : θk ∈ C) (hθS : θStar ∈ C) (hθ : θ ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (batch : Fin J → Fin n) :
    (sadmBatchDelta p h F θk θStar θ x batch) ^ 2 ≤
      (sadmNoiseBound p N d MF MD (Metric.diam C)) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_sadmBatchDelta_le (h := h) hp hMF hMD hJ hC_bdd hθk hθS hθ hF hJac batch) 2

/-! ### Finite-History Decoupling and Martingale Concentration -/

private def prefixMap {Ω α : Type*} (idx : ℕ → Ω → α) (t : ℕ) (ω : Ω) : Fin t → α :=
  fun s ↦ idx s.1 ω

private theorem measurable_prefixMap {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {idx : ℕ → Ω → α} (hmeas : ∀ s, Measurable (idx s)) (t : ℕ) :
    Measurable (prefixMap idx t) := measurable_pi_iff.mpr fun s ↦ hmeas s.1

private theorem integrable_comp_prefixMap {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {idx : ℕ → Ω → α} (hmeas : ∀ s, Measurable (idx s)) (t : ℕ) (f : (Fin t → α) → ℝ) :
    Integrable (fun ω ↦ f (prefixMap idx t ω)) P := by
  let _ : Fintype α := Fintype.ofFinite α
  refine Integrable.of_bound ((measurable_of_countable f).comp
    (measurable_prefixMap hmeas t)).aestronglyMeasurable (∑ q : Fin t → α, |f q|)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun q _ ↦ abs_nonneg (f q)) (Finset.mem_univ (prefixMap idx t ω))

private theorem indepFun_prefixMap {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {idx : ℕ → Ω → α} (hmeas : ∀ s, Measurable (idx s))
    (hindep : iIndepFun idx P) (t : ℕ) : IndepFun (prefixMap idx t) (idx t) P := by
  have hind := indep_iSup_of_disjoint (fun s ↦ (hmeas s).comap_le) hindep
    (by simp [Set.disjoint_singleton_right] : Disjoint ({s : ℕ | s < t}) ({t} : Set ℕ))
  have hm_pre : MeasurableSpace.comap (prefixMap idx t) inferInstance ≤
      ⨆ s ∈ {s : ℕ | s < t}, MeasurableSpace.comap (idx s) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_le fun s ↦ by
      rw [MeasurableSpace.comap_comp]
      exact le_biSup (fun i ↦ MeasurableSpace.comap (idx i) inferInstance) s.2
  exact indep_of_indep_of_le hind hm_pre
    (le_biSup (fun i ↦ MeasurableSpace.comap (idx i) inferInstance) (Set.mem_singleton t))

private theorem integral_comp_prefixMap_idx {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {idx : ℕ → Ω → α}
    (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    (t : ℕ) (f : (Fin t → α) → α → ℝ) :
    ∫ ω, f (prefixMap idx t ω) (idx t ω) ∂P =
      ∫ ω, ((1 / (Fintype.card α : ℝ)) * ∑ a : α, f (prefixMap idx t ω) a) ∂P := by
  classical
  have hind := indepFun_prefixMap hmeas hindep t
  have hdecomp : (fun ω ↦ f (prefixMap idx t ω) (idx t ω)) =
      fun ω ↦ ∑ a : α, (if idx t ω = a then (1 : ℝ) else 0) * f (prefixMap idx t ω) a := by
    ext ω; simp [ite_mul]
  have hint_term : ∀ a : α, Integrable
      (fun ω ↦ (if idx t ω = a then (1 : ℝ) else 0) * f (prefixMap idx t ω) a) P := fun a ↦
    Integrable.bdd_mul (c := (1 : ℝ)) (integrable_comp_prefixMap (P := P) hmeas t (fun p ↦ f p a))
      ((measurable_of_countable fun b : α ↦ if b = a then (1 : ℝ) else 0).comp
        (hmeas t)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          split_ifs <;> norm_num)
  have hterm : ∀ a : α,
      ∫ ω, (if idx t ω = a then (1 : ℝ) else 0) * f (prefixMap idx t ω) a ∂P =
        (1 / (Fintype.card α : ℝ)) * ∫ ω, f (prefixMap idx t ω) a ∂P := fun a ↦ by
    let X : Ω → ℝ := fun ω ↦ if idx t ω = a then (1 : ℝ) else 0
    let Y : Ω → ℝ := fun ω ↦ f (prefixMap idx t ω) a
    have hind_a : IndepFun X Y P := hind.symm.comp
      (measurable_of_countable fun b : α ↦ if b = a then (1 : ℝ) else 0)
      (measurable_of_countable fun p ↦ f p a)
    have hXm : Measurable X :=
      (measurable_of_countable fun b : α ↦ if b = a then (1 : ℝ) else 0).comp (hmeas t)
    have hYm : Measurable Y :=
      (measurable_of_countable fun p ↦ f p a).comp (measurable_prefixMap hmeas t)
    change ∫ ω, (X * Y) ω ∂P = _
    rw [hind_a.integral_mul_eq_mul_integral hXm.aestronglyMeasurable hYm.aestronglyMeasurable]
    have hprob : ∫ ω, X ω ∂P = 1 / (Fintype.card α : ℝ) := by
      have hind_ind : X = Set.indicator (idx t ⁻¹' {a}) 1 := by
        ext ω; simp [X, Set.indicator]
      rw [hind_ind, integral_indicator_one ((hmeas t) (measurableSet_singleton a)),
        measureReal_def, ← Measure.map_apply (hmeas t) (measurableSet_singleton a),
        hunif t, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a)]
      simp [Finset.card_univ]
    rw [hprob]
  rw [hdecomp, integral_finsetSum _ fun a _ ↦ hint_term a]
  simp_rw [hterm, ← Finset.mul_sum, ← integral_finsetSum _ fun a _ ↦
    integrable_comp_prefixMap (P := P) hmeas t (fun p ↦ f p a), ← integral_const_mul]

private theorem martingale_step_integral_eq_zero {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {idx : ℕ → Ω → α}
    (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    (t : ℕ) (step : (Fin t → α) → α → ℝ) (hzero : ∀ q, ∑ a : α, step q a = 0) :
    ∫ ω, step (prefixMap idx t ω) (idx t ω) ∂P = 0 := by
  rw [integral_comp_prefixMap_idx hmeas hindep hunif t step]; simp [hzero]

private def prefixStepSum {α : Type*} (step : (t : ℕ) → (Fin t → α) → α → ℝ) :
    (t : ℕ) → (Fin t → α) → ℝ
  | t, q => ∑ s : Fin t, step s.1 (fun r : Fin s.1 ↦ q ⟨r.1, r.2.trans s.2⟩) (q s)

private theorem prefixStepSum_prefixMap {Ω α : Type*} (idx : ℕ → Ω → α)
    (step : (t : ℕ) → (Fin t → α) → α → ℝ) (t : ℕ) (ω : Ω) :
    prefixStepSum step t (prefixMap idx t ω) =
      ∑ s ∈ Finset.range t, step s (prefixMap idx s ω) (idx s ω) := by
  dsimp [prefixStepSum]; rw [← Fin.sum_univ_eq_sum_range]; rfl

private theorem martingale_mgf_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {idx : ℕ → Ω → α} (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    (step : (t : ℕ) → (Fin t → α) → α → ℝ) (σ : ℝ)
    (hzero : ∀ t q, ∑ a : α, step t q a = 0)
    (hbound : ∀ t q a, |step t q a| ≤ σ) (α_mgf : ℝ) (T : ℕ) :
    Integrable
        (fun ω ↦ Real.exp (α_mgf * ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω)))
        P ∧
      ∫ ω, Real.exp (α_mgf * ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω)) ∂P ≤
        Real.exp ((T : ℝ) * α_mgf ^ 2 * σ ^ 2) := by
  have hint : ∀ k : ℕ, Integrable (fun ω ↦ Real.exp
      (α_mgf * ∑ s ∈ Finset.range k, step s (prefixMap idx s ω) (idx s ω))) P := fun k ↦ by
    have heq : (fun ω ↦ Real.exp
          (α_mgf * ∑ s ∈ Finset.range k, step s (prefixMap idx s ω) (idx s ω))) =
        fun ω ↦ Real.exp (α_mgf * prefixStepSum step k (prefixMap idx k ω)) := by
      ext ω; rw [prefixStepSum_prefixMap]
    rw [heq]
    exact integrable_comp_prefixMap (P := P) hmeas k
      (fun q ↦ Real.exp (α_mgf * prefixStepSum step k q))
  refine ⟨hint T, ?_⟩
  induction T with
  | zero => simp
  | succ t ih =>
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsplit : (fun ω ↦ Real.exp
          (α_mgf * ∑ s ∈ Finset.range (t + 1), step s (prefixMap idx s ω) (idx s ω))) =
        fun ω ↦ Real.exp (α_mgf * prefixStepSum step t (prefixMap idx t ω)) *
          Real.exp (α_mgf * step t (prefixMap idx t ω) (idx t ω)) := by
      ext ω; rw [Finset.sum_range_succ, mul_add, Real.exp_add, prefixStepSum_prefixMap]
    rw [hsplit, integral_comp_prefixMap_idx hmeas hindep hunif t
      (fun q a ↦ Real.exp (α_mgf * prefixStepSum step t q) * Real.exp (α_mgf * step t q a))]
    have hpt : ∀ ω : Ω, (1 / (Fintype.card α : ℝ)) * ∑ a : α,
          Real.exp (α_mgf * prefixStepSum step t (prefixMap idx t ω)) *
            Real.exp (α_mgf * step t (prefixMap idx t ω) a) ≤
        Real.exp (α_mgf ^ 2 * σ ^ 2) *
          Real.exp (α_mgf * prefixStepSum step t (prefixMap idx t ω)) := fun ω ↦ by
      set q := prefixMap idx t ω
      have hsum_exp : ∑ a : α, Real.exp (α_mgf * step t q a) ≤
          (Fintype.card α : ℝ) * Real.exp (α_mgf ^ 2 * σ ^ 2) := by
        calc ∑ a : α, Real.exp (α_mgf * step t q a)
            ≤ ∑ a : α, (α_mgf * step t q a + Real.exp ((α_mgf * step t q a) ^ 2)) :=
              Finset.sum_le_sum fun a _ ↦ exp_le_add_exp_sq _
          _ = ∑ a : α, Real.exp ((α_mgf * step t q a) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero t q, mul_zero, zero_add]
          _ ≤ ∑ _a : α, Real.exp (α_mgf ^ 2 * σ ^ 2) := Finset.sum_le_sum fun a _ ↦
              Real.exp_le_exp.mpr (by
                have hsq : (step t q a) ^ 2 ≤ σ ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound t q a) 2
                nlinarith [sq_nonneg α_mgf])
          _ = (Fintype.card α : ℝ) * Real.exp (α_mgf ^ 2 * σ ^ 2) := by simp
      rw [← Finset.mul_sum]
      have hmul := mul_le_mul_of_nonneg_left hsum_exp (mul_nonneg (by positivity :
        (0 : ℝ) ≤ 1 / (Fintype.card α : ℝ)) (Real.exp_pos (α_mgf * prefixStepSum step t q)).le)
      have hid : (1 / (Fintype.card α : ℝ)) * (Real.exp (α_mgf * prefixStepSum step t q) *
            ((Fintype.card α : ℝ) * Real.exp (α_mgf ^ 2 * σ ^ 2))) =
          Real.exp (α_mgf ^ 2 * σ ^ 2) * Real.exp (α_mgf * prefixStepSum step t q) := by
        field_simp [hcard]
      linarith
    have hint_lhs := integrable_comp_prefixMap (P := P) hmeas t
      (fun q ↦ (1 / (Fintype.card α : ℝ)) *
        ∑ a : α, Real.exp (α_mgf * prefixStepSum step t q) * Real.exp (α_mgf * step t q a))
    have hint_rhs := (integrable_comp_prefixMap (P := P) hmeas t
      (fun q ↦ Real.exp (α_mgf * prefixStepSum step t q))).const_mul (Real.exp (α_mgf ^ 2 * σ ^ 2))
    have heq_ih : ∫ ω, Real.exp (α_mgf * prefixStepSum step t (prefixMap idx t ω)) ∂P =
        ∫ ω, Real.exp (α_mgf * ∑ s ∈ Finset.range t, step s (prefixMap idx s ω) (idx s ω))
          ∂P := by congr 1; ext ω; rw [prefixStepSum_prefixMap]
    calc ∫ ω, (1 / (Fintype.card α : ℝ)) * ∑ a : α,
            Real.exp (α_mgf * prefixStepSum step t (prefixMap idx t ω)) *
              Real.exp (α_mgf * step t (prefixMap idx t ω) a) ∂P
        ≤ ∫ ω, Real.exp (α_mgf ^ 2 * σ ^ 2) *
            Real.exp (α_mgf * prefixStepSum step t (prefixMap idx t ω)) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
      _ = Real.exp (α_mgf ^ 2 * σ ^ 2) *
            ∫ ω, Real.exp (α_mgf * ∑ s ∈ Finset.range t, step s (prefixMap idx s ω) (idx s ω))
              ∂P := by rw [integral_const_mul, heq_ih]
      _ ≤ Real.exp (α_mgf ^ 2 * σ ^ 2) * Real.exp ((t : ℝ) * α_mgf ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (((t + 1 : ℕ) : ℝ) * α_mgf ^ 2 * σ ^ 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem martingale_sum_tail_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {idx : ℕ → Ω → α} (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    (step : (t : ℕ) → (Fin t → α) → α → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hzero : ∀ t q, ∑ a : α, step t q a = 0)
    (hbound : ∀ t q a, |step t q a| ≤ σ) {T : ℕ} (hT : 1 ≤ T) {M : ℝ} (hM : 0 < M) :
    P.real {ω | M * σ * Real.sqrt T ≤ ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω)} ≤
      Real.exp (-(M ^ 2) / 4) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  let α_mgf : ℝ := M / (2 * σ * Real.sqrt T)
  obtain ⟨hint, hmgf⟩ := martingale_mgf_le hmeas hindep hunif step σ hzero hbound α_mgf T
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (M * σ * Real.sqrt T) (by positivity) hint
  have hexp_eq : -α_mgf * (M * σ * Real.sqrt T) + (T : ℝ) * α_mgf ^ 2 * σ ^ 2 = -(M ^ 2) / 4 := by
    have hsq : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
    dsimp [α_mgf]; field_simp [hσ.ne', hsqT.ne']; rw [hsq]; ring
  calc P.real {ω | M * σ * Real.sqrt T ≤
          ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω)}
      ≤ Real.exp (-α_mgf * (M * σ * Real.sqrt T)) *
          mgf (fun ω ↦ ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω)) P α_mgf :=
        hchernoff
    _ ≤ Real.exp (-α_mgf * (M * σ * Real.sqrt T)) * Real.exp ((T : ℝ) * α_mgf ^ 2 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left (by simpa [mgf] using hmgf) (Real.exp_pos _).le
    _ = Real.exp (-(M ^ 2) / 4) := by rw [← Real.exp_add, hexp_eq]

private theorem expected_residual_le_of_martingale {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {idx : ℕ → Ω → α}
    (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    {T : ℕ} (detB : ℝ) (R : Ω → ℝ) (R_pre : (Fin T → α) → ℝ)
    (hR_pre : ∀ ω, R ω = R_pre (prefixMap idx T ω)) (step : (t : ℕ) → (Fin t → α) → α → ℝ)
    (hzero : ∀ t q, ∑ a : α, step t q a = 0)
    (hpath : ∀ ω, R ω ≤ detB + (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, step t (prefixMap idx t ω) (idx t ω)) :
    ∫ ω, R ω ∂P ≤ detB := by
  have hres_int : Integrable R P := by
    have heq : R = fun ω ↦ R_pre (prefixMap idx T ω) := funext hR_pre
    rw [heq]; exact integrable_comp_prefixMap (P := P) hmeas T R_pre
  have hstep_int : ∀ t : ℕ, Integrable (fun ω ↦ step t (prefixMap idx t ω) (idx t ω)) P :=
    fun t ↦ integrable_comp_prefixMap (P := P) hmeas (t + 1) fun q ↦
      step t (fun r : Fin t ↦ q ⟨r.1, Nat.lt_succ_of_lt r.2⟩) (q ⟨t, Nat.lt_succ_self t⟩)
  have hrhs_int : Integrable (fun ω ↦ detB + (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, step t (prefixMap idx t ω) (idx t ω)) P :=
    (integrable_const detB).add ((integrable_finsetSum _ fun t _ ↦ hstep_int t).const_mul _)
  have hmono := integral_mono hres_int hrhs_int hpath
  rw [integral_add (integrable_const detB)
      ((integrable_finsetSum _ fun t _ ↦ hstep_int t).const_mul _),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
    integral_finsetSum _ fun t _ ↦ hstep_int t] at hmono
  have hsum0 : ∑ t ∈ Finset.range T, ∫ ω, step t (prefixMap idx t ω) (idx t ω) ∂P = 0 :=
    Finset.sum_eq_zero fun t _ ↦
      martingale_step_integral_eq_zero hmeas hindep hunif t (step t) (hzero t)
  rw [hsum0, mul_zero, add_zero] at hmono; exact hmono

private theorem residual_tail_le_of_martingale {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {idx : ℕ → Ω → α}
    (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    {T : ℕ} (hT : 1 ≤ T) {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) (detB : ℝ) (R : Ω → ℝ)
    (step : (t : ℕ) → (Fin t → α) → α → ℝ) (hzero : ∀ t q, ∑ a : α, step t q a = 0)
    (hbound : ∀ t q a, |step t q a| ≤ σ)
    (hpath : ∀ ω, R ω ≤ detB + (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, step t (prefixMap idx t ω) (idx t ω)) :
    P.real {ω | detB + M * σ / Real.sqrt T ≤ R ω} ≤ Real.exp (-(M ^ 2) / 4) := by
  have hsub : {ω | detB + M * σ / Real.sqrt T ≤ R ω} ⊆
      {ω | M * σ * Real.sqrt T ≤ ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω)} := by
    intro ω hω
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    have havg : M * σ / Real.sqrt T ≤ (1 / (T : ℝ)) *
        ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω) := by
      change detB + M * σ / Real.sqrt T ≤ R ω at hω; linarith [hpath ω]
    have hmul := mul_le_mul_of_nonneg_left havg hTpos.le
    have hid1 : (T : ℝ) * (M * σ / Real.sqrt T) = M * σ * Real.sqrt T := by
      calc (T : ℝ) * (M * σ / Real.sqrt T)
          = (Real.sqrt T * Real.sqrt T) * (M * σ / Real.sqrt T) := by
            rw [Real.mul_self_sqrt hTpos.le]
        _ = M * σ * Real.sqrt T := by field_simp [hsqT.ne']
    have hid2 : (T : ℝ) * ((1 / (T : ℝ)) * ∑ s ∈ Finset.range T,
        step s (prefixMap idx s ω) (idx s ω)) =
        ∑ s ∈ Finset.range T, step s (prefixMap idx s ω) (idx s ω) := by
      field_simp [hTpos.ne']
    change M * σ * Real.sqrt T ≤ _; linarith
  exact (measureReal_mono hsub).trans
    (martingale_sum_tail_le hmeas hindep hunif step σ hσ hzero hbound hT hM)

/-! ### Generic OADM History Congruences and Single-Sample SADM (`trm:oadm`) -/

private noncomputable def padSeq {α : Type*} (a₀ : α) (t : ℕ) (q : Fin t → α) (s : ℕ) : α :=
  if hs : s < t then q ⟨s, hs⟩ else a₀

private theorem padSeq_prefixMap {Ω α : Type*} (a₀ : α) (idx : ℕ → Ω → α) (t : ℕ) (ω : Ω)
    {s : ℕ} (hs : s < t) : padSeq a₀ t (prefixMap idx t ω) s = idx s ω := by
  simp [padSeq, prefixMap, hs]

private theorem oadmAvgTheta_congr {d : ℕ} (h β : ℝ)
    (ft₁ ft₂ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (T : ℕ) (hft : ∀ s < T, ft₁ s = ft₂ s) :
    oadmAvgTheta1 h β ft₁ g C T = oadmAvgTheta1 h β ft₂ g C T ∧
      oadmAvgTheta2 h β ft₁ g C T = oadmAvgTheta2 h β ft₂ g C T := by
  rw [oadmAvgTheta1_def, oadmAvgTheta1_def, oadmAvgTheta2_def, oadmAvgTheta2_def]
  refine ⟨congrArg ((1 / (T : ℝ)) • ·) (Finset.sum_congr rfl fun t ht ↦
      oadmTheta1_congr h β ft₁ ft₂ g C t fun s hs ↦ hft s (hs.trans (Finset.mem_range.mp ht))),
    congrArg ((1 / (T : ℝ)) • ·) (Finset.sum_congr rfl fun t ht ↦ by
      rw [oadmTheta2_def, oadmTheta2_def]
      exact congrArg (fun p ↦ p.2.1) (oadmIterates_congr h β ft₁ ft₂ g C (t + 1) fun s hs ↦
        hft s (Nat.lt_of_lt_of_le hs (Nat.succ_le_of_lt (Finset.mem_range.mp ht)))))⟩

private theorem oadm_expected_residual_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {idx : ℕ → Ω → α}
    (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    {p h β : ℝ} {d m N n T : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (θk θStar : EuclideanSpace ℝ (Fin d)) (detB : ℝ)
    (sampleObj : α → EuclideanSpace ℝ (Fin d) → ℝ)
    (delta : EuclideanSpace ℝ (Fin d) → α → ℝ) (hzero : ∀ θ, ∑ a : α, delta θ a = 0)
    (hpath : ∀ ω, sadmResidual p h F x g θk θStar
        (oadmAvgTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C T)
        (oadmAvgTheta2 h β (fun s ↦ sampleObj (idx s ω)) g C T) ≤
      detB + (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        delta (oadmTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C t) (idx t ω)) :
    ∫ ω, sadmResidual p h F x g θk θStar
        (oadmAvgTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C T)
        (oadmAvgTheta2 h β (fun s ↦ sampleObj (idx s ω)) g C T) ∂P ≤ detB := by
  let a₀ : α := Classical.arbitrary α
  let step : (t : ℕ) → (Fin t → α) → α → ℝ := fun t q a ↦
    delta (oadmTheta1 h β (fun s ↦ sampleObj (padSeq a₀ t q s)) g C t) a
  refine expected_residual_le_of_martingale hmeas hindep hunif detB _
    (fun q ↦ sadmResidual p h F x g θk θStar
      (oadmAvgTheta1 h β (fun s ↦ sampleObj (padSeq a₀ T q s)) g C T)
      (oadmAvgTheta2 h β (fun s ↦ sampleObj (padSeq a₀ T q s)) g C T)) (fun ω ↦ ?_) step
    (fun t q ↦ hzero _) (fun ω ↦ ?_)
  · have hc := oadmAvgTheta_congr h β (fun s ↦ sampleObj (idx s ω))
      (fun s ↦ sampleObj (padSeq a₀ T (prefixMap idx T ω) s)) g C T
      fun s hs ↦ by rw [padSeq_prefixMap a₀ idx T ω hs]
    rw [hc.1, hc.2]
  · have hsum : ∑ t ∈ Finset.range T, step t (prefixMap idx t ω) (idx t ω) =
        ∑ t ∈ Finset.range T,
          delta (oadmTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C t) (idx t ω) :=
      Finset.sum_congr rfl fun t _ ↦ by
        have hθ := oadmTheta1_congr h β (fun s ↦ sampleObj (padSeq a₀ t (prefixMap idx t ω) s))
          (fun s ↦ sampleObj (idx s ω)) g C t fun r hr ↦ by rw [padSeq_prefixMap a₀ idx t ω hr]
        dsimp [step]; rw [hθ]
    rw [hsum]; exact hpath ω

private theorem oadm_residual_tail_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {idx : ℕ → Ω → α} (hmeas : ∀ s, Measurable (idx s)) (hindep : iIndepFun idx P)
    (hunif : ∀ s, P.map (idx s) = Measure.uniformOfFinset Finset.univ)
    {p h β : ℝ} {d m N n T : ℕ} (hT : 1 ≤ T) {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (θk θStar : EuclideanSpace ℝ (Fin d)) (detB : ℝ)
    (sampleObj : α → EuclideanSpace ℝ (Fin d) → ℝ)
    (delta : EuclideanSpace ℝ (Fin d) → α → ℝ) (hzero : ∀ θ, ∑ a : α, delta θ a = 0)
    (hmem : ∀ f : ℕ → α, ∀ t, oadmTheta1 h β (fun s ↦ sampleObj (f s)) g C t ∈ C)
    (hbound : ∀ θ ∈ C, ∀ a, |delta θ a| ≤ σ)
    (hpath : ∀ ω, sadmResidual p h F x g θk θStar
        (oadmAvgTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C T)
        (oadmAvgTheta2 h β (fun s ↦ sampleObj (idx s ω)) g C T) ≤
      detB + (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        delta (oadmTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C t) (idx t ω)) :
    P.real {ω | detB + M * σ / Real.sqrt T ≤ sadmResidual p h F x g θk θStar
        (oadmAvgTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C T)
        (oadmAvgTheta2 h β (fun s ↦ sampleObj (idx s ω)) g C T)} ≤
      Real.exp (-(M ^ 2) / 4) := by
  let a₀ : α := Classical.arbitrary α
  let step : (t : ℕ) → (Fin t → α) → α → ℝ := fun t q a ↦
    delta (oadmTheta1 h β (fun s ↦ sampleObj (padSeq a₀ t q s)) g C t) a
  refine residual_tail_le_of_martingale hmeas hindep hunif hT hM hσ detB _ step
    (fun t q ↦ hzero _) (fun t q a ↦ hbound _ (hmem _ t) a) (fun ω ↦ ?_)
  have hsum : ∑ t ∈ Finset.range T, step t (prefixMap idx t ω) (idx t ω) =
      ∑ t ∈ Finset.range T,
        delta (oadmTheta1 h β (fun s ↦ sampleObj (idx s ω)) g C t) (idx t ω) :=
    Finset.sum_congr rfl fun t _ ↦ by
      have hθ := oadmTheta1_congr h β (fun s ↦ sampleObj (padSeq a₀ t (prefixMap idx t ω) s))
        (fun s ↦ sampleObj (idx s ω)) g C t fun r hr ↦ by rw [padSeq_prefixMap a₀ idx t ω hr]
      dsimp [step]; rw [hθ]
  rw [hsum]; exact hpath ω

private theorem sum_sadmSampleDelta_eq_zero {p h : ℝ} {d m N n : ℕ} (hn : 0 < n)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar θ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, sadmSampleDelta p h F θk θStar θ x i = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have havg : ∀ z : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin n, sadmSampleObj p h F θk (x i) z = (n : ℝ) * sadmAvgObj p h F x θk z :=
    fun z ↦ by rw [sadmAvgObj_apply]; field_simp [hn']
  simp only [sadmSampleDelta_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, havg]; ring

/-- Zero-mean martingale difference property $\mathbb{E}[\delta_t] = 0$
(`suppl.tex`, lines 96--104). -/
theorem sadmSampleDelta_integral_eq_zero {p h β : ℝ} {d m N n : ℕ} (hn : 0 < n)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sampleIdx : ℕ → Ω → Fin n) (hmeas : ∀ s, Measurable (sampleIdx s))
    (hindep : iIndepFun sampleIdx P)
    (hunif : ∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ) (t : ℕ) :
    ∫ ω, sadmSampleDelta p h F θk θStar
        (sadmTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) t) x (sampleIdx t ω) ∂P = 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let a₀ : Fin n := ⟨0, hn⟩
  let step : (Fin t → Fin n) → Fin n → ℝ := fun q i ↦
    sadmSampleDelta p h F θk θStar (sadmTheta1 p h β F θk x g C (padSeq a₀ t q) t) x i
  have heq : (fun ω ↦ sadmSampleDelta p h F θk θStar
        (sadmTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) t) x (sampleIdx t ω)) =
      fun ω ↦ step (prefixMap sampleIdx t ω) (sampleIdx t ω) := by
    ext ω
    have hθ := sadmTheta1_congr p h β F θk x g C _ _ t fun s hs ↦
      (padSeq_prefixMap a₀ sampleIdx t ω hs).symm
    dsimp [step]; rw [hθ]
  rw [heq]
  exact martingale_step_integral_eq_zero hmeas hindep hunif t step fun q ↦
    sum_sadmSampleDelta_eq_zero hn F θk θStar _ x

/-- Expected residual bound $\mathbb{E}[R^T] = O(\log T / T)$ for single-sample SADM
(`suppl.tex`, lines 105--110). -/
theorem sadm_expected_residual_le {p h β MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMD : 0 ≤ MD) (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sampleIdx : ℕ → Ω → Fin n) (hmeas : ∀ s, Measurable (sampleIdx s))
    (hindep : iIndepFun sampleIdx P)
    (hunif : ∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ) :
    ∫ ω, sadmResidual p h F x g θk θStar
        (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
        (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T) ∂P ≤
      ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
          Real.log ((T : ℝ) + 1) +
        ((β + h) / (2 * T)) * (Metric.diam C) ^ 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [sadmAvgTheta1_eq_oadmAvgTheta1, sadmAvgTheta2_eq_oadmAvgTheta2,
    ← sadmTheta1_eq_oadmTheta1] using
    oadm_expected_residual_le hmeas hindep hunif F x g C θk θStar _
      (fun i ↦ sadmSampleObj p h F θk (x i)) (fun θ i ↦ sadmSampleDelta p h F θk θStar θ x i)
      (fun θ ↦ sum_sadmSampleDelta_eq_zero hn F θk θStar θ x) fun ω ↦ by
        simpa only [← sadmAvgTheta1_eq_oadmAvgTheta1, ← sadmAvgTheta2_eq_oadmAvgTheta2,
          ← sadmTheta1_eq_oadmTheta1] using
          sadm_residual_le_obj_bound_add_martingale hp hh hβ hMD hT hC_conv hC_closed hC_bdd h0
            hθk hθS hJac hg_cont hg_sc hg0 hg_nonneg (fun s ↦ sampleIdx s ω)

/-- Repaired exponential tail bound (``, `suppl.tex`, lines 178--182). -/
theorem sadm_residual_tail_le_exp_neg_sq_div_four {p h β MF MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD) (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) {M : ℝ} (hM : 0 < M)
    (hσ : 0 < sadmNoiseBound p N d MF MD (Metric.diam C))
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sampleIdx : ℕ → Ω → Fin n) (hmeas : ∀ s, Measurable (sampleIdx s))
    (hindep : iIndepFun sampleIdx P)
    (hunif : ∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ) :
    P.real {ω |
        ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
            Real.log ((T : ℝ) + 1) +
          ((β + h) / (2 * T)) * (Metric.diam C) ^ 2 +
          M * sadmNoiseBound p N d MF MD (Metric.diam C) / Real.sqrt T ≤
        sadmResidual p h F x g θk θStar
          (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
          (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)} ≤
      Real.exp (-(M ^ 2) / 4) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [sadmAvgTheta1_eq_oadmAvgTheta1, sadmAvgTheta2_eq_oadmAvgTheta2] using
    oadm_residual_tail_le hmeas hindep hunif hT hM hσ F x g C θk θStar _
      (fun i ↦ sadmSampleObj p h F θk (x i)) (fun θ i ↦ sadmSampleDelta p h F θk θStar θ x i)
      (fun θ ↦ sum_sadmSampleDelta_eq_zero hn F θk θStar θ x)
      (fun f t ↦ by
        rw [← sadmTheta1_eq_oadmTheta1]
        exact sadmTheta1_mem hp hh hβ F θk x g hC_conv hC_closed h0 f t)
      (fun θ hθ i ↦ abs_sadmSampleDelta_le hp hMF hMD hC_bdd hθk hθS hθ hF hJac i)
      fun ω ↦ by
        simpa only [← sadmAvgTheta1_eq_oadmAvgTheta1, ← sadmAvgTheta2_eq_oadmAvgTheta2,
          ← sadmTheta1_eq_oadmTheta1] using
          sadm_residual_le_obj_bound_add_martingale hp hh hβ hMD hT hC_conv hC_closed hC_bdd h0
            hθk hθS hJac hg_cont hg_sc hg0 hg_nonneg (fun s ↦ sampleIdx s ω)

/-- Repaired leading constant $k_1$ for Theorem 1 (``,
`main.tex`, line 580; `suppl.tex`, line 186). -/
noncomputable def sadmTheoremK1 (p h β : ℝ) (N d : ℕ) (MD diamC : ℝ) : ℝ :=
  ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * diamC) ^ 2 * Real.log 3 / (2 * h * Real.log 2) +
    ((β + h) / 2) * diamC ^ 2

theorem sadmTheoremK1_def (p h β : ℝ) (N d : ℕ) (MD diamC : ℝ) :
    sadmTheoremK1 p h β N d MD diamC =
      ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * diamC) ^ 2 * Real.log 3 / (2 * h * Real.log 2) +
        ((β + h) / 2) * diamC ^ 2 := by rfl

theorem sadmTheoremK1_nonneg {p h β : ℝ} (hh : 0 < h) (hβ : 0 < β) (N d : ℕ)
    (MD diamC : ℝ) :
    0 ≤ sadmTheoremK1 p h β N d MD diamC := by
  rw [sadmTheoremK1_def]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

private theorem det_bound_le_k1_log_div {p h β : ℝ} {d N T : ℕ}
    (hh : 0 < h) (hβ : 0 < β) (MD : ℝ) {diamC : ℝ} (hT : 3 ≤ T) :
    ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * diamC) ^ 2 / (2 * h * T) *
        Real.log ((T : ℝ) + 1) + ((β + h) / (2 * T)) * diamC ^ 2 ≤
      sadmTheoremK1 p h β N d MD diamC * (Real.log (T : ℝ) / (T : ℝ)) := by
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ T)
  have hTpos : (0 : ℝ) < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : 1 ≤ Real.log (T : ℝ) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          linarith [Real.exp_one_lt_three]))
  have hlog_add : Real.log ((T : ℝ) + 1) ≤ (Real.log 3 / Real.log 2) * Real.log (T : ℝ) := by
    have hlog_le : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log (by norm_num) hT2
    have hadd1 : Real.log (1 + 1 / (T : ℝ)) ≤ Real.log 3 - Real.log 2 :=
      (Real.log_le_log (by positivity) (by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hT2])).trans_eq
        (Real.log_div (by norm_num) (by norm_num))
    rw [show (T : ℝ) + 1 = (T : ℝ) * (1 + 1 / (T : ℝ)) by field_simp [hTpos.ne'],
      Real.log_mul hTpos.ne' (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3)))
    have hstep : Real.log 3 - Real.log 2 ≤ (Real.log 3 / Real.log 2 - 1) * Real.log T := by
      rw [show (Real.log 3 / Real.log 2 - 1) * Real.log T =
          ((Real.log 3 - Real.log 2) * Real.log T) / Real.log 2 by field_simp [hlog2.ne'],
        le_div_iff₀ hlog2]; linarith
    linarith
  have h1 :
      ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * diamC) ^ 2 / (2 * h * T) *
          Real.log ((T : ℝ) + 1) ≤
        ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * diamC) ^ 2 * Real.log 3 / (2 * h * Real.log 2) *
          (Real.log (T : ℝ) / (T : ℝ)) :=
    (mul_le_mul_of_nonneg_left hlog_add (by positivity)).trans_eq
      (by field_simp [hh.ne', hTpos.ne', hlog2.ne'])
  have h2 : ((β + h) / (2 * T)) * diamC ^ 2 ≤
      (((β + h) / 2) * diamC ^ 2) * (Real.log (T : ℝ) / (T : ℝ)) := by
    calc ((β + h) / (2 * T)) * diamC ^ 2
        = (((β + h) / 2) * diamC ^ 2) * (1 / (T : ℝ)) := by ring
      _ ≤ (((β + h) / 2) * diamC ^ 2) * (Real.log (T : ℝ) / (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog1 hTpos.le) (by positivity)
  rw [sadmTheoremK1_def, add_mul]; linarith

private theorem tail_k1_of_tail4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p h β MD diamC : ℝ} {d N T : ℕ} (hh : 0 < h) (hβ : 0 < β)
    (hT : 3 ≤ T) {M σ : ℝ} (R : Ω → ℝ)
    (htail4 : P.real {ω | ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * diamC) ^ 2 / (2 * h * T) *
        Real.log ((T : ℝ) + 1) + ((β + h) / (2 * T)) * diamC ^ 2 + M * σ / Real.sqrt T ≤ R ω} ≤
      Real.exp (-(M ^ 2) / 4)) :
    P.real {ω | sadmTheoremK1 p h β N d MD diamC * (Real.log (T : ℝ) / (T : ℝ)) +
        σ * (M / Real.sqrt T) ≤ R ω} ≤ Real.exp (-(M ^ 2) / 16) := by
  have hdet := det_bound_le_k1_log_div (p := p) (d := d) (N := N) hh hβ MD (diamC := diamC) hT
  have hsub :
      {ω | sadmTheoremK1 p h β N d MD diamC * (Real.log (T : ℝ) / (T : ℝ)) +
          σ * (M / Real.sqrt T) ≤ R ω} ⊆
        {ω | ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * diamC) ^ 2 / (2 * h * T) *
              Real.log ((T : ℝ) + 1) + ((β + h) / (2 * T)) * diamC ^ 2 +
              M * σ / Real.sqrt T ≤ R ω} := fun ω hω ↦ by
    change _ ≤ _ at hω ⊢
    have hid : σ * (M / Real.sqrt T) = M * σ / Real.sqrt T := by ring
    linarith [hdet, hid]
  exact (measureReal_mono hsub).trans
    (htail4.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg M])))

/-- Theorem 1 exponential tail bound (``, `main.tex`, line 580) with
constants `k₁ = sadmTheoremK1 ...` and `k₂ = sadmNoiseBound ...` for $T \ge 3$ and $M > 0$. -/
theorem sadm_theorem1_tail_bound {p h β MF MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD) (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 3 ≤ T) {M : ℝ} (hM : 0 < M)
    (hσ : 0 < sadmNoiseBound p N d MF MD (Metric.diam C))
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sampleIdx : ℕ → Ω → Fin n) (hmeas : ∀ s, Measurable (sampleIdx s))
    (hindep : iIndepFun sampleIdx P)
    (hunif : ∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ) :
    P.real {ω |
        sadmTheoremK1 p h β N d MD (Metric.diam C) * (Real.log (T : ℝ) / (T : ℝ)) +
          sadmNoiseBound p N d MF MD (Metric.diam C) * (M / Real.sqrt T) ≤
        sadmResidual p h F x g θk θStar
          (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
          (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)} ≤
      Real.exp (-(M ^ 2) / 16) :=
  tail_k1_of_tail4 hh hβ hT _ (sadm_residual_tail_le_exp_neg_sq_div_four hp hh hβ hMF hMD hn
    (by omega : 1 ≤ T) hM hσ hC_conv hC_closed hC_bdd h0 hθk hθS hF hJac hg_cont hg_sc hg0
    hg_nonneg sampleIdx hmeas hindep hunif)

/-- Theorem 1 (``, `main.tex`, lines 573--584): deterministic $O(\log T / T)$
feasibility (``), $O(\log T / T)$ expected residual (``),
and exponential tail bound (``) for single-sample SADM. -/
theorem sadm_theorem1_convergence {p h β MF MD LG : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD) (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)}
    (hσ : 0 < sadmNoiseBound p N d MF MD (Metric.diam C))
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ LG * ‖θ₁ - θ₂‖)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sampleIdx : ℕ → Ω → Fin n) (hmeas : ∀ s, Measurable (sampleIdx s))
    (hindep : iIndepFun sampleIdx P)
    (hunif : ∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ) :
    (∀ {T : ℕ}, 1 ≤ T → ∀ ω : Ω,
        ‖sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T -
            sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T‖ ^ 2 ≤
          (2 / (T : ℝ)) *
            ((2 / β) * (Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C + LG) *
                Metric.diam C * (1 + Real.log (T : ℝ)) +
              (1 + h / β) * (Metric.diam C) ^ 2)) ∧
      (∀ {T : ℕ}, 1 ≤ T →
        ∫ ω, sadmResidual p h F x g θk θStar
            (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
            (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T) ∂P ≤
          ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
              Real.log ((T : ℝ) + 1) +
            ((β + h) / (2 * T)) * (Metric.diam C) ^ 2) ∧
      (∀ {T : ℕ} {M : ℝ}, 3 ≤ T → 0 < M →
        P.real {ω |
            sadmTheoremK1 p h β N d MD (Metric.diam C) * (Real.log (T : ℝ) / (T : ℝ)) +
              sadmNoiseBound p N d MF MD (Metric.diam C) * (M / Real.sqrt T) ≤
            sadmResidual p h F x g θk θStar
              (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
              (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)} ≤
          Real.exp (-(M ^ 2) / 16)) :=
  ⟨fun hT ω ↦ sadm_avg_feasibility_sq_le hp hh hβ hMD hT hC_conv hC_closed hC_bdd h0 hθk hθS
      hJac hg_cont hg_sc hg_lip hg0 hg_nonneg (fun s ↦ sampleIdx s ω),
    fun hT ↦ sadm_expected_residual_le hp hh hβ hMD hn hT hC_conv hC_closed hC_bdd h0 hθk hθS
      hJac hg_cont hg_sc hg0 hg_nonneg sampleIdx hmeas hindep hunif,
    fun hT hM ↦ sadm_theorem1_tail_bound hp hh hβ hMF hMD hn hT hM hσ hC_conv hC_closed hC_bdd
      h0 hθk hθS hF hJac hg_cont hg_sc hg0 hg_nonneg sampleIdx hmeas hindep hunif⟩

/-! ### Mini-Batch SADM Expectation and Convergence (`append:corbatch`) -/

private theorem sum_sadmBatchDelta_eq_zero {p h : ℝ} {d m N n J : ℕ} (hJ : 0 < J) (hn : 0 < n)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar θ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ batch : Fin J → Fin n, sadmBatchDelta p h F θk θStar θ x batch = 0 := by
  simp_rw [sadmBatchDelta_eq_avg hJ]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∀ j : Fin J,
      ∑ batch : Fin J → Fin n, sadmSampleDelta p h F θk θStar θ x (batch j) = 0 := fun j ↦ by
    let e := Equiv.piSplitAt j (fun _ : Fin J ↦ Fin n)
    rw [Fintype.sum_equiv e (fun b ↦ sadmSampleDelta p h F θk θStar θ x (b j))
      (fun q ↦ sadmSampleDelta p h F θk θStar θ x q.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_sadmSampleDelta_eq_zero hn, mul_zero]
  simp [hzero]

/-- Expected $O(\log T / T)$ objective residual bound for mini-batch SADM
(`append:corbatch`). -/
theorem sadmBatch_expected_residual_le {p h β MD : ℝ} {d m N n J : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMD : 0 ≤ MD) (hJ : 0 < J) (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (batchIdx : ℕ → Ω → Fin J → Fin n) (hmeas : ∀ s, Measurable (batchIdx s))
    (hindep : iIndepFun batchIdx P)
    (hunif : ∀ s, P.map (batchIdx s) = Measure.uniformOfFinset Finset.univ) :
    ∫ ω, sadmResidual p h F x g θk θStar
        (sadmBatchAvgTheta1 p h β F θk x g C (fun s ↦ batchIdx s ω) T)
        (sadmBatchAvgTheta2 p h β F θk x g C (fun s ↦ batchIdx s ω) T) ∂P ≤
      ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
          Real.log ((T : ℝ) + 1) +
        ((β + h) / (2 * T)) * (Metric.diam C) ^ 2 := by
  let _ : Nonempty (Fin J → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  simpa only [sadmBatchAvgTheta1_eq_oadmAvgTheta1, sadmBatchAvgTheta2_eq_oadmAvgTheta2] using
    oadm_expected_residual_le hmeas hindep hunif F x g C θk θStar _
      (fun b ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (b j)))
      (fun θ b ↦ sadmBatchDelta p h F θk θStar θ x b)
      (fun θ ↦ sum_sadmBatchDelta_eq_zero hJ hn F θk θStar θ x) fun ω ↦ by
        simpa only [← sadmBatchAvgTheta1_eq_oadmAvgTheta1, ← sadmBatchAvgTheta2_eq_oadmAvgTheta2,
          ← sadmBatchTheta1_eq_oadmTheta1] using
          sadmBatch_residual_le_obj_bound_add_martingale hp hh hβ hMD hJ hT hC_conv hC_closed
            hC_bdd h0 hθk hθS hJac hg_cont hg_sc hg0 hg_nonneg (fun s ↦ batchIdx s ω)

/-- Corollary 1 (``, `suppl.tex`, lines 245--261): deterministic
feasibility, expected residual, and high-probability exponential tail bound for mini-batch SADM. -/
theorem sadmBatch_theorem1_convergence {p h β MF MD LG : ℝ} {d m N n J : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD)
    (hJ : 0 < J) (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)}
    (hσ : 0 < sadmNoiseBound p N d MF MD (Metric.diam C))
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ LG * ‖θ₁ - θ₂‖)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (batchIdx : ℕ → Ω → Fin J → Fin n) (hmeas : ∀ s, Measurable (batchIdx s))
    (hindep : iIndepFun batchIdx P)
    (hunif : ∀ s, P.map (batchIdx s) = Measure.uniformOfFinset Finset.univ) :
    (∀ {T : ℕ}, 1 ≤ T → ∀ ω : Ω,
        ‖sadmBatchAvgTheta1 p h β F θk x g C (fun s ↦ batchIdx s ω) T -
            sadmBatchAvgTheta2 p h β F θk x g C (fun s ↦ batchIdx s ω) T‖ ^ 2 ≤
          (2 / (T : ℝ)) *
            ((2 / β) * (Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C + LG) *
                Metric.diam C * (1 + Real.log (T : ℝ)) +
              (1 + h / β) * (Metric.diam C) ^ 2)) ∧
      (∀ {T : ℕ}, 1 ≤ T →
        ∫ ω, sadmResidual p h F x g θk θStar
            (sadmBatchAvgTheta1 p h β F θk x g C (fun s ↦ batchIdx s ω) T)
            (sadmBatchAvgTheta2 p h β F θk x g C (fun s ↦ batchIdx s ω) T) ∂P ≤
          ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
              Real.log ((T : ℝ) + 1) +
            ((β + h) / (2 * T)) * (Metric.diam C) ^ 2) ∧
      (∀ {T : ℕ} {M : ℝ}, 3 ≤ T → 0 < M →
        P.real {ω |
            sadmTheoremK1 p h β N d MD (Metric.diam C) * (Real.log (T : ℝ) / (T : ℝ)) +
              sadmNoiseBound p N d MF MD (Metric.diam C) * (M / Real.sqrt T) ≤
            sadmResidual p h F x g θk θStar
              (sadmBatchAvgTheta1 p h β F θk x g C (fun s ↦ batchIdx s ω) T)
              (sadmBatchAvgTheta2 p h β F θk x g C (fun s ↦ batchIdx s ω) T)} ≤
          Real.exp (-(M ^ 2) / 16)) := by
  refine ⟨fun hT ω ↦ sadmBatch_avg_feasibility_sq_le hp hh hβ hMD hJ hT hC_conv hC_closed
      hC_bdd h0 hθk hθS hJac hg_cont hg_sc hg_lip hg0 hg_nonneg (fun s ↦ batchIdx s ω),
    fun hT ↦ sadmBatch_expected_residual_le hp hh hβ hMD hJ hn hT hC_conv hC_closed hC_bdd h0
      hθk hθS hJac hg_cont hg_sc hg0 hg_nonneg batchIdx hmeas hindep hunif,
    fun {T M} hT hM ↦ tail_k1_of_tail4 hh hβ hT _ (by
      let _ : Nonempty (Fin J → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
      simpa only [sadmBatchAvgTheta1_eq_oadmAvgTheta1, sadmBatchAvgTheta2_eq_oadmAvgTheta2] using
        oadm_residual_tail_le hmeas hindep hunif (by omega : 1 ≤ T) hM hσ F x g C θk θStar _
          (fun b ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (b j)))
          (fun θ b ↦ sadmBatchDelta p h F θk θStar θ x b)
          (fun θ ↦ sum_sadmBatchDelta_eq_zero hJ hn F θk θStar θ x)
          (fun f t ↦ by
            rw [← sadmBatchTheta1_eq_oadmTheta1]
            exact sadmBatchTheta1_mem hp hh hβ F θk x g hC_conv hC_closed h0 f t)
          (fun θ hθ b ↦ abs_sadmBatchDelta_le hp hMF hMD hJ hC_bdd hθk hθS hθ hF hJac b)
          fun ω ↦ by
            simpa only [← sadmBatchAvgTheta1_eq_oadmAvgTheta1,
              ← sadmBatchAvgTheta2_eq_oadmAvgTheta2, ← sadmBatchTheta1_eq_oadmTheta1] using
              sadmBatch_residual_le_obj_bound_add_martingale hp hh hβ hMD hJ (by omega : 1 ≤ T)
                hC_conv hC_closed hC_bdd h0 hθk hθS hJac hg_cont hg_sc hg0 hg_nonneg
                (fun s ↦ batchIdx s ω))⟩

/-! ### High-Probability Accuracy Linkage for MBO (`main.tex`, line 589) -/

/-- For any $\varepsilon > 0$ and $\delta \in (0, 1)$, there exists $T_0 \ge 3$ such that for all
$T \ge T_0$, single-sample SADM achieves objective residual $< \varepsilon$ with probability at
least $1 - \delta$ (`main.tex`, line 589, supporting `mbo_subseq_limit_isStationaryPoint`). -/
theorem sadm_exists_iters_tol_prob {p h β MF MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMF : 0 ≤ MF) (hMD : 0 ≤ MD) (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)}
    (hσ : 0 < sadmNoiseBound p N d MF MD (Metric.diam C))
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hF : ∀ i : Fin n, ∀ r : Fin N, |F θk (x i) r| ≤ MF)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (sampleIdx : ℕ → Ω → Fin n) (hmeas : ∀ s, Measurable (sampleIdx s))
    (hindep : iIndepFun sampleIdx P)
    (hunif : ∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ T₀ : ℕ, 3 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      P.real {ω | ε ≤ sadmResidual p h F x g θk θStar
        (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
        (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)} ≤ δ := by
  let k₁ := sadmTheoremK1 p h β N d MD (Metric.diam C)
  let σ := sadmNoiseBound p N d MF MD (Metric.diam C)
  have hk₁_nn : 0 ≤ k₁ := sadmTheoremK1_nonneg hh hβ N d MD (Metric.diam C)
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ.1 hδ.2
  let M : ℝ := Real.sqrt (-16 * Real.log δ) + 1
  have hM_sq : -16 * Real.log δ ≤ M ^ 2 := by
    have hsq : Real.sqrt (-16 * Real.log δ) ^ 2 = -16 * Real.log δ := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (-16 * Real.log δ)]
  have hexp_le : Real.exp (-(M ^ 2) / 16) ≤ δ :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hδ.1)
  let B : ℝ := 2 * k₁ + σ * M
  refine ⟨max 3 (Nat.ceil ((B / ε) ^ 2) + 1), le_max_left _ _, fun T hT ↦ ?_⟩
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
  have hTpos : (0 : ℝ) < T := by positivity
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hceil : (B / ε) ^ 2 ≤ (T : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show Nat.ceil ((B / ε) ^ 2) ≤ T from
      Nat.le_trans (Nat.le_succ _) ((le_max_right _ _).trans hT)))
  have hB_le : B / Real.sqrt T ≤ ε :=
    (div_le_iff₀ hsqT).mpr (by linarith [(div_le_iff₀ hε).mp (Real.le_sqrt_of_sq_le hceil)])
  have hlog_le : Real.log (T : ℝ) ≤ 2 * Real.sqrt T := by
    calc Real.log (T : ℝ) = Real.log (Real.sqrt T ^ 2) := by rw [Real.sq_sqrt hTpos.le]
      _ = 2 * Real.log (Real.sqrt T) := by rw [Real.log_pow]; ring
      _ ≤ 2 * (Real.sqrt T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hsqT
      _ ≤ 2 * Real.sqrt T := by linarith
  have hlog_div : Real.log (T : ℝ) / (T : ℝ) ≤ 2 / Real.sqrt T := by
    rw [div_le_div_iff₀ hTpos hsqT]
    calc Real.log (T : ℝ) * Real.sqrt T ≤ (2 * Real.sqrt T) * Real.sqrt T :=
          mul_le_mul_of_nonneg_right hlog_le hsqT.le
      _ = 2 * (T : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hTpos.le]
  have hrate : k₁ * (Real.log (T : ℝ) / (T : ℝ)) + σ * (M / Real.sqrt T) ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hlog_div hk₁_nn
    have h2 : k₁ * (2 / Real.sqrt T) + σ * (M / Real.sqrt T) = B / Real.sqrt T := by
      dsimp [B]; ring
    linarith
  have hsub :
      {ω | ε ≤ sadmResidual p h F x g θk θStar
          (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
          (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)} ⊆
        {ω | k₁ * (Real.log (T : ℝ) / (T : ℝ)) + σ * (M / Real.sqrt T) ≤
          sadmResidual p h F x g θk θStar
            (sadmAvgTheta1 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)
            (sadmAvgTheta2 p h β F θk x g C (fun s ↦ sampleIdx s ω) T)} := fun ω hω ↦ by
    change _ ≤ _ at hω ⊢; linarith
  exact (measureReal_mono hsub).trans
    ((sadm_theorem1_tail_bound hp hh hβ hMF hMD hn hT3 (by positivity : 0 < M) hσ hC_conv
      hC_closed hC_bdd h0 hθk hθS hF hJac hg_cont hg_sc hg0 hg_nonneg sampleIdx hmeas hindep
      hunif).trans hexp_le)

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity of `sadm_theorem1_convergence` on the concrete i.i.d. Bernoulli-index
product space $\Omega = \mathbb{N} \to \mathrm{Fin}\ 2$ with $d = m = N = 1$, $n = 2$, $p = 2$,
$h = \beta = 1$, $\mathcal{C} = \overline{B}(0, 1)$, $g(\theta) = \frac{1}{2}\|\theta\|^2$, and
linear regression residual $F(\theta; x) = \theta - x$, instantiating $T = 3, M = 1$. -/
theorem sadm_theorem1_nonvacuous :
    let Ω := ℕ → Fin 2
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun θ y ↦ θ - y
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      if i = 0 then 0 else EuclideanSpace.single 0 (1 : ℝ)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2) * ‖θ‖ ^ 2
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let θk : EuclideanSpace ℝ (Fin 1) := 0
    let sampleIdx : ℕ → Ω → Fin 2 := fun s ω ↦ ω s
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (θStar : EuclideanSpace ℝ (Fin 1)),
      θStar ∈ C ∧ 0 < sadmNoiseBound 2 1 1 1 1 (Metric.diam C) ∧
        Convex ℝ C ∧ IsClosed C ∧ Bornology.IsBounded C ∧ θk ∈ C ∧
        (∀ i : Fin 2, ∀ r : Fin 1, |F θk (x i) r| ≤ 1) ∧
        (∀ i : Fin 2, ∀ r : Fin 1, ∀ j : Fin 1, |jacobianEntry F (x i) θk r j| ≤ 1) ∧
        ContinuousOn g C ∧ StrongConvexOn C 1 g ∧
        (∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ 1 * ‖θ₁ - θ₂‖) ∧
        g 0 = 0 ∧ (∀ θ ∈ C, 0 ≤ g θ) ∧
        (∀ s, Measurable (sampleIdx s)) ∧ iIndepFun sampleIdx P ∧
        (∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ) ∧
        P.real {ω |
            sadmTheoremK1 2 1 1 1 1 1 (Metric.diam C) * (Real.log (3 : ℝ) / (3 : ℝ)) +
              sadmNoiseBound 2 1 1 1 1 (Metric.diam C) * (1 / Real.sqrt 3) ≤
            sadmResidual 2 1 F x g θk θStar
              (sadmAvgTheta1 2 1 1 F θk x g C (fun s ↦ sampleIdx s ω) 3)
              (sadmAvgTheta2 2 1 1 F θk x g C (fun s ↦ sampleIdx s ω) 3)} ≤
          Real.exp (-(1 : ℝ) / 16) := by
  intro Ω F x g C θk sampleIdx
  let μ0 : Measure (Fin 2) := Measure.uniformOfFinset Finset.univ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μ0)
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_bdd : Bornology.IsBounded C := Metric.isBounded_closedBall
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := Metric.mem_closedBall_self zero_le_one
  have hg_cont : ContinuousOn g C :=
    (continuous_const.mul ((continuous_norm).pow 2)).continuousOn
  have hg_sc : StrongConvexOn C 1 g := by
    rw [strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) hC_conv using 2 with θ
    dsimp [g]; ring
  have hg_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ 1 * ‖θ₁ - θ₂‖ := by
    intro θ₁ hθ₁ θ₂ hθ₂
    rw [Metric.mem_closedBall, dist_zero_right] at hθ₁ hθ₂
    have hdiff : g θ₁ - g θ₂ = ((1 / 2 : ℝ) * (‖θ₁‖ + ‖θ₂‖)) * (‖θ₁‖ - ‖θ₂‖) := by
      dsimp [g]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    calc ((1 / 2 : ℝ) * (‖θ₁‖ + ‖θ₂‖)) * |‖θ₁‖ - ‖θ₂‖|
        ≤ ((1 / 2 : ℝ) * (1 + 1)) * ‖θ₁ - θ₂‖ :=
          mul_le_mul (by linarith) (abs_norm_sub_norm_le θ₁ θ₂) (abs_nonneg _) (by positivity)
      _ = 1 * ‖θ₁ - θ₂‖ := by ring
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ := fun θ _ ↦ by dsimp [g]; positivity
  have hF : ∀ i : Fin 2, ∀ r : Fin 1, |F θk (x i) r| ≤ 1 := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> simp [F, θk, x]
  have hJac : ∀ i : Fin 2, ∀ r : Fin 1, ∀ j : Fin 1, |jacobianEntry F (x i) θk r j| ≤ 1 := by
    intro i r j; rw [jacobianEntry_def]
    have hf : fderiv ℝ (fun θ' ↦ F θ' (x i)) θk = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id θk).sub_const (x i)).fderiv
    rw [hf]; fin_cases r; fin_cases j; simp
  have hσ : 0 < sadmNoiseBound 2 1 1 1 1 (Metric.diam C) := by
    rw [sadmNoiseBound_def]; have hd : 0 ≤ Metric.diam C := Metric.diam_nonneg; norm_num; nlinarith
  have hmeas : ∀ s, Measurable (sampleIdx s) := fun s ↦ measurable_pi_apply s
  have hindep : iIndepFun sampleIdx P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hunif : ∀ s, P.map (sampleIdx s) = Measure.uniformOfFinset Finset.univ :=
    fun s ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ0) s
  obtain ⟨θStar, ⟨hθS, _⟩, _⟩ := existsUnique_isMinOn_sadmAvgObj_add_g
    (by norm_num : (1 : ℝ) ≤ 2) zero_lt_one zero_lt_one zero_lt_two F x g θk ⟨0, h0⟩ hC_conv
    hC_closed hg_cont hg_sc
  have hconv := sadm_theorem1_convergence (p := 2) (h := 1) (β := 1) (MF := 1) (MD := 1) (LG := 1)
    (by norm_num) zero_lt_one zero_lt_one zero_le_one zero_le_one zero_lt_two hσ hC_conv hC_closed
    hC_bdd h0 h0 hθS hF hJac hg_cont hg_sc hg_lip hg0 hg_nonneg sampleIdx hmeas hindep hunif
  refine ⟨P, hP, θStar, hθS, hσ, hC_conv, hC_closed, hC_bdd, h0, hF, hJac, hg_cont, hg_sc, hg_lip,
    hg0, hg_nonneg, hmeas, hindep, hunif, ?_⟩
  have htail := hconv.2.2 (le_refl 3) zero_lt_one
  convert htail using 2
  norm_num

end Papers.arxiv_2106_10759
