module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27414.Defs
public import Papers.arxiv_2603_27414.WeightDirection

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi

/-!
# Anscombe Stopped-Sum Perturbation and Blockwise Central Limit Theorem

Kolmogorov maximal inequality reduction, Anscombe-type stopped-sum approximation in probability,
tightness of partial sums, and independent-block multivariate-to-scalar central limit theorem at
deterministic limit allocations `⌊t N * ν₀ I⌋₊` for `arXiv:2603.27414v1`.

## Source correspondence

* `sections/appendix/proofs.tex`: Anscombe stopped-sum perturbation and block CLT for
  `\label{thm:asymptotic2}` (lines 111–142).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 3. Anscombe stopped-sum perturbation and blockwise central limit theorem -/

section AnscombeAndBlockCLT

variable {k : ℕ}

private lemma measureReal_exists_le_abs_sum_range_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hLp : ∀ j, MemLp (Y j) 2 P) (hmean : ∀ j, ∫ ω, Y j ω ∂P = 0) (M : ℕ) {c : ℝ}
    (hc : 0 < c) :
    P.real {ω | ∃ m ≤ M, c ≤ |∑ j ∈ Finset.range m, Y j ω|} ≤
      c⁻¹ ^ 2 * ∑ j ∈ Finset.range M, ∫ ω, (Y j ω) ^ 2 ∂P := by
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hv₀ : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have he (x : ℝ) : ‖e x‖ = |x| := by simp [e, norm_smul, hv₀, Real.norm_eq_abs]
  have hkol := measureReal_exists_le_norm_sum_range_le (hind.comp (fun _ ↦ e) fun _ ↦ e.measurable)
    (fun j ↦ e.comp_memLp' (hLp j)) (fun j ↦ by
      change ∫ ω, e (Y j ω) ∂P = 0
      rw [e.integral_comp_comm ((hLp j).integrable one_le_two), hmean j, map_zero]) M hc
  rw [show {ω | ∃ m ≤ M, c ≤ |∑ j ∈ Finset.range m, Y j ω|} =
      {ω | ∃ m ≤ M, c ≤ ‖∑ j ∈ Finset.range m, e (Y j ω)‖} from by
    ext ω; simp only [Set.mem_ofPred_eq, ← map_sum e, he],
    ← show (∑ j ∈ Finset.range M, ∫ ω, ‖e (Y j ω)‖ ^ 2 ∂P) =
      ∑ j ∈ Finset.range M, ∫ ω, (Y j ω) ^ 2 ∂P from Finset.sum_congr rfl fun j _ ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [he, sq_abs])]
  exact hkol

/-- Anscombe-Kolmogorov stopped-sum perturbation converges to `0` in probability. -/
theorem tendstoInMeasure_stopped_sum_sub_floor_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY0 : MemLp (Y 0) 2 P)
    (hind : iIndepFun Y P) (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {ν₀ : ℝ}
    (hν₀ : 0 ≤ ν₀) {τ : ℕ → Ω → ℕ}
    (hτ : TendstoInMeasure P (fun N ω ↦ (τ N ω : ℝ) / t N) atTop (fun _ ↦ ν₀)) :
    TendstoInMeasure P (fun N ω ↦ (√(t N))⁻¹ * ∑ j ∈ Finset.range (τ N ω), Y j ω -
      (√(t N))⁻¹ * ∑ j ∈ Finset.range ⌊t N * ν₀⌋₊, Y j ω) atTop (fun _ ↦ 0) := by
  have hY_Lp (j : ℕ) : MemLp (Y j) 2 P := (hident j).memLp_iff.mpr hY0
  have hY_mean (j : ℕ) : ∫ ω, Y j ω ∂P = 0 := (hident j).integral_eq.trans hmean0
  let v : ℝ := ∫ ω, (Y 0 ω) ^ 2 ∂P
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hY_sq (j : ℕ) : ∫ ω, (Y j ω) ^ 2 ∂P = v := by simpa [Function.comp_apply] using
    ((hident j).comp (u := fun z : ℝ ↦ z ^ 2) (by fun_prop)).integral_eq
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  let δ : ℝ := min 1 (η * ε ^ 2 / (32 * (v + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_bnd : 16 * δ * v / ε ^ 2 ≤ η / 2 := by
    have h1 : 16 * δ * v ≤ 16 * (η * ε ^ 2 / (32 * (v + 1))) * (v + 1) := by
      have : δ ≤ η * ε ^ 2 / (32 * (v + 1)) := min_le_right _ _; nlinarith
    have h2 : 16 * (η * ε ^ 2 / (32 * (v + 1))) * (v + 1) = η * ε ^ 2 / 2 := by
      field_simp [show v + 1 ≠ 0 by linarith]; ring
    rw [div_le_iff₀ (sq_pos_of_pos hε)]; linarith
  have hτ_prob : Tendsto (fun N ↦ P.real {ω | δ ≤ |(τ N ω : ℝ) / t N - ν₀|}) atTop (𝓝 0) := by
    simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hτ) δ hδ_pos
  filter_upwards [ht.eventually_ge_atTop (1 / δ),
    hτ_prob.eventually (gt_mem_nhds (half_pos hη))] with N hNt hτN
  have ht_pos : 0 < t N := lt_of_lt_of_le (by positivity) hNt
  let r : ℕ := ⌊δ * t N⌋₊ + 1; let L : ℕ := ⌊t N * ν₀⌋₊ - r; let R : ℕ := 2 * r
  let S (m : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range m, Y j ω
  have h_sub : {ω | ε ≤ ‖(√(t N))⁻¹ * S (τ N ω) ω - (√(t N))⁻¹ * S ⌊t N * ν₀⌋₊ ω - 0‖} ⊆
      {ω | δ ≤ |(τ N ω : ℝ) / t N - ν₀|} ∪
        {ω | ∃ u ≤ R, (ε / 2) * √(t N) ≤ |∑ i ∈ Finset.range u, Y (L + i) ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr ht_pos), le_inv_mul_iff₀ (Real.sqrt_pos.mpr ht_pos)] at hω
    rw [mul_comm (√(t N)) ε] at hω
    rcases le_or_gt δ |(τ N ω : ℝ) / t N - ν₀| with hfar | hnear; · exact Or.inl hfar
    refine Or.inr ?_
    have hdiff : |(τ N ω : ℝ) - t N * ν₀| < δ * t N := by
      rw [show (τ N ω : ℝ) - t N * ν₀ = t N * ((τ N ω : ℝ) / t N - ν₀) by
        field_simp [ht_pos.ne'], abs_mul, abs_of_pos ht_pos]
      exact (mul_lt_mul_of_pos_left hnear ht_pos).trans_eq (mul_comm _ _)
    have h_up : τ N ω ≤ L + R := by
      have : τ N ω < ⌊t N * ν₀⌋₊ + r + 1 := by exact_mod_cast (by
        have : (r : ℝ) = (⌊δ * t N⌋₊ : ℝ) + 1 := by simp [r]
        linarith [(abs_lt.mp hdiff).2, Nat.lt_floor_add_one (t N * ν₀),
          Nat.lt_floor_add_one (δ * t N)] : (τ N ω : ℝ) < (⌊t N * ν₀⌋₊ : ℝ) + (r : ℝ) + 1)
      omega
    have h_lo : L ≤ τ N ω := by
      by_cases hfl : ⌊t N * ν₀⌋₊ ≤ r; · simp [L, Nat.sub_eq_zero_of_le hfl]
      have : (L : ℝ) = (⌊t N * ν₀⌋₊ : ℝ) - (r : ℝ) := Nat.cast_sub (Nat.lt_of_not_le hfl).le
      have : δ * t N < (r : ℝ) := by dsimp [r]; push_cast; exact Nat.lt_floor_add_one _
      have : (⌊t N * ν₀⌋₊ : ℝ) ≤ t N * ν₀ := Nat.floor_le (mul_nonneg ht_pos.le hν₀)
      exact_mod_cast (by linarith [(abs_lt.mp hdiff).1] : (L : ℝ) ≤ (τ N ω : ℝ))
    have hS_sub (m : ℕ) (hm : L ≤ m) :
        S m ω - S L ω = ∑ i ∈ Finset.range (m - L), Y (L + i) ω := by
      have hadd := Finset.sum_range_add (fun i ↦ Y i ω) L (m - L)
      rw [Nat.add_sub_of_le hm] at hadd; exact (eq_sub_of_add_eq' hadd.symm).symm
    have htri : |S (τ N ω) ω - S ⌊t N * ν₀⌋₊ ω| ≤ |∑ i ∈ Finset.range (τ N ω - L), Y (L + i) ω|
        + |∑ i ∈ Finset.range (⌊t N * ν₀⌋₊ - L), Y (L + i) ω| := by
      rw [← hS_sub (τ N ω) h_lo, ← hS_sub ⌊t N * ν₀⌋₊ (Nat.sub_le _ _),
        show S (τ N ω) ω - S ⌊t N * ν₀⌋₊ ω = (S (τ N ω) ω - S L ω) - (S ⌊t N * ν₀⌋₊ ω - S L ω) by
          ring]; exact abs_sub _ _
    change ∃ u ≤ R, (ε / 2) * √(t N) ≤ |∑ i ∈ Finset.range u, Y (L + i) ω|
    by_contra! hall; linarith [hall (τ N ω - L) (by omega), hall (⌊t N * ν₀⌋₊ - L) (by omega)]
  have hkol : P.real
      {ω | ∃ u ≤ R, (ε / 2) * √(t N) ≤ |∑ i ∈ Finset.range u, Y (L + i) ω|} ≤ η / 2 := by
    refine (measureReal_exists_le_abs_sum_range_le (hind.precomp (add_right_injective L))
      (fun i ↦ hY_Lp (L + i)) (fun i ↦ hY_mean (L + i)) R (by positivity)).trans ?_
    simp_rw [hY_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : 1 ≤ δ * t N := (div_le_iff₀ hδ_pos).mp hNt |>.trans_eq (mul_comm _ _)
    have hR : (R : ℝ) ≤ 4 * δ * t N := by
      have : (r : ℝ) ≤ 2 * (δ * t N) := by
        dsimp [r]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ δ * t N)]
      dsimp [R]; push_cast; linarith
    rw [inv_pow, mul_pow, Real.sq_sqrt ht_pos.le]
    refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hv_nn)
      (by positivity)).trans_eq ?_).trans hδ_bnd
    field_simp [hε.ne', ht_pos.ne']; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono h_sub).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_lt_of_le hτN hkol).trans_eq (add_halves η)))

/-- Tightness of normalized i.i.d. partial sums `√(t N)⁻¹ * ∑_{j < ⌊t N * ν₀⌋} Y j`. -/
theorem tight_inv_sqrt_mul_sum_floor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY0 : MemLp (Y 0) 2 P)
    (hind : iIndepFun Y P) (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (ν₀ : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ N in atTop,
      P.real {ω | C ≤ |(√(t N))⁻¹ * ∑ j ∈ Finset.range ⌊t N * ν₀⌋₊, Y j ω|} < η := by
  have hY_Lp (j : ℕ) : MemLp (Y j) 2 P := (hident j).memLp_iff.mpr hY0
  have hY_mean (j : ℕ) : ∫ ω, Y j ω ∂P = 0 := (hident j).integral_eq.trans hmean0
  let v : ℝ := Var[Y 0; P]; let M : ℝ := max ν₀ 0 * v; let C : ℝ := √((M + 1) / (η / 2))
  have hv_nn : 0 ≤ v := variance_nonneg _ P
  have hM_nn : 0 ≤ M := mul_nonneg (le_max_right _ _) hv_nn
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), ht.eventually_gt_atTop 0 |>.mono fun N htN ↦ ?_⟩
  let m : ℕ := ⌊t N * ν₀⌋₊; let U (ω : Ω) : ℝ := (√(t N))⁻¹ * ∑ j ∈ Finset.range m, Y j ω
  have hU_Lp : MemLp U 2 P := (memLp_finsetSum _ fun j _ ↦ hY_Lp j).const_mul _
  have hU_var : ∫ ω, (U ω) ^ 2 ∂P = ((m : ℝ) / t N) * v := by
    have hU_m : P[U] = 0 := by
      rw [show P[U] = (√(t N))⁻¹ * ∫ ω, ∑ j ∈ Finset.range m, Y j ω ∂P from
        integral_const_mul _ _, integral_finsetSum _ fun j _ ↦ (hY_Lp j).integrable one_le_two]
      simp [hY_mean]
    have hv := variance_eq_integral hU_Lp.aemeasurable; simp_rw [hU_m, sub_zero] at hv
    rw [← hv, show U = fun ω ↦ (√(t N))⁻¹ * (∑ j ∈ Finset.range m, Y j) ω from by
        ext ω; simp [U],
      variance_const_mul, IndepFun.variance_sum (fun j _ ↦ hY_Lp j)
        (fun _ _ _ _ hj ↦ hind.indepFun hj)]
    simp_rw [fun j ↦ (hident j).variance_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt htN.le, v]; ring
  have hm_le : (m : ℝ) / t N ≤ max ν₀ 0 := by
    rcases le_or_gt ν₀ 0 with hle | hlt
    · simp [m, Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos htN.le hle)]
    · exact (div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg htN.le hlt.le)) htN.le).trans_eq
        ((mul_div_cancel_left₀ _ htN.ne').trans (max_eq_left hlt.le).symm)
  have hC2 : C ^ 2 = (M + 1) / (η / 2) := Real.sq_sqrt (by positivity)
  have hsub : {ω | C ≤ |U ω|} ⊆ {ω | C ^ 2 ≤ (U ω) ^ 2} := fun ω hω ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hω 2
  refine (measureReal_mono hsub).trans_lt ((le_div_iff₀' (by rw [hC2]; positivity)).mpr
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hU_Lp.integrable_sq
      (C ^ 2)) |>.trans_lt ?_)
  calc (∫ ω, (U ω) ^ 2 ∂P) / C ^ 2
      ≤ M / ((M + 1) / (η / 2)) := hC2 ▸ div_le_div_of_nonneg_right
        (hU_var.trans_le (mul_le_mul_of_nonneg_right hm_le hv_nn)) (by positivity)
    _ < η := by rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

private lemma iIndepFun_uncurry_blocks {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {Z : (i : ι) → ℕ → Ω → E i} (hZ : ∀ i j, AEMeasurable (Z i j) P)
    (hind : iIndepFun (fun p : ι × ℕ ↦ Z p.1 p.2) P) :
    iIndepFun (fun (i : ι) ω (j : ℕ) ↦ Z i j ω) P := by
  let Zσ : (p : Σ _ : ι, ℕ) → Ω → E p.1 := fun p ↦ Z p.1 p.2
  have hmeas_σ : AEMeasurable (fun ω (p : Σ _ : ι, ℕ) ↦ Zσ p ω) P :=
    aemeasurable_pi_iff.mpr fun p ↦ hZ p.1 p.2
  have hmeas_blk (i : ι) : AEMeasurable (fun ω (j : ℕ) ↦ Z i j ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ hZ i j
  have (i : ι) (j : ℕ) : IsProbabilityMeasure (P.map (Z i j)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ i j)).mpr inferInstance
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hmeas_blk]
  calc P.map (fun ω i j ↦ Z i j ω)
      = (P.map (fun ω p ↦ Zσ p ω)).map (MeasurableEquiv.piCurry (fun i _ ↦ E i)) := by
          rw [AEMeasurable.map_map_of_aemeasurable
            (MeasurableEquiv.piCurry _).measurable.aemeasurable hmeas_σ]; rfl
    _ = (Measure.infinitePi fun p ↦ P.map (Zσ p)).map
          (MeasurableEquiv.piCurry (fun i _ ↦ E i)) := by
          rw [(hind.precomp
            (Equiv.sigmaEquivProd ι ℕ).injective).map_fun_eq_infinitePi_map₀ hmeas_σ]
    _ = Measure.infinitePi fun i ↦ Measure.infinitePi fun j ↦ P.map (Z i j) :=
          Measure.infinitePi_map_piCurry (fun i j ↦ P.map (Z i j))
    _ = Measure.infinitePi fun i ↦ P.map (fun ω j ↦ Z i j ω) := by
          simp_rw [fun i ↦ ((hind.precomp (g := fun j : ℕ ↦ (i, j))
            (fun _ _ h ↦ (Prod.ext_iff.mp h).2)).map_fun_eq_infinitePi_map₀ (hmeas_blk i)).symm]

private lemma tendsto_floor_mul_div_self {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {c : ℝ}
    (hc : 0 ≤ c) : Tendsto (fun N ↦ (⌊t N * c⌋₊ : ℝ) / t N) atTop (𝓝 c) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)) tendsto_const_nhds
    (ht.eventually_gt_atTop 0 |>.mono fun N htN ↦ by
      simpa [sub_div, mul_div_cancel_left₀ _ htN.ne', one_div] using
        div_le_div_of_nonneg_right (Nat.sub_one_lt_floor (t N * c)).le htN.le)
    (ht.eventually_gt_atTop 0 |>.mono fun N htN ↦ (div_le_div_of_nonneg_right
      (Nat.floor_le (mul_nonneg htN.le hc)) htN.le).trans_eq (mul_div_cancel_left₀ _ htN.ne'))

/-- Blockwise central limit theorem at deterministic allocations `⌊t N * ν₀ I⌋₊`. -/
theorem tendstoInDistribution_block_clt {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S_cov : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S_cov) (hS : S_cov.PosDef) {a : Fin k → ℝ} {ν₀ : Finset (Fin k) → ℝ}
    (hν₀ : ∀ I ∈ ℐ, 0 ≤ ν₀ I) (hcov₀ : CoversSupportReal ℐ a ν₀)
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    TendstoInDistribution (fun N ω ↦ ∑ I : ℐ, if 0 < ν₀ I.1 then
      optDirWeights ℐ S_cov a ν₀ I.1 ⬝ᵥ ((√(t N))⁻¹ • ∑ j ∈ Finset.range ⌊t N * ν₀ I.1⌋₊,
        (Z I j ω - coordProjVec I.1 (meanVec P))) else 0) atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob)
      (gaussianReal 0 (allocMinVar ℐ S_cov a ν₀).toNNReal) := by
  classical
  let w₀ := optDirWeights ℐ S_cov a ν₀; let μ := meanVec P
  let s_pos : Finset ℐ := Finset.univ.filter (fun I : ℐ ↦ 0 < ν₀ I.1)
  let blk (I : ℐ) (N : ℕ) (ω : Ω) : ℝ := w₀ I.1 ⬝ᵥ
    ((√(t N))⁻¹ • ∑ j ∈ Finset.range ⌊t N * ν₀ I.1⌋₊, (Z I j ω - coordProjVec I.1 μ))
  have hZ_aem (I : ℐ) (j : ℕ) : AEMeasurable (Z I j) μ_prob := (hZ_law I j).aemeasurable
  have hblk_ind := iIndepFun_uncurry_blocks hZ_aem hZ_ind
  have hblk_aem (I : ℐ) (N : ℕ) : AEMeasurable (blk I N) μ_prob := by
    dsimp [blk]; simp_rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum _ fun j _ ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦
      (((hZ_aem I j).eval i).sub_const _).const_mul _).const_mul _
  obtain ⟨_, hP2, hcov_eq⟩ := (mem_covDistSet_iff).mp hP
  let v (I : ℐ) : ℝ := w₀ I.1 ⬝ᵥ principalSubmatrix S_cov I.1 *ᵥ w₀ I.1
  have hv_nn (I : ℐ) : 0 ≤ v I := by simpa only [star_trivial] using
    (posSemidef_principalSubmatrix hS.posSemidef I.1).dotProduct_mulVec_nonneg _
  have hchar_blk (I : ℐ) (hI : I ∈ s_pos) (u : ℝ) :
      Tendsto (fun N ↦ charFun (μ_prob.map (blk I N)) u) atTop
        (𝓝 (charFun (gaussianReal 0 (ν₀ I.1 * v I).toNNReal) u)) := by
    have hIpos : 0 < ν₀ I.1 := (Finset.mem_filter.mp hI).2
    let φ : (I.1 → ℝ) → ℝ := fun y ↦ w₀ I.1 ⬝ᵥ y
    have hφ_c : Continuous φ :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    let ξ (j : ℕ) (ω : Ω) : ℝ := φ (Z I j ω)
    have hξ_mean : μ_prob[ξ 0] = w₀ I.1 ⬝ᵥ coordProjVec I.1 μ := by
      change ∫ ω, φ (Z I 0 ω) ∂μ_prob = _
      rw [← integral_map (hZ_aem I 0) hφ_c.aestronglyMeasurable, (hZ_law I 0).map_eq,
        integral_dotProduct_map_coordProj (hP2.integrable one_le_two), coordEmbed_dotProduct]
    have hξ_var : Var[ξ 0; μ_prob] = v I := by
      change Var[φ ∘ Z I 0; μ_prob] = v I; rw [← variance_map hφ_c.aemeasurable (hZ_aem I 0),
        (hZ_law I 0).map_eq, variance_dotProduct_map_coordProj hP2 I.1 (w₀ I.1), hcov_eq]
    let m (N : ℕ) : ℕ := ⌊t N * ν₀ I.1⌋₊
    let Y (N : ℕ) (ω : Ω) : ℝ :=
      (√(m N : ℝ))⁻¹ * (∑ j ∈ Finset.range (m N), ξ j ω - (m N : ℝ) * μ_prob[ξ 0])
    have hm_lim : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp
      (((tendsto_const_mul_atTop_of_pos hIpos).mpr ht).congr fun _ ↦ mul_comm _ _)
    have hclt_m := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 (v I).toNNReal)
      (Y := (id : ℝ → ℝ))
      (by
        change HasLaw id (gaussianReal 0 Var[ξ 0; μ_prob].toNNReal) _
        rw [hξ_var]; exact HasLaw.id)
      ((memLp_map_measure_iff hφ_c.aestronglyMeasurable (hZ_aem I 0)).mp <|
        (hZ_law I 0).map_eq.symm ▸ memLp_dotProduct_map_coordProj hP2 I.1 _)
      ((hZ_ind.precomp (g := fun j : ℕ ↦ (I, j)) (fun _ _ h ↦ (Prod.ext_iff.mp h).2)).comp
        (fun _ ↦ φ) fun _ ↦ hφ_c.measurable)
      (fun j ↦ ((hZ_law I j).identDistrib (hZ_law I 0)).comp hφ_c.measurable)
    have hY_clt : TendstoInDistribution Y atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob)
        (gaussianReal 0 (v I).toNNReal) :=
      ⟨fun N ↦ hclt_m.forall_aemeasurable (m N), hclt_m.aemeasurable_limit,
        hclt_m.tendsto.comp hm_lim⟩
    let s (N : ℕ) (_ : Ω) : ℝ := (√((m N : ℝ) / t N))⁻¹
    have hs_lim : Tendsto (fun N ↦ (√((m N : ℝ) / t N))⁻¹) atTop (𝓝 (√(ν₀ I.1))⁻¹) :=
      (tendsto_floor_mul_div_self ht hIpos.le).sqrt.inv₀ (Real.sqrt_pos.mpr hIpos).ne'
    have hG_clt := hY_clt.inv_smul_of_tendsto_measure_abs_sub_ge
      (inv_ne_zero (Real.sqrt_pos.mpr hIpos).ne') (fun _ ↦ aemeasurable_const) fun ε hε ↦
        tendsto_const_nhds.congr' <| (hs_lim.eventually (Metric.ball_mem_nhds _ hε)).mono fun N hN ↦
          by dsimp only; rw [Real.dist_eq] at hN; rw [Set.eq_empty_of_forall_notMem
            (s := {ω | ε ≤ |s N ω - (√(ν₀ I.1))⁻¹|}) fun _ hge ↦ not_lt_of_ge hge hN,
            measureReal_empty]
    have hlim_law : HasLaw (fun ω' : ℝ ↦ ((√(ν₀ I.1))⁻¹)⁻¹ • id ω')
        (gaussianReal 0 (ν₀ I.1 * v I).toNNReal) (gaussianReal 0 (v I).toNNReal) := by
      have hv_eq : NNReal.mk ((√(ν₀ I.1)) ^ 2) (sq_nonneg _) * (v I).toNNReal =
          (ν₀ I.1 * v I).toNNReal := by ext; push_cast; rw [Real.sq_sqrt hIpos.le,
        Real.coe_toNNReal _ (hv_nn I), Real.coe_toNNReal _ (mul_nonneg hIpos.le (hv_nn I))]
      simpa [inv_inv, smul_eq_mul, mul_zero, hv_eq, id_eq] using
        gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 (v I).toNNReal)) √(ν₀ I.1)
    refine (hlim_law.map_eq ▸ hG_clt.tendsto_charFun u).congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0, hm_lim.eventually_gt_atTop 0] with N _ hmN
    have hblk_eq : blk I N = fun ω ↦ (s N ω)⁻¹ • Y N ω := by
      ext ω; have hsqrt_eq : (√(t N))⁻¹ = √((m N : ℝ) / t N) * (√(m N : ℝ))⁻¹ := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_eq_mul_div,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmN)).ne', one_div]
      dsimp [blk, s, Y]; rw [hξ_mean]; dsimp [ξ, φ]
      simp_rw [inv_inv, dotProduct_smul, smul_eq_mul, dotProduct_sum, dotProduct_sub]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        hsqrt_eq, mul_assoc, m]
    congr 2; ext ω; exact (congrFun hblk_eq ω).symm
  refine TendstoInDistribution.of_tendsto_charFun (fun N ↦ Finset.aemeasurable_fun_sum Finset.univ
    fun I _ ↦ by by_cases h : 0 < ν₀ I.1 <;> [simpa only [h, ↓reduceIte] using hblk_aem I N;
      simpa only [h, ↓reduceIte] using aemeasurable_const]) measurable_id.aemeasurable fun u ↦ ?_
  have hind_N (N : ℕ) : iIndepFun (fun I : ℐ ↦ blk I N) μ_prob :=
    hblk_ind.comp (fun I y ↦ w₀ I.1 ⬝ᵥ
      ((√(t N))⁻¹ • ∑ j ∈ Finset.range ⌊t N * ν₀ I.1⌋₊, (y j - coordProjVec I.1 μ)))
      fun I ↦ Continuous.measurable <| continuous_const.dotProduct (by fun_prop)
  have hprod := tendsto_finsetProd s_pos fun I hI ↦ hchar_blk I hI u
  have hprod_eq : (∏ I ∈ s_pos, charFun (gaussianReal 0 (ν₀ I.1 * v I).toNNReal) u) =
      charFun (gaussianReal 0 (allocMinVar ℐ S_cov a ν₀).toNNReal) u := by
    simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      ← Complex.exp_sum]; congr 2
    have hsum_v : (∑ I ∈ s_pos, ((ν₀ I.1 * v I).toNNReal : ℝ)) = allocMinVar ℐ S_cov a ν₀ := by
      rw [Finset.sum_congr rfl fun I hI ↦ Real.coe_toNNReal _
          (mul_nonneg (Finset.mem_filter.mp hI).2.le (hv_nn I)),
        show ∑ I ∈ s_pos, ν₀ I.1 * v I = ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν₀ I),
          ν₀ I * (w₀ I ⬝ᵥ principalSubmatrix S_cov I *ᵥ w₀ I) from by
          rw [Finset.sum_filter, Finset.sum_coe_sort ℐ (fun I ↦ if 0 < ν₀ I then ν₀ I *
            (w₀ I ⬝ᵥ principalSubmatrix S_cov I *ᵥ w₀ I) else 0), ← Finset.sum_filter],
        sum_smul_quadForm_optDirWeights_eq_allocMinVar ℐ hS hν₀ hcov₀]
    rw [Real.coe_toNNReal _ (allocMinVar_nonneg ℐ hS.posSemidef a hν₀), ← hsum_v]
    push_cast; rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  have hchar_main (N : ℕ) :
      charFun (μ_prob.map (fun ω ↦ ∑ I : ℐ, if 0 < ν₀ I.1 then blk I N ω else 0)) u =
        ∏ I ∈ s_pos, charFun (μ_prob.map (blk I N)) u := by
    rw [show (fun ω ↦ ∑ I : ℐ, if 0 < ν₀ I.1 then blk I N ω else 0) =
      fun ω ↦ ∑ I ∈ s_pos, blk I N ω from funext fun _ ↦ (Finset.sum_filter _ _).symm]
    rw [congrFun (((hind_N N).precomp Subtype.val_injective).charFun_map_fun_finsetSum_eq_prod
      (s := s_pos) (fun I _ ↦ hblk_aem I N)) u, Finset.prod_apply]
  rw [hprod_eq] at hprod; simpa only [Measure.map_id, hchar_main, blk, w₀, μ] using hprod

end AnscombeAndBlockCLT

end Papers.arxiv_2603_27414
