module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Fochesato, Han Wang, Antonis
   Papachristodoulou, Paul Goulart, "Synthesis of safety certificates for discrete-time
   uncertain systems via convex optimization", arXiv:2505.08559,
   https://arxiv.org/abs/2505.08559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08559.FiniteHorizon
public import Papers.arxiv_2505_08559.InfiniteHorizon

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.PosDef

/-!
# Counterexamples for Infinite-Horizon and Finite-Horizon Design (`arXiv:2505.08559` §3)

Genuine-carrier compiling counterexamples demonstrating why each statement discrepancy in
§3 of `arXiv:2505.08559` fails under the paper's own standing assumptions and requires the
repaired formulations in `InfiniteHorizon` and `FiniteHorizon`.

## Main declarations

- `Papers.arxiv_2505_08559.exists_infHorizon_not_max_volume`: volume suboptimality of `(8)`
  relative to invariant ellipsoids satisfying `(1)`–`(2)`.
- `Papers.arxiv_2505_08559.exists_geom_supermartingale_violates_sub_cond`: Lemma 3.5(iii)
  `h_{t+1} - h_t` condition fails on Example 1's geometric choices.
- `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_covLMI_missing_D`,
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_covLMI_fin_two`: covariance LMI
  `(14d)–(14e)` counterexamples on genuine 1D and 2D `IsDisturbanceLaw` processes.
- `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_offdiag_lmi`: off-diagonal block
  `(14f)` transpose discrepancy `Bᵀ Yᵀ` vs `Yᵀ Bᵀ`.
- `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_initLMI`: initial-set LMI `(14g)`
  `R / (1 - σ)` yields `b(x₀) ≥ 0` rather than `b(x₀) ≥ σ` and fails Theorem 3.7 at `T = 1`.
- `Papers.arxiv_2505_08559.exists_counterexample_alpha2_without_fallback`: Theorem 3.7 `α₂(η)`
  without the `η ≥ 1 / (1 - ψ)` fallback fails on a genuine `IsDisturbanceLaw` at `T = 2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_08559

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal InnerProductSpace MatrixOrder

section DisturbanceLawBuilders

private noncomputable def threePointMeasure (p0 pp : ℝ) : Measure (Fin 3) :=
  (ENNReal.ofReal p0) • Measure.dirac 0 + (ENNReal.ofReal pp) • Measure.dirac 1 +
    (ENNReal.ofReal pp) • Measure.dirac 2

private lemma isProbabilityMeasure_threePoint {p0 pp : ℝ} (hp0 : 0 ≤ p0) (hpp : 0 ≤ pp)
    (hsum : p0 + 2 * pp = 1) : IsProbabilityMeasure (threePointMeasure p0 pp) := by
  refine ⟨?_⟩
  simp only [threePointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 hpp, ← ENNReal.ofReal_add (add_nonneg hp0 hpp) hpp,
    show p0 + pp + pp = 1 by linarith, ENNReal.ofReal_one]

private noncomputable def threePointVec (r : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![r]
  | 2 => WithLp.toLp 2 ![-r]

private noncomputable def threePointProcess (r : ℝ) :
    ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω ↦ threePointVec r (ω t)

private lemma isDisturbanceLaw_threePoint {p0 pp : ℝ} (hp0 : 0 ≤ p0) (hpp : 0 ≤ pp) (r : ℝ)
    [IsProbabilityMeasure (threePointMeasure p0 pp)] :
    IsDisturbanceLaw (Measure.infinitePi fun _ ↦ threePointMeasure p0 pp)
      (threePointProcess r) ((‖|r| - (-|r|)‖₊ ^ 2) / 4) := by
  let μ := threePointMeasure p0 pp
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ ↦ μ
  have hm_g : Measurable (threePointVec r) := Measurable.of_discrete
  have hm_w : ∀ t, Measurable (threePointProcess r t) := fun t ↦ hm_g.comp (measurable_pi_apply t)
  have hind : iIndepFun (threePointProcess r) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ μ) (X := fun _ ↦ threePointVec r)
      fun _ ↦ hm_g
  have hmap : ∀ t, P.map (threePointProcess r t) = μ.map (threePointVec r) := fun t ↦ by
    rw [show threePointProcess r t = (threePointVec r) ∘ (fun ω : ℕ → Fin 3 ↦ ω t) from rfl,
      ← Measure.map_map hm_g (measurable_pi_apply t), Measure.infinitePi_map_eval]
  have hmean : ∀ t, ∫ ω, threePointProcess r t ω ∂P = 0 := fun t ↦ by
    have hmap_int : ∫ ω, threePointProcess r t ω ∂P = ∫ x, threePointVec r x ∂μ := by
      calc ∫ ω, threePointProcess r t ω ∂P
          = ∫ ω, threePointVec r ((fun ω : ℕ → Fin 3 ↦ ω t) ω) ∂P := rfl
        _ = ∫ x, threePointVec r x ∂(P.map (fun ω : ℕ → Fin 3 ↦ ω t)) :=
              (integral_map (measurable_pi_apply t).aemeasurable
                hm_g.aestronglyMeasurable).symm
        _ = ∫ x, threePointVec r x ∂μ := by rw [Measure.infinitePi_map_eval]
    rw [hmap_int, integral_fintype Integrable.of_finite]
    ext i; fin_cases i
    simp [Fin.sum_univ_three, μ, threePointMeasure, Measure.real, threePointVec, hp0, hpp]
  refine ⟨hm_w, hind, fun t ↦ (hmap t).trans (hmap 0).symm, hmean, fun t ↦ ?_⟩
  rw [ProbabilityTheory.isSubgaussianVec_iff_forall_norm_le_one]
  intro u hu
  have hnorm_vec : ∀ k : Fin 3, ‖threePointVec r k‖ ≤ |r| := fun k ↦ by
    fin_cases k <;>
      simp [threePointVec, EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hmem : ∀ ω, ⟪u, threePointProcess r t ω⟫_ℝ ∈ Set.Icc (-|r|) |r| := fun ω ↦ by
    have hcs := abs_real_inner_le_norm u (threePointProcess r t ω)
    exact abs_le.mp (hcs.trans
      ((mul_le_mul hu (hnorm_vec (ω t)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have hint_proj : ∫ ω, ⟪u, threePointProcess r t ω⟫_ℝ ∂P = 0 := by
    have hL : Integrable (threePointProcess r t) P :=
      Integrable.mono' (integrable_const |r|) (hm_w t).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hnorm_vec (ω t))
    calc ∫ ω, ⟪u, threePointProcess r t ω⟫_ℝ ∂P
        = (innerSL ℝ u) (∫ ω, threePointProcess r t ω ∂P) := (innerSL ℝ u).integral_comp_comm hL
      _ = 0 := by change ⟪u, ∫ ω, threePointProcess r t ω ∂P⟫_ℝ = 0; rw [hmean t, inner_zero_right]
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((continuous_const.inner continuous_id).measurable.comp (hm_w t)).aemeasurable
    (ae_of_all _ hmem) hint_proj
  have hpow : (‖|r| - (-|r|)‖₊ / 2) ^ 2 = (‖|r| - (-|r|)‖₊ ^ 2) / 4 := by
    rw [div_pow]; norm_num
  simpa only [Function.comp_def, id_eq, hpow] using hsg

private lemma disturbanceCov_threePoint {p0 pp : ℝ} (hp0 : 0 ≤ p0) (hpp : 0 ≤ pp) (r : ℝ)
    [IsProbabilityMeasure (threePointMeasure p0 pp)] :
    disturbanceCov (Measure.infinitePi fun _ ↦ threePointMeasure p0 pp)
      (threePointProcess r) = ![![2 * pp * r ^ 2]] := by
  let μ := threePointMeasure p0 pp
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ ↦ μ
  have hw := isDisturbanceLaw_threePoint hp0 hpp r
  have htr := hw.integral_inner_eq_trace 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hleft : ∫ ω, ⟪(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
      (threePointProcess r 0 ω), threePointProcess r 0 ω⟫_ℝ ∂P = 2 * pp * r ^ 2 := by
    have hfn : ∀ ω : ℕ → Fin 3, ⟪(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
          (threePointProcess r 0 ω), threePointProcess r 0 ω⟫_ℝ =
        ⟪threePointVec r (ω 0), threePointVec r (ω 0)⟫_ℝ := fun ω ↦ by
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.one_mulVec,
        threePointProcess, PiLp.inner_apply]
      simp [dotProduct, sq]
    simp_rw [hfn]
    let f : Fin 3 → ℝ := fun x ↦ ⟪threePointVec r x, threePointVec r x⟫_ℝ
    have hmap_int : ∫ ω : ℕ → Fin 3, f (ω 0) ∂P = ∫ x : Fin 3, f x ∂μ := by
      calc ∫ ω, f ((fun g : ℕ → Fin 3 ↦ g 0) ω) ∂P
          = ∫ x, f x ∂(P.map (fun g : ℕ → Fin 3 ↦ g 0)) :=
              (integral_map (measurable_pi_apply 0).aemeasurable
                Measurable.of_discrete.aestronglyMeasurable).symm
        _ = ∫ x, f x ∂μ := by rw [Measure.infinitePi_map_eval]
    change ∫ ω : ℕ → Fin 3, f (ω 0) ∂P = _
    rw [hmap_int, integral_fintype Integrable.of_finite]
    simp [f, Fin.sum_univ_three, μ, threePointMeasure, Measure.real, threePointVec,
      hp0, hpp, EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sq_sqrt (sq_nonneg r), sq_abs]
    ring
  have hright : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * disturbanceCov P (threePointProcess r)).trace =
      disturbanceCov P (threePointProcess r) 0 0 := by simp [Matrix.trace]
  rw [hleft, hright] at htr
  ext i j; fin_cases i; fin_cases j; exact htr.symm

private noncomputable def rademacherSeqProcess :
    ℕ → (ℕ → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
  fun t ω ↦ rademacherEuclideanVec (Fin 2) (ω t)

private lemma isDisturbanceLaw_rademacherSeq :
    IsDisturbanceLaw (Measure.infinitePi fun _ ↦ rademacherProductMeasure (Fin 2))
      rademacherSeqProcess 1 := by
  let μ := rademacherProductMeasure (Fin 2)
  let P : Measure (ℕ → Fin 2 → Bool) := Measure.infinitePi fun _ ↦ μ
  have hm_g : Measurable (rademacherEuclideanVec (Fin 2)) := Measurable.of_discrete
  have hm_w : ∀ t, Measurable (rademacherSeqProcess t) := fun t ↦ hm_g.comp (measurable_pi_apply t)
  have hind : iIndepFun rademacherSeqProcess P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ μ)
      (X := fun _ ↦ rademacherEuclideanVec (Fin 2)) fun _ ↦ hm_g
  have hmap : ∀ t, P.map (rademacherSeqProcess t) = μ.map (rademacherEuclideanVec (Fin 2)) :=
    fun t ↦ by
      rw [show rademacherSeqProcess t = (rademacherEuclideanVec (Fin 2)) ∘ (fun ω ↦ ω t) from rfl,
        ← Measure.map_map hm_g (measurable_pi_apply t), Measure.infinitePi_map_eval]
  have hsubg : ∀ t, IsSubgaussianVec (rademacherSeqProcess t) 1 P := fun t u ↦ by
    have h0 := isSubgaussianVec_rademacherEuclideanVec (Fin 2) u
    have hmgf : ∀ s, mgf (fun ω ↦ ⟪u, rademacherSeqProcess t ω⟫_ℝ) P s =
        mgf (fun x ↦ ⟪u, rademacherEuclideanVec (Fin 2) x⟫_ℝ) μ s := fun s ↦ by
      let g_s : (Fin 2 → Bool) → ℝ :=
        fun x ↦ Real.exp (s * ⟪u, rademacherEuclideanVec (Fin 2) x⟫_ℝ)
      rw [mgf, mgf]
      calc ∫ ω, Real.exp (s * ⟪u, rademacherSeqProcess t ω⟫_ℝ) ∂P
          = ∫ ω, g_s ((fun ω : ℕ → Fin 2 → Bool ↦ ω t) ω) ∂P := rfl
        _ = ∫ x, g_s x ∂(P.map (fun ω : ℕ → Fin 2 → Bool ↦ ω t)) :=
              (integral_map (measurable_pi_apply t).aemeasurable
                Measurable.of_discrete.aestronglyMeasurable).symm
        _ = ∫ x, g_s x ∂μ := by rw [Measure.infinitePi_map_eval]
    refine ⟨fun s ↦ ?_, fun s ↦ (hmgf s).trans_le (h0.mgf_le s)⟩
    let g_s : (Fin 2 → Bool) → ℝ :=
      fun x ↦ Real.exp (s * ⟪u, rademacherEuclideanVec (Fin 2) x⟫_ℝ)
    have h1 : Integrable g_s (P.map (fun ω : ℕ → Fin 2 → Bool ↦ ω t)) := by
      rw [Measure.infinitePi_map_eval]; exact h0.integrable_exp_mul s
    exact (integrable_map_measure (g := g_s) Measurable.of_discrete.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).mp h1
  have hmean : ∀ t, ∫ ω, rademacherSeqProcess t ω ∂P = 0 := fun t ↦ by
    ext j
    have hint_P : Integrable (rademacherSeqProcess t) P :=
      Integrable.mono' (integrable_const (Real.sqrt 2)) (hm_w t).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          change ‖rademacherEuclideanVec (Fin 2) (ω t)‖ ≤ Real.sqrt 2
          rw [norm_rademacherEuclideanVec]; simp)
    have hproj : (EuclideanSpace.proj j) (∫ ω, rademacherSeqProcess t ω ∂P) =
        ∫ ω, (EuclideanSpace.proj j) (rademacherSeqProcess t ω) ∂P :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hint_P).symm
    change (EuclideanSpace.proj j) (∫ ω, rademacherSeqProcess t ω ∂P) = 0
    rw [hproj]
    exact (hsubg t).hasSubgaussianMGF_coord_euclideanSpace j |>.integral_eq_zero
  refine ⟨hm_w, hind, fun t ↦ (hmap t).trans (hmap 0).symm, hmean, hsubg⟩

private lemma disturbanceCov_rademacherSeq :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) *
      disturbanceCov (Measure.infinitePi fun _ ↦ rademacherProductMeasure (Fin 2))
        rademacherSeqProcess).trace = 2 := by
  let P : Measure (ℕ → Fin 2 → Bool) :=
    Measure.infinitePi fun _ ↦ rademacherProductMeasure (Fin 2)
  have hw := isDisturbanceLaw_rademacherSeq
  rw [← hw.integral_inner_eq_trace 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)]
  have hfn : (fun ω : ℕ → Fin 2 → Bool ↦
      ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (rademacherSeqProcess 0 ω),
        rademacherSeqProcess 0 ω⟫_ℝ) = fun _ ↦ (2 : ℝ) := by
    ext ω
    rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.one_mulVec,
      rademacherSeqProcess]
    have hinner : (rademacherEuclideanVec (Fin 2) (ω 0)).ofLp ⬝ᵥ
          (rademacherEuclideanVec (Fin 2) (ω 0)).ofLp =
        ‖rademacherEuclideanVec (Fin 2) (ω 0)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    rw [hinner, norm_rademacherEuclideanVec]
    norm_num
  rw [hfn, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma disturbanceCov_rademacherSeq_eq_one :
    disturbanceCov (Measure.infinitePi fun _ ↦ rademacherProductMeasure (Fin 2))
      rademacherSeqProcess = 1 := by
  let μ := rademacherProductMeasure (Fin 2)
  let P : Measure (ℕ → Fin 2 → Bool) := Measure.infinitePi fun _ ↦ μ
  have hw := isDisturbanceLaw_rademacherSeq
  have hmeas : Measurable (fun ω : ℕ → Fin 2 → Bool ↦ ω 0) := measurable_pi_apply 0
  have hsmul : ∀ (c : ℝ≥0) (y : ℝ≥0∞), c • y = (c : ℝ≥0∞) * y := fun _ _ ↦ rfl
  have hcell : ∀ x : Fin 2 → Bool, μ.real {x} = 1 / 4 := fun x ↦ by
    let p0 : unitInterval := ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    have h1 : (unitInterval.toNNReal p0 : ℝ) = 1 / 2 := rfl
    have h2 : (unitInterval.toNNReal (unitInterval.symm p0) : ℝ) = 1 / 2 := by
      change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num
    have hpi : μ {x} = ∏ k : Fin 2, ProbabilityTheory.bernoulliMeasure true false p0 {x k} := by
      dsimp only [μ]
      rw [ProbabilityTheory.rademacherProductMeasure_def, ← Set.univ_pi_singleton, Measure.pi_pi]
    have hbit : ∀ k : Fin 2,
        ProbabilityTheory.bernoulliMeasure true false p0 {x k} =
          ENNReal.ofReal (1 / 2) := fun k ↦ by
      rw [ProbabilityTheory.bernoulliMeasure_def, add_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, hsmul, hsmul]
      cases x k <;>
        (simp only [Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff,
          Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true, mul_zero,
          zero_add, add_zero]
         apply (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top (by simp)).mp
         rw [ENNReal.coe_toReal]
         simp [h1, h2, ENNReal.toReal_inv, ENNReal.toReal_ofNat])
    simp only [Measure.real, hpi, hbit, Fin.prod_univ_two,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx : x = ![x 0, x 1] := by ext k; fin_cases k <;> rfl
    rw [hx]
    cases x 0 <;> cases x 1 <;> simp
  ext i j
  have htr := hw.integral_inner_eq_trace 0 (Matrix.single j i (1 : ℝ))
  have hleft :
      ∫ ω, ⟪(Matrix.single j i (1 : ℝ)).toEuclideanLin (rademacherSeqProcess 0 ω),
        rademacherSeqProcess 0 ω⟫_ℝ ∂P =
        ∑ x : Fin 2 → Bool, (1 / 4 : ℝ) *
          ((if x j then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)) := by
    let f : (Fin 2 → Bool) → ℝ := fun x ↦
      (if x j then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)
    have hfn : (fun ω : ℕ → Fin 2 → Bool ↦
        ⟪(Matrix.single j i (1 : ℝ)).toEuclideanLin (rademacherSeqProcess 0 ω),
          rademacherSeqProcess 0 ω⟫_ℝ) = fun ω ↦ f (ω 0) := by
      ext ω
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_dotProduct, rademacherSeqProcess]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [f]; simp [dotProduct, Matrix.mulVec, Matrix.single, Fin.sum_univ_two,
          ProbabilityTheory.rademacherEuclideanVec_apply])
    rw [hfn]
    have hmap : ∫ ω : ℕ → Fin 2 → Bool, f (ω 0) ∂P = ∫ x : Fin 2 → Bool, f x ∂μ := by
      calc ∫ ω, f ((fun g : ℕ → Fin 2 → Bool ↦ g 0) ω) ∂P
          = ∫ x, f x ∂(P.map (fun g : ℕ → Fin 2 → Bool ↦ g 0)) :=
              (integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
        _ = ∫ x, f x ∂μ := by rw [Measure.infinitePi_map_eval]
    rw [hmap, integral_fintype Integrable.of_finite]
    simp only [hcell, smul_eq_mul, f]
  have hright : ((Matrix.single j i (1 : ℝ)) * disturbanceCov P rademacherSeqProcess).trace =
      disturbanceCov P rademacherSeqProcess i j := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]
  rw [hleft, hright, huniv] at htr
  fin_cases i <;> fin_cases j <;> (simp at htr ⊢; linarith)

end DisturbanceLawBuilders

/-! ### 1. Theorem 3.3(3): Infinite-Horizon Volume Suboptimality -/

section InfiniteHorizonVolume

private lemma det_le_quarter_of_isInfHorizonFeasible {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    {Y : Matrix (Fin 1) (Fin 2) ℝ}
    (hFeas : IsInfHorizonFeasible !![(0 : ℝ), 1; 0, 0] (0 : Matrix (Fin 2) (Fin 1) ℝ)
      ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (![Pi.single 0 1, Pi.single 0 (-1), Pi.single 1 1, Pi.single 1 (-1)] : Fin 4 → Fin 2 → ℝ)
      (1 / 2) (1 / 4) Ω Y) : Ω.det ≤ 1 / 4 := by
  have hΩ : Ω.PosDef := hFeas.1
  have h_inv_le := quadForm_inv_step_sub_le_of_infHorizonInvarianceLMI hΩ hFeas.2.1
    (WithLp.toLp 2 ![0, 1]) 0
  dsimp only at h_inv_le
  have hx' : ((!![(0 : ℝ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin !₂[0, 1] +
      (0 : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin (linearFeedback Ω Y !₂[0, 1]) +
      ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin 0).ofLp = ![1, 0] := by
    change !![(0 : ℝ), 1; 0, 0] *ᵥ ![0, 1] + (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ
        (linearFeedback Ω Y !₂[0, 1]).ofLp +
      ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ 0 = ![1, 0]
    ext i; fin_cases i <;> simp
  rw [hx'] at h_inv_le
  have hstep : ![1, (0 : ℝ)] ⬝ᵥ Ω⁻¹ *ᵥ ![1, 0] ≤ (1 / 4 : ℝ) * (![0, 1] ⬝ᵥ Ω⁻¹ *ᵥ ![0, 1]) := by
    change ![1, (0 : ℝ)] ⬝ᵥ Ω⁻¹ *ᵥ ![1, 0] - (1 - 1 / 2) * (![0, 1] ⬝ᵥ Ω⁻¹ *ᵥ ![0, 1]) ≤
      (1 / 4 : ℝ) * ((0 : Fin 2 → ℝ) ⬝ᵥ 0 - ![0, 1] ⬝ᵥ Ω⁻¹ *ᵥ ![0, 1]) at h_inv_le
    rw [dotProduct_zero, zero_sub] at h_inv_le
    linarith
  have h00 : (![1, (0 : ℝ)] ⬝ᵥ Ω⁻¹ *ᵥ ![1, 0]) = Ω⁻¹ 0 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have h11 : (![0, (1 : ℝ)] ⬝ᵥ Ω⁻¹ *ᵥ ![0, 1]) = Ω⁻¹ 1 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [h00, h11] at hstep
  have hinv_eq : Ω⁻¹ = Ω.det⁻¹ • Ω.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet_pos : 0 < Ω.det := hΩ.det_pos
  have hinv00 : Ω⁻¹ 0 0 = Ω 1 1 / Ω.det := by
    rw [hinv_eq, Matrix.smul_apply, Matrix.adjugate_fin_two, smul_eq_mul, div_eq_inv_mul]; simp
  have hinv11 : Ω⁻¹ 1 1 = Ω 0 0 / Ω.det := by
    rw [hinv_eq, Matrix.smul_apply, Matrix.adjugate_fin_two, smul_eq_mul, div_eq_inv_mul]; simp
  rw [hinv00, hinv11, mul_div_assoc', div_le_div_iff_of_pos_right hdet_pos] at hstep
  have hq : 4 * Ω 1 1 ≤ Ω 0 0 := by linarith
  have hsafe0 := hFeas.2.2.2 0
  simp only [Matrix.cons_val_zero, dotProduct, Matrix.mulVec, Pi.single_apply, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, add_zero, mul_one, one_mul] at hsafe0
  have hsym : Ω 1 0 = Ω 0 1 := (hΩ.isHermitian.isSymm.apply 1 0).symm
  have hdet_eq : Ω.det = Ω 0 0 * Ω 1 1 - Ω 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsym]; ring
  nlinarith [sq_nonneg (Ω 0 1), hΩ.diag_pos (i := 1)]

/-- **Counterexample to infinite-horizon volume maximality over all invariant ellipsoids**:
for `A = [[0, 1], [0, 0]]`, `B = 0`, `D = (1/10) • 1`, `β = 1/2`, `λ = 1/4`, the infinite-horizon
SDP is strictly feasible (`Ω₁ = diag(1, 1/8)`), yet every feasible solution has strictly smaller
ellipsoid volume than the valid invariant ellipsoid `Ω₂ = diag(1, 1/2)`. -/
theorem exists_infHorizon_not_max_volume :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := (16 : ℝ) • 1
    let a : Fin 4 → Fin 2 → ℝ :=
      ![Pi.single 0 1, Pi.single 0 (-1), Pi.single 1 1, Pi.single 1 (-1)]
    (∃ Ω₁ Y₁, IsInfHorizonFeasible A B D R a (1 / 2) (1 / 4) Ω₁ Y₁) ∧
      (∃ Ω₂ Y₂, Ω₂.PosDef ∧
        IsRobustInvariantStep A B D (linearFeedback Ω₂ Y₂) Ω₂ ∧
        ellipsoidalInitSet R 0 ⊆ Matrix.quadraticEllipsoid 0 Ω₂ ∧
        Matrix.quadraticEllipsoid 0 Ω₂ ⊆ polytopicSafeSet a ∧
        ∀ Ω Y, IsInfHorizonFeasible A B D R a (1 / 2) (1 / 4) Ω Y →
          volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin 2)) Ω) <
            volume (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin 2)) Ω₂)) := by
  intro A B D R a
  let Ω₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 8 : ℝ)]
  let Ω₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
  have hΩ₁ : Ω₁.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hΩ₂ : Ω₂.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  refine ⟨⟨Ω₁, 0, hΩ₁, ?_, ?_, fun j ↦ ?_⟩,
      ⟨Ω₂, 0, hΩ₂, ?_, ?_, ?_, fun Ω Y hFeas ↦ ?_⟩⟩
  · rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨infHorizonInvarianceLMI_isSymm A B D (1 / 2) (1 / 4) hΩ₁.isHermitian.isSymm 0,
      fun v ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      infHorizonInvarianceLMI_inl_inl_inl_inl, infHorizonInvarianceLMI_inl_inl_inl_inr,
      infHorizonInvarianceLMI_inl_inr_inl_inl, infHorizonInvarianceLMI_inl_inr_inl_inr,
      infHorizonInvarianceLMI_inl_inl_inr, infHorizonInvarianceLMI_inl_inr_inr,
      infHorizonInvarianceLMI_inr_inl_inl, infHorizonInvarianceLMI_inr_inl_inr,
      infHorizonInvarianceLMI_inr_inr, A, B, D, Ω₁, Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.zero_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]; norm_num
    nlinarith [sq_nonneg (v (.inl (.inl 0))),
      sq_nonneg (v (.inl (.inl 1)) - 4 * v (.inr 0)),
      sq_nonneg (5 * v (.inl (.inr 0)) - 2 * v (.inr 0)),
      sq_nonneg (5 * v (.inl (.inr 1)) - 2 * v (.inr 1)),
      sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [R, Ω₁]),
      fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.isValue, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, R, Ω₁, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; norm_num
    nlinarith [sq_nonneg (4 * v (.inl 0) + (1 / 4 : ℝ) * v (.inr 0)),
      sq_nonneg (4 * v (.inl 1) + (1 / 4 : ℝ) * v (.inr 1)),
      sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
  · fin_cases j <;>
      simp [a, Ω₁, dotProduct, Matrix.mulVec, Pi.single_apply] <;> norm_num
  · intro x hx w hw
    rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero] at hx ⊢
    rw [mem_unitBallSupport_iff] at hw
    have hΩ₂_inv : Ω₂⁻¹ = Matrix.diagonal ![1, (2 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₂]
    have hfb : linearFeedback Ω₂ (0 : Matrix (Fin 1) (Fin 2) ℝ) x = 0 := by
      ext i; simp [linearFeedback_ofLp]
    rw [hfb, map_zero, add_zero, hΩ₂_inv]
    rw [hΩ₂_inv] at hx
    have hx' : x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2 ≤ 1 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_two,
        Fin.isValue] at hx
      norm_num at hx; linarith
    have hw' : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 ≤ 1 := by
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue] at hw; linarith
    have hnext0 : (A.toEuclideanLin x + D.toEuclideanLin w).ofLp 0 =
        x.ofLp 1 + (1 / 10 : ℝ) * w.ofLp 0 := by
      change (A *ᵥ x.ofLp + D *ᵥ w.ofLp) 0 = _
      simp [A, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hnext1 : (A.toEuclideanLin x + D.toEuclideanLin w).ofLp 1 = (1 / 10 : ℝ) * w.ofLp 1 := by
      change (A *ᵥ x.ofLp + D *ᵥ w.ofLp) 1 = _
      simp [A, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue]
    norm_num [hnext0, hnext1]
    nlinarith [sq_nonneg (x.ofLp 1 - 4 * w.ofLp 0), sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
  · intro x hx
    rw [mem_ellipsoidalInitSet_iff] at hx
    rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero]
    have hΩ₂_inv : Ω₂⁻¹ = Matrix.diagonal ![1, (2 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₂]
    rw [hΩ₂_inv]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, R] at hx ⊢
    norm_num at hx ⊢
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  · rw [quadraticEllipsoid_subset_polytopicSafeSet_iff hΩ₂]
    intro j; fin_cases j <;>
      simp [a, Ω₂, dotProduct, Matrix.mulVec, Pi.single_apply] <;> norm_num
  · have hdet_lt : Ω.det < Ω₂.det := by
      have h1 := det_le_quarter_of_isInfHorizonFeasible hFeas
      have h2 : Ω₂.det = 1 / 2 := by simp [Ω₂]
      linarith
    rw [volume_quadraticEllipsoid_eq hFeas.1, volume_quadraticEllipsoid_eq hΩ₂]
    have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hntop : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne
    rw [mul_comm _ (volume _), mul_comm _ (volume _)]
    exact ENNReal.mul_lt_mul_right hpos.ne' hntop
      ((ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr hΩ₂.det_pos)).mpr
        (Real.sqrt_lt_sqrt hFeas.1.det_pos.le hdet_lt))

end InfiniteHorizonVolume

/-! ### 2. Lemma 3.5(iii), Covariance LMI `(14d)–(14e)`, Off-Diagonal `(14f)`, Init `(14g)` -/

section FiniteHorizonErrata

/-- **Counterexample to difference-form supermartingale summand bound**: for geometric choices
`g i = η` and `h i = ψ * η ^ i` with `ψ > 0` and `η > 1`, `(∏ g i) * ψ ≤ h (t + 1) - h t` fails
for every `t`, whereas `(∏ g i) * ψ ≤ h (t + 1)` holds with equality. -/
theorem exists_geom_supermartingale_violates_sub_cond {ψ η : ℝ} (hψ : 0 < ψ) (hη : 1 < η) (t : ℕ) :
    let g : ℕ → ℝ := fun _ ↦ η
    let h : ℕ → ℝ := fun i ↦ ψ * η ^ i
    ¬ ((∏ i ∈ Finset.Icc 1 (t + 1), g i) * ψ ≤ h (t + 1) - h t) ∧
      (∏ i ∈ Finset.Icc 1 (t + 1), g i) * ψ ≤ h (t + 1) := by
  intro g h
  have hprod : ∏ i ∈ Finset.Icc 1 (t + 1), g i = η ^ (t + 1) := by
    simp [g, Finset.prod_const, Nat.card_Icc]
  have hpow_pos : 0 < ψ * η ^ t := mul_pos hψ (pow_pos (by linarith) t)
  rw [hprod]
  exact ⟨fun hle ↦ by dsimp [h] at hle; linarith, by dsimp [h]; linarith⟩

/-- **Counterexample to unrepaired covariance LMI (omitted `D` in 1D)**: under standing bounds
`0 < β < 1`, `β - 1 < δ ≤ β`, and the closed-loop invariance LMI, `D = 2 • 1`, `Ω = 2 • 1`,
`lam = 1/2` satisfies `fromBlocks (lam • 1) S^{1/2} ★ Ω ⪰ 0` and `lam ≤ β - δ = 1/2`, yet
`SatisfiesStochasticCBF` fails (`Tr(Dᵀ Ω⁻¹ D S) = 2 > 1/2`). -/
theorem exists_counterexample_unrepaired_covLMI_missing_D :
    ∃ (Ωs : Type) (_ : MeasurableSpace Ωs) (P : Measure Ωs) (_ : IsProbabilityMeasure P)
      (w : ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (c : ℝ≥0) (hw : IsDisturbanceLaw P w c)
      (A B D Ω : Matrix (Fin 1) (Fin 1) ℝ) (Y : Matrix (Fin 1) (Fin 1) ℝ) (β δ lam : ℝ),
      0 < β ∧ β < 1 ∧ β - 1 < δ ∧ δ ≤ β ∧ Ω.PosDef ∧ 0 ≤ lam ∧ lam ≤ β - δ ∧
      0 ≤ Matrix.fromBlocks (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (CFC.sqrt (disturbanceCov P w)) (CFC.sqrt (disturbanceCov P w)) Ω ∧
      0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
      ¬ SatisfiesStochasticCBF A B D (linearFeedback Ω Y) 0 P w hw.1 Ω β δ 1 := by
  have : IsProbabilityMeasure (threePointMeasure 0 (1 / 2)) :=
    isProbabilityMeasure_threePoint le_rfl (by norm_num) (by norm_num)
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ ↦ threePointMeasure 0 (1 / 2)
  have hw :=
    isDisturbanceLaw_threePoint (p0 := 0) (pp := 1 / 2) le_rfl (by norm_num) 1
  have hcov : disturbanceCov P (threePointProcess 1) = 1 := by
    rw [disturbanceCov_threePoint le_rfl (by norm_num) 1]
    ext i j; fin_cases i; fin_cases j; norm_num
  let Ω : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hΩ : Ω.PosDef := Matrix.PosDef.one.smul (by norm_num)
  refine ⟨ℕ → Fin 3, inferInstance, P, inferInstance, threePointProcess 1, _, hw,
    0, 0, (2 : ℝ) • 1, Ω, 0, 3 / 4, 1 / 4, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, hΩ, by norm_num, by norm_num, ?_, ?_,
    fun hcbf ↦ ?_⟩
  · rw [hcov, CFC.sqrt_one, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [Ω, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Ω]; norm_num
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * v (.inl 0) + v (.inr 0)), sq_nonneg (v (.inr 0))]
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [Ω, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.mul_apply, Matrix.zero_mul, Matrix.transpose_zero,
      Matrix.zero_apply, add_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Ω]
    norm_num
    nlinarith [sq_nonneg (v (.inl 0)), sq_nonneg (v (.inr 0))]
  · have hq := (satisfiesStochasticCBF_iff_condExp_quadForm_le (fun k _ ↦
      integrable_quadForm_closedLoopTraj_linearFeedback (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
        ((2 : ℝ) • 1) Ω 0 0 hw Ω⁻¹ (k + 1))).mp hcbf 0 zero_lt_one
    have hcond := condExp_quadForm_closedLoopTraj_linearFeedback (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • 1) hΩ 0 0 hw 0
    have hΩinv : Ω⁻¹ = (1 / 2 : ℝ) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Ω]
    have hae : ∀ᵐ ω ∂P, (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
          Ω⁻¹ * ((2 : ℝ) • 1) *
          disturbanceCov P (threePointProcess 1)).trace ≤ (3 / 4 - 1 / 4) := by
      filter_upwards [hq, hcond] with ω h1 h2
      rw [h2] at h1
      simpa only [closedLoopTraj_zero, inner_zero_left, mul_zero, zero_add] using h1
    obtain ⟨_, hω⟩ := hae.exists
    rw [hcov, hΩinv] at hω
    simp [Matrix.trace] at hω; norm_num at hω

/-- **Counterexample to unrepaired covariance LMI (scalar `λ I` in 2D)**: with `D = 1`, `Ω = 2 • 1`,
`β = 3/4`, `δ = 1/4`, and a genuine 2D i.i.d. Rademacher `IsDisturbanceLaw` (`S = 1 ≻ 0`),
`λ = 1/2` satisfies `fromBlocks (λ I) S^{1/2} ★ Ω ⪰ 0`, `λ ≤ β - δ`, and the invariance LMI,
yet `SatisfiesStochasticCBF` fails because `Tr(Dᵀ Ω⁻¹ D S) = 1 > 1/2`. -/
theorem exists_counterexample_unrepaired_covLMI_fin_two :
    ∃ (Ωs : Type) (_ : MeasurableSpace Ωs) (P : Measure Ωs) (_ : IsProbabilityMeasure P)
      (w : ℕ → Ωs → EuclideanSpace ℝ (Fin 2)) (c : ℝ≥0) (hw : IsDisturbanceLaw P w c)
      (A B D Ω : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin 2) ℝ) (β δ lam : ℝ),
      D = 1 ∧ (disturbanceCov P w).PosDef ∧
      0 < β ∧ β < 1 ∧ β - 1 < δ ∧ δ ≤ β ∧ Ω.PosDef ∧ 0 ≤ lam ∧ lam ≤ β - δ ∧
      0 ≤ Matrix.fromBlocks (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (CFC.sqrt (disturbanceCov P w)) (CFC.sqrt (disturbanceCov P w)) Ω ∧
      0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
      ¬ SatisfiesStochasticCBF A B D (linearFeedback Ω Y) 0 P w hw.1 Ω β δ 1 := by
  let P : Measure (ℕ → Fin 2 → Bool) := Measure.infinitePi fun _ ↦ rademacherProductMeasure (Fin 2)
  have hw := isDisturbanceLaw_rademacherSeq
  have hS : disturbanceCov P rademacherSeqProcess = 1 :=
    disturbanceCov_rademacherSeq_eq_one
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hΩ : Ω.PosDef := Matrix.PosDef.one.smul (by norm_num)
  refine ⟨ℕ → Fin 2 → Bool, inferInstance, P, inferInstance, rademacherSeqProcess, 1, hw,
    0, 0, 1, Ω, 0, 3 / 4, 1 / 4, 1 / 2, rfl, hS ▸ Matrix.PosDef.one,
    by norm_num, by norm_num, by norm_num, by norm_num, hΩ, by norm_num, by norm_num, ?_, ?_,
    fun hcbf ↦ ?_⟩
  · rw [hS, CFC.sqrt_one, Matrix.nonneg_iff_posSemidef,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [Ω, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.isValue, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Ω]
    norm_num
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * v (.inl 0) + v (.inr 0)), sq_nonneg (v (.inr 0)),
      sq_nonneg ((1 / 2 : ℝ) * v (.inl 1) + v (.inr 1)), sq_nonneg (v (.inr 1))]
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [Ω, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.isValue, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Matrix.zero_mul, Matrix.transpose_zero, Matrix.zero_apply, add_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Ω]
    norm_num
    nlinarith [sq_nonneg (v (.inl 0)), sq_nonneg (v (.inl 1)),
      sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
  · have hq := (satisfiesStochasticCBF_iff_condExp_quadForm_le (fun k _ ↦
      integrable_quadForm_closedLoopTraj_linearFeedback (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 Ω 0 0
        hw Ω⁻¹ (k + 1))).mp hcbf 0 zero_lt_one
    have hcond := condExp_quadForm_closedLoopTraj_linearFeedback (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 hΩ 0 0 hw 0
    have hΩinv : Ω⁻¹ = (1 / 2 : ℝ) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ω]
    have hae : ∀ᵐ ω ∂P,
        (Ω⁻¹ * disturbanceCov P rademacherSeqProcess).trace ≤ (3 / 4 - 1 / 4 : ℝ) := by
      filter_upwards [hq, hcond] with ω h1 h2
      rw [h2] at h1
      simpa [P, closedLoopTraj_zero] using h1
    obtain ⟨_, hω⟩ := hae.exists
    rw [hS, hΩinv, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at hω
    norm_num at hω

/-- **Counterexample to off-diagonal LMI transpose error**: using `Bᵀ * Yᵀ` instead of `Yᵀ * Bᵀ`
accepts `A = 0, B = !![1, 0; 0, 0], Y = !![0, 4; 0, 0], Ω = 1, β = 1/2, δ = 0, D = (1/10) • 1`
(since `Bᵀ * Yᵀ = 0`), while `SatisfiesStochasticCBF` fails at `x₀ = (0, 1/2)`. -/
theorem exists_counterexample_unrepaired_offdiag_lmi :
    ∃ (Ωs : Type) (_ : MeasurableSpace Ωs) (P : Measure Ωs) (_ : IsProbabilityMeasure P)
      (w : ℕ → Ωs → EuclideanSpace ℝ (Fin 2)) (c : ℝ≥0) (hw : IsDisturbanceLaw P w c)
      (A B D Ω Y : Matrix (Fin 2) (Fin 2) ℝ) (β δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < β ∧ β < 1 ∧ β - 1 < δ ∧ δ ≤ β ∧
      Ω.PosDef ∧ (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace ≤ β - δ ∧
      0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Ω * Aᵀ + Bᵀ * Yᵀ) (Ω * Aᵀ + Bᵀ * Yᵀ)ᵀ Ω ∧
      ¬ SatisfiesStochasticCBF A B D (linearFeedback Ω Y) x₀ P w hw.1 Ω β δ 1 := by
  let P : Measure (ℕ → Fin 2 → Bool) := Measure.infinitePi fun _ ↦ rademacherProductMeasure (Fin 2)
  have hw := isDisturbanceLaw_rademacherSeq
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, 4; 0, 0]
  let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  have hBY : Bᵀ * Yᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Y, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨ℕ → Fin 2 → Bool, inferInstance, P, inferInstance, rademacherSeqProcess, 1, hw,
    0, B, D, 1, Y, 1 / 2, 0, x₀, by norm_num, by norm_num, by norm_num, by norm_num,
    Matrix.PosDef.one, ?_, ?_, fun hcbf ↦ ?_⟩
  · have htr_eq : (Dᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * D *
        disturbanceCov P rademacherSeqProcess).trace =
        (1 / 100 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) *
          disturbanceCov P rademacherSeqProcess).trace := by
      simp [D, Matrix.trace_smul]; ring
    rw [htr_eq, disturbanceCov_rademacherSeq]; norm_num
  · rw [Matrix.transpose_zero, Matrix.mul_zero, zero_add, hBY, Matrix.transpose_zero,
      Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.isValue, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul]
    norm_num
    nlinarith [sq_nonneg (v (.inl 0)), sq_nonneg (v (.inl 1)),
      sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
  · have hq := (satisfiesStochasticCBF_iff_condExp_quadForm_le (fun k _ ↦
      integrable_quadForm_closedLoopTraj_linearFeedback (0 : Matrix (Fin 2) (Fin 2) ℝ) B D 1 Y
        x₀ hw 1⁻¹ (k + 1))).mp hcbf 0 zero_lt_one
    have hcond := condExp_quadForm_closedLoopTraj_linearFeedback (0 : Matrix (Fin 2) (Fin 2) ℝ) B D
      Matrix.PosDef.one Y x₀ hw 0
    have htr_pos : (Dᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * D *
        disturbanceCov P rademacherSeqProcess).trace = 1 / 50 := by
      have htr_eq : (Dᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * D *
          disturbanceCov P rademacherSeqProcess).trace =
          (1 / 100 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) *
            disturbanceCov P rademacherSeqProcess).trace := by
        simp [D, Matrix.trace_smul]; ring
      rw [htr_eq, disturbanceCov_rademacherSeq]; norm_num
    have hae : ∀ᵐ ω ∂P, ⟪x₀, ((0 + B * (Y * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹))ᵀ * 1⁻¹ *
          (0 + B * (Y * 1⁻¹))).toEuclideanLin x₀⟫_ℝ +
          (Dᵀ * 1⁻¹ * D * disturbanceCov P rademacherSeqProcess).trace ≤
        (1 - 1 / 2) * ⟪x₀, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin x₀⟫_ℝ + (1 / 2 - 0) := by
      filter_upwards [hq, hcond] with ω h1 h2
      rw [h2] at h1
      simpa only [closedLoopTraj_zero] using h1
    obtain ⟨_, hω⟩ := hae.exists
    have hmat : ((0 + B * (Y * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹))ᵀ * 1⁻¹ *
        (0 + B * (Y * 1⁻¹))) = !![0, 0; 0, (16 : ℝ)] := by
      rw [inv_one]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Y, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [htr_pos, hmat, inv_one, Matrix.inner_toEuclideanLin_eq_dotProduct,
      Matrix.inner_toEuclideanLin_eq_dotProduct] at hω
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, x₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hω
    norm_num at hω

/-- **Counterexample to initial-set LMI rescaling `R / (1 - σ)`**: using `(1 / (1 - σ)) • R`
yields only `b(x₀) ≥ 0` instead of `b(x₀) ≥ σ`, allowing `x₀ ∈ ℐ` to violate the claimed
`(1 - α)`-safety bound at `T = 1` under a genuine 1D `IsDisturbanceLaw` for every
`η ∈ (1, 1 / (1 - β)]`. -/
theorem exists_counterexample_unrepaired_initLMI :
    ∃ (Ωs : Type) (_ : MeasurableSpace Ωs) (P : Measure Ωs) (_ : IsProbabilityMeasure P)
      (w : ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (c : ℝ≥0)
      (A B D R Ω Y : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin 2 → Fin 1 → ℝ) (β δ σ : ℝ),
      IsDisturbanceLaw P w c ∧ 0 < β ∧ β < 1 ∧ β - 1 < δ ∧ δ ≤ β ∧
      0 < σ ∧ σ < 1 ∧ R.PosDef ∧ Ω.PosDef ∧
      (∃ Λ, 0 ≤ Matrix.fromBlocks Λ (D * CFC.sqrt (disturbanceCov P w))ᵀ
        (D * CFC.sqrt (disturbanceCov P w)) Ω ∧ Λ.trace ≤ β - δ) ∧
      0 ≤ Matrix.fromBlocks ((1 - β) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
      0 ≤ Matrix.fromBlocks ((1 / (1 - σ)) • R) 1 1 Ω ∧
      (∀ j, a j ⬝ᵥ Ω *ᵥ a j ≤ 1) ∧
      (∀ η ∈ Set.Ioc 1 (1 / (1 - β)),
        ¬ IsFinHorizonSafe A B D (linearFeedback Ω Y) (ellipsoidalInitSet R σ)
          (polytopicSafeSet a) P w 1 (finHorizonAlphaBound β δ σ 1 η)) ∧
      ¬ IsFinHorizonSafe A B D (linearFeedback Ω Y) (ellipsoidalInitSet R σ)
        (polytopicSafeSet a) P w 1 (finHorizonOptAlpha β δ σ 1) := by
  let μ := threePointMeasure (1 / 5) (2 / 5)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_threePoint (by norm_num) (by norm_num) (by norm_num)
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ ↦ μ
  have hw := isDisturbanceLaw_threePoint (p0 := 1 / 5) (pp := 2 / 5)
    (by norm_num) (by norm_num) (11 / 20)
  have hcov : disturbanceCov P (threePointProcess (11 / 20)) = ![![121 / 500]] := by
    rw [disturbanceCov_threePoint (by norm_num) (by norm_num) (11 / 20)]
    ext i j; fin_cases i; fin_cases j; norm_num
  let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let B0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
  let a : Fin 2 → Fin 1 → ℝ := ![Pi.single 0 1, Pi.single 0 (-1)]
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hx0 : x0 ∈ ellipsoidalInitSet R (9 / 10) := by
    rw [mem_ellipsoidalInitSet_iff]; simp [R, x0, dotProduct, Matrix.mulVec]; norm_num
  have hP_safe : P.real {ω | ∀ t ≤ 1, closedLoopTraj A B0 D
      (linearFeedback (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) x0
      (fun k ↦ threePointProcess (11 / 20) k ω) t ∈ polytopicSafeSet a} ≤ 3 / 5 := by
    have hsub : {ω | ∀ t ≤ 1, closedLoopTraj A B0 D
        (linearFeedback (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) x0
        (fun k ↦ threePointProcess (11 / 20) k ω) t ∈ polytopicSafeSet a} ⊆
        (({0} : Finset ℕ) : Set ℕ).pi (fun _ ↦ ({1} : Set (Fin 3))ᶜ) := by
      intro ω hω k hk
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hk; subst hk
      intro h1; rw [Set.mem_singleton_iff] at h1
      have hs := hω 1 le_rfl 1
      have hfb : linearFeedback (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (0 : Matrix (Fin 1) (Fin 1) ℝ) x0 = 0 := by
        ext i; simp [linearFeedback_ofLp]
      simp [a, A, B0, D, x0, threePointProcess, h1, threePointVec, dotProduct, hfb] at hs
      norm_num at hs
    have hm_pi : P ((({0} : Finset ℕ) : Set ℕ).pi fun _ ↦ ({1} : Set (Fin 3))ᶜ) =
        ENNReal.ofReal (3 / 5) := by
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_singleton]
      have hc : μ ({1}ᶜ : Set (Fin 3)) = ENNReal.ofReal (3 / 5) := by
        rw [measure_compl MeasurableSet.of_discrete (measure_ne_top μ _), measure_univ]
        simp only [μ, threePointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.mem_singleton_iff, Fin.zero_eq_one_iff, Nat.reduceEqDiff, Set.indicator_of_notMem,
          not_false_eq_true, mul_zero, Set.indicator_of_mem, Pi.one_apply, mul_one, zero_add,
          (show (2 : Fin 3) ∉ ({1} : Set (Fin 3)) by decide), add_zero]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num
      exact hc
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (by rw [Measure.real, hm_pi, ENNReal.toReal_ofReal (by norm_num)])
  refine ⟨ℕ → Fin 3, inferInstance, P, inferInstance, threePointProcess (11 / 20), _,
    A, B0, D, R, 1, 0, a, 1 / 4, 0, 9 / 10, hw, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one, ?_, ?_, ?_,
    fun j ↦ ?_, fun η hη hs ↦ ?_, fun hs ↦ ?_⟩
  · rw [covLMI_iff_trace_le D hw.disturbanceCov_posSemidef Matrix.PosDef.one, hcov]
    simp only [D, Matrix.transpose_one, inv_one, Matrix.mul_one, Matrix.trace, Matrix.diag_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    erw [Matrix.one_mul]; simp only [Matrix.cons_val_zero]; norm_num
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [A, B0, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, A, B0]; norm_num
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * v (.inl 0) + v (.inr 0)), sq_nonneg (v (.inl 0))]
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [R, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, R]; norm_num
    nlinarith [sq_nonneg (v (.inl 0) + v (.inr 0))]
  · fin_cases j <;> simp [a, dotProduct, Matrix.mulVec]
  · have hs0 := (hs x0 hx0).trans hP_safe
    rw [finHorizonAlphaBound_def] at hs0
    have hη1 : 1 < η := hη.1
    have hη2 : η ≤ 4 / 3 := hη.2.trans_eq (by norm_num)
    have hdiv : (1 : ℝ) / (1 - (1 / 4 - 0)) = 4 / 3 := by norm_num
    rw [hdiv] at hs0
    split_ifs at hs0 with hlt
    · rw [exitBoundAlpha1_def] at hs0
      have hsub_pos : 0 < η - 1 := sub_pos.mpr hη1
      have hsimp : exitBoundAlpha1 (1 / 4 - 0) 1 η (9 / 10) = 1 / (10 * η) + 1 / 4 := by
        rw [exitBoundAlpha1_def]; field_simp [hsub_pos.ne', (show η ≠ 0 by linarith)]; ring
      rw [← exitBoundAlpha1_def, hsimp] at hs0
      have : 1 / (10 * η) < 1 / 10 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · push Not at hlt
      have hη_eq : η = 4 / 3 := le_antisymm hη2 hlt.2
      subst hη_eq
      rw [exitBoundAlpha2_def] at hs0; norm_num at hs0
  · have hs0 := (hs x0 hx0).trans hP_safe
    rw [finHorizonOptAlpha_def] at hs0; norm_num at hs0

/-- **Counterexample to `α₂(η)` without fallback when `δ ≥ 0`**: when `δ = 0 ≥ 0` and
`1 < η = 3/2 < 1 / (1 - ψ) = 2`, the full repaired `IsFinHorizonFeasible` holds on a genuine 1D
`IsDisturbanceLaw` at `T = 2`, yet `(1 - α₂(η))`-safety fails strictly (`121/400 < 38/115`). -/
theorem exists_counterexample_alpha2_without_fallback :
    ∃ (Ωs : Type) (_ : MeasurableSpace Ωs) (P : Measure Ωs) (_ : IsProbabilityMeasure P)
      (w : ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (c : ℝ≥0)
      (A B D R Ω Y : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin 2 → Fin 1 → ℝ) (β δ σ η : ℝ),
      IsDisturbanceLaw P w c ∧
      0 < β ∧ β < 1 ∧ 0 ≤ δ ∧ δ ≤ β ∧ 0 < σ ∧ σ < 1 ∧ 1 < η ∧ η ≤ 1 / (1 - β) ∧
      IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y ∧
      ¬ IsFinHorizonSafe A B D (linearFeedback Ω Y) (ellipsoidalInitSet R σ)
        (polytopicSafeSet a) P w 2 (exitBoundAlpha2 (β - δ) 2 η σ) := by
  let μ := threePointMeasure (11 / 20) (9 / 40)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_threePoint (by norm_num) (by norm_num) (by norm_num)
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ ↦ μ
  have hw := isDisturbanceLaw_threePoint (p0 := 11 / 20) (pp := 9 / 40)
    (by norm_num) (by norm_num) (21 / 20)
  have hcov : disturbanceCov P (threePointProcess (21 / 20)) = ![![3969 / 8000]] := by
    rw [disturbanceCov_threePoint (by norm_num) (by norm_num) (21 / 20)]
    ext i j; fin_cases i; fin_cases j; norm_num
  let R : Matrix (Fin 1) (Fin 1) ℝ := (40 : ℝ) • 1
  let a : Fin 2 → Fin 1 → ℝ := ![Pi.single 0 1, Pi.single 0 (-1)]
  refine ⟨ℕ → Fin 3, inferInstance, P, inferInstance, threePointProcess (21 / 20), _,
    0, 0, 1, R, 1, 0, a, 1 / 2, 0, 19 / 20, 3 / 2, hw,
    by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ⟨Matrix.PosDef.one, ?_, ?_, ?_, fun j ↦ ?_⟩, fun hs ↦ ?_⟩
  · rw [covLMI_iff_trace_le 1 hw.disturbanceCov_posSemidef Matrix.PosDef.one, hcov]
    simp only [Matrix.transpose_one, inv_one, Matrix.mul_one, Matrix.trace, Matrix.diag_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    erw [Matrix.one_mul]; simp only [Matrix.cons_val_zero]; norm_num
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_mul, Matrix.transpose_zero, add_zero, Matrix.zero_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul]; norm_num
    nlinarith [sq_nonneg (v (.inl 0)), sq_nonneg (v (.inr 0))]
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [R, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, R]; norm_num
    nlinarith [sq_nonneg (6 * v (.inl 0) + (1 / 6 : ℝ) * v (.inr 0)), sq_nonneg (v (.inl 0)),
      sq_nonneg (v (.inr 0))]
  · fin_cases j <;> simp [a, dotProduct, Matrix.mulVec]
  · have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ellipsoidalInitSet R (19 / 20) := by
      rw [mem_ellipsoidalInitSet_iff]; simp; norm_num
    have hs0 := hs 0 h0_mem
    have hsub : {ω : ℕ → Fin 3 | ∀ t ≤ 2, closedLoopTraj (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 (linearFeedback 1 0) 0
        (fun k ↦ threePointProcess (21 / 20) k ω) t ∈ polytopicSafeSet a} ⊆
        (Finset.range 2 : Set ℕ).pi (fun _ ↦ ({0} : Set (Fin 3))) := by
      intro ω hω k hk
      have hlt2 : k < 2 := Finset.mem_range.mp hk
      have hfb : ∀ z : EuclideanSpace ℝ (Fin 1),
          linearFeedback (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) z = 0 :=
        fun z ↦ by ext i; simp [linearFeedback_ofLp]
      have hx1 : ∀ z : EuclideanSpace ℝ (Fin 1), (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin z +
          (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
            (linearFeedback 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) z) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (threePointProcess (21 / 20) k ω) =
          threePointProcess (21 / 20) k ω := fun z ↦ by
        simp [hfb, Matrix.toEuclideanLin, Matrix.toLpLin_one]
      have hsafe := hω (k + 1) (by omega)
      have hk1 : closedLoopTraj (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1
          (linearFeedback 1 0) 0 (fun m ↦ threePointProcess (21 / 20) m ω) (k + 1) =
          threePointProcess (21 / 20) k ω := by
        rw [closedLoopTraj_succ]; exact hx1 _
      rw [hk1] at hsafe
      have hs0' := hsafe 0; have hs1' := hsafe 1
      dsimp only [threePointProcess] at hs0' hs1'
      obtain ⟨xk, hxk⟩ : ∃ xk, ω k = xk := ⟨ω k, rfl⟩
      fin_cases xk
      · exact hxk
      · rw [hxk] at hs1'; simp [a, threePointVec, dotProduct] at hs1'; norm_num at hs1'
      · rw [hxk] at hs0'; simp [a, threePointVec, dotProduct] at hs0'; norm_num at hs0'
    have hpi : P ((Finset.range 2 : Set ℕ).pi fun _ ↦ ({0} : Set (Fin 3))) =
        ENNReal.ofReal (121 / 400) := by
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_const,
        Finset.card_range]
      have h0 : μ {0} = ENNReal.ofReal (11 / 20) := by
        simp [μ, threePointMeasure]
      rw [h0, ← ENNReal.ofReal_pow (by norm_num)]; norm_num
    have hle := (measureReal_mono hsub (measure_ne_top P _)).trans
      (by rw [Measure.real, hpi, ENNReal.toReal_ofReal (by norm_num)])
    rw [exitBoundAlpha2_def] at hs0; norm_num at hs0 hle; linarith

end FiniteHorizonErrata

end Papers.arxiv_2505_08559

end
