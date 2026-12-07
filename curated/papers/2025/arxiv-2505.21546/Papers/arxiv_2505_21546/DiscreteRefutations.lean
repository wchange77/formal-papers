module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Suddhasattwa Das, "Image
   denoising as a conditional expectation", arXiv:2505.21546 (v1),
   https://arxiv.org/abs/2505.21546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_21546.AlgorithmAndRegression
public import Papers.arxiv_2505_21546.CounterexampleKernels
public import Papers.arxiv_2505_21546.Refutations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Independence.Basic

/-!
# Formal Refutations of Discrete Convergence Claims (`eqn:scheme:7`, `thm:2`, `corr:3`)

Provides unconditional, standard-Lean-axioms-only formal disproofs under all standing assumptions
(`A:1`–`A:5`) and stated local hypotheses for the discrete estimator convergence theorem and
corollary in Chakroborty and Das (2025):

- `discreteMarkovMatrix`, `discreteKernelMatrix`, `discreteSystemMatrix`, `discreteTikhonovCoeff`,
  `discreteDenoiser`: discrete Tikhonov regression pipeline from `algo:1` and `eqn:scheme:5`
  (`main.tex:407–440, 535–548`).
- `refute_eqn_scheme_7`: refutes the almost-sure uniform convergence claim `eqn:scheme:7`
  (`main.tex:552–554`) under all standing hypotheses and `fbar ∈ ℋ`.
- `refute_thm_2_part_i`, `refute_thm_2_part_ii`, `refute_thm_2_part_iii`: refutes parts `(i)`,
  `(ii)`, and `(iii)` of Theorem 2 (`thm:2`, `main.tex:691–702`) under all standing and local
  hypotheses (including exact i.i.d. centered Gaussian noise law in part `(iii)`).
- `refute_corr_3_bounded`, `refute_corr_3_standing`: refutes Corollary 3 (`corr:3`,
  `main.tex:706–713`, `eqn:scheme:8`) both for bounded grayscale images with the Gaussian kernel
  and under full `StandingAssumptions` (`A:1`–`A:5`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2505_21546

/-! ### Private `unitSquare` Symmetry and Separation Helpers -/

private def originPt : unitSquare :=
  ⟨0, mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

private def cornerPt : unitSquare :=
  ⟨WithLp.toLp 2 ![1, 1],
    toLp_fin2_mem_unitSquare ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩⟩

private def reflectUnitSquare (x : unitSquare) : unitSquare :=
  ⟨WithLp.toLp 2 ![1 - x.1 0, 1 - x.1 1],
    toLp_fin2_mem_unitSquare
      ⟨by linarith [(mem_unitSquare_iff.mp x.2).1.2], by linarith [(mem_unitSquare_iff.mp x.2).1.1]⟩
      ⟨by linarith [(mem_unitSquare_iff.mp x.2).2.2],
       by linarith [(mem_unitSquare_iff.mp x.2).2.1]⟩⟩

private theorem reflectUnitSquare_originPt : reflectUnitSquare originPt = cornerPt := by
  ext i; fin_cases i <;> simp [reflectUnitSquare, originPt, cornerPt]

private theorem reflectUnitSquare_cornerPt : reflectUnitSquare cornerPt = originPt := by
  ext i; fin_cases i <;> simp [reflectUnitSquare, originPt, cornerPt]

private theorem dist_reflectUnitSquare (x y : unitSquare) :
    dist (reflectUnitSquare x) (reflectUnitSquare y) = dist x y := by
  have hsq : dist (reflectUnitSquare x) (reflectUnitSquare y) ^ 2 = dist x y ^ 2 := by
    change ‖(reflectUnitSquare x : EuclideanSpace ℝ (Fin 2)) - reflectUnitSquare y‖ ^ 2 =
      ‖(x : EuclideanSpace ℝ (Fin 2)) - y‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [reflectUnitSquare, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [dist_nonneg (x := reflectUnitSquare x) (y := reflectUnitSquare y),
    dist_nonneg (x := x) (y := y)]

private theorem gaussianKernel_reflectUnitSquare (δ : ℝ) (x y : unitSquare) :
    gaussianKernel δ (reflectUnitSquare x) (reflectUnitSquare y) = gaussianKernel δ x y := by
  simp only [gaussianKernel_apply, dist_reflectUnitSquare]

private theorem gaussianKernel_originPt_cornerPt :
    gaussianKernel 1 originPt cornerPt = Real.exp (-2) := by
  have hsq : dist originPt cornerPt ^ 2 = 2 := by
    change ‖(originPt : EuclideanSpace ℝ (Fin 2)) - cornerPt‖ ^ 2 = 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [originPt, cornerPt]; norm_num
  rw [gaussianKernel_apply, hsq]; ring_nf

private theorem unitSquareDiagGrid_revPerm (n : ℕ) (i : Fin n) :
    unitSquareDiagGrid n (Fin.revPerm i) = reflectUnitSquare (unitSquareDiagGrid n i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
    subst h; exact Fin.elim0 i)
  have hrev : ((Fin.revPerm i).1 : ℝ) = (n : ℝ) - 1 - (i.1 : ℝ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub i.2]
    push_cast; ring
  ext j
  fin_cases j
  · rw [unitSquareDiagGrid_apply]
    simp only [reflectUnitSquare, unitSquareDiagGrid_apply]
    change ((Fin.revPerm i).1 + 1 / 2 : ℝ) / n = 1 - ((i.1 : ℝ) + 1 / 2) / n
    rw [hrev]; field_simp [hn_pos.ne']; ring
  · rw [unitSquareDiagGrid_apply]
    simp only [reflectUnitSquare, unitSquareDiagGrid_apply]
    change ((Fin.revPerm i).1 + 1 / 2 : ℝ) / n = 1 - ((i.1 : ℝ) + 1 / 2) / n
    rw [hrev]; field_simp [hn_pos.ne']; ring

/-- Symmetric 2D `K × K` uniform midpoint pixel grid `((i + 1/2) / K, (j + 1/2) / K)` on
`unitSquare` (`[0, 1]²`). -/
def unitSquareGrid (K : ℕ) (p : Fin K × Fin K) : unitSquare :=
  let t₀ : ℝ := ((p.1.1 : ℝ) + 1 / 2) / (K : ℝ)
  let t₁ : ℝ := ((p.2.1 : ℝ) + 1 / 2) / (K : ℝ)
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
    subst h; exact Fin.elim0 p.1)
  have h0 : t₀ ∈ Icc (0 : ℝ) 1 := by
    have hi : (p.1.1 : ℝ) + 1 ≤ K := by exact_mod_cast p.1.2
    exact ⟨by positivity, (div_le_one hK).mpr (by linarith)⟩
  have h1 : t₁ ∈ Icc (0 : ℝ) 1 := by
    have hj : (p.2.1 : ℝ) + 1 ≤ K := by exact_mod_cast p.2.2
    exact ⟨by positivity, (div_le_one hK).mpr (by linarith)⟩
  ⟨WithLp.toLp 2 ![t₀, t₁], toLp_fin2_mem_unitSquare h0 h1⟩

/-- Definitional unfolding of `unitSquareGrid`. -/
theorem unitSquareGrid_def (K : ℕ) (p : Fin K × Fin K) :
    (unitSquareGrid K p : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![((p.1.1 : ℝ) + 1 / 2) / (K : ℝ), ((p.2.1 : ℝ) + 1 / 2) / (K : ℝ)] := by
  rfl

/-- Coordinate evaluation of `unitSquareGrid`. -/
@[simp, grind =]
theorem unitSquareGrid_apply (K : ℕ) (p : Fin K × Fin K) (j : Fin 2) :
    (unitSquareGrid K p).1 j =
      if j = 0 then ((p.1.1 : ℝ) + 1 / 2) / (K : ℝ) else ((p.2.1 : ℝ) + 1 / 2) / (K : ℝ) := by
  fin_cases j <;> rfl

private theorem unitSquareGrid_revPerm (K : ℕ) (p : Fin K × Fin K) :
    unitSquareGrid K (Fin.revPerm p.1, Fin.revPerm p.2) =
      reflectUnitSquare (unitSquareGrid K p) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
    subst h; exact Fin.elim0 p.1)
  have hrev1 : ((Fin.revPerm p.1).1 : ℝ) = (K : ℝ) - 1 - (p.1.1 : ℝ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub p.1.2]
    push_cast; ring
  have hrev2 : ((Fin.revPerm p.2).1 : ℝ) = (K : ℝ) - 1 - (p.2.1 : ℝ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub p.2.2]
    push_cast; ring
  ext j
  fin_cases j
  · rw [unitSquareGrid_apply]
    simp only [reflectUnitSquare, unitSquareGrid_apply, ↓reduceIte]
    change ((Fin.revPerm p.1).1 + 1 / 2 : ℝ) / K = 1 - ((p.1.1 : ℝ) + 1 / 2) / K
    rw [hrev1]; field_simp [hK_pos.ne']; ring
  · rw [unitSquareGrid_apply]
    simp only [reflectUnitSquare, unitSquareGrid_apply]
    change ((Fin.revPerm p.2).1 + 1 / 2 : ℝ) / K = 1 - ((p.2.1 : ℝ) + 1 / 2) / K
    rw [hrev2]; field_simp [hK_pos.ne']; ring

private def clampUnitSquare (q : ℝ × ℝ) : unitSquare :=
  let u₀ : ℝ := max 0 (min 1 q.1)
  let u₁ : ℝ := max 0 (min 1 q.2)
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hu₁ : u₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  ⟨WithLp.toLp 2 ![u₀, u₁], toLp_fin2_mem_unitSquare hu₀ hu₁⟩

private theorem continuous_clampUnitSquare : Continuous clampUnitSquare := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.max (continuous_const.min continuous_fst)
  · exact continuous_const.max (continuous_const.min continuous_snd)

private theorem clampUnitSquare_eq_of_mem {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) :
    clampUnitSquare (t₀, t₁) =
      ⟨WithLp.toLp 2 ![t₀, t₁], toLp_fin2_mem_unitSquare ht₀ ht₁⟩ := by
  ext j
  fin_cases j
  · simp [clampUnitSquare, min_eq_right ht₀.2, max_eq_right ht₀.1]
  · simp [clampUnitSquare, min_eq_right ht₁.2, max_eq_right ht₁.1]

/-- Equidistribution / 2D Riemann-sum convergence: for every continuous function `φ` on
`unitSquare`, the uniform average over the `K × K` midpoint grid `unitSquareGrid K` converges to
`∫ x, φ x ∂uniformUnitSquare` as `K → ∞`. -/
theorem tendsto_avg_unitSquareGrid {φ : unitSquare → ℝ} (hφ : Continuous φ) :
    Filter.Tendsto
      (fun K : ℕ ↦ ((K * K : ℕ) : ℝ)⁻¹ * ∑ p : Fin K × Fin K, φ (unitSquareGrid K p))
      Filter.atTop (𝓝 (∫ x, φ x ∂uniformUnitSquare)) := by
  let Φ : ℝ × ℝ → ℝ := fun q ↦ φ (clampUnitSquare q)
  have hΦ_cont : Continuous Φ := hφ.comp continuous_clampUnitSquare
  have hΦ_unif : UniformContinuousOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΦ_unif (ε / 2) (half_pos hε)
  obtain ⟨K₀, hK₀_lt⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨K₀ + 1, fun K hK ↦ ?_⟩
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hinvK_lt : (1 : ℝ) / K < δ := by
    have hle : (K₀ + 1 : ℝ) ≤ K := by exact_mod_cast hK
    have h1 : (1 : ℝ) / K ≤ 1 / ((K₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact h1.trans_lt hK₀_lt
  have hφ_int : Integrable φ uniformUnitSquare :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_eq : ∫ x, φ x ∂uniformUnitSquare =
      ∫ t₀ in (0 : ℝ)..1, ∫ t₁ in (0 : ℝ)..1, Φ (t₀, t₁) := by
    rw [integral_uniformUnitSquare hφ_int]
    have hinner :
        (fun t₀ : Icc (0 : ℝ) 1 ↦
          ∫ t₁ : Icc (0 : ℝ) 1,
            φ ⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩
            ∂unitIntervalMeasure) =
        fun t₀ : Icc (0 : ℝ) 1 ↦ ∫ t₁ in (0 : ℝ)..1, Φ (t₀.1, t₁) := by
      ext t₀
      rw [← integral_unitIntervalMeasure (fun t₁ ↦ Φ (t₀.1, t₁))]
      refine integral_congr_ae (.of_forall fun t₁ ↦ ?_)
      simp only [Φ, clampUnitSquare_eq_of_mem t₀.2 t₁.2]
    rw [hinner, integral_unitIntervalMeasure (fun t₀ ↦ ∫ t₁ in (0 : ℝ)..1, Φ (t₀, t₁))]
  let pt : ℕ → ℝ := fun i ↦ (i : ℝ) / K
  have hpt_mem : ∀ i ≤ K, pt i ∈ Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨div_nonneg (Nat.cast_nonneg i) hK_real.le,
      (div_le_one hK_real).mpr (by exact_mod_cast hi)⟩
  have hpt_mono : ∀ i : ℕ, pt i ≤ pt (i + 1) := fun i ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hK_real.le
  have hΦ_int : ∀ (t₀ a b : ℝ), IntervalIntegrable (fun t₁ ↦ Φ (t₀, t₁)) volume a b :=
    fun t₀ a b ↦ (hΦ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have houter_cont : ∀ (a b : ℝ), Continuous fun t₀ ↦ ∫ t₁ in a..b, Φ (t₀, t₁) :=
    fun a b ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ Φ (x, y)) hΦ_cont a b
  have hsplit_inner : ∀ t₀ : ℝ,
      (∫ t₁ in (0 : ℝ)..1, Φ (t₀, t₁)) =
        ∑ j : Fin K, ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁) := by
    intro t₀
    have h0 : pt 0 = 0 := by simp [pt]
    have hK1 : pt K = 1 := by simp [pt, div_self hK_real.ne']
    have hadj_in := intervalIntegral.sum_integral_adjacent_intervals
      (a := pt) (n := K) (fun j _ ↦ hΦ_int t₀ (pt j) (pt (j + 1)))
    rw [← h0, ← hK1, ← hadj_in]
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ ∫ t₁ in pt j..pt (j + 1), Φ (t₀, t₁)) K).symm
  have hsplit_double :
      (∫ t₀ in (0 : ℝ)..1, ∫ t₁ in (0 : ℝ)..1, Φ (t₀, t₁)) =
        ∑ i : Fin K, ∑ j : Fin K,
          ∫ t₀ in pt i.1..pt (i.1 + 1), ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁) := by
    have h0 : pt 0 = 0 := by simp [pt]
    have hK1 : pt K = 1 := by simp [pt, div_self hK_real.ne']
    have hadj_out := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := pt) (n := K)
      (fun i _ ↦ (houter_cont 0 1).intervalIntegrable (pt i) (pt (i + 1)))
    rw [h0, hK1] at hadj_out
    rw [← hadj_out, ← Fin.sum_univ_eq_sum_range _ K]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hsplit_inner]
    have hsum_int : ∀ s : Finset (Fin K),
        (∫ t₀ in pt i.1..pt (i.1 + 1),
            ∑ j ∈ s, ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) =
          ∑ j ∈ s,
            ∫ t₀ in pt i.1..pt (i.1 + 1), ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        have hcont_s : Continuous fun t₀ ↦ ∑ k ∈ s, ∫ t₁ in pt k.1..pt (k.1 + 1), Φ (t₀, t₁) := by
          clear ih hj
          induction s using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert k s' hk ihs =>
            simp_rw [Finset.sum_insert hk]
            exact (houter_cont (pt k.1) (pt (k.1 + 1))).add ihs
        rw [← ih, ← intervalIntegral.integral_add
          ((houter_cont (pt j.1) (pt (j.1 + 1))).intervalIntegrable (pt i.1) (pt (i.1 + 1)))
          (hcont_s.intervalIntegrable (pt i.1) (pt (i.1 + 1)))]
    exact hsum_int Finset.univ
  have hcell_bound : ∀ i j : Fin K,
      |(∫ t₀ in pt i.1..pt (i.1 + 1), ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) -
          (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * φ (unitSquareGrid K (i, j))| ≤
        (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (ε / 2) := by
    intro i j
    let M : ℝ := φ (unitSquareGrid K (i, j))
    let m₀ : ℝ := ((i.1 : ℝ) + 1 / 2) / K
    let m₁ : ℝ := ((j.1 : ℝ) + 1 / 2) / K
    have hm₀_mem : m₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hK_real).mpr (by
      have : (i.1 : ℝ) + 1 ≤ K := by exact_mod_cast i.2
      linarith)⟩
    have hm₁_mem : m₁ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hK_real).mpr (by
      have : (j.1 : ℝ) + 1 ≤ K := by exact_mod_cast j.2
      linarith)⟩
    have hM_eq : Φ (m₀, m₁) = M := by
      simp only [Φ, M]
      rw [clampUnitSquare_eq_of_mem hm₀_mem hm₁_mem]
      rfl
    have hlen_i : pt (i.1 + 1) - pt i.1 = (K : ℝ)⁻¹ := by
      simp only [pt, Nat.cast_add, Nat.cast_one]
      field_simp [hK_real.ne']; ring
    have hlen_j : pt (j.1 + 1) - pt j.1 = (K : ℝ)⁻¹ := by
      simp only [pt, Nat.cast_add, Nat.cast_one]
      field_simp [hK_real.ne']; ring
    have hconst_rect :
        (∫ _t₀ in pt i.1..pt (i.1 + 1), ∫ _t₁ in pt j.1..pt (j.1 + 1), M) =
          (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * M := by
      simp only [intervalIntegral.integral_const, hlen_j, hlen_i, smul_eq_mul]
      ring
    have hpt_osc : ∀ t₀ ∈ Icc (pt i.1) (pt (i.1 + 1)), ∀ t₁ ∈ Icc (pt j.1) (pt (j.1 + 1)),
        |Φ (t₀, t₁) - M| ≤ ε / 2 := by
      intro t₀ ht₀ t₁ ht₁
      have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨(hpt_mem i.1 i.2.le).1.trans ht₀.1, ht₀.2.trans (hpt_mem (i.1 + 1) i.2).2⟩
      have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨(hpt_mem j.1 j.2.le).1.trans ht₁.1, ht₁.2.trans (hpt_mem (j.1 + 1) j.2).2⟩
      have hadj : ∀ {a : ℕ} {b : ℝ},
          (a : ℝ) / K ≤ b → b ≤ ((a + 1 : ℕ) : ℝ) / K →
          |b - ((a : ℝ) + 1 / 2) / K| < (K : ℝ)⁻¹ := by
        intro a b ha hb
        have hlo : -(1 / (2 * (K : ℝ))) ≤ b - ((a : ℝ) + 1 / 2) / K := by
          rw [le_sub_iff_add_le]
          calc -(1 / (2 * (K : ℝ))) + ((a : ℝ) + 1 / 2) / K
              = (a : ℝ) / K := by field_simp [hK_real.ne']; ring
            _ ≤ b := ha
        have hhi : b - ((a : ℝ) + 1 / 2) / K ≤ 1 / (2 * (K : ℝ)) := by
          rw [sub_le_iff_le_add]
          calc b ≤ ((a + 1 : ℕ) : ℝ) / K := hb
            _ = 1 / (2 * (K : ℝ)) + ((a : ℝ) + 1 / 2) / K := by
                push_cast; field_simp [hK_real.ne']; ring
        have habs : |b - ((a : ℝ) + 1 / 2) / K| ≤ 1 / (2 * (K : ℝ)) := abs_le.mpr ⟨hlo, hhi⟩
        have hlt : 1 / (2 * (K : ℝ)) < (K : ℝ)⁻¹ := by
          rw [one_div]
          exact inv_strictAnti₀ (by positivity) (by linarith)
        exact habs.trans_lt hlt
      rw [one_div] at hinvK_lt
      have hd0 : dist t₀ m₀ < δ := by
        rw [Real.dist_eq]
        exact (hadj ht₀.1 ht₀.2).trans hinvK_lt
      have hd1 : dist t₁ m₁ < δ := by
        rw [Real.dist_eq]
        exact (hadj ht₁.1 ht₁.2).trans hinvK_lt
      have hdist : dist (t₀, t₁) (m₀, m₁) < δ := by
        rw [Prod.dist_eq]
        exact max_lt hd0 hd1
      rw [← hM_eq, ← Real.dist_eq]
      exact (hδ (t₀, t₁) ⟨ht₀_mem, ht₁_mem⟩ (m₀, m₁) ⟨hm₀_mem, hm₁_mem⟩ hdist).le
    have hinner_bound : ∀ t₀ ∈ Icc (pt i.1) (pt (i.1 + 1)),
        |(∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) - (K : ℝ)⁻¹ * M| ≤
          (K : ℝ)⁻¹ * (ε / 2) := by
      intro t₀ ht₀
      have hc : (∫ _t₁ in pt j.1..pt (j.1 + 1), M) = (K : ℝ)⁻¹ * M := by
        simp [intervalIntegral.integral_const, hlen_j, smul_eq_mul]
      rw [← hc, ← intervalIntegral.integral_sub (hΦ_int t₀ _ _) intervalIntegrable_const]
      refine (intervalIntegral.abs_integral_le_integral_abs (hpt_mono j.1)).trans ?_
      have habs_int : IntervalIntegrable (fun t₁ ↦ |Φ (t₀, t₁) - M|) volume
          (pt j.1) (pt (j.1 + 1)) :=
        ((hΦ_cont.comp (continuous_const.prodMk continuous_id)).sub
          continuous_const).abs.intervalIntegrable _ _
      refine (intervalIntegral.integral_mono_on (hpt_mono j.1) habs_int intervalIntegrable_const
        fun t₁ ht₁ ↦ hpt_osc t₀ ht₀ t₁ ht₁).trans_eq ?_
      simp only [intervalIntegral.integral_const, hlen_j, smul_eq_mul]
    rw [← hconst_rect, ← intervalIntegral.integral_sub
      ((houter_cont _ _).intervalIntegrable _ _) intervalIntegrable_const]
    have hsub_inner : ∀ t₀,
        (∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) -
          (∫ _t₁ in pt j.1..pt (j.1 + 1), M) =
        (∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) - (K : ℝ)⁻¹ * M := by
      intro t₀
      simp [intervalIntegral.integral_const, hlen_j, smul_eq_mul]
    simp_rw [hsub_inner]
    refine (intervalIntegral.abs_integral_le_integral_abs (hpt_mono i.1)).trans ?_
    have habs_outer : IntervalIntegrable
        (fun t₀ ↦ |(∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) - (K : ℝ)⁻¹ * M|)
        volume (pt i.1) (pt (i.1 + 1)) :=
      (((houter_cont _ _).sub continuous_const).abs).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on (hpt_mono i.1) habs_outer intervalIntegrable_const
      hinner_bound).trans_eq ?_
    simp only [intervalIntegral.integral_const, hlen_i, smul_eq_mul]
    ring
  rw [Real.dist_eq, abs_sub_comm, hint_eq, hsplit_double]
  have hsum_eq :
      ((K * K : ℕ) : ℝ)⁻¹ * ∑ p : Fin K × Fin K, φ (unitSquareGrid K p) =
        ∑ i : Fin K, ∑ j : Fin K, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * φ (unitSquareGrid K (i, j)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hsum_eq, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have htri1 :
      |∑ i : Fin K, ∑ j : Fin K,
          ((∫ t₀ in pt i.1..pt (i.1 + 1), ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) -
            (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * φ (unitSquareGrid K (i, j)))| ≤
        ∑ i : Fin K, ∑ j : Fin K,
          |(∫ t₀ in pt i.1..pt (i.1 + 1), ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) -
            (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * φ (unitSquareGrid K (i, j))| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum_bound :
      (∑ _i : Fin K, ∑ _j : Fin K, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (ε / 2)) = ε / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_real.ne']
  have hle_half :
      |∑ i : Fin K, ∑ j : Fin K,
          ((∫ t₀ in pt i.1..pt (i.1 + 1), ∫ t₁ in pt j.1..pt (j.1 + 1), Φ (t₀, t₁)) -
            (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * φ (unitSquareGrid K (i, j)))| ≤ ε / 2 := by
    refine htri1.trans ?_
    rw [← hsum_bound]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell_bound i j
  linarith

private theorem isContinuousSPD_gaussianKernel_unitSquare :
    IsContinuousSPD (fun x y : unitSquare ↦ gaussianKernel 1 x y) := by
  have heq : (fun x y : unitSquare ↦ gaussianKernel 1 x y) =
      fun x y : unitSquare ↦ gaussianKernel 1 (x : EuclideanSpace ℝ (Fin 2)) y := by
    ext x y; simp only [gaussianKernel_apply]; rfl
  rw [heq]
  exact isContinuousSPD_gaussianKernel_subtype one_pos unitSquare

private theorem hasTrueImage_gaussianSection :
    HasTrueImage (fun x : unitSquare ↦ gaussianKernel 1 originPt x) :=
  hasTrueImage_iff.mpr ⟨(continuous_gaussianKernel (Z := unitSquare) 1).comp
    (continuous_const.prodMk continuous_id),
    fun x ↦ ⟨(gaussianKernel_pos 1 originPt x).le, gaussianKernel_le_one zero_le_one originPt x⟩⟩

private theorem standingAssumptions_nonUniv_constOne :
    StandingAssumptions unitSquare
      (fun _ : unitSquare ↦ (1 : ℝ))
      uniformUnitSquare
      (gaussianNoiseKernel 1)
      (jointMeasure uniformUnitSquare (gaussianNoiseKernel 1))
      nonUnivZeroMeanCosKernel :=
  ⟨hasTrueImage_iff.mpr ⟨continuous_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩,
    inferInstance, inferInstance, hasZeroMeanNoiseKernel_gaussian uniformUnitSquare 1,
    hasJointMarginal_jointMeasure uniformUnitSquare (gaussianNoiseKernel 1),
    isContinuousSPD_nonUnivZeroMeanCosKernel⟩

private theorem exp_neg_two_lt_half : Real.exp (-2 : ℝ) < 1 / 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have he2 : (2 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private theorem exists_gap_of_eq_origin_corner {g : unitSquare → ℝ}
    (heq : g originPt = g cornerPt) :
    ∃ z : unitSquare, (1 / 4 : ℝ) ≤ |g z - gaussianKernel 1 originPt z| := by
  by_contra! hlt
  have h0 := hlt originPt
  have h1 := hlt cornerPt
  have hf0 : gaussianKernel 1 originPt originPt = 1 := gaussianKernel_self 1 originPt
  have hf1 : gaussianKernel 1 originPt cornerPt = Real.exp (-2) := gaussianKernel_originPt_cornerPt
  have hgap : (1 : ℝ) - Real.exp (-2) ≤
      |g originPt - gaussianKernel 1 originPt originPt| +
        |g cornerPt - gaussianKernel 1 originPt cornerPt| := by
    have hsplit : (1 : ℝ) - Real.exp (-2) =
        (1 - g originPt) + (g cornerPt - Real.exp (-2)) := by rw [heq]; ring
    have hpos : 0 ≤ (1 : ℝ) - Real.exp (-2) := by linarith [exp_neg_two_lt_half]
    calc (1 : ℝ) - Real.exp (-2) = |(1 : ℝ) - Real.exp (-2)| := (abs_of_nonneg hpos).symm
      _ ≤ |1 - g originPt| + |g cornerPt - Real.exp (-2)| := by rw [hsplit]; exact abs_add_le _ _
      _ = |g originPt - 1| + |g cornerPt - Real.exp (-2)| := by rw [abs_sub_comm 1]
      _ = _ := by rw [hf0, hf1]
  linarith [exp_neg_two_lt_half]

private def edgeIndicatorFn (z : unitSquare) : ℝ :=
  if z.1 0 = 0 then 1 else 0

private theorem edgeIndicatorFn_mem_Icc (z : unitSquare) : edgeIndicatorFn z ∈ Icc (0 : ℝ) 1 := by
  unfold edgeIndicatorFn; split_ifs <;> norm_num

private theorem exists_dist_edgeIndicator_ge_half {h : unitSquare → ℝ} (hh : Continuous h) :
    ∃ z : unitSquare, 1 / 2 ≤ |h z - edgeIndicatorFn z| := by
  by_contra! hlt
  have h0 : |h originPt - 1| < 1 / 2 := by simpa [edgeIndicatorFn, originPt] using hlt originPt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := originPt))
    ((1 / 2 - |h originPt - 1|) / 2) (by linarith)
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  let pt : unitSquare :=
    ⟨WithLp.toLp 2 ![t, 0], toLp_fin2_mem_unitSquare ⟨ht_pos.le, ht_le_one⟩ ⟨le_rfl, zero_le_one⟩⟩
  have hdist : dist pt originPt < δ := by
    have hsq : dist pt originPt ^ 2 = t ^ 2 := by
      change ‖(pt : EuclideanSpace ℝ (Fin 2)) - originPt‖ ^ 2 = t ^ 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [pt, originPt, Real.norm_eq_abs, sq_abs]
    have hdist_eq : dist pt originPt = t := by
      nlinarith [dist_nonneg (x := pt) (y := originPt), ht_pos]
    rwa [hdist_eq]
  have hnear : |h pt - h originPt| < (1 / 2 - |h originPt - 1|) / 2 := by
    simpa [Real.dist_eq] using hδ hdist
  have h1 : |h pt| < 1 / 2 := by
    have he1 : edgeIndicatorFn pt = 0 :=
      ite_eq_right_iff.mpr fun heq ↦ False.elim (ht_pos.ne' (by simpa [pt] using heq))
    simpa [he1] using hlt pt
  have htri : (1 : ℝ) ≤ |h originPt - 1| + |h pt - h originPt| + |h pt| := by
    have hsplit : (1 : ℝ) = (1 - h originPt) + (h originPt - h pt) + h pt := by ring
    calc (1 : ℝ) = |(1 : ℝ)| := (abs_of_pos zero_lt_one).symm
      _ = |(1 - h originPt) + (h originPt - h pt) + h pt| := by rw [← hsplit]
      _ ≤ |(1 - h originPt) + (h originPt - h pt)| + |h pt| := abs_add_le _ _
      _ ≤ |1 - h originPt| + |h originPt - h pt| + |h pt| := by
          linarith [abs_add_le (1 - h originPt) (h originPt - h pt)]
      _ = |h originPt - 1| + |h pt - h originPt| + |h pt| := by
          rw [abs_sub_comm 1 (h originPt), abs_sub_comm (h originPt) (h pt)]
  linarith

private theorem continuous_finset_linear_comb {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f : Fin N → X → ℝ} (hf : ∀ n, Continuous (f n)) (a : Fin N → ℝ) :
    Continuous fun z : X ↦ ∑ n : Fin N, a n * f n z := by
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (continuous_const.mul (hf n)).add ih

/-! ### 4. Discrete Tikhonov Estimator (`eqn:scheme:5`) and Refutation of `eqn:scheme:7` -/

/-- Discrete Markov matrix `P_{i, j} := p(x_i, x_j)` (`algo:1`, `main.tex:431`). -/
def discreteMarkovMatrix {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ p (x i) (x j)

/-- Definitional unfolding of `discreteMarkovMatrix`. -/
theorem discreteMarkovMatrix_def {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X) :
    discreteMarkovMatrix p x = Matrix.of fun i j ↦ p (x i) (x j) := by
  rfl

/-- Entry evaluation of `discreteMarkovMatrix`. -/
@[simp, grind =]
theorem discreteMarkovMatrix_apply {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (i j : Fin N) : discreteMarkovMatrix p x i j = p (x i) (x j) := by
  rfl

/-- Discrete RKHS kernel matrix `K_{i, m} := k(x_i, x'_m)` (`algo:1`, `main.tex:433`). -/
def discreteKernelMatrix {X : Type*} {N M : ℕ} (k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i m ↦ k (x i) (x' m)

/-- Definitional unfolding of `discreteKernelMatrix`. -/
theorem discreteKernelMatrix_def {X : Type*} {N M : ℕ} (k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) :
    discreteKernelMatrix k x x' = Matrix.of fun i m ↦ k (x i) (x' m) := by
  rfl

/-- Entry evaluation of `discreteKernelMatrix`. -/
@[simp, grind =]
theorem discreteKernelMatrix_apply {X : Type*} {N M : ℕ} (k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) (i : Fin N) (m : Fin M) :
    discreteKernelMatrix k x x' i m = k (x i) (x' m) := by
  rfl

/-- Discrete normal-equation matrix `A_{N, M} := (P K)^T (P K)` (`eqn:scheme:5`,
`main.tex:538–548`). -/
def discreteSystemMatrix {X : Type*} {N M : ℕ} (p k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) : Matrix (Fin M) (Fin M) ℝ :=
  (discreteMarkovMatrix p x * discreteKernelMatrix k x x')ᵀ *
    (discreteMarkovMatrix p x * discreteKernelMatrix k x x')

/-- Definitional unfolding of `discreteSystemMatrix`. -/
theorem discreteSystemMatrix_def {X : Type*} {N M : ℕ} (p k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) :
    discreteSystemMatrix p k x x' =
      (discreteMarkovMatrix p x * discreteKernelMatrix k x x')ᵀ *
        (discreteMarkovMatrix p x * discreteKernelMatrix k x x') := by
  rfl

/-- Discrete Tikhonov coefficient vector `a_{N, M, θ} := (A_{N, M} + θ I)⁻¹ K^T P^T rhs`
(`eqn:scheme:5`, `main.tex:537–543`). -/
def discreteTikhonovCoeff {X : Type*} {N M : ℕ} (p k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) (θ : ℝ) (rhs : Fin N → ℝ) : Fin M → ℝ :=
  (discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ
    ((discreteMarkovMatrix p x * discreteKernelMatrix k x x')ᵀ *ᵥ rhs)

/-- Definitional unfolding of `discreteTikhonovCoeff`. -/
theorem discreteTikhonovCoeff_def {X : Type*} {N M : ℕ} (p k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) (θ : ℝ) (rhs : Fin N → ℝ) :
    discreteTikhonovCoeff p k x x' θ rhs =
      (discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ
        ((discreteMarkovMatrix p x * discreteKernelMatrix k x x')ᵀ *ᵥ rhs) := by
  rfl

/-- Discrete kernel-section denoiser `f̂(z) := ∑ m, a_m k(z, x'_m)` (`algo:1`, `eqn:scheme:5`). -/
def discreteDenoiser {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) (z : X) : ℝ :=
  ∑ m : Fin M, a m * k z (x' m)

/-- Definitional unfolding of `discreteDenoiser`. -/
theorem discreteDenoiser_def {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) :
    discreteDenoiser k x' a = fun z ↦ ∑ m : Fin M, a m * k z (x' m) := by
  rfl

/-- Pointwise evaluation of `discreteDenoiser`. -/
@[simp, grind =]
theorem discreteDenoiser_apply {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) (z : X) :
    discreteDenoiser k x' a z = ∑ m : Fin M, a m * k z (x' m) := by
  rfl

private theorem posDef_discreteSystemMatrix_add_smul {X : Type*} {N M : ℕ}
    (p k : X → X → ℝ) (x : Fin N → X) (x' : Fin M → X) {θ : ℝ} (hθ : 0 < θ) :
    (discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef := by
  let L : Matrix (Fin N) (Fin M) ℝ := discreteMarkovMatrix p x * discreteKernelMatrix k x x'
  have h1 : Matrix.PosSemidef (Lᵀ * L) := Matrix.posSemidef_conjTranspose_mul_self L
  have h2 : Matrix.PosDef (θ • (1 : Matrix (Fin M) (Fin M) ℝ)) := Matrix.PosDef.one.smul hθ
  rw [discreteSystemMatrix_def, add_comm]
  exact h2.add_posSemidef h1

private theorem discreteSystemMatrix_add_smul_mulVec_cancel {X : Type*} {N M : ℕ}
    (p k : X → X → ℝ) (x : Fin N → X) (x' : Fin M → X) {θ : ℝ} (hθ : 0 < θ)
    (v : Fin M → ℝ) :
    (discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ
      ((discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ v) = v := by
  have hu := (posDef_discreteSystemMatrix_add_smul p k x x' hθ).isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mulVec]

private theorem discreteSystemMatrix_add_smul_injective {X : Type*} {N M : ℕ}
    (p k : X → X → ℝ) (x : Fin N → X) (x' : Fin M → X) {θ : ℝ} (hθ : 0 < θ)
    {u v : Fin M → ℝ}
    (h : (discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ u =
      (discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ v) :
    u = v := by
  have hu := (posDef_discreteSystemMatrix_add_smul p k x x' hθ).isUnit
  have hinv := congrArg
    ((discreteSystemMatrix p k x x' + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)] using hinv

private theorem discreteTikhonovCoeff_perm_symm {N M : ℕ}
    {x : Fin N → unitSquare} {x' : Fin M → unitSquare}
    (τ : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin M))
    (hτ : ∀ i, x (τ i) = reflectUnitSquare (x i))
    (hσ : ∀ m, x' (σ m) = reflectUnitSquare (x' m))
    {θ : ℝ} (hθ : 0 < θ) {c : ℝ} :
    ∀ m : Fin M,
      discreteTikhonovCoeff (fun _ _ : unitSquare ↦ (1 : ℝ))
        (fun u v : unitSquare ↦ gaussianKernel 1 u v) x x' θ (fun _ ↦ c) (σ m) =
      discreteTikhonovCoeff (fun _ _ : unitSquare ↦ (1 : ℝ))
        (fun u v : unitSquare ↦ gaussianKernel 1 u v) x x' θ (fun _ ↦ c) m := by
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ 1
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let L : Matrix (Fin N) (Fin M) ℝ := discreteMarkovMatrix p x * discreteKernelMatrix k x x'
  let A : Matrix (Fin M) (Fin M) ℝ := discreteSystemMatrix p k x x'
  let a : Fin M → ℝ := discreteTikhonovCoeff p k x x' θ (fun _ ↦ c)
  have hcol : ∀ i : Fin N, ∀ m : Fin M, L i (σ m) = L i m := by
    intro i m
    simp only [L, Matrix.mul_apply, discreteMarkovMatrix_apply, discreteKernelMatrix_apply, p,
      one_mul, hσ m]
    calc ∑ j : Fin N, k (x j) (reflectUnitSquare (x' m))
        = ∑ j : Fin N, k (x (τ j)) (reflectUnitSquare (x' m)) :=
          (Equiv.sum_comp τ fun j ↦ k (x j) (reflectUnitSquare (x' m))).symm
      _ = ∑ j : Fin N, k (x j) (x' m) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hτ j]; exact gaussianKernel_reflectUnitSquare 1 (x j) (x' m)
  have hAσ : ∀ m₁ m₂ : Fin M, A (σ m₁) (σ m₂) = A m₁ m₂ := by
    intro m₁ m₂
    change (Lᵀ * L) (σ m₁) (σ m₂) = (Lᵀ * L) m₁ m₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcol i m₁, hcol i m₂]
  have heq_vec : (A + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ (fun m ↦ a (σ m)) =
      (A + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ a := by
    ext m
    have hnorm : ∀ r : Fin M,
        ((A + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ a) r = (Lᵀ *ᵥ fun _ ↦ c) r :=
      fun r ↦ congrFun (discreteSystemMatrix_add_smul_mulVec_cancel p k x x' hθ _) r
    rw [hnorm m]
    have hlhs :
        ((A + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ (fun r ↦ a (σ r))) m =
          ((A + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ a) (σ m) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      calc ∑ r : Fin M, (A m r + θ * (if m = r then 1 else 0)) * a (σ r)
          = ∑ r : Fin M, (A (σ m) (σ r) + θ * (if σ m = σ r then 1 else 0)) * a (σ r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hAσ m r]
            by_cases hmr : m = r
            · subst hmr; simp
            · have hσne : σ m ≠ σ r := fun h ↦ hmr (σ.injective h)
              simp [hmr, hσne]
        _ = ∑ r : Fin M, (A (σ m) r + θ * (if σ m = r then 1 else 0)) * a r :=
            Equiv.sum_comp σ fun r ↦ (A (σ m) r + θ * (if σ m = r then 1 else 0)) * a r
    rw [hlhs, hnorm (σ m)]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcol i m]
  exact fun m ↦ congrFun (discreteSystemMatrix_add_smul_injective p k x x' hθ heq_vec) m

private theorem discreteDenoiser_eq_origin_corner_of_perm_symm {M : ℕ}
    {x' : Fin M → unitSquare} (σ : Equiv.Perm (Fin M))
    (hσ : ∀ m, x' (σ m) = reflectUnitSquare (x' m))
    {a : Fin M → ℝ} (ha : ∀ m, a (σ m) = a m) :
    discreteDenoiser (fun u v : unitSquare ↦ gaussianKernel 1 u v) x' a originPt =
      discreteDenoiser (fun u v : unitSquare ↦ gaussianKernel 1 u v) x' a cornerPt := by
  simp only [discreteDenoiser_apply]
  calc ∑ m : Fin M, a m * gaussianKernel 1 originPt (x' m)
      = ∑ m : Fin M, a (σ m) * gaussianKernel 1 originPt (x' (σ m)) :=
        (Equiv.sum_comp σ fun m ↦ a m * gaussianKernel 1 originPt (x' m)).symm
    _ = ∑ m : Fin M, a m * gaussianKernel 1 cornerPt (x' m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ha m, hσ m, ← reflectUnitSquare_cornerPt, gaussianKernel_reflectUnitSquare]

/-- Refutation of `eqn:scheme:7` (`main.tex:552–554`): under full `StandingAssumptions`
(`A:1`–`A:5`) on `unitSquare` with `k = gaussianKernel 1`, `fbar = k(0, ·) ∈ ℋ`, zero noise
`y_n = 0`, and valid constant Markov kernel `p ≡ 1`, for EVERY `M ≥ 1`, EVERY `N ≥ 1`, and
EVERY `θ > 0`, the discrete denoiser on `unitSquareDiagGrid N` and `unitSquareDiagGrid M` stays
at supremum distance at least `1 / 4` from `fbar`. -/
theorem refute_eqn_scheme_7 :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k p : unitSquare → unitSquare → ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        μ = jointMeasure μX ν ∧
        (∃ x₀ : unitSquare, fbar = fun x ↦ k x₀ x) ∧
        Continuous (Function.uncurry p) ∧
        (∀ u v, 0 < p u v) ∧
        (∀ (α : Measure unitSquare) [IsProbabilityMeasure α] (u : unitSquare),
          ∫ v, p u v ∂α = 1) ∧
        ∀ (M N : ℕ) (θ : ℝ), 0 < M → 0 < N → 0 < θ →
          let x : Fin N → unitSquare := unitSquareDiagGrid N
          let x' : Fin M → unitSquare := unitSquareDiagGrid M
          let rhs : Fin N → ℝ := fun i ↦ ∑ j : Fin N, p (x i) (x j) * fbar (x j)
          let a := discreteTikhonovCoeff p k x x' θ rhs
          (∃ z : unitSquare, (1 / 4 : ℝ) ≤ |discreteDenoiser k x' a z - fbar z|) ∧
            ¬ ∀ z : unitSquare, |discreteDenoiser k x' a z - fbar z| < 1 / 4 := by
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let fbar : unitSquare → ℝ := fun x ↦ k originPt x
  let μX : Measure unitSquare := uniformUnitSquare
  let ν : Kernel unitSquare ℝ := Kernel.const unitSquare (Measure.dirac (0 : ℝ))
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
  have hzero : HasZeroMeanNoiseKernel μX ν :=
    hasZeroMeanNoiseKernel_iff.mpr (.of_forall fun _ ↦
      ⟨by simp only [ν, Kernel.const_apply]; exact integrable_dirac (by simp), by simp [ν]⟩)
  have hSA : StandingAssumptions unitSquare fbar μX ν μ k :=
    ⟨hasTrueImage_gaussianSection, inferInstance, inferInstance, hzero,
      hasJointMarginal_jointMeasure μX ν, isContinuousSPD_gaussianKernel_unitSquare⟩
  refine ⟨fbar, μX, ν, μ, k, p, hSA, rfl, ⟨originPt, rfl⟩, continuous_const,
    fun _ _ ↦ zero_lt_one, fun α _ _ ↦ by simp [p], ?_⟩
  intro M N θ _ _ hθ
  let c : ℝ := ∑ j : Fin N, fbar (unitSquareDiagGrid N j)
  have hrhs : (fun i : Fin N ↦ ∑ j : Fin N, p (unitSquareDiagGrid N i) (unitSquareDiagGrid N j) *
      fbar (unitSquareDiagGrid N j)) = fun _ ↦ c := by
    ext i; simp [p, c]
  dsimp only
  rw [hrhs]
  have ha_symm := discreteTikhonovCoeff_perm_symm (Fin.revPerm (n := N)) (Fin.revPerm (n := M))
    (unitSquareDiagGrid_revPerm N) (unitSquareDiagGrid_revPerm M) hθ (c := c)
  obtain ⟨z, hz⟩ := exists_gap_of_eq_origin_corner
    (discreteDenoiser_eq_origin_corner_of_perm_symm (Fin.revPerm (n := M))
      (unitSquareDiagGrid_revPerm M) ha_symm)
  exact ⟨⟨z, hz⟩, fun hlt ↦ by linarith [hlt z]⟩

/-- Refutation of `eqn:scheme:7` (`main.tex:552–554`) on authentic 2D uniform `K × K` and
`L × L` pixel grids `unitSquareGrid K` and `unitSquareGrid L` (whose empirical measures converge
weakly to `uniformUnitSquare` by `tendsto_avg_unitSquareGrid`): for EVERY `K ≥ 1`, EVERY
`L ≥ 1`, and EVERY `θ > 0`, the discrete denoiser stays at supremum distance at least `1 / 4`
from `fbar`. -/
theorem refute_eqn_scheme_7_grid :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k p : unitSquare → unitSquare → ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        μ = jointMeasure μX ν ∧
        (∃ x₀ : unitSquare, fbar = fun x ↦ k x₀ x) ∧
        Continuous (Function.uncurry p) ∧
        (∀ u v, 0 < p u v) ∧
        (∀ (α : Measure unitSquare) [IsProbabilityMeasure α] (u : unitSquare),
          ∫ v, p u v ∂α = 1) ∧
        ∀ (K L : ℕ) (θ : ℝ), 0 < K → 0 < L → 0 < θ →
          let x : Fin (K * K) → unitSquare := fun idx ↦
            unitSquareGrid K (finProdFinEquiv.symm idx)
          let x' : Fin (L * L) → unitSquare := fun idx ↦
            unitSquareGrid L (finProdFinEquiv.symm idx)
          let rhs : Fin (K * K) → ℝ := fun i ↦ ∑ j : Fin (K * K), p (x i) (x j) * fbar (x j)
          let a := discreteTikhonovCoeff p k x x' θ rhs
          (∃ z : unitSquare, (1 / 4 : ℝ) ≤ |discreteDenoiser k x' a z - fbar z|) ∧
            ¬ ∀ z : unitSquare, |discreteDenoiser k x' a z - fbar z| < 1 / 4 := by
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let fbar : unitSquare → ℝ := fun x ↦ k originPt x
  let μX : Measure unitSquare := uniformUnitSquare
  let ν : Kernel unitSquare ℝ := Kernel.const unitSquare (Measure.dirac (0 : ℝ))
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
  have hzero : HasZeroMeanNoiseKernel μX ν :=
    hasZeroMeanNoiseKernel_iff.mpr (.of_forall fun _ ↦
      ⟨by simp only [ν, Kernel.const_apply]; exact integrable_dirac (by simp), by simp [ν]⟩)
  have hSA : StandingAssumptions unitSquare fbar μX ν μ k :=
    ⟨hasTrueImage_gaussianSection, inferInstance, inferInstance, hzero,
      hasJointMarginal_jointMeasure μX ν, isContinuousSPD_gaussianKernel_unitSquare⟩
  refine ⟨fbar, μX, ν, μ, k, p, hSA, rfl, ⟨originPt, rfl⟩, continuous_const,
    fun _ _ ↦ zero_lt_one, fun α _ _ ↦ by simp [p], ?_⟩
  intro K L θ _ _ hθ
  let x : Fin (K * K) → unitSquare := fun idx ↦ unitSquareGrid K (finProdFinEquiv.symm idx)
  let x' : Fin (L * L) → unitSquare := fun idx ↦ unitSquareGrid L (finProdFinEquiv.symm idx)
  let τ : Equiv.Perm (Fin (K * K)) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Fin.revPerm (n := K)) (Fin.revPerm (n := K))).trans finProdFinEquiv)
  let σ : Equiv.Perm (Fin (L * L)) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Fin.revPerm (n := L)) (Fin.revPerm (n := L))).trans finProdFinEquiv)
  have hτ : ∀ i, x (τ i) = reflectUnitSquare (x i) := fun i ↦ by
    simp only [x, τ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    exact unitSquareGrid_revPerm K (finProdFinEquiv.symm i)
  have hσ : ∀ m, x' (σ m) = reflectUnitSquare (x' m) := fun m ↦ by
    simp only [x', σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    exact unitSquareGrid_revPerm L (finProdFinEquiv.symm m)
  let c : ℝ := ∑ j : Fin (K * K), fbar (x j)
  have hrhs : (fun i : Fin (K * K) ↦ ∑ j : Fin (K * K), p (x i) (x j) * fbar (x j)) =
      fun _ ↦ c := by
    ext i; simp [p, c]
  dsimp only
  change (∃ z : unitSquare,
      (1 / 4 : ℝ) ≤ |discreteDenoiser k x' (discreteTikhonovCoeff p k x x' θ
        (fun i : Fin (K * K) ↦ ∑ j : Fin (K * K), p (x i) (x j) * fbar (x j))) z - fbar z|) ∧
    ¬ ∀ z : unitSquare,
      |discreteDenoiser k x' (discreteTikhonovCoeff p k x x' θ
        (fun i : Fin (K * K) ↦ ∑ j : Fin (K * K), p (x i) (x j) * fbar (x j))) z - fbar z| < 1 / 4
  rw [hrhs]
  have ha_symm := discreteTikhonovCoeff_perm_symm τ σ hτ hσ hθ (c := c)
  obtain ⟨z, hz⟩ := exists_gap_of_eq_origin_corner
    (discreteDenoiser_eq_origin_corner_of_perm_symm σ hσ ha_symm)
  exact ⟨⟨z, hz⟩, fun hlt ↦ by linarith [hlt z]⟩

/-! ### 5. Refutation of Theorem 2 (`thm:2(i)`, `thm:2(ii)`, `thm:2(iii)`, `main.tex:691–702`) -/

/-- Refutation of Theorem 2(i) (`thm:2`, `main.tex:694–698`): under full `StandingAssumptions`
(`A:1`–`A:5`) on `unitSquare` with `k = nonUnivZeroMeanCosKernel` and `fbar ≡ 1`, for `ε₁ = 1 / 2`,
no finite linear combination of kernel sections approximates `fbar` uniformly within `ε₁`. -/
theorem refute_thm_2_part_i :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k : unitSquare → unitSquare → ℝ) (ε₁ : ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        0 < ε₁ ∧
        ¬ ∃ (M : ℕ) (x' : Fin M → unitSquare) (a : Fin M → ℝ),
          ∀ z : unitSquare, |fbar z - ∑ m : Fin M, a m * k (x' m) z| < ε₁ := by
  refine ⟨fun _ ↦ 1, uniformUnitSquare, gaussianNoiseKernel 1,
    jointMeasure uniformUnitSquare (gaussianNoiseKernel 1), nonUnivZeroMeanCosKernel, 1 / 2,
    standingAssumptions_nonUniv_constOne, by norm_num, ?_⟩
  rintro ⟨M, x', a, hlt⟩
  obtain ⟨z, hz⟩ := exists_one_sub_span_ge_one M x' a
  linarith [hlt z]

private theorem twoByTwo_rankOne_solve {d θ : ℝ} (hd : 0 ≤ d) (hθ : 0 < θ) :
    (Matrix.of (fun _ _ : Fin 2 ↦ d) + θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      (![d / (2 * d + θ), d / (2 * d + θ)] : Fin 2 → ℝ) = ![d, d] := by
  have hden : 2 * d + θ ≠ 0 := by linarith
  ext m
  fin_cases m
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.reduceEq, mul_one,
      mul_zero, add_zero]
    field_simp [hden]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.mk_one, Fin.reduceEq, mul_one,
      mul_zero, add_zero]
    field_simp [hden]; ring

private theorem twoPoint_firstTerm_eq (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ 1
    let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
    let x' : Fin 2 → unitSquare := ![originPt, cornerPt]
    let c : ℝ := ∑ j : Fin N, k (unitSquareDiagGrid N j) originPt
    let d : ℝ := (N : ℝ) * c ^ 2
    let A := discreteSystemMatrix p k (unitSquareDiagGrid N) x'
    (A + θ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (A *ᵥ (![1, 0] : Fin 2 → ℝ)) =
      ![d / (2 * d + θ), d / (2 * d + θ)] := by
  intro p k x' c d A
  have hc_symm : ∑ j : Fin N, k (unitSquareDiagGrid N j) cornerPt = c := by
    calc ∑ j : Fin N, k (unitSquareDiagGrid N j) cornerPt
        = ∑ j : Fin N, k (unitSquareDiagGrid N (Fin.revPerm j)) (reflectUnitSquare originPt) := by
          rw [reflectUnitSquare_originPt]
          exact (Equiv.sum_comp (Fin.revPerm (n := N)) fun j ↦
            k (unitSquareDiagGrid N j) cornerPt).symm
      _ = ∑ j : Fin N, k (unitSquareDiagGrid N j) originPt :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [unitSquareDiagGrid_revPerm N j]
            exact gaussianKernel_reflectUnitSquare 1 (unitSquareDiagGrid N j) originPt
  have hA_eq : A = Matrix.of fun _ _ : Fin 2 ↦ d := by
    ext m₁ m₂
    simp only [A, discreteSystemMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      discreteMarkovMatrix_apply, discreteKernelMatrix_apply, Matrix.of_apply, p, one_mul]
    have hcol : ∀ m : Fin 2, ∑ j : Fin N, k (unitSquareDiagGrid N j) (x' m) = c := by
      intro m; fin_cases m
      · rfl
      · exact hc_symm
    simp_rw [hcol]
    simp [Finset.sum_const, nsmul_eq_mul, sq, d]
  have hAabar : A *ᵥ (![1, 0] : Fin 2 → ℝ) = ![d, d] := by
    rw [hA_eq]
    ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine discreteSystemMatrix_add_smul_injective p k (unitSquareDiagGrid N) x' hθ ?_
  change (A + θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      ((A + θ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (A *ᵥ (![1, 0] : Fin 2 → ℝ))) =
    (A + θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![d / (2 * d + θ), d / (2 * d + θ)]
  rw [discreteSystemMatrix_add_smul_mulVec_cancel p k (unitSquareDiagGrid N) x' hθ, hAabar, hA_eq]
  exact (twoByTwo_rankOne_solve (by positivity) hθ).symm

/-- Refutation of Theorem 2(ii) (`thm:2`, `main.tex:699`) under BOTH readings of "the first term
in `eqn:def:err:4` is less than `ε₂`": under full `StandingAssumptions` (`A:1`–`A:5`) on
`unitSquare` with `k = gaussianKernel 1`, `p ≡ 1`, `fbar = k(0, ·)`, `M = 2`,
`x' = ![originPt, cornerPt]`, and `abar = ![1, 0]` (so `K^ν abar = fbar` with zero error in
part `(i)`), for EVERY `N ≥ 1` (on `unitSquareDiagGrid N`) and EVERY `θ > 0`:
1. the error `|firstTerm z - K^ν abar z|` (`eqn:def:err:5`) is at least `1 / 4` at some `z`;
2. the literal norm `|firstTerm x₀|` exceeds `1 / 4` for every `0 < θ < Real.exp (-4)`. -/
theorem refute_thm_2_part_ii :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k p : unitSquare → unitSquare → ℝ)
      (x' : Fin 2 → unitSquare) (abar : Fin 2 → ℝ) (x₀ : unitSquare) (ε₂ : ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        Continuous (Function.uncurry p) ∧
        (∀ u v, 0 < p u v) ∧
        (∀ (α : Measure unitSquare) [IsProbabilityMeasure α] (u : unitSquare),
          ∫ v, p u v ∂α = 1) ∧
        (∀ z : unitSquare, discreteDenoiser k x' abar z = fbar z) ∧
        0 < ε₂ ∧
        (∀ (N : ℕ) (θ : ℝ), 0 < N → 0 < θ →
          let A := discreteSystemMatrix p k (unitSquareDiagGrid N) x'
          let aFirst := (A + θ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (A *ᵥ abar)
          (∃ z : unitSquare,
              ε₂ ≤ |discreteDenoiser k x' aFirst z - discreteDenoiser k x' abar z|) ∧
            ¬ ∀ z : unitSquare,
              |discreteDenoiser k x' aFirst z - discreteDenoiser k x' abar z| < ε₂) ∧
        (∀ (N : ℕ) (θ : ℝ), 0 < N → 0 < θ → θ < Real.exp (-4) →
          let A := discreteSystemMatrix p k (unitSquareDiagGrid N) x'
          let aFirst := (A + θ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (A *ᵥ abar)
          ε₂ ≤ |discreteDenoiser k x' aFirst x₀| ∧
            ¬ |discreteDenoiser k x' aFirst x₀| < ε₂) := by
  let k : unitSquare → unitSquare → ℝ := fun u v ↦ gaussianKernel 1 u v
  let fbar : unitSquare → ℝ := fun x ↦ k originPt x
  let μX : Measure unitSquare := uniformUnitSquare
  let ν : Kernel unitSquare ℝ := gaussianNoiseKernel 1
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ (1 : ℝ)
  let x' : Fin 2 → unitSquare := ![originPt, cornerPt]
  let abar : Fin 2 → ℝ := ![1, 0]
  have hSA : StandingAssumptions unitSquare fbar μX ν μ k :=
    ⟨hasTrueImage_gaussianSection, inferInstance, inferInstance,
      hasZeroMeanNoiseKernel_gaussian μX 1, hasJointMarginal_jointMeasure μX ν,
      isContinuousSPD_gaussianKernel_unitSquare⟩
  have hrep : ∀ z : unitSquare, discreteDenoiser k x' abar z = fbar z := fun z ↦ by
    simp only [discreteDenoiser_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, x', abar, one_mul, zero_mul, add_zero, fbar, k]
    exact gaussianKernel_symm 1 z originPt
  refine ⟨fbar, μX, ν, μ, k, p, x', abar, originPt, 1 / 4, hSA, continuous_const,
    fun _ _ ↦ zero_lt_one, fun α _ _ ↦ by simp [p], hrep, by norm_num, ?_, ?_⟩
  · intro N θ _ hθ
    dsimp only
    rw [twoPoint_firstTerm_eq N hθ]
    simp_rw [hrep]
    let c : ℝ := ∑ j : Fin N, k (unitSquareDiagGrid N j) originPt
    let d : ℝ := (N : ℝ) * c ^ 2
    obtain ⟨z, hz⟩ := exists_gap_of_eq_origin_corner
      (g := discreteDenoiser k x' ![d / (2 * d + θ), d / (2 * d + θ)]) (by
        simp only [discreteDenoiser_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, x', k]
        rw [gaussianKernel_self, gaussianKernel_originPt_cornerPt,
          gaussianKernel_symm 1 cornerPt originPt, gaussianKernel_originPt_cornerPt,
          gaussianKernel_self]
        ring)
    exact ⟨⟨z, hz⟩, fun hlt ↦ by linarith [hlt z]⟩
  · intro N θ hN hθ hθ_lt
    dsimp only
    rw [twoPoint_firstTerm_eq N hθ]
    let c : ℝ := ∑ j : Fin N, k (unitSquareDiagGrid N j) originPt
    let d : ℝ := (N : ℝ) * c ^ 2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hc_ge : (N : ℝ) * Real.exp (-2) ≤ c := by
      calc (N : ℝ) * Real.exp (-2) = ∑ _j : Fin N, Real.exp (-2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin N, k (unitSquareDiagGrid N j) originPt :=
            Finset.sum_le_sum fun j _ ↦ by
              simp only [k, gaussianKernel_apply]
              have hsq : ‖((unitSquareDiagGrid N j : EuclideanSpace ℝ (Fin 2)) - originPt)‖ ^ 2 ≤
                  2 := norm_sub_sq_unitSquare_le (unitSquareDiagGrid N j).2 originPt.2
              rw [Subtype.dist_eq, dist_eq_norm]
              exact Real.exp_le_exp.mpr (by linarith)
    have hd_ge : Real.exp (-4) ≤ d := by
      have he4 : Real.exp (-4 : ℝ) = Real.exp (-2) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      have hc1 : Real.exp (-2) ≤ c := by nlinarith [Real.exp_pos (-2 : ℝ)]
      rw [he4]
      have hsq : Real.exp (-2) ^ 2 ≤ c ^ 2 := by nlinarith [Real.exp_pos (-2 : ℝ)]
      dsimp only [d]; nlinarith [sq_nonneg c]
    have hden_pos : 0 < 2 * d + θ := by linarith [Real.exp_pos (-4 : ℝ)]
    have hα_ge : (1 / 3 : ℝ) ≤ d / (2 * d + θ) := by
      rw [le_div_iff₀ hden_pos]; linarith
    have hval : discreteDenoiser k x' ![d / (2 * d + θ), d / (2 * d + θ)] originPt =
        (d / (2 * d + θ)) * (1 + Real.exp (-2)) := by
      simp only [discreteDenoiser_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, x', k, gaussianKernel_self,
        gaussianKernel_originPt_cornerPt]
      ring
    have hle : (1 / 4 : ℝ) ≤
        |discreteDenoiser k x' ![d / (2 * d + θ), d / (2 * d + θ)] originPt| := by
      rw [hval, abs_of_nonneg (mul_nonneg (by linarith) (by linarith [Real.exp_pos (-2 : ℝ)]))]
      nlinarith [Real.exp_pos (-2 : ℝ)]
    exact ⟨hle, fun hlt ↦ by linarith⟩

private theorem hasLaw_sum_iid_gaussianReal {N : ℕ} (v : ℝ≥0) (s : Finset (Fin N)) :
    HasLaw (fun Y : Fin N → ℝ ↦ ∑ i ∈ s, Y i) (gaussianReal 0 (s.card • v))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) := by
  classical
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  have hindep : iIndepFun (fun i (Y : Fin N → ℝ) ↦ Y i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp only [Finset.sum_empty, Finset.card_empty, zero_smul, gaussianReal_zero_var]
    rw [Measure.map_const, measure_univ, one_smul]
  | @insert a s ha ih =>
    have hcoord : HasLaw (fun Y : Fin N → ℝ ↦ Y a) (gaussianReal 0 v) P :=
      ⟨(measurable_pi_apply a).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 v) a).map_eq⟩
    have hpair : IndepFun (fun Y : Fin N → ℝ ↦ Y a) (fun Y : Fin N → ℝ ↦ ∑ i ∈ s, Y i) P := by
      have h_sets := hindep.indepFun_finset ({a} : Finset (Fin N)) s
        (Finset.disjoint_singleton_left.mpr ha) (fun i ↦ measurable_pi_apply i)
      let φ₁ : (({a} : Finset (Fin N)) → ℝ) → ℝ := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
      let φ₂ : (s → ℝ) → ℝ := fun f ↦ ∑ i : s, f i
      have hcomp := h_sets.comp (measurable_pi_apply ⟨a, Finset.mem_singleton_self a⟩)
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      have heq1 : (φ₁ ∘ fun (Y : Fin N → ℝ) (i : ({a} : Finset (Fin N))) ↦ Y i.1) =
          fun Y : Fin N → ℝ ↦ Y a := rfl
      have heq2 : (φ₂ ∘ fun (Y : Fin N → ℝ) (i : s) ↦ Y i.1) =
          fun Y : Fin N → ℝ ↦ ∑ i ∈ s, Y i := by
        ext Y
        exact Finset.sum_attach s (fun i ↦ Y i)
      rwa [heq1, heq2] at hcomp
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hpair hcoord ih
    have hfn : (fun Y : Fin N → ℝ ↦ ∑ i ∈ insert a s, Y i) =
        (fun Y : Fin N → ℝ ↦ Y a) + fun Y : Fin N → ℝ ↦ ∑ i ∈ s, Y i := by
      ext Y; exact Finset.sum_insert ha
    have hcard : (insert a s).card • v = v + s.card • v := by
      rw [Finset.card_insert_of_notMem ha, add_smul, one_smul, add_comm]
    rw [hfn, hcard]
    refine ⟨((measurable_pi_apply a).add
      (Finset.measurable_sum s fun i _ ↦ measurable_pi_apply i)).aemeasurable, ?_⟩
    simpa using hmap

private theorem hasLaw_normalized_mean_gaussianReal {N : ℕ} (hN : 0 < N) (v : ℝ≥0) :
    HasLaw (fun Y : Fin N → ℝ ↦ (Real.sqrt N)⁻¹ * ∑ i : Fin N, Y i) (gaussianReal 0 v)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) := by
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  have hsum : HasLaw (fun Y : Fin N → ℝ ↦ ∑ i : Fin N, Y i) (gaussianReal 0 (N • v)) P := by
    simpa [Fintype.card_fin] using hasLaw_sum_iid_gaussianReal (N := N) v Finset.univ
  have hmeas_sum : Measurable (fun Y : Fin N → ℝ ↦ ∑ i : Fin N, Y i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  refine ⟨((measurable_const_mul _).comp hmeas_sum).aemeasurable, ?_⟩
  rw [show (fun Y : Fin N → ℝ ↦ (Real.sqrt N)⁻¹ * ∑ i : Fin N, Y i) =
      ((Real.sqrt N)⁻¹ * ·) ∘ (fun Y : Fin N → ℝ ↦ ∑ i : Fin N, Y i) from rfl,
    ← Measure.map_map (measurable_const_mul _) hmeas_sum, hsum.map_eq, gaussianReal_map_const_mul]
  have hvar : NNReal.mk (((Real.sqrt N)⁻¹) ^ 2) (sq_nonneg _) * (N • v) = v := by
    ext
    push_cast
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hN.ne']
  rw [mul_zero, hvar]

/-- Refutation of Theorem 2(iii) (`thm:2`, `main.tex:700`) and `eqn:def:err:6` (`main.tex:685`):
under full `StandingAssumptions` (`A:1`–`A:5`) on `unitSquare` with zero-signal true image
`fbar ≡ 0` (so parts `(i)` and `(ii)` hold with zero error for `M = 1`, `x' = ![x₀]`,
`abar = ![0]`, and any `θ₀ > 0`, allowing `θ = 1`), `k = gaussianKernel 1`, valid Markov kernel
`p ≡ 1`, centered Gaussian noise `Y_n ~ N(0, 100²)`, and `ε₄ = 1 / 4`, for EVERY `N ≥ 1` and
EVERY pixel grid `x : Fin N → unitSquare`, the probability that the operator-normalized second
term of `eqn:def:err:4` at `x₀` is less than `(θ * N^(1/2) * ε₄^(1/2))⁻¹` is strictly less than
`1 - ε₄`. -/
theorem refute_thm_2_part_iii :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (v : ℝ≥0)
      (ν : Kernel unitSquare ℝ) (μ : Measure (unitSquare × ℝ))
      (k p : unitSquare → unitSquare → ℝ) (x₀ : unitSquare) (θ ε₄ : ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        ν = gaussianNoiseKernel v ∧
        μ = jointMeasure μX ν ∧
        Continuous (Function.uncurry p) ∧
        (∀ u w, 0 < p u w) ∧
        (∀ (α : Measure unitSquare) [IsProbabilityMeasure α] (u : unitSquare),
          ∫ w, p u w ∂α = 1) ∧
        0 < θ ∧ 0 < ε₄ ∧ ε₄ < 1 ∧
        ∀ (N : ℕ) (x : Fin N → unitSquare), 0 < N →
          let cN : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, k (x i) x₀
          let secondTerm : (Fin N → ℝ) → ℝ := fun Y ↦
            k x₀ x₀ * ((cN ^ 2 + θ)⁻¹ * (cN * ((N : ℝ)⁻¹ * ∑ n : Fin N, Y n)))
          (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v).real
            {Y | |secondTerm Y| < (θ * (N : ℝ) ^ (1 / 2 : ℝ) * ε₄ ^ (1 / 2 : ℝ))⁻¹} <
            1 - ε₄ := by
  let fbar : unitSquare → ℝ := fun _ ↦ 0
  let μX : Measure unitSquare := uniformUnitSquare
  let v : ℝ≥0 := ⟨100 ^ 2, by positivity⟩
  let ν : Kernel unitSquare ℝ := gaussianNoiseKernel v
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let k : unitSquare → unitSquare → ℝ := fun u w ↦ gaussianKernel 1 u w
  let p : unitSquare → unitSquare → ℝ := fun _ _ ↦ 1
  have hSA : StandingAssumptions unitSquare fbar μX ν μ k :=
    ⟨hasTrueImage_iff.mpr ⟨continuous_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
      inferInstance, inferInstance, hasZeroMeanNoiseKernel_gaussian μX v,
      hasJointMarginal_jointMeasure μX ν, isContinuousSPD_gaussianKernel_unitSquare⟩
  refine ⟨fbar, μX, v, ν, μ, k, p, originPt, 1, 1 / 4, hSA, rfl, rfl, continuous_const,
    fun _ _ ↦ zero_lt_one, fun α _ _ ↦ by simp [p], zero_lt_one, by norm_num, by norm_num, ?_⟩
  intro N x hN
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  let cN : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, k (x i) originPt
  let W : (Fin N → ℝ) → ℝ := fun Y ↦ (Real.sqrt N)⁻¹ * ∑ n : Fin N, Y n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcN_lo : Real.exp (-2) ≤ cN := by
    have hterm : ∀ i : Fin N, Real.exp (-2) ≤ k (x i) originPt := fun i ↦ by
      simp only [k, gaussianKernel_apply]
      have hsq : ‖((x i : EuclideanSpace ℝ (Fin 2)) - originPt)‖ ^ 2 ≤ 2 :=
        norm_sub_sq_unitSquare_le (x i).2 originPt.2
      rw [Subtype.dist_eq, dist_eq_norm]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-2) = (N : ℝ)⁻¹ * ∑ _i : Fin N, Real.exp (-2) := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
      _ ≤ cN := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (inv_nonneg.mpr hN_pos.le)
  have hcN_hi : cN ≤ 1 := by
    calc cN ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ gaussianKernel_le_one zero_le_one (x i) originPt)
            (inv_nonneg.mpr hN_pos.le)
      _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hN_pos.ne']
  have hcoeff_ge : Real.exp (-2) / 2 ≤ cN / (cN ^ 2 + 1) := by
    have hsq : cN ^ 2 + 1 ≤ 2 := by nlinarith [Real.exp_pos (-2 : ℝ)]
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [Real.exp_pos (-2 : ℝ)]
  have h4e2_lt : 4 * Real.exp 2 < 36 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_pos 1]
  have hsub :
      {Y : Fin N → ℝ | |k originPt originPt * ((cN ^ 2 + 1)⁻¹ * (cN * ((N : ℝ)⁻¹ * ∑ n, Y n)))| <
          (1 * (N : ℝ) ^ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ))⁻¹} ⊆
      W ⁻¹' Ioo (-36 : ℝ) 36 := by
    intro Y hY
    simp only [Set.mem_preimage, Set.mem_Ioo]
    have hY' : |k originPt originPt * ((cN ^ 2 + 1)⁻¹ * (cN * ((N : ℝ)⁻¹ * ∑ n, Y n)))| <
        (1 * (N : ℝ) ^ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := hY
    have hk0 : k originPt originPt = 1 := gaussianKernel_self 1 originPt
    have hquarter : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) =
        (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrtN : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
    rw [hk0, one_mul, one_mul, hquarter, hsqrtN] at hY'
    have hW_eq : (N : ℝ)⁻¹ * ∑ n : Fin N, Y n = (Real.sqrt N)⁻¹ * W Y := by
      dsimp only [W]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN_pos.le]
    rw [hW_eq] at hY'
    have hlhs :
        |(cN ^ 2 + 1)⁻¹ * (cN * ((Real.sqrt N)⁻¹ * W Y))| =
          (cN / (cN ^ 2 + 1)) * (Real.sqrt N)⁻¹ * |W Y| := by
      rw [show (cN ^ 2 + 1)⁻¹ * (cN * ((Real.sqrt N)⁻¹ * W Y)) =
            (cN / (cN ^ 2 + 1) * (Real.sqrt N)⁻¹) * W Y by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith [Real.exp_pos (-2 : ℝ)])
          (by positivity)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    have hrhs : (Real.sqrt N * (1 / 2 : ℝ))⁻¹ = 2 * (Real.sqrt N)⁻¹ := by
      have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      field_simp [hsq_pos.ne']
    rw [hlhs, hrhs] at hY'
    have hW_lt : (cN / (cN ^ 2 + 1)) * |W Y| < 2 := by
      have hsq_pos : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hN_pos)
      nlinarith
    have hW_lt2 : |W Y| < 4 * Real.exp 2 := by
      have hle1 : (Real.exp (-2) / 2) * |W Y| ≤ (cN / (cN ^ 2 + 1)) * |W Y| :=
        mul_le_mul_of_nonneg_right hcoeff_ge (abs_nonneg _)
      have hmul : Real.exp (-2) * |W Y| < 4 := by linarith
      have hexp : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 2]
    exact abs_lt.mp (lt_trans hW_lt2 h4e2_lt)
  have hlaw : HasLaw W (gaussianReal 0 v) P := hasLaw_normalized_mean_gaussianReal hN v
  have hmeas_bound :
      P.real (W ⁻¹' Ioo (-36 : ℝ) 36) = (gaussianReal 0 v).real (Ioo (-36 : ℝ) 36) := by
    rw [Measure.real, Measure.real, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioo]
  have hv_ne : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := by rw [h]; rfl
    change (100 : ℝ) ^ 2 = 0 at hv0
    norm_num at hv0
  have hgauss_real :
      (gaussianReal 0 v).real (Ioo (-36 : ℝ) 36) =
        ∫ t in Ioo (-36 : ℝ) 36, gaussianPDFReal 0 v t := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 hv_ne,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
        fun t _ ↦ gaussianPDFReal_nonneg 0 v t)]
  have hpdf_le : ∀ t : ℝ, gaussianPDFReal 0 v t ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    intro t
    rw [gaussianPDFReal_def]
    refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hbound : (gaussianReal 0 v).real (Ioo (-36 : ℝ) 36) ≤
      72 * (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    rw [hgauss_real]
    calc ∫ t in Ioo (-36 : ℝ) 36, gaussianPDFReal 0 v t
        ≤ ∫ _t in Ioo (-36 : ℝ) 36, (Real.sqrt (2 * Real.pi * v))⁻¹ :=
          setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
            (integrableOn_const (by simp)) measurableSet_Ioo fun t _ ↦ hpdf_le t
      _ = 72 * (Real.sqrt (2 * Real.pi * v))⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
          norm_num
  have hsqrt_gt : (200 : ℝ) < Real.sqrt (2 * Real.pi * v) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hv_val : (v : ℝ) = 100 ^ 2 := rfl
    exact (Real.lt_sqrt (by norm_num)).mpr (by rw [hv_val]; nlinarith)
  have hmono : P.real
      {Y : Fin N → ℝ | |k originPt originPt * ((cN ^ 2 + 1)⁻¹ * (cN * ((N : ℝ)⁻¹ * ∑ n, Y n)))| <
          (1 * (N : ℝ) ^ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ))⁻¹} ≤
      P.real (W ⁻¹' Ioo (-36 : ℝ) 36) :=
    measureReal_mono hsub
  have hfrac : 72 * (Real.sqrt (2 * Real.pi * v))⁻¹ < 3 / 4 := by
    have hinv : (Real.sqrt (2 * Real.pi * v))⁻¹ < (200 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hsqrt_gt
    linarith
  linarith

/-! ### 6. Refutation of Corollary 3 (`corr:3`, `main.tex:706–713`, `eqn:scheme:8`) -/

/-- Refutation of Corollary 3 (`corr:3`, `main.tex:706–713`, `eqn:scheme:8`) in its literal
bounded-image form: even with the universal Gaussian kernel `k = gaussianKernel 1`, for the
`[0, 1]`-valued bounded grayscale image `edgeIndicatorFn` on compact `unitSquare` and
`ε₁ = ε₂ = ε₃ = 1 / 8`, EVERY kernel-section output `discreteDenoiser k x' a` (for EVERY `M`,
`x'`, and `a`, hence EVERY realization of `eqn:scheme:5`) has supremum error at least
`1 / 2 > ε₁ + ε₂ + ε₃`. -/
theorem refute_corr_3_bounded :
    ∃ (fbar : unitSquare → ℝ) (k : unitSquare → unitSquare → ℝ) (ε₁ ε₂ ε₃ : ℝ),
      (∀ z, fbar z ∈ Icc (0 : ℝ) 1) ∧
        IsContinuousSPD k ∧
        0 < ε₁ ∧ 0 < ε₂ ∧ 0 < ε₃ ∧
        ∀ (M : ℕ) (x' : Fin M → unitSquare) (a : Fin M → ℝ),
          ¬ ∀ z : unitSquare, |discreteDenoiser k x' a z - fbar z| < ε₁ + ε₂ + ε₃ := by
  let k : unitSquare → unitSquare → ℝ := fun u w ↦ gaussianKernel 1 u w
  refine ⟨edgeIndicatorFn, k, 1 / 8, 1 / 8, 1 / 8, edgeIndicatorFn_mem_Icc,
    isContinuousSPD_gaussianKernel_unitSquare,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro M x' a hlt
  have hcont : Continuous (discreteDenoiser k x' a) := by
    rw [discreteDenoiser_def]
    exact continuous_finset_linear_comb
      (fun m ↦ (continuous_gaussianKernel (Z := unitSquare) 1).comp
        (continuous_id.prodMk continuous_const)) a
  obtain ⟨z, hz⟩ := exists_dist_edgeIndicator_ge_half hcont
  linarith [hlt z]

/-- Refutation of Corollary 3 (`corr:3`, `main.tex:706–713`, `eqn:scheme:8`) even when strengthened
with full `StandingAssumptions` (`A:1`–`A:5`, so `fbar` is continuous and `[0, 1]`-valued): with
`k = nonUnivZeroMeanCosKernel`, `fbar ≡ 1`, and `ε₁ = ε₂ = ε₃ = 1 / 4`, EVERY kernel-section
output `discreteDenoiser k x' a` has supremum error at least `1 > ε₁ + ε₂ + ε₃`. -/
theorem refute_corr_3_standing :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k : unitSquare → unitSquare → ℝ) (ε₁ ε₂ ε₃ : ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        0 < ε₁ ∧ 0 < ε₂ ∧ 0 < ε₃ ∧
        ∀ (M : ℕ) (x' : Fin M → unitSquare) (a : Fin M → ℝ),
          ¬ ∀ z : unitSquare, |discreteDenoiser k x' a z - fbar z| < ε₁ + ε₂ + ε₃ := by
  refine ⟨fun _ ↦ 1, uniformUnitSquare, gaussianNoiseKernel 1,
    jointMeasure uniformUnitSquare (gaussianNoiseKernel 1), nonUnivZeroMeanCosKernel,
    1 / 4, 1 / 4, 1 / 4, standingAssumptions_nonUniv_constOne,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro M x' a hlt
  obtain ⟨z, hz⟩ := exists_one_sub_span_ge_one M x' a
  have hsymm :
      ∑ m : Fin M, a m * nonUnivZeroMeanCosKernel z (x' m) =
        ∑ m : Fin M, a m * nonUnivZeroMeanCosKernel (x' m) z :=
    Finset.sum_congr rfl fun m _ ↦ by rw [nonUnivZeroMeanCosKernel_symm]
  have h1 : |discreteDenoiser nonUnivZeroMeanCosKernel x' a z - 1| =
      |1 - ∑ m : Fin M, a m * nonUnivZeroMeanCosKernel (x' m) z| := by
    rw [discreteDenoiser_apply, hsymm, abs_sub_comm]
  linarith [hlt z]

end Papers.arxiv_2505_21546
