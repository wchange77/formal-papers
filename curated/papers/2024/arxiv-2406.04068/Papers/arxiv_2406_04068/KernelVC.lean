module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# VC Dimension of Euclidean Balls, Kernel/Distributional Assumptions, and Volume Estimates

This module develops the geometric and combinatorial ingredients needed for Section 4.2 and
Appendix C (`sec:calsharpproofs`) of Chidambaram and Ge (2024) (`arXiv:2406.04068v1`):

1. `allBalls` and `ratClosedBalls`: VC dimension at most `d + 2` for Euclidean open/closed balls
   in `EuclideanSpace ℝ (Fin d)` (via Radon's linear-dependence lifting to `Fin (d + 2) → ℝ`),
   countability of rational closed balls, and sandwich approximation of arbitrary balls by
   rational closed balls.
2. `prodSetFamily`: transfer of `HasVCDimLe`, countability, and measurability to product cylinder
   families `{B ×ˢ A | B ∈ ℬ}`.
3. `volume_closedBall_diff_le`: explicit Lebesgue measure bound on spherical shells in
   `EuclideanSpace ℝ (Fin d)`.
4. `IsPaperKernel` (`kernelassumpt`), `IsRepairedKernel` (repaired $u^d L(u) \to 0$ condition),
   `IsPaperDist` (`distassumpt`), and `IsAhlforsRegularDist`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section BallVC

/-- Family of all open and closed Euclidean balls in `EuclideanSpace ℝ (Fin d)`. -/
def allBalls (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {B | ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    B = Metric.closedBall c r ∨ B = Metric.ball c r}

/-- Countable family of closed Euclidean balls in `EuclideanSpace ℝ (Fin d)` with rational center
and nonnegative rational radius. -/
def ratClosedBalls (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {B | ∃ (c : Fin d → ℚ) (r : ℚ), 0 ≤ r ∧
    B = Metric.closedBall (WithLp.toLp 2 (fun i ↦ (c i : ℝ))) (r : ℝ)}

lemma ratClosedBalls_subset_allBalls (d : ℕ) : ratClosedBalls d ⊆ allBalls d := by
  rintro B ⟨c, r, _, rfl⟩
  exact ⟨WithLp.toLp 2 (fun i ↦ (c i : ℝ)), (r : ℝ), Or.inl rfl⟩

lemma ratClosedBalls_countable (d : ℕ) : (ratClosedBalls d).Countable := by
  have heq : ratClosedBalls d =
      (fun p : (Fin d → ℚ) × {r : ℚ // 0 ≤ r} ↦
        Metric.closedBall (WithLp.toLp 2 (fun i ↦ (p.1 i : ℝ))) (p.2.1 : ℝ)) ''
        Set.univ := by
    ext B
    simp only [ratClosedBalls, Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨c, r, hr, rfl⟩
      exact ⟨c, r, hr, rfl⟩
    · rintro ⟨c, r, hr, rfl⟩
      exact ⟨c, r, hr, rfl⟩
  rw [heq]
  exact Set.Countable.image Set.countable_univ _

lemma measurableSet_of_mem_ratClosedBalls {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B ∈ ratClosedBalls d) : MeasurableSet B := by
  obtain ⟨c, r, _, rfl⟩ := hB
  exact Metric.isClosed_closedBall.measurableSet

private noncomputable def ballLift (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 2) → ℝ :=
  fun i ↦
    if h : i.val < d then x ⟨i.val, h⟩
    else if i.val = d then ‖x‖ ^ 2
    else 1

private lemma ballLift_coord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ballLift d x ⟨j.val, by omega⟩ = x j := by
  simp [ballLift, j.isLt]

private lemma ballLift_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ballLift d x ⟨d, by omega⟩ = ‖x‖ ^ 2 := by
  simp [ballLift]

private lemma ballLift_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ballLift d x ⟨d + 1, by omega⟩ = 1 := by
  simp [ballLift]

/-- Euclidean open and closed balls in `ℝ^d` have VC dimension at most `d + 2`. -/
theorem hasVCDimLe_allBalls (d : ℕ) : HasVCDimLe (allBalls d) (d + 2) := by
  intro S hS hshat
  let f : S → (Fin (d + 2) → ℝ) := fun x ↦ ballLift d x.1
  have hnot : ¬ LinearIndependent ℝ f := by
    intro hli
    have hcard : Fintype.card S ≤ Module.finrank ℝ (Fin (d + 2) → ℝ) :=
      hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hS, Module.finrank_pi_fintype, Module.finrank_self] at hcard
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hcard
    omega
  obtain ⟨w, hw_sum, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hsum_one : ∑ x : S, w x = 0 := by
    have h := congrFun hw_sum ⟨d + 1, by omega⟩
    simpa [f, ballLift_one, Finset.sum_apply] using h
  have hsum_norm : ∑ x : S, w x * ‖x.1‖ ^ 2 = 0 := by
    have h := congrFun hw_sum ⟨d, by omega⟩
    simpa [f, ballLift_norm_sq, Finset.sum_apply, smul_eq_mul] using h
  have hsum_coord : ∀ j : Fin d, ∑ x : S, w x * x.1 j = 0 := fun j ↦ by
    have h := congrFun hw_sum ⟨j.val, by omega⟩
    simpa [f, ballLift_coord, Finset.sum_apply, smul_eq_mul] using h
  have hsum_vec : ∑ x : S, w x • x.1 = 0 := by
    ext j
    have h := hsum_coord j
    simp only [PiLp.zero_apply]
    simpa [PiLp.smul_apply, smul_eq_mul, Finset.sum_apply] using h
  let T : Set (EuclideanSpace ℝ (Fin d)) := {x | ∃ hx : x ∈ S, 0 < w ⟨x, hx⟩}
  have hTS : T ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := fun _ hx ↦ hx.1
  obtain ⟨B, ⟨c, r, hB_eq⟩, hBT⟩ := hshat hTS
  have hw_inner : ∑ x : S, w x * inner ℝ x.1 c = 0 := by
    calc ∑ x : S, w x * inner ℝ x.1 c
        = ∑ x : S, inner ℝ (w x • x.1) c := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [real_inner_smul_left]
      _ = inner ℝ (∑ x : S, w x • x.1) c := (sum_inner _ _ _).symm
      _ = 0 := by rw [hsum_vec, inner_zero_left]
  have hsum_dist : ∑ x : S, w x * (‖x.1 - c‖ ^ 2 - r ^ 2) = 0 := by
    have hexpand : ∀ x : S, w x * (‖x.1 - c‖ ^ 2 - r ^ 2) =
        w x * ‖x.1‖ ^ 2 - 2 * (w x * inner ℝ x.1 c) + (‖c‖ ^ 2 - r ^ 2) * w x := fun x ↦ by
      rw [norm_sub_sq_real]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_norm, hw_inner, hsum_one]
    ring
  have hpos_exists : ∃ y : S, 0 < w y := by
    by_contra! hle
    have hnonneg : ∀ y : S, 0 ≤ -w y := fun y ↦ neg_nonneg.mpr (hle y)
    have hsum_neg : ∑ y : S, (-w y) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_one, neg_zero]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnonneg y).mp hsum_neg x₀
      (Finset.mem_univ x₀)
    exact hx₀ (by linarith)
  obtain ⟨y₀, hy₀⟩ := hpos_exists
  rcases hB_eq with rfl | rfl
  · have hy₀_mem : y₀.1 ∈ Metric.closedBall c r :=
      (hBT.symm ▸ (show y₀.1 ∈ T from ⟨y₀.2, hy₀⟩)).2
    have hr0 : 0 ≤ r := (norm_nonneg (y₀.1 - c)).trans (by simpa [dist_eq_norm] using hy₀_mem)
    have hterm_nonneg : ∀ x : S, 0 ≤ w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) := by
      intro x
      rcases lt_trichotomy 0 (w x) with hpos | hzero | hneg
      · have hxT : x.1 ∈ T := ⟨x.2, hpos⟩
        have hxB : x.1 ∈ Metric.closedBall c r := (hBT.symm ▸ hxT).2
        have hle_r : ‖x.1 - c‖ ≤ r := by simpa [dist_eq_norm] using hxB
        have hsq_le : ‖x.1 - c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (x.1 - c)]
        exact mul_nonneg hpos.le (sub_nonneg.mpr hsq_le)
      · rw [← hzero, zero_mul]
      · have hxT : x.1 ∉ T := fun h ↦ by
          obtain ⟨_, hpos⟩ := h
          linarith
        have hxB : x.1 ∉ Metric.closedBall c r := fun hmem ↦ hxT (hBT ▸ ⟨x.2, hmem⟩)
        have hgt_r : r < ‖x.1 - c‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_eq_norm]
          using hxB)
        have hsq_lt : r ^ 2 < ‖x.1 - c‖ ^ 2 := by nlinarith [norm_nonneg (x.1 - c), hr0]
        nlinarith
    have hneg_exists : ∃ z : S, w z < 0 := by
      by_contra! hge
      have hsum_zero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hge z).mp hsum_one y₀
        (Finset.mem_univ y₀)
      linarith
    obtain ⟨z₀, hz₀⟩ := hneg_exists
    have hz₀_lt : 0 < w z₀ * (r ^ 2 - ‖z₀.1 - c‖ ^ 2) := by
      have hxT : z₀.1 ∉ T := fun h ↦ by
        obtain ⟨_, hpos⟩ := h
        linarith
      have hxB : z₀.1 ∉ Metric.closedBall c r := fun hmem ↦ hxT (hBT ▸ ⟨z₀.2, hmem⟩)
      have hgt_r : r < ‖z₀.1 - c‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_eq_norm]
        using hxB)
      have hsq_lt : r ^ 2 < ‖z₀.1 - c‖ ^ 2 := by nlinarith [norm_nonneg (z₀.1 - c), hr0]
      exact mul_pos_of_neg_of_neg hz₀ (by linarith)
    have hsum_pos : 0 < ∑ x : S, w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) :=
      Finset.sum_pos' (fun x _ ↦ hterm_nonneg x) ⟨z₀, Finset.mem_univ z₀, hz₀_lt⟩
    have hzero2 : ∑ x : S, w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) = 0 := by
      have heq : ∑ x : S, w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) =
          -∑ x : S, w x * (‖x.1 - c‖ ^ 2 - r ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [heq, hsum_dist, neg_zero]
    linarith
  · have hy₀_mem : y₀.1 ∈ Metric.ball c r :=
      (hBT.symm ▸ (show y₀.1 ∈ T from ⟨y₀.2, hy₀⟩)).2
    have hr0 : 0 ≤ r :=
      (norm_nonneg (y₀.1 - c)).trans (le_of_lt (by simpa [dist_eq_norm] using hy₀_mem))
    have hterm_nonneg : ∀ x : S, 0 ≤ w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) := by
      intro x
      rcases lt_trichotomy 0 (w x) with hpos | hzero | hneg
      · have hxT : x.1 ∈ T := ⟨x.2, hpos⟩
        have hxB : x.1 ∈ Metric.ball c r := (hBT.symm ▸ hxT).2
        have hlt_r : ‖x.1 - c‖ < r := by simpa [dist_eq_norm] using hxB
        have hsq_lt : ‖x.1 - c‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (x.1 - c)]
        exact mul_nonneg hpos.le (by linarith)
      · rw [← hzero, zero_mul]
      · have hxT : x.1 ∉ T := fun h ↦ by
          obtain ⟨_, hpos⟩ := h
          linarith
        have hxB : x.1 ∉ Metric.ball c r := fun hmem ↦ hxT (hBT ▸ ⟨x.2, hmem⟩)
        have hge_r : r ≤ ‖x.1 - c‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hxB)
        have hsq_le : r ^ 2 ≤ ‖x.1 - c‖ ^ 2 := by nlinarith [norm_nonneg (x.1 - c), hr0]
        nlinarith
    have hy₀_lt : 0 < w y₀ * (r ^ 2 - ‖y₀.1 - c‖ ^ 2) := by
      have hlt_r : ‖y₀.1 - c‖ < r := by simpa [dist_eq_norm] using hy₀_mem
      have hsq_lt : ‖y₀.1 - c‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (y₀.1 - c)]
      exact mul_pos hy₀ (by linarith)
    have hsum_pos : 0 < ∑ x : S, w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) :=
      Finset.sum_pos' (fun x _ ↦ hterm_nonneg x) ⟨y₀, Finset.mem_univ y₀, hy₀_lt⟩
    have hzero2 : ∑ x : S, w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) = 0 := by
      have heq : ∑ x : S, w x * (r ^ 2 - ‖x.1 - c‖ ^ 2) =
          -∑ x : S, w x * (‖x.1 - c‖ ^ 2 - r ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [heq, hsum_dist, neg_zero]
    linarith

lemma hasVCDimLe_ratClosedBalls (d : ℕ) : HasVCDimLe (ratClosedBalls d) (d + 2) :=
  (hasVCDimLe_allBalls d).mono_left (ratClosedBalls_subset_allBalls d)

private lemma exists_rat_center_close {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : Fin d → ℚ, dist x (WithLp.toLp 2 (fun i ↦ (c i : ℝ))) < δ := by
  let η : ℝ := δ / ((d : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hcoord : ∀ i : Fin d, ∃ q : ℚ, |x i - (q : ℝ)| < η := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x i - η < x i + η)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose c hc using hcoord
  refine ⟨c, ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(x - WithLp.toLp 2 (fun j ↦ (c j : ℝ))) i‖ ^ 2 < δ ^ 2 := by
    calc ∑ i : Fin d, ‖(x - WithLp.toLp 2 (fun j ↦ (c j : ℝ))) i‖ ^ 2
        ≤ ∑ _i : Fin d, η ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : ‖(x - WithLp.toLp 2 (fun j ↦ (c j : ℝ))) i‖ = |x i - (c i : ℝ)| := by
            simp [Real.norm_eq_abs]
          rw [hi]
          nlinarith [abs_nonneg (x i - (c i : ℝ)), hc i]
      _ = (d : ℝ) * η ^ 2 := by simp
      _ = (d : ℝ) * (δ / ((d : ℝ) + 1)) ^ 2 := rfl
      _ < δ ^ 2 := by
        have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith
        have hden : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
        rw [div_pow, ← mul_div_assoc, mul_comm (d : ℝ), mul_div_assoc,
          mul_lt_iff_lt_one_right (sq_pos_of_pos hδ)]
        exact (div_lt_one hden).mpr hd_lt
  calc √(∑ i : Fin d, ‖(x - WithLp.toLp 2 (fun j ↦ (c j : ℝ))) i‖ ^ 2)
      < √(δ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
    _ = δ := Real.sqrt_sq hδ.le

lemma exists_ratClosedBall_superset {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∃ B ∈ ratClosedBalls d, Metric.closedBall x r ⊆ B ∧ B ⊆ Metric.closedBall x (r + δ) := by
  obtain ⟨c, hc⟩ := exists_rat_center_close x (by positivity : 0 < δ / 3)
  let cvec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (c i : ℝ))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : r + δ / 3 < r + 2 * δ / 3)
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨Metric.closedBall cvec (q : ℝ), ⟨c, q, hq0, rfl⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Metric.mem_closedBall] at hz ⊢
    have hzc : dist z cvec ≤ dist z x + dist x cvec := dist_triangle z x cvec
    linarith
  · rw [Metric.mem_closedBall] at hz ⊢
    have hzx : dist z x ≤ dist z cvec + dist cvec x := dist_triangle z cvec x
    rw [dist_comm cvec x] at hzx
    linarith

lemma exists_ratClosedBall_subset_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) :
    ∃ B ∈ ratClosedBalls d, Metric.closedBall x (r - δ) ⊆ B ∧ B ⊆ Metric.ball x r := by
  by_cases hle : r ≤ δ
  · obtain ⟨c, hc⟩ := exists_rat_center_close x (by positivity : 0 < r / 3)
    let cvec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (c i : ℝ))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : r / 3 < 2 * r / 3)
    have hq0 : 0 ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨Metric.closedBall cvec (q : ℝ), ⟨c, q, hq0, rfl⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hz ⊢
      have hzc : dist z cvec ≤ dist z x + dist x cvec := dist_triangle z x cvec
      linarith
    · rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      have hzx : dist z x ≤ dist z cvec + dist cvec x := dist_triangle z cvec x
      rw [dist_comm cvec x] at hzx
      linarith
  · obtain ⟨c, hc⟩ := exists_rat_center_close x (by positivity : 0 < δ / 3)
    let cvec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (c i : ℝ))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : r - 2 * δ / 3 < r - δ / 3)
    have hgt : δ < r := not_le.mp hle
    have hq0 : 0 ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨Metric.closedBall cvec (q : ℝ), ⟨c, q, hq0, rfl⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hz ⊢
      have hzc : dist z cvec ≤ dist z x + dist x cvec := dist_triangle z x cvec
      linarith
    · rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      have hzx : dist z x ≤ dist z cvec + dist cvec x := dist_triangle z cvec x
      rw [dist_comm cvec x] at hzx
      linarith

end BallVC

section ProductVC

/-- Product cylinder set family `{B ×ˢ A | B ∈ ℬ}` on `α × β`. -/
def prodSetFamily {α β : Type*} (ℬ : Set (Set α)) (A : Set β) : Set (Set (α × β)) :=
  {S | ∃ B ∈ ℬ, S = B ×ˢ A}

lemma prodSetFamily_countable {α β : Type*} {ℬ : Set (Set α)} (hℬ : ℬ.Countable) (A : Set β) :
    (prodSetFamily ℬ A).Countable := by
  have heq : prodSetFamily ℬ A = (fun B : Set α ↦ B ×ˢ A) '' ℬ := by
    ext S
    simp [prodSetFamily, eq_comm]
  rw [heq]
  exact hℬ.image _

lemma measurableSet_of_mem_prodSetFamily {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ℬ : Set (Set α)} (hℬ : ∀ B ∈ ℬ, MeasurableSet B) {A : Set β} (hA : MeasurableSet A)
    {S : Set (α × β)} (hS : S ∈ prodSetFamily ℬ A) : MeasurableSet S := by
  obtain ⟨B, hB, rfl⟩ := hS
  exact (hℬ B hB).prod hA

lemma hasVCDimLe_prodSetFamily {α β : Type*} {ℬ : Set (Set α)} {D : ℕ}
    (hvc : HasVCDimLe ℬ D) (A : Set β) : HasVCDimLe (prodSetFamily ℬ A) D := by
  classical
  intro S hS hshat
  have hA : ∀ p ∈ S, p.2 ∈ A := by
    intro p hp
    obtain ⟨_, ⟨B, _, rfl⟩, hEq⟩ := hshat (Set.singleton_subset_iff.mpr hp)
    have hp_in : p ∈ (S : Set (α × β)) ∩ B ×ˢ A := hEq.symm ▸ Set.mem_singleton p
    exact hp_in.2.2
  have hinj : Set.InjOn Prod.fst (S : Set (α × β)) := by
    intro p hp q hq hpq
    by_contra hne
    obtain ⟨_, ⟨B, _, rfl⟩, hEq⟩ := hshat (Set.singleton_subset_iff.mpr hp)
    have hp_in : p ∈ (S : Set (α × β)) ∩ B ×ˢ A := hEq.symm ▸ Set.mem_singleton p
    have hq_in : q ∈ (S : Set (α × β)) ∩ B ×ˢ A :=
      ⟨hq, ⟨hpq ▸ hp_in.2.1, hA q hq⟩⟩
    rw [hEq, Set.mem_singleton_iff] at hq_in
    exact hne hq_in.symm
  have hcard : (S.image Prod.fst).card = D + 1 := by
    rw [Finset.card_image_of_injOn hinj, hS]
  refine hvc (S.image Prod.fst) hcard fun T hT ↦ ?_
  let T' : Set (α × β) := {p | p ∈ (S : Set (α × β)) ∧ p.1 ∈ T}
  have hT'S : T' ⊆ (S : Set (α × β)) := fun _ hp ↦ hp.1
  obtain ⟨_, ⟨B, hB, rfl⟩, hEq⟩ := hshat hT'S
  refine ⟨B, hB, Subset.antisymm ?_ ?_⟩
  · rintro a ⟨haS, haB⟩
    have ha_img : a ∈ S.image Prod.fst := Finset.mem_coe.mp haS
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp ha_img
    have hp_in : p ∈ (S : Set (α × β)) ∩ B ×ˢ A := ⟨hpS, haB, hA p hpS⟩
    rw [hEq] at hp_in
    exact hp_in.2
  · intro a haT
    have haS : a ∈ (S.image Prod.fst : Set α) := hT haT
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp haS)
    have hpT' : p ∈ T' := ⟨hpS, haT⟩
    have hp_in : p ∈ (S : Set (α × β)) ∩ B ×ˢ A := hEq.symm ▸ hpT'
    exact ⟨haS, hp_in.2.1⟩

end ProductVC

section VolumeAndAssumptions

lemma volume_closedBall_diff_le {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {r₁ r₂ R : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ ≤ R) :
    volume.real (Metric.closedBall x r₂ \ Metric.closedBall x r₁) ≤
      ((√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * d * R ^ (d - 1)) * (r₂ - r₁) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let c_d : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hcd_nn : 0 ≤ c_d := div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (Real.Gamma_nonneg_of_nonneg (by positivity))
  have hfin₁ : volume (Metric.closedBall x r₁) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hfin₂ : volume (Metric.closedBall x r₂) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsub : Metric.closedBall x r₁ ⊆ Metric.closedBall x r₂ :=
    Metric.closedBall_subset_closedBall hr₁₂
  rw [Measure.real, measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet hfin₁,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin₂,
    EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (hr₁.trans hr₁₂),
    ENNReal.toReal_ofReal hr₁, ENNReal.toReal_ofReal hcd_nn]
  have hr2_nn : 0 ≤ r₂ := hr₁.trans hr₁₂
  have hR_nn : 0 ≤ R := hr2_nn.trans hr₂R
  have hpow_diff : r₂ ^ d - r₁ ^ d ≤ (d : ℝ) * R ^ (d - 1) * (r₂ - r₁) := by
    have hfac : r₂ ^ d - r₁ ^ d =
        (r₂ - r₁) * ∑ i ∈ Finset.range d, r₂ ^ i * r₁ ^ (d - 1 - i) := by
      rw [← (Commute.all r₂ r₁).mul_geom_sum₂ d]
    have hsum_le : ∑ i ∈ Finset.range d, r₂ ^ i * r₁ ^ (d - 1 - i) ≤ (d : ℝ) * R ^ (d - 1) := by
      calc ∑ i ∈ Finset.range d, r₂ ^ i * r₁ ^ (d - 1 - i)
          ≤ ∑ _i ∈ Finset.range d, R ^ (d - 1) := Finset.sum_le_sum fun i hi ↦ by
            have hi_lt : i < d := Finset.mem_range.mp hi
            have h1 : r₂ ^ i ≤ R ^ i := pow_le_pow_left₀ hr2_nn hr₂R i
            have h2 : r₁ ^ (d - 1 - i) ≤ R ^ (d - 1 - i) :=
              pow_le_pow_left₀ hr₁ (hr₁₂.trans hr₂R) _
            calc r₂ ^ i * r₁ ^ (d - 1 - i)
                ≤ R ^ i * R ^ (d - 1 - i) :=
                  mul_le_mul h1 h2 (pow_nonneg hr₁ _) (pow_nonneg hR_nn _)
              _ = R ^ (i + (d - 1 - i)) := (pow_add R _ _).symm
              _ = R ^ (d - 1) := by congr 1; omega
        _ = (d : ℝ) * R ^ (d - 1) := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hr₁₂)
    linarith [hfac, hmul]
  calc r₂ ^ d * c_d - r₁ ^ d * c_d = (r₂ ^ d - r₁ ^ d) * c_d := by ring
    _ ≤ ((d : ℝ) * R ^ (d - 1) * (r₂ - r₁)) * c_d := mul_le_mul_of_nonneg_right hpow_diff hcd_nn
    _ = (c_d * d * R ^ (d - 1)) * (r₂ - r₁) := by ring

/-- Paper's stated **Assumption `kernelassumpt`** (`arXiv:2406.04068v1`, Appendix C):
bounded radial antitone kernel `K(x) = L(‖x‖) ∈ [0, K*]` with `u * L(u) → 0` and `L(u*) > 0`. -/
def IsPaperKernel (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (L : ℝ → ℝ) (Kstar : ℝ),
    (∀ x, K x ∈ Set.Icc 0 Kstar) ∧
    (∀ x, K x = L ‖x‖) ∧
    AntitoneOn L (Set.Ici 0) ∧
    Tendsto (fun u : ℝ ↦ u * L u) atTop (𝓝 0) ∧
    ∃ ustar > 0, 0 < L ustar

/-- Repaired **Assumption `kernelassumpt`** for dimension `d` (Devroye 1978 Theorem 2):
strengthens `u * L(u) → 0` to `u^d * L(u) → 0`. -/
def IsRepairedKernel (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (L : ℝ → ℝ) (Kstar : ℝ),
    (∀ x, K x ∈ Set.Icc 0 Kstar) ∧
    (∀ x, K x = L ‖x‖) ∧
    AntitoneOn L (Set.Ici 0) ∧
    Tendsto (fun u : ℝ ↦ u ^ d * L u) atTop (𝓝 0) ∧
    ∃ ustar > 0, 0 < L ustar

lemma isRepairedKernel_one_iff_isPaperKernel (K : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsRepairedKernel 1 K ↔ IsPaperKernel 1 K := by
  simp [IsRepairedKernel, IsPaperKernel]

lemma IsRepairedKernel.toIsPaperKernel {d : ℕ} (hd : 1 ≤ d) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsRepairedKernel d K) : IsPaperKernel d K := by
  obtain ⟨L, Kstar, hrng, heq, hanti, htend, hustar⟩ := hK
  refine ⟨L, Kstar, hrng, heq, hanti, ?_, hustar⟩
  have hLnn : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ L u := fun {u} hu ↦ by
    let v : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then u else 0)
    have hv : ‖v‖ = u := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d, ‖v i‖ ^ 2 = u ^ 2 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [v, Real.norm_eq_abs]
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [v, hi0]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum, Real.sqrt_sq hu]
    have hk_mem := hrng v
    rw [heq, hv] at hk_mem
    exact hk_mem.1
  have hnn : ∀ᶠ u : ℝ in atTop, 0 ≤ u * L u := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact mul_nonneg hu (hLnn hu)
  have hle : ∀ᶠ u : ℝ in atTop, u * L u ≤ u ^ d * L u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_nn : 0 ≤ u := zero_le_one.trans hu
    have hpow : u ≤ u ^ d := by
      simpa using pow_le_pow_right₀ hu hd
    exact mul_le_mul_of_nonneg_right hpow (hLnn hu_nn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend hnn hle

/-- Paper's stated **Assumption `distassumpt`** (`arXiv:2406.04068v1`, Appendix C) for a joint
probability measure `P` on `ℝ^d × ℝ`: `X` has compact topological support `supp(P.map Prod.fst)`
and Lebesgue density `p` bounded below by `c₀ > 0` on the support, `|Y - m(X)| ≤ B` a.s., and
`m(x) = E[Y | X = x]` is bounded and continuous on the support. -/
def IsPaperDist (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  IsCompact (P.map Prod.fst).support ∧
  ∃ (p : EuclideanSpace ℝ (Fin d) → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (M B c₀ : ℝ),
    0 < c₀ ∧ 0 ≤ M ∧ 0 ≤ B ∧
    (∀ x, 0 ≤ p x) ∧ Measurable p ∧
    P.map Prod.fst = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
    (∀ x ∈ (P.map Prod.fst).support, c₀ ≤ p x) ∧
    Measurable m ∧ ContinuousOn m (P.map Prod.fst).support ∧
    (∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M) ∧
    P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] (fun z ↦ m z.1) ∧
    ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B

/-- Repaired **Assumption `distassumpt`**: augments `IsPaperDist d P` with Ahlfors regularity
(local volume lower bound `c₁ * r^d ≤ volume.real (supp ∩ closedBall x r)` on the support),
ruling out cusps and thin islands accumulating at support points. -/
def IsAhlforsRegularDist (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  IsPaperDist d P ∧
  ∃ (c₁ r₀ : ℝ), 0 < c₁ ∧ 0 < r₀ ∧
    ∀ x ∈ (P.map Prod.fst).support, ∀ r ∈ Set.Ioc 0 r₀,
      c₁ * r ^ d ≤ volume.real ((P.map Prod.fst).support ∩ Metric.closedBall x r)

lemma IsAhlforsRegularDist.toIsPaperDist {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hP : IsAhlforsRegularDist d P) :
    IsPaperDist d P :=
  hP.1

end VolumeAndAssumptions

end Papers.arxiv_2406_04068
