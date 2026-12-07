module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Issa, Amedeo Roberto Esposito,
   Michael Gastpar, "Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
   Leakage", arXiv:2302.14518 (v1), https://arxiv.org/abs/2302.14518. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14518.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Isotropic Gaussian Noise and $L_2$-Ball Leakage Integral

This module formalizes Section 3 and Appendix B of Issa, Esposito, and Gastpar,
*Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal Leakage*:

* The $d$-dimensional isotropic Gaussian density `isotropicGaussianDensity` with variance $\sigma^2$
  per coordinate, together with nonnegativity, normalization, sign-invariance, and maximum at `0`.
* Exact Euclidean distance minimization over a closed $L_2$-ball
  `iInf_lpNorm_two_sub_lpBall` and the corresponding outer-ball density supremum
  `iSup_isotropicGaussianDensity_lpBall`.
* Spherical-angle Wallis/Gamma identities `integral_sin_pow_zero_pi`, `sphericalAngleFactor_eq`,
  and the radial Gaussian moment identity `integral_Ioi_pow_mul_exp_neg_sq`.
* Closed-form evaluation `ballLeakageIntegral_two_isotropicGaussian` of the $L_2$ outer-ball
  leakage integral $h(d, 2, f, R)$ and the per-step logarithmic argument identity
  `gaussianL2StepTerm_eq` for Theorem 4 (`main.tex:311-322`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2302_14518

/-! ### 1. Euclidean Ball Distance Minimization and Outer-Ball Supremum -/

private lemma lpNorm_two_eq_euclideanNorm (d : ℕ) (x : Fin d → ℝ) :
    lpNorm d 2 x = ‖WithLp.toLp 2 x‖ := by
  rw [lpNorm_two, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma lpNorm_two_add_le (d : ℕ) (x y : Fin d → ℝ) :
    lpNorm d 2 (x + y) ≤ lpNorm d 2 x + lpNorm d 2 y := by
  simpa only [lpNorm_two_eq_euclideanNorm, WithLp.toLp_add] using
    norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Euclidean projection onto the closed $L_2$-ball $\mathcal{B}_2^d(0, R)$ attains the minimum
distance $\|w\|_2 - R$ for every $w \notin \mathcal{B}_2^d(0, R)$ ($R \ge 0$). -/
theorem iInf_lpNorm_two_sub_lpBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {w : Fin d → ℝ}
    (hw : w ∉ lpBall d 2 0 R) :
    (⨅ x : lpBall d 2 0 R, lpNorm d 2 (w - x.1)) = lpNorm d 2 w - R := by
  have hw_gt : R < lpNorm d 2 w := by
    rw [mem_lpBall_iff, sub_zero, not_le] at hw
    exact hw
  have hw_pos : 0 < lpNorm d 2 w := lt_of_le_of_lt hR hw_gt
  have hne : Nonempty (lpBall d 2 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  have hbdd : BddBelow (Set.range fun x : lpBall d 2 0 R => lpNorm d 2 (w - x.1)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact lpNorm_nonneg d 2 _⟩
  refine le_antisymm ?_ (le_ciInf fun x => ?_)
  · let xStar : Fin d → ℝ := (R / lpNorm d 2 w) • w
    have hxStar_mem : xStar ∈ lpBall d 2 0 R := by
      rw [mem_lpBall_iff, sub_zero, lpNorm_smul, abs_of_nonneg (div_nonneg hR hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
    have hdiff : w - xStar = (1 - R / lpNorm d 2 w) • w := by
      ext i
      simp only [xStar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h1_sub_pos : 0 < 1 - R / lpNorm d 2 w := sub_pos.mpr ((div_lt_one hw_pos).mpr hw_gt)
    have hval : lpNorm d 2 (w - xStar) = lpNorm d 2 w - R := by
      rw [hdiff, lpNorm_smul, abs_of_pos h1_sub_pos, sub_mul, one_mul,
        div_mul_cancel₀ _ hw_pos.ne']
    rw [← hval]
    exact ciInf_le hbdd ⟨xStar, hxStar_mem⟩
  · have htri : lpNorm d 2 w ≤ lpNorm d 2 (w - x.1) + lpNorm d 2 x.1 := by
      simpa using lpNorm_two_add_le d (w - x.1) x.1
    have hx_le : lpNorm d 2 x.1 ≤ R := by
      have hx := x.2
      rw [mem_lpBall_iff, sub_zero] at hx
      exact hx
    linarith

/-- For $w \notin \mathcal{B}_2^d(0, R)$ ($R \ge 0$), the supremum of the isotropic Gaussian
density over $x \in \mathcal{B}_2^d(0, R)$ equals
$(2\pi\sigma^2)^{-d/2} \exp\bigl(-(\|w\|_2 - R)^2 / (2\sigma^2)\bigr)$. -/
theorem iSup_isotropicGaussianDensity_lpBall {d : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    {w : Fin d → ℝ} (hw : w ∉ lpBall d 2 0 R) :
    (⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1)) =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(lpNorm d 2 w - R) ^ 2 / (2 * σ ^ 2)) := by
  have hw_gt : R < lpNorm d 2 w := by
    rw [mem_lpBall_iff, sub_zero, not_le] at hw
    exact hw
  have hw_pos : 0 < lpNorm d 2 w := lt_of_le_of_lt hR hw_gt
  have hne : Nonempty (lpBall d 2 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  have h_rewrite : ∀ y : Fin d → ℝ,
      isotropicGaussianDensity d σ y =
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(lpNorm d 2 y) ^ 2 / (2 * σ ^ 2)) := by
    intro y
    rw [isotropicGaussianDensity_def, lpNorm_two,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    congr 2
    rw [← Finset.sum_div, neg_div]
  have hbdd : BddAbove (Set.range fun x : lpBall d 2 0 R =>
      isotropicGaussianDensity d σ (w - x.1)) :=
    ⟨isotropicGaussianDensity d σ 0, by
      rintro _ ⟨x, rfl⟩; exact isMaximizedAtZero_isotropicGaussianDensity d σ _⟩
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · rw [h_rewrite]
    have h_dist : lpNorm d 2 w - R ≤ lpNorm d 2 (w - x.1) := by
      have htri : lpNorm d 2 w ≤ lpNorm d 2 (w - x.1) + lpNorm d 2 x.1 := by
        simpa using lpNorm_two_add_le d (w - x.1) x.1
      have hx_le : lpNorm d 2 x.1 ≤ R := by
        have hx := x.2
        rw [mem_lpBall_iff, sub_zero] at hx
        exact hx
      linarith
    have h_sq : (lpNorm d 2 w - R) ^ 2 ≤ (lpNorm d 2 (w - x.1)) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hw_gt.le) h_dist 2
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
    exact div_le_div_of_nonneg_right (neg_le_neg h_sq) (by positivity)
  · let xStar : Fin d → ℝ := (R / lpNorm d 2 w) • w
    have hxStar_mem : xStar ∈ lpBall d 2 0 R := by
      rw [mem_lpBall_iff, sub_zero, lpNorm_smul, abs_of_nonneg (div_nonneg hR hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
    have hdiff : w - xStar = (1 - R / lpNorm d 2 w) • w := by
      ext i
      simp only [xStar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h1_sub_pos : 0 < 1 - R / lpNorm d 2 w := sub_pos.mpr ((div_lt_one hw_pos).mpr hw_gt)
    have hval : lpNorm d 2 (w - xStar) = lpNorm d 2 w - R := by
      rw [hdiff, lpNorm_smul, abs_of_pos h1_sub_pos, sub_mul, one_mul,
        div_mul_cancel₀ _ hw_pos.ne']
    have hatt : isotropicGaussianDensity d σ (w - xStar) =
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(lpNorm d 2 w - R) ^ 2 / (2 * σ ^ 2)) := by
      rw [h_rewrite, hval]
    rw [← hatt]
    exact le_ciSup hbdd ⟨xStar, hxStar_mem⟩

/-! ### 3. Trigonometric and Radial Gamma Identities (Appendix B) -/

/-- Wallis-Gamma sine power integral on $[0, \pi]$:
$\int_0^\pi \sin^n(x)\,dx = \frac{\sqrt{\pi}\,\Gamma((n+1)/2)}{\Gamma(n/2 + 1)}$. -/
theorem integral_sin_pow_zero_pi (n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n) =
      Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
        Nat.cast_zero, zero_add]
      have h0 : (0 : ℝ) / 2 + 1 = 1 := by norm_num
      rw [h0, Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
      exact (Real.mul_self_sqrt Real.pi_pos.le).symm
    · simp only [Nat.zero_add, pow_one, integral_sin, Real.cos_zero, Real.cos_pi,
        sub_neg_eq_add, Nat.cast_one]
      have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
      rw [h1, Real.Gamma_one, mul_one, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
        Real.Gamma_one_half_eq]
      have hnum : (1 : ℝ) + 1 = 2 := by norm_num
      rw [hnum]
      field_simp
    · rw [integral_sin_pow]
      simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_self,
        zero_div, zero_add, ih k (by omega)]
      have hk1 : (((k + 2 : ℕ) : ℝ) + 1) / 2 = ((k : ℝ) + 1) / 2 + 1 := by
        push_cast; ring
      have hk2 : ((k + 2 : ℕ) : ℝ) / 2 + 1 = ((k : ℝ) / 2 + 1) + 1 := by
        push_cast; ring
      have hk2_pos : (0 : ℝ) < (k : ℝ) / 2 + 1 := by positivity
      conv_rhs =>
        rw [hk1, hk2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one hk2_pos.ne']
      have hk_ne : (k : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2_ne : (k : ℝ) / 2 + 1 ≠ 0 := hk2_pos.ne'
      have hg2 : Real.Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hk2_pos).ne'
      generalize Real.Gamma (((k : ℝ) + 1) / 2) = G1
      generalize Real.Gamma ((k : ℝ) / 2 + 1) = G2 at hg2 ⊢
      field_simp

/-- Product of spherical sine integrals:
$2\pi \prod_{i=1}^{d-2} \int_0^\pi \sin^i(\phi)\,d\phi = \frac{2 \pi^{d/2}}{\Gamma(d/2)}$
for $d \ge 2$. -/
theorem sphericalAngleFactor_eq {d : ℕ} (hd : 2 ≤ d) :
    2 * Real.pi * (∏ i ∈ Finset.Icc 1 (d - 2), ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ i) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  simp_rw [integral_sin_pow_zero_pi]
  have hd_ge2 : 2 ≤ d := hd
  have h_prod : ∀ m : ℕ,
      (∏ i ∈ Finset.Icc 1 m,
        Real.sqrt Real.pi * Real.Gamma (((i : ℝ) + 1) / 2) / Real.Gamma ((i : ℝ) / 2 + 1)) =
      Real.sqrt Real.pi ^ m / Real.Gamma (((m : ℝ) + 2) / 2) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ih]
      have heq : (((k : ℝ) + 2) / 2) = (((k + 1 : ℕ) : ℝ) + 1) / 2 := by push_cast; ring
      have heq2 : (((k + 1 : ℕ) : ℝ) + 2) / 2 = ((k + 1 : ℕ) : ℝ) / 2 + 1 := by
        push_cast; ring
      rw [heq, heq2, pow_succ]
      have hg_ne : Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      field_simp
  rw [h_prod (d - 2)]
  have hd_sub : ((d - 2 : ℕ) : ℝ) + 2 = (d : ℝ) := by
    rw [Nat.cast_sub hd_ge2]
    push_cast
    ring
  rw [hd_sub]
  have h_pi : Real.pi * Real.sqrt Real.pi ^ (d - 2) = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_one_add' Real.pi_pos.le (by positivity), Nat.cast_sub hd_ge2]
    congr 1
    push_cast
    ring
  calc
    2 * Real.pi * (Real.sqrt Real.pi ^ (d - 2) / Real.Gamma ((d : ℝ) / 2))
      = 2 * (Real.pi * Real.sqrt Real.pi ^ (d - 2)) / Real.Gamma ((d : ℝ) / 2) := by ring
    _ = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by rw [h_pi]

/-- Half-line Gaussian moment identity:
$\int_0^\infty x^n e^{-x^2}\,dx = \frac{1}{2} \Gamma\bigl(\frac{n+1}{2}\bigr)$. -/
theorem integral_Ioi_pow_mul_exp_neg_sq (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x ^ 2)) =
      Real.Gamma (((n : ℝ) + 1) / 2) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (n : ℝ)) zero_lt_two
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h_fun : (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-x ^ (2 : ℝ))) =
      fun x : ℝ => x ^ n * Real.exp (-x ^ 2) := by
    ext x
    rw [Real.rpow_natCast, Real.rpow_two]
  rw [h_fun] at h
  linarith

/-! ### 4. Closed-Form $L_2$ Outer-Ball Leakage Integral (Theorem 4) -/

private lemma integrableOn_radial_gaussian_term {σ : ℝ} (hσ : 0 < σ) (i : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ i * Real.exp (-u ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (i : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) i])
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]
  ring_nf

private lemma integral_radial_gaussian_term {σ : ℝ} (hσ : 0 < σ) (i : ℕ) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ i * Real.exp (-u ^ 2 / (2 * σ ^ 2))) =
      (σ * Real.sqrt 2) ^ (i + 1) * (Real.Gamma (((i : ℝ) + 1) / 2) / 2) := by
  let c : ℝ := σ * Real.sqrt 2
  have hc : 0 < c := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hc_sq : c ^ 2 = 2 * σ ^ 2 := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have h_comp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ i * Real.exp (-u ^ 2 / (2 * σ ^ 2))) (0 : ℝ) hc
  rw [mul_zero, smul_eq_mul] at h_comp
  have h_congr : (∫ t in Set.Ioi (0 : ℝ), (c * t) ^ i * Real.exp (-(c * t) ^ 2 / (2 * σ ^ 2))) =
      c ^ i * ∫ t in Set.Ioi (0 : ℝ), t ^ i * Real.exp (-t ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hexp : -(c * t) ^ 2 / (2 * σ ^ 2) = -t ^ 2 := by
      rw [mul_pow, hc_sq]
      field_simp
    rw [mul_pow, hexp]
    ring
  have h_val : (∫ u in Set.Ioi (0 : ℝ), u ^ i * Real.exp (-u ^ 2 / (2 * σ ^ 2))) =
      c * (c ^ i * ∫ t in Set.Ioi (0 : ℝ), t ^ i * Real.exp (-t ^ 2)) := by
    have hmul := congrArg (fun z => c * z) h_comp
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    rw [← hmul, h_congr]
  rw [h_val, integral_Ioi_pow_mul_exp_neg_sq i]
  dsimp [c]
  rw [pow_succ']
  ring

private lemma integrableOn_finset_sum_Ioi {s : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun u => ∑ i ∈ s, f i u) (Set.Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ioi {s : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) :
    (∫ u in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Set.Ioi (0 : ℝ), f i u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum_Ioi fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_radial_shifted_gaussian {d : ℕ} (hd : 1 ≤ d) {σ R : ℝ} (hσ : 0 < σ) :
    (∫ ρ in Set.Ioi R, ρ ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))) =
      ∑ i ∈ Finset.range d,
        (Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * (σ * Real.sqrt 2) ^ (i + 1) *
          (Real.Gamma (((i : ℝ) + 1) / 2) / 2) := by
  have h_shift : (∫ ρ in Set.Ioi R, ρ ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))) =
      ∫ u in Set.Ioi (0 : ℝ), (u + R) ^ (d - 1) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
    have h_ind : (∫ ρ in Set.Ioi R, ρ ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))) =
        ∫ ρ : ℝ, (Set.Ioi R).indicator
          (fun ρ => ρ ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))) ρ :=
      (MeasureTheory.integral_indicator measurableSet_Ioi).symm
    have h_ind0 : (∫ u in Set.Ioi (0 : ℝ), (u + R) ^ (d - 1) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) =
        ∫ u : ℝ, (Set.Ioi (0 : ℝ)).indicator
          (fun u => (u + R) ^ (d - 1) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) u :=
      (MeasureTheory.integral_indicator measurableSet_Ioi).symm
    rw [h_ind, h_ind0, ← MeasureTheory.integral_add_right_eq_self _ R]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : 0 < u
    · have huR : u + R ∈ Set.Ioi R := by simpa using hu
      simp [Set.mem_Ioi.mpr hu, huR, add_sub_cancel_right]
    · have huR : u + R ∉ Set.Ioi R := by simpa using hu
      simp [hu, huR]
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have h_expand : ∀ u : ℝ,
      (u + R) ^ (d - 1) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) =
        ∑ i ∈ Finset.range d,
          ((Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i)) *
            (u ^ i * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
    intro u
    rw [add_pow, hd_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h_shift]
  simp_rw [h_expand]
  rw [integral_finset_sum_Ioi fun i _ => (integrableOn_radial_gaussian_term hσ i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, integral_radial_gaussian_term hσ i]
  ring

private lemma sphereFactor_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [finrank_euclideanSpace, Fintype.card_fin, Measure.real,
    EuclideanSpace.volume_ball (Fin d) (0 : EuclideanSpace ℝ (Fin d)) 1,
    Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have h_sqrt : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hg_succ : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one hd_pos.ne'
  rw [h_sqrt, hg_succ]
  field_simp

private lemma integrableOn_radial_shifted_gaussian {d : ℕ} (hd : 1 ≤ d) {σ R : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2)))
      (Set.Ioi R) := by
  have h_eq : (fun ρ : ℝ => ρ ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))) =
      fun ρ : ℝ => ((ρ - R) + R) ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2)) := by
    ext ρ; ring_nf
  rw [h_eq]
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have h_sum : ∀ u : ℝ,
      (u + R) ^ (d - 1) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) =
        ∑ i ∈ Finset.range d,
          ((Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i)) *
            (u ^ i * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
    intro u
    rw [add_pow, hd_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_int0 : IntegrableOn
      (fun u : ℝ => (u + R) ^ (d - 1) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) := by
    simp_rw [h_sum]
    exact integrableOn_finset_sum_Ioi fun i _ =>
      (integrableOn_radial_gaussian_term hσ i).const_mul _
  rw [← integrable_indicator_iff measurableSet_Ioi] at h_int0
  rw [← integrable_indicator_iff measurableSet_Ioi]
  rw [← (measurePreserving_add_right volume R).integrable_comp_emb
    (Homeomorph.addRight R).measurableEmbedding]
  refine h_int0.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [Function.comp_def, Homeomorph.coe_addRight]
  by_cases hu : 0 < u
  · have huR : u + R ∈ Set.Ioi R := by simpa using hu
    simp [Set.mem_Ioi.mpr hu, huR]
  · have huR : u + R ∉ Set.Ioi R := by simpa using hu
    simp [hu, huR]

private def euclideanHomeomorph (d : ℕ) : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toEquiv := (WithLp.equiv 2 (Fin d → ℝ)).symm
  continuous_toFun := PiLp.continuous_toLp 2 _
  continuous_invFun := PiLp.continuous_ofLp 2 _

/-- Integrability of the outer-$L_2$-ball isotropic Gaussian supremum. -/
theorem integrableOn_iSup_isotropicGaussianDensity_compl_lpBall {d : ℕ} {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 ≤ R) :
    IntegrableOn
      (fun w => ⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1))
      (lpBall d 2 0 R)ᶜ volume := by
  rcases d with _ | d
  · have h_empty : (lpBall 0 2 0 R)ᶜ = ∅ := by
      ext w
      have hw0 : w = 0 := Subsingleton.elim _ _
      simp only [mem_compl_iff, mem_lpBall_iff, sub_zero, hw0, lpNorm_zero, hR, not_true_eq_false,
        mem_empty_iff_false]
    rw [h_empty]
    exact integrableOn_empty
  · have hd : 1 ≤ d + 1 := Nat.le_add_left 1 d
    have : Nonempty (Fin (d + 1)) := ⟨⟨0, hd⟩⟩
    rw [← integrable_indicator_iff (measurableSet_lpBall (d + 1) 2 0 R).compl]
    let e := PiLp.volume_preserving_toLp (Fin (d + 1))
    let g : ℝ → ℝ := (Set.Ioi R).indicator fun ρ =>
      (2 * Real.pi * σ ^ 2) ^ (-((d + 1 : ℕ) : ℝ) / 2) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))
    have h_eq : ((lpBall (d + 1) 2 0 R)ᶜ.indicator
        (fun w => ⨆ x : lpBall (d + 1) 2 0 R, isotropicGaussianDensity (d + 1) σ (w - x.1))) =
        fun w => g ‖euclideanHomeomorph (d + 1) w‖ := by
      ext w
      by_cases hw : w ∈ lpBall (d + 1) 2 0 R
      · have hle : ‖euclideanHomeomorph (d + 1) w‖ ≤ R := by
          change ‖WithLp.toLp 2 w‖ ≤ R
          rw [← lpNorm_two_eq_euclideanNorm]
          rw [mem_lpBall_iff, sub_zero] at hw
          exact hw
        simp [hw, g, not_lt.mpr hle]
      · have hgt : R < ‖euclideanHomeomorph (d + 1) w‖ := by
          change R < ‖WithLp.toLp 2 w‖
          rw [← lpNorm_two_eq_euclideanNorm]
          rw [mem_lpBall_iff, sub_zero, not_le] at hw
          exact hw
        rw [Set.indicator_of_mem (Set.mem_compl hw)]
        simp only [g, Set.mem_Ioi.mpr hgt, Set.indicator_of_mem]
        have hnorm : ‖euclideanHomeomorph (d + 1) w‖ = lpNorm (d + 1) 2 w :=
          (lpNorm_two_eq_euclideanNorm (d + 1) w).symm
        rw [hnorm]
        exact iSup_isotropicGaussianDensity_lpBall hσ hR hw
    have he_eq :
        (euclideanHomeomorph (d + 1) : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1))) =
          WithLp.toLp 2 :=
      rfl
    have he_mp : MeasurePreserving (euclideanHomeomorph (d + 1)) volume volume := by
      simpa only [he_eq] using e
    have h_comp_int :=
      he_mp.integrable_comp_emb (euclideanHomeomorph (d + 1)).measurableEmbedding
        (g := fun y : EuclideanSpace ℝ (Fin (d + 1)) => g ‖y‖)
    dsimp only [Function.comp_def] at h_comp_int
    rw [h_eq, h_comp_int]
    rw [integrable_fun_norm_addHaar volume (f := g), finrank_euclideanSpace, Fintype.card_fin]
    have h_rad : IntegrableOn
        (fun ρ : ℝ => ρ ^ ((d + 1) - 1) *
          ((2 * Real.pi * σ ^ 2) ^ (-((d + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))))
        (Set.Ioi R) := by
      have h_mul : (fun ρ : ℝ => ρ ^ ((d + 1) - 1) *
          ((2 * Real.pi * σ ^ 2) ^ (-((d + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2)))) =
          fun ρ : ℝ => (2 * Real.pi * σ ^ 2) ^ (-((d + 1 : ℕ) : ℝ) / 2) *
            (ρ ^ ((d + 1) - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))) := by
        ext ρ; ring
      rw [h_mul]
      exact (integrableOn_radial_shifted_gaussian hd hσ).const_mul _
    rw [← integrable_indicator_iff measurableSet_Ioi] at h_rad
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h_rad.congr (Filter.Eventually.of_forall fun ρ => ?_)
    by_cases hρR : R < ρ
    · have hρ0 : 0 < ρ := lt_of_le_of_lt hR hρR
      simp [g, hρR, hρ0, smul_eq_mul]
    · by_cases hρ0 : 0 < ρ
      · simp [g, hρR, hρ0]
      · simp [g, hρR, hρ0]

/-- Closed-form evaluation of the $L_2$ outer-ball leakage integral $h(d, 2, f, R)$ for
isotropic Gaussian noise (valid for all $d \ge 1$, $\sigma > 0$, $R \ge 0$). -/
theorem ballLeakageIntegral_two_isotropicGaussian {d : ℕ} (hd : 1 ≤ d) {σ R : ℝ} (hσ : 0 < σ)
    (hR : 0 ≤ R) :
    ballLeakageIntegral d 2 (isotropicGaussianDensity d σ) R =
      (1 / Real.Gamma ((d : ℝ) / 2)) *
        ∑ i ∈ Finset.range d,
          (Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
            (R / (σ * Real.sqrt 2)) ^ (d - 1 - i) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let e := PiLp.volume_preserving_toLp (Fin d)
  let g : ℝ → ℝ := (Set.Ioi R).indicator fun ρ =>
    (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2))
  have h_eq : ((lpBall d 2 0 R)ᶜ.indicator
      (fun w => ⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1))) =
      fun w => g ‖euclideanHomeomorph d w‖ := by
    ext w
    by_cases hw : w ∈ lpBall d 2 0 R
    · have hle : ‖euclideanHomeomorph d w‖ ≤ R := by
        change ‖WithLp.toLp 2 w‖ ≤ R
        rw [← lpNorm_two_eq_euclideanNorm]
        rw [mem_lpBall_iff, sub_zero] at hw
        exact hw
      simp [hw, g, not_lt.mpr hle]
    · have hgt : R < ‖euclideanHomeomorph d w‖ := by
        change R < ‖WithLp.toLp 2 w‖
        rw [← lpNorm_two_eq_euclideanNorm]
        rw [mem_lpBall_iff, sub_zero, not_le] at hw
        exact hw
      rw [Set.indicator_of_mem (Set.mem_compl hw)]
      simp only [g, Set.mem_Ioi.mpr hgt, Set.indicator_of_mem]
      have hnorm : ‖euclideanHomeomorph d w‖ = lpNorm d 2 w :=
        (lpNorm_two_eq_euclideanNorm d w).symm
      rw [hnorm]
      exact iSup_isotropicGaussianDensity_lpBall hσ hR hw
  have he_eq : (euclideanHomeomorph d : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 := rfl
  have he_mp : MeasurePreserving (euclideanHomeomorph d) volume volume := by
    simpa only [he_eq] using e
  have h_comp_int :
      (∫ w : Fin d → ℝ, g ‖euclideanHomeomorph d w‖) =
        ∫ y : EuclideanSpace ℝ (Fin d), g ‖y‖ :=
    he_mp.integral_comp (euclideanHomeomorph d).measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin d) => g ‖y‖)
  rw [ballLeakageIntegral_def,
    ← MeasureTheory.integral_indicator (measurableSet_lpBall d 2 0 R).compl,
    h_eq, h_comp_int]
  rw [integral_fun_norm_addHaar volume (f := g), nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    sphereFactor_euclideanSpace hd, finrank_euclideanSpace, Fintype.card_fin]
  have h_rad_eq : (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (d - 1) • g ρ) =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        ∫ ρ in Set.Ioi R, ρ ^ (d - 1) * Real.exp (-(ρ - R) ^ 2 / (2 * σ ^ 2)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
    by_cases hρR : R < ρ
    · have hρ0 : 0 < ρ := lt_of_le_of_lt hR hρR
      simp only [g, Set.mem_Ioi.mpr hρR, Set.indicator_of_mem, Set.mem_Ioi.mpr hρ0, smul_eq_mul]
      ring
    · by_cases hρ0 : 0 < ρ
      · simp [g, hρR, hρ0]
      · simp [g, hρR, hρ0]
  rw [h_rad_eq, integral_radial_shifted_gaussian hd hσ]
  simp_rw [Finset.mul_sum]
  congr 1
  ext i
  let c : ℝ := σ * Real.sqrt 2
  have hc : 0 < c := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hc_sq : c ^ 2 = 2 * σ ^ 2 := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have h_pref : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) =
      (c ^ d)⁻¹ := by
    have hbase : 2 * Real.pi * σ ^ 2 = c ^ 2 * Real.pi := by
      rw [hc_sq]
      ring
    have hexp_pi : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
    rw [hbase, Real.mul_rpow (sq_nonneg c) Real.pi_pos.le, mul_assoc,
      ← Real.rpow_add Real.pi_pos, hexp_pi, Real.rpow_zero, mul_one,
      ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
    have hexp : ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hc.le, Real.rpow_natCast]
  by_cases hi : i < d
  · have h_pow : (c ^ d)⁻¹ * c ^ (i + 1) = (c ^ (d - 1 - i))⁻¹ := by
      have hd_split : d = (d - 1 - i) + (i + 1) := by omega
      conv_lhs => rw [hd_split, pow_add, mul_inv]
      rw [mul_assoc (c ^ (d - 1 - i))⁻¹ (c ^ (i + 1))⁻¹ (c ^ (i + 1)),
        inv_mul_cancel₀ (pow_pos hc (i + 1)).ne', mul_one]
    calc
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
            ((Nat.choose (d - 1) i : ℝ) * R ^ (d - 1 - i) * c ^ (i + 1) *
              (Real.Gamma (((i : ℝ) + 1) / 2) / 2)))
        = 2 * (((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2)) *
              c ^ (i + 1)) *
            ((1 / Real.Gamma ((d : ℝ) / 2)) * (Nat.choose (d - 1) i : ℝ) *
              Real.Gamma (((i : ℝ) + 1) / 2) * R ^ (d - 1 - i) / 2) := by ring
      _ = 2 * ((c ^ d)⁻¹ * c ^ (i + 1)) *
            ((1 / Real.Gamma ((d : ℝ) / 2)) * (Nat.choose (d - 1) i : ℝ) *
              Real.Gamma (((i : ℝ) + 1) / 2) * R ^ (d - 1 - i) / 2) := by rw [h_pref]
      _ = (1 / Real.Gamma ((d : ℝ) / 2)) *
            ((Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
              (R / (σ * Real.sqrt 2)) ^ (d - 1 - i)) := by
          rw [h_pow, div_pow]
          dsimp only [c]
          ring
  · have hchoose : Nat.choose (d - 1) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hchoose]

/-- Equivalent factored form of $h(d, 2, f, R)$ for strictly positive radius $R > 0$. -/
theorem ballLeakageIntegral_two_isotropicGaussian_of_pos {d : ℕ} (hd : 1 ≤ d) {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) :
    ballLeakageIntegral d 2 (isotropicGaussianDensity d σ) R =
      (R / (σ * Real.sqrt 2)) ^ (d - 1) * (1 / Real.Gamma ((d : ℝ) / 2)) *
        ∑ i ∈ Finset.range d,
          (Nat.choose (d - 1) i : ℝ) * (σ * Real.sqrt 2 / R) ^ i *
            Real.Gamma (((i : ℝ) + 1) / 2) := by
  rw [ballLeakageIntegral_two_isotropicGaussian hd hσ hR.le, mul_assoc]
  simp_rw [Finset.mul_sum]
  congr 1
  ext i
  let c : ℝ := σ * Real.sqrt 2
  have hc : 0 < c := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  by_cases hi : i < d
  · have hi_le : i ≤ d - 1 := Nat.le_sub_one_of_lt hi
    have h_pow : (R / c) ^ (d - 1) * (c / R) ^ i = (R / c) ^ (d - 1 - i) := by
      have hd_split : d - 1 = (d - 1 - i) + i := (Nat.sub_add_cancel hi_le).symm
      have hinv : c / R = (R / c)⁻¹ := (inv_div R c).symm
      conv_lhs => rw [hd_split, pow_add, hinv, inv_pow]
      rw [mul_assoc ((R / c) ^ (d - 1 - i)) ((R / c) ^ i) (((R / c) ^ i)⁻¹),
        mul_inv_cancel₀ (pow_pos (div_pos hR hc) i).ne', mul_one]
    calc
      (1 / Real.Gamma ((d : ℝ) / 2)) *
          ((Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) * (R / c) ^ (d - 1 - i))
        = (1 / Real.Gamma ((d : ℝ) / 2)) *
            ((Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
              ((R / c) ^ (d - 1) * (c / R) ^ i)) := by rw [← h_pow]
      _ = (R / c) ^ (d - 1) *
            ((1 / Real.Gamma ((d : ℝ) / 2)) *
              ((Nat.choose (d - 1) i : ℝ) * (c / R) ^ i * Real.Gamma (((i : ℝ) + 1) / 2))) := by
          ring
  · have hchoose : Nat.choose (d - 1) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hchoose]

/-- Algebraic identity for the per-step $L_2$-Gaussian maximal-leakage bound argument:
$f(0) V_2(d, R) + h(d, 2, f, R)$ matches the explicit Gamma-binomial formula in Theorem 4
(`main.tex:311-322`). -/
theorem gaussianL2StepTerm_eq {d : ℕ} (hd : 1 ≤ d) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    isotropicGaussianDensity d σ 0 * lpBallVolume d 2 R +
        ballLeakageIntegral d 2 (isotropicGaussianDensity d σ) R =
      lpBallVolume d 2 R / (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) +
        (1 / Real.Gamma ((d : ℝ) / 2)) *
          ∑ i ∈ Finset.range d,
            (Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
              (R / (σ * Real.sqrt 2)) ^ (d - 1 - i) := by
  have hbase : 0 ≤ 2 * Real.pi * σ ^ 2 := by positivity
  have hexp : -(d : ℝ) / 2 = -((d : ℝ) / 2) := by ring
  rw [isotropicGaussianDensity_zero, ballLeakageIntegral_two_isotropicGaussian hd hσ hR,
    hexp, Real.rpow_neg hbase]
  ring

/-- Global integrability of the $L_2$-ball supremum of the isotropic Gaussian density. -/
theorem integrable_ballSup_isotropicGaussian {d : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    Integrable
      (fun w => ⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1)) volume := by
  have hmeas_ball : MeasurableSet (lpBall d 2 0 R) := measurableSet_lpBall d 2 0 R
  rw [← integrableOn_univ, ← Set.union_compl_self (lpBall d 2 0 R)]
  refine IntegrableOn.union ?_
    (integrableOn_iSup_isotropicGaussianDensity_compl_lpBall hσ hR)
  have hcomp : IsCompact (lpBall d 2 0 R) := isCompact_lpBall zero_lt_two 0 R
  have hne : Nonempty (lpBall d 2 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  have h_bdd : ∀ w ∈ lpBall d 2 0 R,
      ‖⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1)‖ ≤
        isotropicGaussianDensity d σ 0 := by
    intro w _
    have hnonneg : 0 ≤ ⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1) :=
      Real.iSup_nonneg fun x => isotropicGaussianDensity_nonneg d σ (w - x.1)
    rw [Real.norm_of_nonneg hnonneg]
    exact ciSup_le fun x => isMaximizedAtZero_isotropicGaussianDensity d σ (w - x.1)
  have h_aesm : AEStronglyMeasurable
      (fun w => ⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1))
      (volume.restrict (lpBall d 2 0 R)) := by
    have h_eq : Set.EqOn
        (fun w => ⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1))
        (fun _ => isotropicGaussianDensity d σ 0) (lpBall d 2 0 R) := by
      intro w hw
      refine le_antisymm ?_ ?_
      · exact ciSup_le fun x => isMaximizedAtZero_isotropicGaussianDensity d σ (w - x.1)
      · have hle := le_ciSup
          (f := fun x : lpBall d 2 0 R => isotropicGaussianDensity d σ (w - x.1))
          ⟨isotropicGaussianDensity d σ 0, by
            rintro _ ⟨x, rfl⟩
            exact isMaximizedAtZero_isotropicGaussianDensity d σ _⟩
          ⟨w, hw⟩
        simpa [sub_self] using hle
    exact (aestronglyMeasurable_const).congr
      (Filter.EventuallyEq.symm (ae_restrict_of_forall_mem hmeas_ball h_eq))
  exact IntegrableOn.of_bound hcomp.measure_lt_top h_aesm (isotropicGaussianDensity d σ 0)
    (ae_restrict_of_forall_mem hmeas_ball h_bdd)

end Papers.arxiv_2302_14518
