module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.WellPosednessErrata

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 4.3 Continuous-Forcing Counterexample (`arXiv:2605.19992v1`)

Formalizes the counterexamples refuting the literal classical well-posedness claim of Theorem 4.3
(`MAS_arxive_0515.tex:808`) under the paper's standing forcing regularity
$f \in C(\overline{Q}_\infty)$ (`:470`), both for pointwise $C^{2,1}$ closed-loop solutions and
for $C(\mathbb{R}_{\ge 0}; (H^2(0, 1))^4) \cap C^1(\mathbb{R}_{\ge 0}; (L^2(0, 1))^4)$ solutions
(`theorem_4_2_continuous_forcing_counterexample`).
-/

public section
noncomputable section
open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace Topology
namespace Papers.arxiv_2605_19992

private lemma orthonormal_erratum3Modes2 :
    Orthonormal ℝ (fun k ↦ toScalarL2 (drMode 2 two_pos (erratum3Subseq k))) := by
  rw [orthonormal_iff_ite]; intro j k; by_cases hjk : j = k
  · subst hjk; simp [norm_toScalarL2_drMode]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    exact inner_toScalarL2_drMode_eq_zero 2 two_pos
      (erratum3Subseq_strictMono.injective.ne hjk)

private lemma erratum3Subseq_gap_of_lt {j k : ℕ} (hjk : j < k) :
    4 * erratum3Subseq j + 4 ≤ erratum3Subseq k := by
  induction hjk with
  | refl => simp only [erratum3Subseq_succ]; exact le_rfl
  | step _ ih => simp only [erratum3Subseq_succ]; omega

private lemma erratum3_opRef_bessel_contradiction {W : ℝ → ScalarL2}
    (hcls : IsInhomogeneousClassicalSolution (opRefL2 erratum3Params)
      (fun t ↦ toScalarL2 (fun x ↦ erratum3Forcing x t)) 0 W) : False := by
  have h1 := hcls.mem_domain zero_le_one
  let z : ScalarL2 := opRefL2 erratum3Params ⟨W 1, h1⟩
  let e : ℕ → ScalarL2 := fun k ↦ toScalarL2 (drMode 2 two_pos (erratum3Subseq k))
  let L : ℕ → ScalarL2 →L[ℝ] ℝ := fun k ↦ innerSL ℝ (e k)
  let y : ℕ → ℝ → ℝ := fun k t ↦ L k (W t)
  let d : ℕ → ℝ := fun k ↦ ⟪toScalarL2 (drMode 1 zero_lt_one (erratum3Subseq k)), e k⟫_ℝ
  let r : ℕ → ℝ → ℝ := fun k s ↦
    ⟪toScalarL2 (fun x ↦ erratum3Forcing x s), e k⟫_ℝ -
      (1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k
  have hf_cont : ContinuousOn (fun s ↦ toScalarL2 (fun x ↦ erratum3Forcing x s)) (Icc 0 1) :=
    (toScalarL2_continuousOn erratum3Forcing_continuousOn).mono Icc_subset_Ici_self
  have hL_cont (k : ℕ) : ContinuousOn (fun s ↦ ⟪toScalarL2 (fun x ↦ erratum3Forcing x s), e k⟫_ℝ)
      (Icc 0 1) :=
    ((innerSL ℝ (e k)).continuous.comp_continuousOn hf_cont).congr fun _ _ ↦ real_inner_comm _ _
  have hr_cont (k : ℕ) : ContinuousOn (r k) (Icc 0 1) :=
    (hL_cont k).sub
      ((continuousOn_const.mul (continuous_tentBump k).continuousOn).mul continuousOn_const)
  have hmode (k : ℕ) : let lam := drEigVal 2 two_pos (erratum3Subseq k)
      lam * y k 1 = lam * ∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s)) *
        ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k + r k s) := by
    intro lam
    have hdy : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun τ ↦ Real.exp (lam * τ) * y k τ)
        (Real.exp (lam * s) * ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k + r k s)) s :=
      fun s hs ↦ by
        have hs0 : 0 ≤ s := (Set.mem_Ioo.mp hs).1.le
        have hds := (hcls.hasDerivWithinAt hs0).hasDerivAt (Ici_mem_nhds (Set.mem_Ioo.mp hs).1)
        have hys : HasDerivAt (fun τ ↦ y k τ) (L k (opRefL2 erratum3Params
            ⟨W s, hcls.mem_domain hs0⟩ + toScalarL2 (fun x ↦ erratum3Forcing x s))) s :=
          (L k).hasFDerivAt.comp_hasDerivAt s hds
        have hL_op : L k (opRefL2 erratum3Params ⟨W s, hcls.mem_domain hs0⟩) =
            -lam * y k s := by
          change ⟪e k, opRefL2 erratum3Params ⟨W s, hcls.mem_domain hs0⟩⟫_ℝ =
            -lam * ⟪e k, W s⟫_ℝ
          rw [real_inner_comm _ (e k), opRefL2_inner_drMode, real_inner_comm (W s) (e k)]
        have hL_f : L k (toScalarL2 (fun x ↦ erratum3Forcing x s)) =
            (1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k + r k s := by
          change ⟪e k, toScalarL2 (fun x ↦ erratum3Forcing x s)⟫_ℝ = _
          rw [real_inner_comm _ (e k)]; dsimp only [r]; ring
        refine ((((hasDerivAt_id' s).const_mul lam).exp).mul hys).congr_deriv ?_
        rw [map_add, hL_op, hL_f]; ring
    have hint_f : IntervalIntegrable (fun s ↦ Real.exp (lam * s) *
        ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k + r k s)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((((continuousOn_const.mul (continuous_tentBump k).continuousOn).mul continuousOn_const).add
          (hr_cont k)))).integrableOn_compact isCompact_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((L k).continuous.comp_continuousOn (hcls.continuousOn.mono Icc_subset_Ici_self)))
      hdy hint_f
    change ∫ s in (0 : ℝ)..1, Real.exp (lam * s) *
        ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k + r k s) =
      Real.exp (lam * 1) * y k 1 - Real.exp (lam * 0) * y k 0 at hftc
    have hy0 : y k 0 = 0 := by dsimp only [y]; rw [hcls.apply_zero, map_zero]
    rw [mul_one, hy0, mul_zero, sub_zero] at hftc
    have hexp_c : Real.exp (-lam) * Real.exp lam = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc lam * y k 1 = lam * (Real.exp (-lam) * (Real.exp lam * y k 1)) := by
          rw [← mul_assoc (Real.exp (-lam)), hexp_c, one_mul]
      _ = _ := by
          rw [← hftc, ← intervalIntegral.integral_const_mul]
          exact congrArg (lam * ·) (intervalIntegral.integral_congr fun s _ ↦ by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf)
  have hdiag (k : ℕ) : 1 / 28 ≤ d k ∧
      drEigVal 2 two_pos (erratum3Subseq k) ≤ 2 * drEigVal 1 zero_lt_one (erratum3Subseq k) := by
    let m := erratum3Subseq k
    let ω := drFreq 1 zero_lt_one m; let ν := drFreq 2 two_pos m
    have hm1 : 1 ≤ m := one_le_erratum3Subseq k
    have hω_gt := drFreq_gt_one 1 zero_lt_one m; have hν_gt := drFreq_gt_one 2 two_pos m
    have hlt := drFreq_one_lt_drFreq_two m
    have hω_mem := drFreq_mem 1 zero_lt_one m; have hν_mem := drFreq_mem 2 two_pos m
    have hdiff_le : ν - ω ≤ Real.pi / 2 := by
      have h1 : (m : ℝ) * Real.pi + Real.pi / 2 < ω := hω_mem.1
      have h2 : ν < ((m + 1 : ℕ) : ℝ) * Real.pi := hν_mem.2
      push_cast at h2; linarith
    have hsin_le := Real.mul_le_sin (sub_pos.mpr hlt).le hdiff_le
    have hsin_diff : Real.sin (ν - ω) =
        Real.sin ω * Real.sin ν * (2 / ν - 1 / ω) := by
      have h1 : ω * Real.cos ω = -Real.sin ω := by linarith [drFreq_eq 1 zero_lt_one m]
      have h2 : ν * Real.cos ν = -2 * Real.sin ν := by linarith [drFreq_eq 2 two_pos m]
      have hω0 : ω ≠ 0 := (zero_lt_one.trans hω_gt).ne'
      have hν0 : ν ≠ 0 := (zero_lt_one.trans hν_gt).ne'
      have hcω : Real.cos ω = -Real.sin ω / ω := eq_div_of_mul_eq hω0 (by linarith)
      have hcν : Real.cos ν = -2 * Real.sin ν / ν := eq_div_of_mul_eq hν0 (by linarith)
      rw [Real.sin_sub, hcω, hcν]
      ring
    have hsin_prod := sin_drFreq_one_mul_two_gt hm1
    have hsin_prod_le : Real.sin ω * Real.sin ν ≤ 1 := by
      nlinarith [abs_le.mp (Real.abs_sin_le_one ω), abs_le.mp (Real.abs_sin_le_one ν)]
    have hsin_bd : (2 / Real.pi) * (ν - ω) ≤ 2 / ν := by
      have hωpos : 0 < ω := zero_lt_one.trans hω_gt
      have hνpos : 0 < ν := zero_lt_one.trans hν_gt
      have h2ω : 2 / ν - 1 / ω ≤ 2 / ν := by linarith [div_pos zero_lt_one hωpos]
      have hmul : Real.sin ω * Real.sin ν * (2 / ν - 1 / ω) ≤ 1 * (2 / ν) := by
        calc Real.sin ω * Real.sin ν * (2 / ν - 1 / ω)
            ≤ Real.sin ω * Real.sin ν * (2 / ν) :=
              mul_le_mul_of_nonneg_left h2ω (by linarith)
          _ ≤ 1 * (2 / ν) :=
              mul_le_mul_of_nonneg_right hsin_prod_le (div_nonneg zero_le_two hνpos.le)
      change (2 / Real.pi) * (ν - ω) ≤ Real.sin (ν - ω) at hsin_le
      linarith
    have hsq_gap : ν ^ 2 - ω ^ 2 < 7 := by
      have hpi_d2 := Real.pi_lt_d2
      have h1 : ν * (ν - ω) ≤ Real.pi := by
        have hpos : 0 < Real.pi / 2 * ν := by positivity
        calc ν * (ν - ω) = (Real.pi / 2 * ν) * ((2 / Real.pi) * (ν - ω)) := by
              field_simp [Real.pi_pos.ne']
          _ ≤ (Real.pi / 2 * ν) * (2 / ν) := mul_le_mul_of_nonneg_left hsin_bd hpos.le
          _ = Real.pi := by
            have hνpos : 0 < ν := zero_lt_one.trans hν_gt
            field_simp [hνpos.ne']
      have h2 : ν ^ 2 - ω ^ 2 < 2 * (ν * (ν - ω)) := by
        have hsum : ν + ω < 2 * ν := by linarith
        calc ν ^ 2 - ω ^ 2 = (ν + ω) * (ν - ω) := by ring
          _ < (2 * ν) * (ν - ω) := mul_lt_mul_of_pos_right hsum (sub_pos.mpr hlt)
          _ = 2 * (ν * (ν - ω)) := by ring
      linarith
    have hsq_pos : 0 < ν ^ 2 - ω ^ 2 := by nlinarith
    have hd_eq : d k = drNorm 1 zero_lt_one m * drNorm 2 two_pos m * 1 *
        Real.sin ω * Real.sin ν / (ν ^ 2 - ω ^ 2) := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        inner_toScalarL2_drMode_diff 1 2 zero_lt_one two_pos m m hlt.ne'
    have hc1 := drNorm_bounds 1 zero_lt_one m; have hc2 := drNorm_bounds 2 two_pos m
    have hnum_gt : 1 / 4 < drNorm 1 zero_lt_one m * drNorm 2 two_pos m * 1 *
        (Real.sin ω * Real.sin ν) := by
      have hp1 : 1 < drNorm 1 zero_lt_one m * drNorm 2 two_pos m := by nlinarith [hc1.1, hc2.1]
      nlinarith [hsin_prod]
    have hd_ge : 1 / 28 ≤ d k := by
      rw [hd_eq, le_div_iff₀ hsq_pos]
      nlinarith
    have hμ10 : 10 ≤ drEigVal 1 zero_lt_one m := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith [ten_mul_four_pow_le_drEigVal k]
    have hlam_le : drEigVal 2 two_pos m ≤ 2 * drEigVal 1 zero_lt_one m := by
      simp only [drEigVal_def] at hμ10 ⊢
      change 10 ≤ ω ^ 2 + 1 at hμ10
      change ν ^ 2 + 1 ≤ 2 * (ω ^ 2 + 1)
      linarith
    exact ⟨hd_ge, hlam_le⟩
  have hrbd (k : ℕ) (s : ℝ) : |r k s| ≤ 1 / 2 ^ k := by
    by_cases hk : s ∈ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k))
        (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k))
    · have hfs : toScalarL2 (fun x ↦ erratum3Forcing x s) =
          (1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) •
            toScalarL2 (drMode 1 zero_lt_one (erratum3Subseq k)) := by
        rw [show (fun x ↦ erratum3Forcing x s) = fun x ↦
          (1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * drMode 1 zero_lt_one (erratum3Subseq k) x
          from funext fun _ ↦ erratum3Forcing_eq_single hk,
          toScalarL2_smul _ (continuous_drMode 1 zero_lt_one _).continuousOn]
      have hr0 : r k s = 0 := by
        dsimp only [r, d]; rw [hfs, inner_smul_left, conj_trivial, sub_self]
      rw [hr0, abs_zero]; positivity
    · dsimp only [r]; rw [tentBump_eq_zero_of_not_mem hk, mul_zero, zero_mul, sub_zero]
      by_cases hex : ∃ j, s ∈ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq j))
          (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq j))
      · obtain ⟨j, hj⟩ := hex
        have hjk_ne : j ≠ k := fun h ↦ hk (h ▸ hj)
        have hfs : toScalarL2 (fun x ↦ erratum3Forcing x s) =
            (1 / Real.sqrt (j + 1 : ℝ) * tentBump j s) •
              toScalarL2 (drMode 1 zero_lt_one (erratum3Subseq j)) := by
          rw [show (fun x ↦ erratum3Forcing x s) = fun x ↦
            (1 / Real.sqrt (j + 1 : ℝ) * tentBump j s) * drMode 1 zero_lt_one (erratum3Subseq j) x
            from funext fun _ ↦ erratum3Forcing_eq_single hj,
            toScalarL2_smul _ (continuous_drMode 1 zero_lt_one _).continuousOn]
        rw [hfs, inner_smul_left, conj_trivial, abs_mul]
        have hcoef : |1 / Real.sqrt (j + 1 : ℝ) * tentBump j s| ≤ 1 := by
          have hs1 : 1 ≤ Real.sqrt (j + 1 : ℝ) := by simp
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (tentBump_mem_Icc j s).1]
          exact (mul_le_mul (div_le_one_of_le₀ hs1 (Real.sqrt_nonneg _))
            (tentBump_mem_Icc j s).2 (tentBump_mem_Icc j s).1 zero_le_one).trans_eq (one_mul 1)
        let ωj := drFreq 1 zero_lt_one (erratum3Subseq j)
        let νk := drFreq 2 two_pos (erratum3Subseq k)
        have hωj_mem := drFreq_mem 1 zero_lt_one (erratum3Subseq j)
        have hνk_mem := drFreq_mem 2 two_pos (erratum3Subseq k)
        have hgap : 4 * 2 ^ k ≤ |νk ^ 2 - ωj ^ 2| ∧ νk ≠ ωj := by
          have hpow_le (m : ℕ) : (2 : ℝ) ^ m ≤ erratum3Subseq m := by
            exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 4) m).trans
              (four_pow_le_erratum3Subseq m)
          rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
          · have hk_ge := erratum3Subseq_gap_of_lt hlt
            have h4ω : 4 * ωj < νk := by
              have h1 : ωj < ((erratum3Subseq j + 1 : ℕ) : ℝ) * Real.pi := hωj_mem.2
              have h2 : (erratum3Subseq k : ℝ) * Real.pi + Real.pi / 2 < νk := hνk_mem.1
              have h3 : 4 * ((erratum3Subseq j + 1 : ℕ) : ℝ) ≤ (erratum3Subseq k : ℝ) := by
                exact_mod_cast hk_ge
              have h4 : 4 * ((erratum3Subseq j + 1 : ℕ) : ℝ) * Real.pi ≤
                  (erratum3Subseq k : ℝ) * Real.pi := mul_le_mul_of_nonneg_right h3 Real.pi_pos.le
              linarith [Real.pi_pos]
            have hν_low1 : 4 < νk := by
              have h1 : (erratum3Subseq k : ℝ) * Real.pi + Real.pi / 2 < νk := hνk_mem.1
              have hk1 : (8 : ℝ) ≤ erratum3Subseq k := by
                have h0 := one_le_erratum3Subseq j
                exact_mod_cast show 8 ≤ erratum3Subseq k by omega
              nlinarith [Real.two_le_pi]
            have hν_low2 : 2 * (2 : ℝ) ^ k < νk := by
              have h1 : (erratum3Subseq k : ℝ) * Real.pi + Real.pi / 2 < νk := hνk_mem.1
              nlinarith [hpow_le k, Real.two_le_pi, Real.pi_pos]
            have hsq : 4 * (2 : ℝ) ^ k ≤ νk ^ 2 - ωj ^ 2 := by
              have hωpos : 0 < ωj := zero_lt_one.trans (drFreq_gt_one 1 zero_lt_one _)
              have hprod : (3 / 4 * νk) * νk ≤ (νk - ωj) * (νk + ωj) :=
                mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
              have h1 : 4 * (2 : ℝ) ^ k ≤ 3 / 4 * νk * νk := by
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
              linarith [show (νk - ωj) * (νk + ωj) = νk ^ 2 - ωj ^ 2 by ring]
            have habs : 4 * (2 : ℝ) ^ k ≤ |νk ^ 2 - ωj ^ 2| :=
              hsq.trans (le_abs_self _)
            exact ⟨habs, (by linarith : ωj < νk).ne'⟩
          · have hj_ge := erratum3Subseq_gap_of_lt hgt
            have h4ν : 4 * νk < ωj := by
              have h1 : νk < ((erratum3Subseq k + 1 : ℕ) : ℝ) * Real.pi := hνk_mem.2
              have h2 : (erratum3Subseq j : ℝ) * Real.pi + Real.pi / 2 < ωj := hωj_mem.1
              have h3 : 4 * ((erratum3Subseq k + 1 : ℕ) : ℝ) ≤ (erratum3Subseq j : ℝ) := by
                exact_mod_cast hj_ge
              have h4 : 4 * ((erratum3Subseq k + 1 : ℕ) : ℝ) * Real.pi ≤
                  (erratum3Subseq j : ℝ) * Real.pi := mul_le_mul_of_nonneg_right h3 Real.pi_pos.le
              linarith [Real.pi_pos]
            have hω_low1 : 4 < ωj := by
              have h1 : (erratum3Subseq j : ℝ) * Real.pi + Real.pi / 2 < ωj := hωj_mem.1
              have hj1 : (8 : ℝ) ≤ erratum3Subseq j := by
                have h0 := one_le_erratum3Subseq k
                exact_mod_cast show 8 ≤ erratum3Subseq j by omega
              nlinarith [Real.two_le_pi]
            have hω_low2 : 2 * (2 : ℝ) ^ k < ωj := by
              have h1 := two_mul_two_pow_lt_drFreq j
              have hp : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := by
                exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt.le
              linarith
            have hsq : 4 * (2 : ℝ) ^ k ≤ ωj ^ 2 - νk ^ 2 := by
              have hνpos : 0 < νk := zero_lt_one.trans (drFreq_gt_one 2 two_pos _)
              have hprod : (3 / 4 * ωj) * ωj ≤ (ωj - νk) * (ωj + νk) :=
                mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
              have h1 : 4 * (2 : ℝ) ^ k ≤ 3 / 4 * ωj * ωj := by
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
              linarith [show (ωj - νk) * (ωj + νk) = ωj ^ 2 - νk ^ 2 by ring]
            have habs : 4 * (2 : ℝ) ^ k ≤ |νk ^ 2 - ωj ^ 2| :=
              hsq.trans (by rw [abs_sub_comm]; exact le_abs_self _)
            exact ⟨habs, (by linarith : νk < ωj).ne⟩
        have hov : |⟪toScalarL2 (drMode 1 zero_lt_one (erratum3Subseq j)), e k⟫_ℝ| ≤ 1 / 2 ^ k := by
          dsimp only [e]
          rw [inner_toScalarL2_drMode_diff 1 2 zero_lt_one two_pos _ _ hgap.2, abs_div]
          have hc1 := drNorm_bounds 1 zero_lt_one (erratum3Subseq j)
          have hc2 := drNorm_bounds 2 two_pos (erratum3Subseq k)
          have hnum : |drNorm 1 zero_lt_one (erratum3Subseq j) *
              drNorm 2 two_pos (erratum3Subseq k) * (2 - 1) * Real.sin ωj * Real.sin νk| ≤ 4 := by
            rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, abs_mul, abs_mul, abs_mul,
              abs_of_pos (zero_lt_one.trans hc1.1), abs_of_pos (zero_lt_one.trans hc2.1)]
            have hs1 := Real.abs_sin_le_one ωj; have hs2 := Real.abs_sin_le_one νk
            have h12 : drNorm 1 zero_lt_one (erratum3Subseq j) *
                drNorm 2 two_pos (erratum3Subseq k) ≤ 2 * 2 :=
              mul_le_mul hc1.2.le hc2.2.le (zero_lt_one.trans hc2.1).le zero_le_two
            have h123 : drNorm 1 zero_lt_one (erratum3Subseq j) *
                drNorm 2 two_pos (erratum3Subseq k) * |Real.sin ωj| ≤ 2 * 2 * 1 :=
              mul_le_mul h12 hs1 (abs_nonneg _) (by norm_num)
            exact (mul_le_mul h123 hs2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
          exact (div_le_div₀ (by positivity) hnum (by positivity) hgap.1).trans
            (by rw [show (4 : ℝ) / (4 * 2 ^ k) = 1 / 2 ^ k by ring])
        exact (mul_le_mul hcoef hov (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      · push Not at hex
        have hz : toScalarL2 (fun x ↦ erratum3Forcing x s) = 0 := by
          rw [show (fun x ↦ erratum3Forcing x s) = fun _ ↦ 0 from
            funext fun _ ↦ erratum3Forcing_eq_zero hex]
          exact Lp.ext ((toScalarL2_ae_eq continuousOn_const).trans (Lp.coeFn_zero _ _ _).symm)
        rw [hz, inner_zero_left, abs_zero]; positivity
  have hgoal_bound (K : ℕ) : (Real.exp (-10) / 3136) * (∑ k ∈ Finset.range K, 1 / (k + 1 : ℝ)) ≤
      2 * ‖z‖ ^ 2 + 4 := by
    have hsum_terms : (∑ k ∈ Finset.range K, (drEigVal 2 two_pos (erratum3Subseq k) *
        y k 1) ^ 2) ≤ ‖z‖ ^ 2 := (Finset.sum_congr rfl fun k _ ↦ by
      have hz : ⟪e k, z⟫_ℝ = -drEigVal 2 two_pos (erratum3Subseq k) * y k 1 := by
        rw [real_inner_comm, opRefL2_inner_drMode, real_inner_comm]; rfl
      rw [hz, Real.norm_eq_abs, sq_abs, neg_mul, neg_sq]).le.trans
        (orthonormal_erratum3Modes2.sum_inner_products_le (s := Finset.range K) z)
    have hterm_ge (k : ℕ) : (Real.exp (-10) / 3136) * (1 / (k + 1 : ℝ)) ≤
        2 * (drEigVal 2 two_pos (erratum3Subseq k) * y k 1) ^ 2 + 2 * (1 / (2 : ℝ) ^ k) ^ 2 := by
      let lam := drEigVal 2 two_pos (erratum3Subseq k)
      let μ := drEigVal 1 zero_lt_one (erratum3Subseq k)
      let A := lam * ∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s)) *
        ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k)
      let B := lam * ∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s)) * r k s
      have hlam : 0 < lam := by
        dsimp only [lam]; rw [drEigVal_def]; positivity
      have hμ : 0 < μ := by dsimp only [μ]; linarith [four_lt_drEigVal k]
      have hint_a : IntervalIntegrable (fun s ↦ Real.exp (-lam * (1 - s)) *
          ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k)) volume 0 1 :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
          ((continuous_const.mul (continuous_tentBump k)).mul continuous_const)).intervalIntegrable
          0 1
      have hint_b : IntervalIntegrable (fun s ↦ Real.exp (-lam * (1 - s)) * r k s) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
          continuous_id))).continuousOn.mul (hr_cont k)).integrableOn_compact isCompact_Icc
      have hy_split : lam * y k 1 = A + B := by
        rw [hmode k]; dsimp only [A, B]; rw [← mul_add, ← intervalIntegral.integral_add hint_a
          hint_b]; exact congrArg (lam * ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
      have ⟨hd_ge, hlam_le⟩ := hdiag k
      have hμ_le_lam : μ ≤ lam := by
        have hlt := drFreq_one_lt_drFreq_two (erratum3Subseq k)
        have h1 := drFreq_gt_one 1 zero_lt_one (erratum3Subseq k)
        dsimp only [μ, lam]; rw [drEigVal_def, drEigVal_def]; nlinarith
      have hA_low : (Real.exp (-5) / 56) / Real.sqrt (k + 1 : ℝ) ≤ A := by
        have hint_ge := integral_exp_mul_tentBump_ge k hlam.le hlam_le
        have hint_rw : (∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s)) *
              ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k)) =
            (1 / Real.sqrt (k + 1 : ℝ) * d k) *
              ∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s)) * tentBump k s := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        have hd0 : 0 ≤ d k := by linarith
        have hg2 : (1 / Real.sqrt (k + 1 : ℝ) * (1 / 28)) * (Real.exp (-5) / (2 * μ)) ≤
            ∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s)) *
              ((1 / Real.sqrt (k + 1 : ℝ) * tentBump k s) * d k) := by
          rw [hint_rw]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hd_ge (by positivity))
            hint_ge (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hg2 hlam.le
        have h3 : (1 / Real.sqrt (k + 1 : ℝ) * (1 / 28)) * (Real.exp (-5) / (2 * μ)) * μ ≤
            A := by
          calc (1 / Real.sqrt (k + 1 : ℝ) * (1 / 28)) * (Real.exp (-5) / (2 * μ)) * μ
              ≤ ((1 / Real.sqrt (k + 1 : ℝ) * (1 / 28)) * (Real.exp (-5) / (2 * μ))) * lam :=
                mul_le_mul_of_nonneg_left hμ_le_lam (by positivity)
            _ = lam * ((1 / Real.sqrt (k + 1 : ℝ) * (1 / 28)) * (Real.exp (-5) / (2 * μ))) := by
                ring
            _ ≤ A := h2
        rw [show (1 / Real.sqrt (k + 1 : ℝ) * (1 / 28)) * (Real.exp (-5) / (2 * μ)) * μ =
          (Real.exp (-5) / 56) / Real.sqrt (k + 1 : ℝ) by field_simp [hμ.ne']; ring] at h3
        exact h3
      have hB_up : |B| ≤ 1 / (2 : ℝ) ^ k := by
        have he_int : IntervalIntegrable (fun s ↦ Real.exp (-lam * (1 - s))) volume 0 1 :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 1
        have hint_exp : (∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s))) =
            (1 - Real.exp (-lam)) / lam := by
          simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun τ ↦ Real.exp (-lam * (1 - τ)) / lam) (fun s _ ↦
              ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).const_mul
                (-lam)).exp.div_const lam).congr_deriv (by simp [mul_div_cancel_right₀ _ hlam.ne']))
            he_int
        have hint_abs : |∫ s in (0 : ℝ)..1, Real.exp (-lam * (1 - s)) * r k s| ≤
            (1 / (2 : ℝ) ^ k) * ((1 - Real.exp (-lam)) / lam) := by
          refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
          rw [← hint_exp, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on zero_le_one hint_b.abs (he_int.const_mul _)
            fun s _ ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
              exact mul_le_mul_of_nonneg_right (hrbd k s) (Real.exp_pos _).le
        dsimp only [B]; rw [abs_mul, abs_of_pos hlam]
        exact (mul_le_mul_of_nonneg_left hint_abs hlam.le).trans (by
          rw [← mul_assoc, mul_comm lam _, mul_assoc, mul_div_cancel₀ _ hlam.ne']
          exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-lam)]))
      have hA_sq : (Real.exp (-10) / 3136) * (1 / (k + 1 : ℝ)) ≤ A ^ 2 := by
        rw [show (Real.exp (-10) / 3136) * (1 / (k + 1 : ℝ)) =
          ((Real.exp (-5) / 56) / Real.sqrt (k + 1 : ℝ)) ^ 2 by
          rw [div_pow, div_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]; ring_nf]
        exact pow_le_pow_left₀ (by positivity) hA_low 2
      have hB_sq : B ^ 2 ≤ (1 / (2 : ℝ) ^ k) ^ 2 := by
        rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg _) hB_up 2
      have hquad : A ^ 2 ≤ 2 * (A + B) ^ 2 + 2 * B ^ 2 := by
        rw [← sub_nonneg]
        convert sq_nonneg (A + 2 * B) using 1
        ring
      rw [hy_split]
      linarith [hA_sq, hB_sq, hquad]
    have hind : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k) ≤ 4 / 3 - (4 / 3) * (1 / 4 : ℝ) ^ N :=
      Nat.rec (by norm_num) fun N ih ↦ by rw [Finset.sum_range_succ, pow_succ]; linarith
    have hgeom : (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k) ^ 2) ≤ 2 := by
      rw [show (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k) ^ 2) =
        ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k from Finset.sum_congr rfl fun k _ ↦ by
          rw [div_pow, one_pow, ← pow_mul, mul_comm k 2, pow_mul,
            show (2 : ℝ) ^ 2 = 4 by norm_num, ← one_div_pow]]
      linarith [hind K, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) K]
    calc (Real.exp (-10) / 3136) * (∑ k ∈ Finset.range K, 1 / (k + 1 : ℝ))
        = ∑ k ∈ Finset.range K, (Real.exp (-10) / 3136) * (1 / (k + 1 : ℝ)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range K,
            (2 * (drEigVal 2 two_pos (erratum3Subseq k) * y k 1) ^ 2 +
              2 * (1 / (2 : ℝ) ^ k) ^ 2) := Finset.sum_le_sum fun k _ ↦ hterm_ge k
      _ ≤ 2 * ‖z‖ ^ 2 + 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  obtain ⟨K, hK⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (div_pos (Real.exp_pos (-10)) (by norm_num : (0 : ℝ) < 3136))).eventually_gt_atTop
      (2 * ‖z‖ ^ 2 + 4) |>.exists
  exact absurd (hgoal_bound K) (not_le_of_gt hK)

/-- Counterexample refuting the literal classical well-posedness claim of Theorem 4.3
(`MAS_arxive_0515.tex:808`) under $f \in C(\overline{Q}_\infty)$ (`:470`), both for pointwise
$C^{2,1}$ solutions and for $C(\mathbb{R}_{\ge 0}; (H^2)^4) \cap C^1(\mathbb{R}_{\ge 0}; (L^2)^4)$
solutions. -/
theorem theorem_4_2_continuous_forcing_counterexample :
    (¬ ∃ (u v qHat : Fin 2 → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ),
      IsClosedLoopSolution erratum3Params u v qHat uRef (fun _ ↦ erratum3Forcing)
        0 0 0 0 0 0 0 0) ∧
    (¬ ∃ (u : Fin 2 → ℝ → SobolevH201) (uRef : ℝ → SobolevH201)
      (v qHat : Fin 2 → ℝ → SobolevH201),
      IsH2ClosedLoopSolution erratum3Params u uRef v qHat
        (fun _ t ↦ toScalarL2 (fun x ↦ erratum3Forcing x t)) 0 0 0 0 0 0 0 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, qHat, uRef, hcl⟩
    have h0 := erratum3_lift_of_tracking (fun i ↦ (hcl.obs_sol i).regularity)
      hcl.toIsTrackingErrorSolution
    have hlift : IsLiftedTrackingSolution erratum3Params
        (trackingLiftedPhi erratum3Params (trackingError u uRef) qHat 0 0 0)
        (trackingLiftedF erratum3Params qHat (fun _ ↦ erratum3Forcing) 0 0 0) 0 :=
      ⟨h0.regularity, h0.pde, h0.bc_left, h0.bc_right, fun i x hx ↦ by
        rw [h0.ic i x hx]; simp [trackingLiftedInit_def, trackingLiftH_def, trackingBoundaryQ_def,
          trackingErrorInit_def, (hcl.obs_sol i).ic 0 ⟨le_rfl, zero_le_one⟩,
          (hcl.obs_sol (prevAgent i)).ic 0 ⟨le_rfl, zero_le_one⟩]⟩
    let H := trackingLiftH erratum3Params 0 0 0 qHat
    have hH_reg : ∀ i, IsClassicalParabolicField (H i) :=
      trackingLiftH_regularity erratum3Params (fun _ ↦ continuousOn_const)
        (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
        (fun _ ↦ (differentiable_const 0).differentiableOn)
        (fun _ ↦ (differentiable_const 0).differentiableOn)
        (fun _ ↦ (differentiable_const 0).differentiableOn)
        continuousOn_deriv_zero_wpe continuousOn_deriv_zero_wpe
        continuousOn_deriv_zero_wpe fun i ↦ (hcl.obs_sol i).regularity
    let S : ℝ → ℝ := fun t ↦ qHat 0 0 t + qHat 1 0 t
    let S' : ℝ → ℝ := fun t ↦ partialT (qHat 0) 0 t + partialT (qHat 1) 0 t
    have hobs_c (i : Fin 2) : ContinuousOn (fun t ↦ qHat i 0 t) (Icc 0 1) :=
      (hcl.obs_sol i).regularity.continuousOn.comp ((continuousOn_const (c := (0 : ℝ))).prodMk
        continuousOn_id) fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht.1⟩
    have hobs_tc (i : Fin 2) : ContinuousOn (fun t ↦ partialT (qHat i) 0 t) (Icc 0 1) :=
      (hcl.obs_sol i).regularity.continuousOn_partialT.comp
        ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht.1⟩
    have hS_c := (hobs_c 0).fun_add (hobs_c 1); have hS'_c := (hobs_tc 0).fun_add (hobs_tc 1)
    have hH_sum (x t : ℝ) : H 0 x t + H 1 x t = -S t + (x ^ 2 - x) * S t := by
      dsimp only [H, S]
      simp only [trackingLiftH_def, boundaryCouplingMatrix_mulVec_apply, trackingBoundaryQ_def,
        Pi.zero_apply, show prevAgent (0 : Fin 2) = 1 by rw [prevAgent_def]; decide,
        show prevAgent (1 : Fin 2) = 0 by rw [prevAgent_def]; decide,
        erratum3Params_l, erratum3Params_k]; ring
    have hXX_sum (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
        partialXX (H 0) x t + partialXX (H 1) x t = 2 * S t := by
      rw [← partialXX_add (hH_reg 0) (hH_reg 1) hx ht, show (fun y s ↦ H 0 y s + H 1 y s) =
        quadLift (fun s ↦ -S s) S from funext fun y ↦ funext fun s ↦ by
          rw [hH_sum y s, quadLift_def],
        partialXX_quadLift _ _ hx]
    have hT_sum (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
        partialT (H 0) x t + partialT (H 1) x t = -S' t + (x ^ 2 - x) * S' t := by
      have hdS : HasDerivWithinAt S (S' t) (Ici 0) t :=
        ((hcl.obs_sol 0).regularity.hasDerivWithinAt_t ⟨le_rfl, zero_le_one⟩ ht).add
          ((hcl.obs_sol 1).regularity.hasDerivWithinAt_t ⟨le_rfl, zero_le_one⟩ ht)
      rw [← partialT_add (hH_reg 0) (hH_reg 1) hx ht, show (fun y s ↦ H 0 y s + H 1 y s) =
        fun y s ↦ -S s + (y ^ 2 - y) * S s from funext fun y ↦ funext fun s ↦ hH_sum y s,
        partialT_def]
      exact (hdS.neg.add (hdS.const_mul (x ^ 2 - x))).derivWithin (uniqueDiffOn_Ici 0 t ht)
    exact contradiction_of_isLiftedTrackingSolution hlift
      (quadTerm := fun i x t ↦ partialXX (H i) x t - H i x t - partialT (H i) x t)
      (fun i t ht ↦ ((continuousOn_partialXX_slice_wpe (hH_reg i) ht.1).fun_sub
        ((hH_reg i).continuousOn_slice ht.1)).fun_sub
        (continuousOn_partialT_slice_wpe (hH_reg i) ht.1))
      (fun i x t ↦ by
        rw [trackingLiftedF_def, erratum3Params_α, erratum3Params_lam]; dsimp only [H]; ring)
      (b₀ := fun t ↦ 3 * S t + S' t) (b₁ := fun t ↦ S t + S' t) (b₂ := fun t ↦ -(S t + S' t))
      ((hS_c.const_mul 3).fun_add hS'_c) (hS_c.fun_add hS'_c) (hS_c.fun_add hS'_c).neg
      fun x hx t ht ↦ by linarith [hXX_sum x hx t ht.1, hH_sum x t, hT_sum x hx t ht.1]
  · rintro ⟨u, uRef, v, qHat, hcl⟩
    have hw := hcl.w_toIsInhomogeneousClassicalSolution (fun _ ↦ isC1OnIci_const 0) 0
    simp only [Pi.zero_apply] at hw
    have hH (s : ℝ) : refLiftH2 erratum3Params 0 s = 0 := by
      rw [refLiftH2_def, quadLiftH2_def]; simp
    have htd (t : ℝ) : timeDerivL2 (refLiftH2 erratum3Params 0) t = 0 := by
      rw [timeDerivL2_def, show (fun s ↦ valH2L (refLiftH2 erratum3Params 0 s)) =
        Function.const ℝ (0 : ScalarL2) from funext fun s ↦ by rw [hH s, map_zero]; rfl,
        derivWithin_const]
      rfl
    have hF_eq : (fun t ↦ toScalarL2 (fun x ↦ erratum3Forcing x t) +
        refLiftedFL2 erratum3Params 0 t) =
        fun t ↦ toScalarL2 (fun x ↦ erratum3Forcing x t) := funext fun t ↦ by
      rw [refLiftedFL2_def, hH t, htd t, map_zero, map_zero, smul_zero, smul_zero, sub_zero,
        sub_zero, add_zero]
    have hW_eq : (fun t ↦ valH2L (u 0 t - v 0 t - refLiftH2 erratum3Params 0 t)) =
        fun t ↦ valH2L (u 0 t - v 0 t) := funext fun t ↦ by rw [hH t, sub_zero]
    have hinit : valH2L ((0 : SobolevH201) - 0 - refLiftH2 erratum3Params 0 0) = 0 := by
      rw [hH 0]; simp
    rw [hF_eq, hW_eq, hinit] at hw
    exact erratum3_opRef_bessel_contradiction hw

end Papers.arxiv_2605_19992
end
