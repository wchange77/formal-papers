module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunmei Chen, Chi Ding, Xiaojing Ye,
   "Transferable Optimization Network for Cross-Domain Image Reconstruction", arXiv:2603.07831
   (v1), https://arxiv.org/abs/2603.07831. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07831.Convergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Iteration Complexity and Erratum 3 (`arXiv:2603.07831v1`)

Formalization of Theorem `4.6(3)` (`\label{convergence-thm}`,
Eq. `(4.28)` `\label{total iterations}` in Section `4.2` of `paper.tex`) under both the repaired
post-update stopping condition (`σ * ε_{t+1} < ε_tol`) and the literal Algorithm `1` Line `18`
pre-update condition (`σ * ε_t < ε_tol`), together with the Erratum 3 counterexample
`not_gamma_pow_le_of_preUpdate_term`.

## Main declarations

* **Stopping count & total complexity**: `postUpdateStopReductionCount`,
  `postUpdateStopReductionCount_pos`, `thm1_total_iterations_postUpdate`,
  `thm1_total_iterations_postUpdate_of_isCoercive`, `thm1_total_iterations_preUpdate`.
* **Erratum 3**: `not_gamma_pow_le_of_preUpdate_term`.

## Formalization notes

Algorithm `1` Line `18` (`paper.tex:498`) checks `\sigma \varepsilon_t < \varepsilon_{\mathrm{tol}}`
before updating `\varepsilon_{t+1} = \gamma \varepsilon_t` (pre-update check), permitting an extra
reduction so `\gamma^{-(\hat{\ell}-1)} \le \sigma \varepsilon_0 \varepsilon_{\mathrm{tol}}⁻¹`
can fail (`not_gamma_pow_le_of_preUpdate_term`), whereas the post-update check satisfies
Theorem `4.6(3)` verbatim (`thm1_total_iterations_postUpdate`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_07831

section StoppingAndTotalIterations

/-- Number of `ε`-reductions before `σ * (ε₀ * γ ^ k) < εtol`. -/
noncomputable def postUpdateStopReductionCount (ε₀ γ σ εtol : ℝ) : ℕ :=
  @dite ℕ (∃ k : ℕ, σ * (ε₀ * γ ^ k) < εtol) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `postUpdateStopReductionCount`. -/
theorem postUpdateStopReductionCount_def (ε₀ γ σ εtol : ℝ) :
    postUpdateStopReductionCount ε₀ γ σ εtol =
      @dite ℕ (∃ k : ℕ, σ * (ε₀ * γ ^ k) < εtol) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  unfold postUpdateStopReductionCount; rfl

/-- Bounds on `postUpdateStopReductionCount`: for `0 < εtol ≤ σ * ε₀`, `1 ≤ lHat`,
`σ * (ε₀ * γ ^ lHat) < εtol ≤ σ * (ε₀ * γ ^ (lHat - 1))`, and
`γ ^ (-(lHat - 1 : ℤ)) ≤ σ * ε₀ * εtol⁻¹`. -/
theorem postUpdateStopReductionCount_pos {ε₀ γ σ εtol : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hεtol0 : 0 < εtol) (hεtol1 : εtol ≤ σ * ε₀) :
    let lHat := postUpdateStopReductionCount ε₀ γ σ εtol
    1 ≤ lHat ∧ σ * (ε₀ * γ ^ lHat) < εtol ∧ εtol ≤ σ * (ε₀ * γ ^ (lHat - 1)) ∧
      γ ^ (-(lHat - 1 : ℤ)) ≤ σ * ε₀ * εtol⁻¹ := by
  classical
  dsimp only
  have hex : ∃ k : ℕ, σ * (ε₀ * γ ^ k) < εtol := by
    have h1 := (tendsto_const_nhds (x := ε₀)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1)
    exact ((by simpa [mul_zero] using (tendsto_const_nhds (x := σ)).mul h1 :
      Tendsto (fun k : ℕ ↦ σ * (ε₀ * γ ^ k)) atTop (𝓝 0)).eventually
      (Iio_mem_nhds hεtol0)).exists
  have hlHat_eq : postUpdateStopReductionCount ε₀ γ σ εtol =
      @Nat.find _ (Classical.decPred _) hex := by
    rw [postUpdateStopReductionCount_def, dite_eq_left hex]
  have hspec : σ * (ε₀ * γ ^ postUpdateStopReductionCount ε₀ γ σ εtol) < εtol := by
    rw [hlHat_eq]; exact @Nat.find_spec _ (Classical.decPred _) hex
  have hlHat_pos : 1 ≤ postUpdateStopReductionCount ε₀ γ σ εtol := Nat.one_le_iff_ne_zero.2
    fun h0 ↦ by rw [h0, pow_zero, mul_one] at hspec; linarith
  have hmin : εtol ≤ σ * (ε₀ * γ ^ (postUpdateStopReductionCount ε₀ γ σ εtol - 1)) := by
    refine le_of_not_gt ?_; rw [hlHat_eq]
    exact @Nat.find_min _ (Classical.decPred _) hex _ (hlHat_eq ▸ Nat.sub_lt hlHat_pos zero_lt_one)
  have hzpow : γ ^ (-(postUpdateStopReductionCount ε₀ γ σ εtol - 1 : ℤ)) ≤ σ * ε₀ * εtol⁻¹ := by
    rw [show (-(postUpdateStopReductionCount ε₀ γ σ εtol - 1 : ℤ)) =
        -((postUpdateStopReductionCount ε₀ γ σ εtol - 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hγ0 _)]
    have hmul := mul_le_mul_of_nonneg_right hmin (inv_nonneg.2 hεtol0.le)
    rw [mul_inv_cancel₀ hεtol0.ne'] at hmul; nlinarith
  exact ⟨hlHat_pos, hspec, hmin, hzpow⟩

private lemma sum_neg_zpow_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range n, γ ^ (-(m : ℤ) * (l : ℤ) - 2) =
      (γ ^ (-(m : ℤ) * ((n - 1 : ℕ) : ℤ)) - γ ^ (m : ℕ)) / ((1 - γ ^ m) * γ ^ 2) := by
  have hden : 0 < (1 - γ ^ m) * γ ^ 2 :=
    mul_pos (sub_pos.2 (pow_lt_one₀ hγ0.le hγ1 (by omega))) (sq_pos_of_pos hγ0)
  let a : ℕ → ℝ := fun k ↦ γ ^ (-(m : ℤ) * ((k : ℤ) - 1))
  have hterm : ∀ l : ℕ, ((1 - γ ^ m) * γ ^ 2) * γ ^ (-(m : ℤ) * (l : ℤ) - 2) =
      a (l + 1) - a l := fun l ↦ by
    have h1 : γ ^ 2 * γ ^ (-(m : ℤ) * (l : ℤ) - 2) = γ ^ (-(m : ℤ) * (l : ℤ)) := by
      rw [← zpow_natCast γ 2, ← zpow_add₀ hγ0.ne']; congr 1; ring
    dsimp only [a]
    rw [mul_assoc, h1, sub_mul, one_mul,
      show -(m : ℤ) * (((l + 1 : ℕ) : ℤ) - 1) = -(m : ℤ) * (l : ℤ) by push_cast; ring,
      show -(m : ℤ) * ((l : ℤ) - 1) = -(m : ℤ) * (l : ℤ) + m by ring,
      ← zpow_natCast γ m, ← zpow_add₀ hγ0.ne']
    congr 2; ring
  have hsum : (∑ l ∈ Finset.range n, γ ^ (-(m : ℤ) * (l : ℤ) - 2)) * ((1 - γ ^ m) * γ ^ 2) =
      γ ^ (-(m : ℤ) * ((n - 1 : ℕ) : ℤ)) - γ ^ (m : ℕ) := by
    rw [mul_comm, Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_range_sub a n]
    simp only [a, Nat.cast_zero, zero_sub, mul_neg_one, neg_neg, zpow_natCast]
    congr 3; omega
  exact (eq_div_iff hden.ne').2 hsum

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {d₁ : ℕ} {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
  (α γStep : ℕ → ℝ) {αbar η₁ η₂ η₃ : ℝ} (γ : ℝ) {ρ σ : ℝ} (x₀ : H) {ε₀ : ℝ}

/-- Total iteration complexity bound under the repaired post-update termination criterion
`σ * ε_{t+1} < εtol` with `0 < εtol ≤ σ * ε₀`. -/
theorem thm1_total_iterations_postUpdate {L_f L_q M εtol phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hεtol0 : 0 < εtol) (hεtol1 : εtol ≤ σ * ε₀) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let lHat := postUpdateStopReductionCount ε₀ γ σ εtol
    let tStop := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (lHat - 1)
    let Δ := lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2
    let C₁ := thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ
    let C₂ := thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ
    1 ≤ lHat ∧ σ * (seq (tStop + 1)).2 < εtol ∧
      (∀ t : ℕ, t < tStop → εtol ≤ σ * (seq (t + 1)).2) ∧
      (@Finset.filter ℕ (isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀)
        (Classical.decPred _) (Finset.range (tStop + 1))).card = lHat ∧
      γ ^ (-(lHat - 1 : ℤ)) ≤ σ * ε₀ * εtol⁻¹ ∧
      ((tStop + 1 : ℕ) : ℝ) ≤
        C₁ * (γ ^ (-3 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (3 : ℕ)) / ((1 - γ ^ 3) * γ ^ 2) +
          C₂ * (γ ^ (-2 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (2 : ℕ)) / ((1 - γ ^ 2) * γ ^ 2) ∧
      ((tStop + 1 : ℕ) : ℝ) ≤
        (C₁ / ((1 - γ ^ 3) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 3 +
          (C₂ / ((1 - γ ^ 2) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 2 := by
  dsimp only
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  set lHat := postUpdateStopReductionCount ε₀ γ σ εtol
  set tStop := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (lHat - 1)
  set Δ := lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2
  set C₁ := thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ
  set C₂ := thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ
  obtain ⟨hlHat, hspec, hmin, hzpow⟩ := postUpdateStopReductionCount_pos hγ0 hγ1 hεtol0 hεtol1
  have hpost_eq : (seq (tStop + 1)).2 = ε₀ * γ ^ lHat := by
    have h1 := eldaSeq_snd_eq_after_reductionTime α γStep γ x₀ hf hq hbound
      hαbar hη₁ hη₂ hη₃ hγ0 hρ0 hρ1 hσ hε₀ (lHat - 1)
    rwa [Nat.sub_add_cancel hlHat] at h1
  have hnot_before : ∀ t : ℕ, t < tStop → εtol ≤ σ * (seq (t + 1)).2 := fun t ht ↦ by
    have hanti := eldaSeq_snd_antitone f grad_f q (gradSmoothedReg q) α γStep
      αbar η₁ η₂ η₃ γ ρ σ x₀ hε₀ hγ0.le hγ1.le ht
    have hred_eq := eldaSeq_snd_eq_at_reductionTime α γStep γ x₀ hf hq hbound
      hαbar hη₁ hη₂ hη₃ hγ0 hρ0 hρ1 hσ hε₀ (lHat - 1)
    change (seq tStop).2 ≤ (seq (t + 1)).2 at hanti; rw [hred_eq] at hanti
    exact hmin.trans (mul_le_mul_of_nonneg_left hanti hσ.le)
  have hcard := card_filter_isReductionStep_range α γStep γ x₀ hf hq hbound
    hαbar hη₁ hη₂ hη₃ hγ0 hρ0 hρ1 hσ hε₀ hlHat
  have hsum_seg : ((tStop + 1 : ℕ) : ℝ) = ∑ l ∈ Finset.range lHat,
      (segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l : ℝ) := by
    exact_mod_cast (sum_segmentLength_eq f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ hlHat).symm
  have hgeom : ((tStop + 1 : ℕ) : ℝ) ≤
      C₁ * (γ ^ (-3 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (3 : ℕ)) / ((1 - γ ^ 3) * γ ^ 2) +
        C₂ * (γ ^ (-2 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (2 : ℕ)) / ((1 - γ ^ 2) * γ ^ 2) := by
    have hle : ∑ l ∈ Finset.range lHat,
        (segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l : ℝ) ≤
        C₁ * ∑ l ∈ Finset.range lHat, γ ^ (-3 * (l : ℤ) - 2) +
          C₂ * ∑ l ∈ Finset.range lHat, γ ^ (-2 * (l : ℤ) - 2) := by
      calc _ ≤ ∑ l ∈ Finset.range lHat,
            (C₁ * γ ^ (-3 * (l : ℤ) - 2) + C₂ * γ ^ (-2 * (l : ℤ) - 2)) :=
          Finset.sum_le_sum fun l _ ↦ thm1_segment_bound_explicit α γStep γ x₀ hf hq hbound
            hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀ l
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum3 := sum_neg_zpow_eq hγ0 hγ1 (m := 3) (n := lHat) (by omega) hlHat
    have hsum2 := sum_neg_zpow_eq hγ0 hγ1 (m := 2) (n := lHat) (by omega) hlHat
    simp only [Nat.cast_ofNat] at hsum3 hsum2
    rw [hsum3, hsum2, ← hsum_seg] at hle
    linarith [show C₁ * ((γ ^ (-3 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ 3) / ((1 - γ ^ 3) * γ ^ 2)) =
        C₁ * (γ ^ (-3 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (3 : ℕ)) / ((1 - γ ^ 3) * γ ^ 2) by ring,
      show C₂ * ((γ ^ (-2 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ 2) / ((1 - γ ^ 2) * γ ^ 2)) =
        C₂ * (γ ^ (-2 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (2 : ℕ)) / ((1 - γ ^ 2) * γ ^ 2) by ring]
  have hC1_pos := thm1Const1_pos (M := M) d₁ Δ hf.nonneg
    (hasRowwiseLipschitzJac_iff.1 hq).1 hη₃ hρ0 hσ hε₀
  have hC2_pos := thm1Const2_pos αbar η₁ η₂ σ Δ hη₃.le hε₀.le
  have hden3_pos : 0 < (1 - γ ^ 3) * γ ^ 2 :=
    mul_pos (sub_pos.2 (pow_lt_one₀ hγ0.le hγ1 (by omega))) (sq_pos_of_pos hγ0)
  have hden2_pos : 0 < (1 - γ ^ 2) * γ ^ 2 :=
    mul_pos (sub_pos.2 (pow_lt_one₀ hγ0.le hγ1 (by omega))) (sq_pos_of_pos hγ0)
  have hcast_eq : (-(lHat - 1 : ℤ)) = -((lHat - 1 : ℕ) : ℤ) := by omega
  have hz3 : γ ^ (-3 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (3 : ℕ) ≤ (σ * ε₀ * εtol⁻¹) ^ 3 := by
    rw [show γ ^ (-3 * ((lHat - 1 : ℕ) : ℤ)) = (γ ^ (-(lHat - 1 : ℤ))) ^ 3 by
      rw [hcast_eq, show (-3 * ((lHat - 1 : ℕ) : ℤ) : ℤ) = (-((lHat - 1 : ℕ) : ℤ)) * (3 : ℕ)
        by ring, zpow_mul, zpow_natCast]]
    linarith [pow_le_pow_left₀ (zpow_nonneg hγ0.le _) hzpow 3, pow_pos hγ0 3]
  have hz2 : γ ^ (-2 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (2 : ℕ) ≤ (σ * ε₀ * εtol⁻¹) ^ 2 := by
    rw [show γ ^ (-2 * ((lHat - 1 : ℕ) : ℤ)) = (γ ^ (-(lHat - 1 : ℤ))) ^ 2 by
      rw [hcast_eq, show (-2 * ((lHat - 1 : ℕ) : ℤ) : ℤ) = (-((lHat - 1 : ℕ) : ℤ)) * (2 : ℕ)
        by ring, zpow_mul, zpow_natCast]]
    linarith [pow_le_pow_left₀ (zpow_nonneg hγ0.le _) hzpow 2, pow_pos hγ0 2]
  have h1 : C₁ * (γ ^ (-3 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (3 : ℕ)) / ((1 - γ ^ 3) * γ ^ 2) ≤
      (C₁ / ((1 - γ ^ 3) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 3 := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hz3 (div_pos hC1_pos hden3_pos).le
  have h2 : C₂ * (γ ^ (-2 * ((lHat - 1 : ℕ) : ℤ)) - γ ^ (2 : ℕ)) / ((1 - γ ^ 2) * γ ^ 2) ≤
      (C₂ / ((1 - γ ^ 2) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 2 := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hz2 (div_pos hC2_pos hden2_pos).le
  exact ⟨hlHat, hpost_eq ▸ hspec, hnot_before, hcard, hzpow, hgeom, by linarith⟩

/-- Finite-dimensional coercive wrapper for Theorem 4.6(3) under the post-update termination
criterion. -/
theorem thm1_total_iterations_postUpdate_of_isCoercive [ProperSpace H] {L_f L_q M εtol : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)))
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀)
    (hεtol0 : 0 < εtol) (hεtol1 : εtol ≤ σ * ε₀) :
    ∃ xStar : H, IsMinOn (lowerObj f q) Set.univ xStar ∧
      let lHat := postUpdateStopReductionCount ε₀ γ σ εtol
      let tStop := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (lHat - 1)
      let Δ := lowerObj f q x₀ - lowerObj f q xStar + (d₁ : ℝ) * ε₀ / 2
      let C₁ := thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ
      let C₂ := thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ
      ((tStop + 1 : ℕ) : ℝ) ≤
        (C₁ / ((1 - γ ^ 3) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 3 +
          (C₂ / ((1 - γ ^ 2) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 2 := by
  obtain ⟨xStar, hmin⟩ := exists_isMinOn_of_continuous_of_isCoercive
    (continuous_lowerObj_of_hasRowwiseLipschitzJac hf hq) hcoer
  exact ⟨xStar, hmin, (thm1_total_iterations_postUpdate α γStep γ x₀ hf hq
    (fun x ↦ hmin (Set.mem_univ x)) hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀ hεtol0 hεtol1
    ).2.2.2.2.2.2⟩

/-- Repaired Theorem 4.6(3) for literal Algorithm 1 Line 18 (pre-update check `σ * ε_t < εtol`):
termination occurs at `tPre = tStop + 1` with `lPre ∈ {lHat, lHat + 1}` reductions, shifted
exponent bound `γ ^ (-(lPre - 2 : ℤ)) ≤ σ * ε₀ * εtol⁻¹`, and at most one additional iteration. -/
theorem thm1_total_iterations_preUpdate {L_f L_q M εtol phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hεtol0 : 0 < εtol) (hεtol1 : εtol ≤ σ * ε₀) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let lHat := postUpdateStopReductionCount ε₀ γ σ εtol
    let tStop := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (lHat - 1)
    let Δ := lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2
    let C₁ := thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ
    let C₂ := thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ
    ∃ hexPre : ∃ t : ℕ, σ * (seq t).2 < εtol,
      let tPre := @Nat.find _ (Classical.decPred _) hexPre
      let lPre := (@Finset.filter ℕ (isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀)
        (Classical.decPred _) (Finset.range (tPre + 1))).card
      tPre = tStop + 1 ∧ lHat ≤ lPre ∧ lPre ≤ lHat + 1 ∧
        γ ^ (-(lPre - 2 : ℤ)) ≤ σ * ε₀ * εtol⁻¹ ∧
        ((tPre + 1 : ℕ) : ℝ) ≤
          (C₁ / ((1 - γ ^ 3) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 3 +
            (C₂ / ((1 - γ ^ 2) * γ ^ 2)) * (σ * ε₀ * εtol⁻¹) ^ 2 + 1 := by
  dsimp only
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  set lHat := postUpdateStopReductionCount ε₀ γ σ εtol
  set tStop := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (lHat - 1)
  obtain ⟨_, hterm, hnot_before, hcard_stop, hzpow, _, hpoly⟩ :=
    thm1_total_iterations_postUpdate α γStep γ x₀ hf hq hbound
      hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀ hεtol0 hεtol1
  have hnot' : ∀ t < tStop, εtol ≤ σ * (seq (t + 1)).2 := hnot_before
  have hcard' : (@Finset.filter ℕ (isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀)
      (Classical.decPred _) (Finset.range (tStop + 1))).card = lHat := hcard_stop
  have hexPre : ∃ t : ℕ, σ * (seq t).2 < εtol := ⟨tStop + 1, hterm⟩
  have hfind_eq : @Nat.find _ (Classical.decPred _) hexPre = tStop + 1 := by
    refine le_antisymm (Nat.find_le hterm) ((Nat.le_find_iff hexPre (tStop + 1)).2 fun t ht ↦ ?_)
    rw [not_lt]
    cases t with
    | zero => simpa [seq] using hεtol1
    | succ t' => exact hnot' t' (by omega)
  let tPre := @Nat.find _ (Classical.decPred _) hexPre
  let lPre := (@Finset.filter ℕ (isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀)
    (Classical.decPred _) (Finset.range (tPre + 1))).card
  have hl_bounds : lHat ≤ lPre ∧ lPre ≤ lHat + 1 := by
    dsimp only [lPre, tPre]; rw [hfind_eq, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hred
    · rw [Finset.card_insert_of_notMem (by simp), hcard']; omega
    · rw [hcard']; omega
  have hzpow_pre : γ ^ (-(lPre - 2 : ℤ)) ≤ σ * ε₀ * εtol⁻¹ :=
    (zpow_le_zpow_right_of_le_one₀ hγ0 hγ1.le (by omega : -(lHat - 1 : ℤ) ≤ -(lPre - 2 : ℤ))).trans
      hzpow
  have ht : ((tPre + 1 : ℕ) : ℝ) = ((tStop + 1 : ℕ) : ℝ) + 1 := by
    dsimp only [tPre]; rw [hfind_eq]; push_cast; ring
  exact ⟨hexPre, hfind_eq, hl_bounds.1, hl_bounds.2, hzpow_pre, by linarith⟩

end StoppingAndTotalIterations

section Erratum3Witness

/-- Erratum 3 concrete counterexample: under all standing assumptions `(A1)`–`(A3)` and
`0 < εtol ≤ σ * ε₀`, literal Algorithm 1 Line 18 (pre-update check `σ * ε_t < εtol`) terminates
at `t = 1` with `lPre = 2` reductions, violating `γ ^ (-(lPre - 1 : ℤ)) ≤ σ * ε₀ * εtol⁻¹`. -/
theorem not_gamma_pow_le_of_preUpdate_term :
    ∃ (f : ℝ → ℝ) (grad_f : ℝ → ℝ) (q : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ))
      (α γStep : ℕ → ℝ) (αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ εtol xStar : ℝ),
      0 < αbar ∧ 0 < η₁ ∧ 0 < η₂ ∧ 0 < η₃ ∧ 0 < γ ∧ γ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      0 < σ ∧ σ < 1 ∧ 0 < ε₀ ∧ 0 < εtol ∧ εtol ≤ σ * ε₀ ∧
      (∀ t : ℕ, 0 < α t) ∧ (∀ t : ℕ, 0 < γStep t) ∧
      TauCeti.HasLipschitzGrad 1 f grad_f ∧ HasStackedLipschitzJac 0 1 q ∧
      VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)) ∧
      IsMinOn (lowerObj f q) Set.univ xStar ∧
      ∃ hexPre : ∃ t : ℕ,
          σ * (eldaSeq f grad_f q (gradSmoothedReg q)
            α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 < εtol,
        let tPre := @Nat.find _ (Classical.decPred _) hexPre
        let lPre := (@Finset.filter ℕ (isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀)
          (Classical.decPred _) (Finset.range (tPre + 1))).card
        1 ≤ lPre ∧ ¬ (γ ^ (-(lPre - 1 : ℤ)) ≤ σ * ε₀ * εtol⁻¹) := by
  classical
  let f : ℝ → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let q : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ 1
  have hfx : ∀ x : ℝ, fderiv ℝ q x = 0 :=
    fun x ↦ (hasFDerivAt_const (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) x).fderiv
  have hq : HasStackedLipschitzJac 0 1 q := hasStackedLipschitzJac_iff.2
    ⟨le_rfl, zero_lt_one, fun x ↦ (hasFDerivAt_const _ x).differentiableAt,
      fun x y ↦ by simp [hfx x, hfx y], fun x ↦ by simp [hfx x]⟩
  have hlow_eq : ∀ x : ℝ, lowerObj f q x = ‖x‖ ^ 2 / 2 := fun x ↦ by
    rw [lowerObj_apply]; simp [f, q]
  have hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)) := by
    rw [show (fun x : ℝ ↦ (lowerObj f q x : EReal)) =
        (VariationalAnalysis.halfNormSq : ℝ → EReal) from funext fun x ↦ by
      rw [hlow_eq x, VariationalAnalysis.halfNormSq_apply,
        show ‖x‖ ^ 2 / 2 = 2⁻¹ * ‖x‖ ^ 2 by ring]]
    exact VariationalAnalysis.isCoercive_halfNormSq
  have hmin0 : IsMinOn (lowerObj f q) Set.univ (0 : ℝ) := by
    rw [isMinOn_iff]; intro x _; rw [hlow_eq x, hlow_eq 0]; norm_num; positivity
  refine ⟨f, id, q, α, α, 1, 1, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1, 1, 3 / 8, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, TauCeti.hasLipschitzGrad_half_norm_sq,
    hq, hcoer, hmin0, ?_⟩
  let seq := eldaSeq f id q (gradSmoothedReg q) α α 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) 1 1
  have hgrad_zero : ∀ ε x : ℝ, gradSmoothedReg q ε x = 0 := fun ε x ↦ by
    rw [gradSmoothedReg_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hfz : fderiv ℝ (fun z ↦ q z k) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
    rw [hfz, map_zero, zero_apply]
  have hreg_zero : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ, smoothedReg q ε x = 0 := fun ε hε x ↦ by
    rw [smoothedReg_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hqk : q x k = 0 := rfl
    rw [hqk, vectorHuber_of_norm_le (by simp [hε.le])]; simp
  have hstep_zero : ∀ t : ℕ, ∀ x ε : ℝ, 0 < ε →
      (eldaStep f id q (gradSmoothedReg q) α α 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) t x ε).1 = 0 :=
    fun t x ε hε ↦ by
      rw [eldaStep_fst]
      have hu_eq : eldaUpdateU id (gradSmoothedReg q ε) (α t) (α t) x = 0 := by
        rw [eldaUpdateU_apply, hgrad_zero]; simp [α]
      have huc : uCond (smoothedObj f q ε) (fun z ↦ id z + gradSmoothedReg q ε z) 1 1 x 0 := by
        rw [uCond_iff, hgrad_zero]; refine ⟨by simp, ?_⟩
        simp only [smoothedObj_def, hreg_zero ε hε, add_zero, f, norm_zero, zero_sub, norm_neg]
        nlinarith [sq_nonneg ‖x‖]
      rw [hu_eq, ite_eq_left_iff.2 fun h ↦ absurd huc h]
  have hx1 : (seq 1).1 = 0 := by
    change (eldaSeq f id q (gradSmoothedReg q) α α 1 1 1 1
      (1 / 2) (1 / 2) (1 / 2) 1 1 (0 + 1)).1 = 0
    rw [eldaSeq_succ, eldaSeq_zero]; exact hstep_zero 0 1 1 zero_lt_one
  have hred0 : isReductionStep f id q α α 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) 1 1 0 := by
    rw [isReductionStep_iff, eldaSeq_zero, hx1, hgrad_zero]; norm_num
  have hε1 : (seq 1).2 = 1 / 2 := by
    have hs := eldaSeq_snd_succ_eq_ite (f := f) (grad_f := id) (q := q) (α := α) (γStep := α)
      (αbar := 1) (η₁ := 1) (η₂ := 1) (η₃ := 1) (γ := 1 / 2) (ρ := 1 / 2) (σ := 1 / 2)
      (x₀ := 1) (ε₀ := 1) 0
    rw [ite_eq_left_iff.2 fun h ↦ absurd hred0 h, eldaSeq_zero] at hs
    exact hs.trans (by norm_num)
  have hx2 : (seq 2).1 = 0 := by
    change (eldaSeq f id q (gradSmoothedReg q) α α 1 1 1 1
      (1 / 2) (1 / 2) (1 / 2) 1 1 (1 + 1)).1 = 0
    rw [eldaSeq_succ]; change (eldaStep f id q (gradSmoothedReg q) α α 1 1 1 1 (1 / 2) (1 / 2)
      (1 / 2) 1 (seq 1).1 (seq 1).2).1 = 0
    rw [hε1]; exact hstep_zero 1 (seq 1).1 (1 / 2) (by norm_num)
  have hred1 : isReductionStep f id q α α 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) 1 1 1 := by
    rw [isReductionStep_iff]; change ‖id (seq 2).1 + gradSmoothedReg q (seq 1).2 (seq 2).1‖ < _
    rw [hε1, hx2, hgrad_zero]; norm_num
  have hexPre : ∃ t : ℕ, (1 / 2 : ℝ) * (seq t).2 < 3 / 8 := ⟨1, by rw [hε1]; norm_num⟩
  have htPre : @Nat.find _ (Classical.decPred _) hexPre = 1 := by
    refine le_antisymm (Nat.find_le (by rw [hε1]; norm_num))
      ((Nat.le_find_iff hexPre 1).2 fun t ht ↦ ?_)
    have ht0 : t = 0 := by omega
    dsimp only [seq]; rw [ht0, eldaSeq_zero]; norm_num
  have hlPre : (@Finset.filter ℕ (isReductionStep f id q α α 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) 1 1)
      (Classical.decPred _) (Finset.range (@Nat.find _ (Classical.decPred _) hexPre + 1))).card =
      2 := by
    rw [htPre, show (1 + 1 : ℕ) = 2 from rfl]
    have hset : @Finset.filter ℕ (isReductionStep f id q α α 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) 1 1)
        (Classical.decPred _) (Finset.range 2) = {0, 1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ht, _⟩ ↦ by omega, fun ht ↦ by rcases ht with rfl | rfl <;> exact ⟨by omega, ‹_›⟩⟩
    rw [hset]; simp
  refine ⟨hexPre, ?_⟩
  dsimp only; rw [hlPre]
  refine ⟨by omega, ?_⟩
  rw [show (-(((2 : ℕ) : ℤ) - 1) : ℤ) = -1 by rfl, zpow_neg_one]; norm_num

end Erratum3Witness

end Papers.arxiv_2603_07831
