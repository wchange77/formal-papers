module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_33516.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2610_33516.DualityAndReduction
import Papers.arxiv_2610_33516.SSCAndTaylor

/-!
# Global and Local Convergence Rates for Weak-AICN

Formalization of the convergence rate theory for Affine-Invariant Cubic Newton with weak learners
(weak-AICN) on an arbitrary real Hilbert space `E`, proved under standard Lean axioms without
finite-dimensionality assumptions:

1. **Weak contracting-point inequality**: subhomogeneity and lower boundedness of the cubic
   Taylor model, the weak contracting-point inequality comparing `L (F_{k+1})` against any target
   point `Y : E` with contraction weight `η * Θ_k^2`, and monotone objective decrease.
2. **Path-averaged recurrence lemmas**: `O(1/k^2)` decay for `Δ_{k+1} ≤ Δ_k - c_k Δ_k^{3/2}`
   and exponential decay for `Δ_{k+1} ≤ (1 - c_k) Δ_k`, expressed via path averages of `c_i`.
3. **Bounded local radius and global convergence**: two-phase global convergence under a uniform
   local Hessian-norm radius bound `HasBoundedLocalRadius`, consisting of an initial linear phase
   (with explicit phase-length bound) followed by a global
   `O(1 / (η^2 * avgThetaSq^2 * (k - k_0)^2))` phase, together with sufficient conditions under
   strong convexity with smoothness or Lipschitz Hessians.
4. **Local linear rate and Hessian-dominated global linear rate**: one-step and multi-step local
   linear contraction of the dual gradient norm `‖g_t‖_{H_t}^*` inside the local quadratic-like
   region `‖g_t‖_{H_t}^* ≤ Θ_t / (6 C_{est})`, and global linear convergence for Hessian-dominated
   losses for any learning rate `η ∈ (0, 1]`.

## Main declarations

* `Papers.«arxiv-2610.33516».cubicModel_smul_le`,
  `Papers.«arxiv-2610.33516».neg_half_hessianDualNorm_sq_le_cubicModel`,
  `Papers.«arxiv-2610.33516».bddBelow_cubicModel_univ`,
  `Papers.«arxiv-2610.33516».weak_aicn_contracting_point`,
  `Papers.«arxiv-2610.33516».le_of_isWeakAICNStep`, and
  `Papers.«arxiv-2610.33516».antitone_of_isWeakAICNSeq`: cubic model bounds, weak
  contracting-point inequality, and objective monotonicity.
* `Papers.«arxiv-2610.33516».lemma_alpha_3div2_recursion` and
  `Papers.«arxiv-2610.33516».lemma_linear_recursion`: path-averaged `3/2`-power and linear
  recurrence inequalities.
* `Papers.«arxiv-2610.33516».HasBoundedLocalRadius`, `Papers.«arxiv-2610.33516».avgThetaSq`,
  `Papers.«arxiv-2610.33516».thm_aicn_global_rate`,
  `Papers.«arxiv-2610.33516».hasBoundedLocalRadius_of_smooth`,
  `Papers.«arxiv-2610.33516».hasBoundedLocalRadius_of_lipschitz_hessian`, and
  `Papers.«arxiv-2610.33516».remark_sufficient_condition_for_bounded_local_radius`: two-phase
  global convergence rate and sufficient conditions for bounded local radius.
* `Papers.«arxiv-2610.33516».thm_local_linear_step`,
  `Papers.«arxiv-2610.33516».thm_local_linear`, and
  `Papers.«arxiv-2610.33516».thm_hessDominatedLinear`: local linear dual-gradient and objective
  contraction, and global linear convergence for Hessian-dominated losses.

## Source correspondence

Read against `references.tex` (`arXiv:2610.33516v1`):

* Section 3.1 & Appendix B.3 (`\label{weak-aicn-contracting-point}`):
  `cubicModel_smul_le`, `bddBelow_cubicModel_univ`, `weak_aicn_contracting_point`,
  `le_of_isWeakAICNStep`.
* Section 3.2 & Appendix B.4 (`\label{lemmaAlpha3div2Recursion}`,
  `\label{lemmaLinearRecursion}`): `lemma_alpha_3div2_recursion`, `lemma_linear_recursion`.
* Section 3.2 & Appendix B.5 (`\label{F-aicn-bounded-radius}`, `\label{thm:aicn_global_rate}`):
  `HasBoundedLocalRadius`, `avgThetaSq`, `thm_aicn_global_rate`.
* Section 3.2 & Appendix B.6 (`\label{thm:local_linear}`,
  `\label{remark:sufficient_condition_for_bounded_local_radius}`):
  `thm_local_linear_step`, `thm_local_linear`, `hasBoundedLocalRadius_of_smooth`,
  `hasBoundedLocalRadius_of_lipschitz_hessian`,
  `remark_sufficient_condition_for_bounded_local_radius`.
* Section 3.3 & Appendix B.7 (`\label{thm:hessDominatedLinear}`):
  `thm_hessDominatedLinear`.
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped Gradient NNReal

noncomputable section

namespace Papers.arxiv_2610_33516

section ContractingPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subhomogeneity of the cubic Taylor model along `η • f` for `0 ≤ η ≤ 1` when `0 ≤ H` and
`0 ≤ cEst`. -/
theorem cubicModel_smul_le {H : E →L[ℝ] E} (hH : 0 ≤ H) (g : E) {cEst : ℝ} (hc : 0 ≤ cEst)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (f : E) :
    cubicModel H g cEst (η • f) ≤ η * cubicModel H g cEst f :=
  cubicModel_smul_le_mul hH g hc hη₀ hη₁ f

private lemma cubicModel_mono_cEst (H : E →L[ℝ] E) (g : E) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (f : E) : cubicModel H g c₁ f ≤ cubicModel H g c₂ f := by
  rw [cubicModel_def, cubicModel_def]
  have hn : 0 ≤ hessianNorm H f ^ 3 := pow_nonneg (hessianNorm_nonneg H f) 3
  have hdiff : 0 ≤ ((c₂ - c₁) / 6) * hessianNorm H f ^ 3 := by positivity
  linarith [show (c₂ / 6) * hessianNorm H f ^ 3 - (c₁ / 6) * hessianNorm H f ^ 3 =
    ((c₂ - c₁) / 6) * hessianNorm H f ^ 3 by ring]

variable [CompleteSpace E]

/-- Global quadratic-minimum lower bound on `cubicModel H g cEst` when `H` is strictly positive
and `0 ≤ cEst`. -/
theorem neg_half_hessianDualNorm_sq_le_cubicModel {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (g : E) {cEst : ℝ} (hc : 0 ≤ cEst) (f : E) :
    -(1 / 2 : ℝ) * hessianDualNorm H g ^ 2 ≤ cubicModel H g cEst f := by
  have hmin :
      quadraticModel H g (exactNewtonStep H g) ≤ quadraticModel H g f :=
    isMinOn_quadraticModel_exactNewtonStep hH g (Set.mem_univ f)
  rw [quadraticModel_exactNewtonStep hH g] at hmin
  rw [cubicModel_def]
  have hcub : 0 ≤ (cEst / 6) * hessianNorm H f ^ 3 := by
    have hn : 0 ≤ hessianNorm H f := hessianNorm_nonneg H f
    positivity
  linarith

/-- Lower boundedness of `cubicModel H g cEst '' Set.univ` when `H` is strictly positive and
`0 ≤ cEst`. -/
theorem bddBelow_cubicModel_univ {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g : E)
    {cEst : ℝ} (hc : 0 ≤ cEst) :
    BddBelow (cubicModel H g cEst '' Set.univ) :=
  ⟨-(1 / 2 : ℝ) * hessianDualNorm H g ^ 2, fun _ ⟨f, _, hf⟩ ↦
    hf ▸ neg_half_hessianDualNorm_sq_le_cubicModel hH g hc f⟩

private lemma add_cubicModel_le_of_ssc {L : E → ℝ} {cSsc cEst : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hc : cSsc ≤ cEst) (Fk Y : E) :
    L Fk + cubicModel (TauCeti.hessianOperator L Fk) (∇ L Fk) cEst (Y - Fk) ≤
      L Y + (cEst / 3) * hessianNorm (TauCeti.hessianOperator L Fk) (Y - Fk) ^ 3 := by
  let Hk := TauCeti.hessianOperator L Fk
  have hlow := sub_le_quadraticModel_add_cubic hL Fk (Y - Fk)
  rw [add_sub_cancel Fk Y] at hlow
  rw [cubicModel_def]
  have hn : 0 ≤ hessianNorm Hk (Y - Fk) ^ 3 := pow_nonneg (hessianNorm_nonneg Hk (Y - Fk)) 3
  have hc_term : ((cSsc + cEst) / 6) * hessianNorm Hk (Y - Fk) ^ 3 ≤
      (cEst / 3) * hessianNorm Hk (Y - Fk) ^ 3 := by
    have hcoeff : (cSsc + cEst) / 6 ≤ cEst / 3 := by linarith
    exact mul_le_mul_of_nonneg_right hcoeff hn
  linarith

/-- **Weak contracting-point inequality**: for any semi-strongly self-concordant loss `L`,
scalable weak-learner family `Fset`, `cSsc ≤ cEst`, learning rate `0 < η ≤ 1`, weak-AICN step
from `Fk` to `Fnext`, and comparison point `Y : E`,
`L Fnext ≤ (1 - η * Θk^2) * L Fk + η * Θk^2 * (L Y + (cEst / 3) * ‖Y - Fk‖_{Hk}^3)`. -/
theorem weak_aicn_contracting_point {L : E → ℝ} {cSsc cEst η : ℝ} {Fset : Set E}
    {Fk Fnext : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hStep : IsWeakAICNStep L Fset cEst η Fk Fnext) (Y : E) :
    L Fnext ≤
      (1 - η * weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2) * L Fk +
        η * weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2 *
          (L Y + (cEst / 3) * hessianNorm (TauCeti.hessianOperator L Fk) (Y - Fk) ^ 3) := by
  let Hk := TauCeti.hessianOperator L Fk
  let gk := ∇ L Fk
  let Θk := weakCosineAngle Hk Fset gk
  have hHk : IsStrictlyPositive Hk := hL.isStrictlyPositive_hessian Fk
  have hc_nonneg : 0 ≤ cEst := hL.pos.le.trans hc
  obtain ⟨f, hf, hmin, rfl⟩ := (isWeakAICNStep_def L Fset cEst η Fk Fnext).mp hStep
  have hne : Fset.Nonempty := ⟨f, hf⟩
  have h1 : L (Fk + η • f) ≤ L Fk + cubicModel Hk gk cEst (η • f) :=
    (le_add_quadraticModel_add_cubic hL Fk (η • f)).trans
      (add_le_add_right (cubicModel_mono_cEst Hk gk hc (η • f)) (L Fk))
  have h2 : cubicModel Hk gk cEst (η • f) ≤ η * cubicModel Hk gk cEst f :=
    cubicModel_smul_le hHk.nonneg gk hc_nonneg hη₀.le hη₁ f
  have h3 : cubicModel Hk gk cEst f ≤ sInf (cubicModel Hk gk cEst '' Fset) :=
    le_csInf (hne.image _) fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hmin hy
  have h4 :
      sInf (cubicModel Hk gk cEst '' Fset) ≤
        Θk ^ 2 * sInf (cubicModel Hk gk cEst '' Set.univ) :=
    sInf_cubicModel_le_weakCosineAngle_sq_mul hHk hF hne gk hc_nonneg
  have h5 :
      sInf (cubicModel Hk gk cEst '' Set.univ) ≤ cubicModel Hk gk cEst (Y - Fk) :=
    csInf_le (bddBelow_cubicModel_univ hHk gk hc_nonneg) ⟨Y - Fk, Set.mem_univ _, rfl⟩
  have hηΘ : 0 ≤ η * Θk ^ 2 := mul_nonneg hη₀.le (sq_nonneg Θk)
  have h6 :
      cubicModel Hk gk cEst f ≤ Θk ^ 2 * cubicModel Hk gk cEst (Y - Fk) :=
    (h3.trans h4).trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg Θk))
  have h7 :
      L (Fk + η • f) ≤
        (1 - η * Θk ^ 2) * L Fk + η * Θk ^ 2 * (L Fk + cubicModel Hk gk cEst (Y - Fk)) := by
    have hmul : η * cubicModel Hk gk cEst f ≤ (η * Θk ^ 2) * cubicModel Hk gk cEst (Y - Fk) := by
      calc
        η * cubicModel Hk gk cEst f
            ≤ η * (Θk ^ 2 * cubicModel Hk gk cEst (Y - Fk)) :=
          mul_le_mul_of_nonneg_left h6 hη₀.le
        _ = (η * Θk ^ 2) * cubicModel Hk gk cEst (Y - Fk) := by ring
    linarith [h1, h2, hmul,
      show L Fk + (η * Θk ^ 2) * cubicModel Hk gk cEst (Y - Fk) =
        (1 - η * Θk ^ 2) * L Fk + η * Θk ^ 2 * (L Fk + cubicModel Hk gk cEst (Y - Fk)) by ring]
  have h8 :
      L Fk + cubicModel Hk gk cEst (Y - Fk) ≤
        L Y + (cEst / 3) * hessianNorm Hk (Y - Fk) ^ 3 :=
    add_cubicModel_le_of_ssc hL hc Fk Y
  exact h7.trans (add_le_add_right (mul_le_mul_of_nonneg_left h8 hηΘ) _)

/-- Monotone objective decrease `L Fnext ≤ L Fk` for any single weak-AICN step, obtained by
specializing `weak_aicn_contracting_point` at `Y = Fk`. -/
theorem le_of_isWeakAICNStep {L : E → ℝ} {cSsc cEst η : ℝ} {Fset : Set E}
    {Fk Fnext : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hStep : IsWeakAICNStep L Fset cEst η Fk Fnext) :
    L Fnext ≤ L Fk := by
  have h := weak_aicn_contracting_point hL hF hc hη₀ hη₁ hStep Fk
  simp only [sub_self, hessianNorm_zero] at h
  linarith [show (1 - η * weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2) * L Fk +
    η * weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2 *
      (L Fk + (cEst / 3) * (0 : ℝ) ^ 3) = L Fk by ring]

/-- Objective values `k ↦ L (F k)` along any weak-AICN sequence are antitone. -/
theorem antitone_of_isWeakAICNSeq {L : E → ℝ} {cSsc cEst η : ℝ} {Fset : Set E}
    {F : ℕ → E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) :
    Antitone (fun k ↦ L (F k)) :=
  antitone_nat_of_succ_le fun k ↦ le_of_isWeakAICNStep hL hF hc hη₀ hη₁ (hSeq.step k)

end ContractingPoint

section RecurrenceLemmas

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₁ : b ≤ 1) : a * b ≤ 1 := by nlinarith

private lemma rpow_three_halves_eq_sqrt_mul {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hexp, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]

private lemma inv_sqrt_sub_inv_sqrt_ge {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hc : 0 ≤ c) (hrec : b ≤ a - c * a ^ (3 / 2 : ℝ)) :
    c / 2 ≤ 1 / Real.sqrt b - 1 / Real.sqrt a := by
  let sa := Real.sqrt a
  let sb := Real.sqrt b
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha
  have hsb : 0 < sb := Real.sqrt_pos.mpr hb
  have hsba : sb ≤ sa := Real.sqrt_le_sqrt hba
  have hsa2 : sa ^ 2 = a := Real.sq_sqrt ha.le
  have hsb2 : sb ^ 2 = b := Real.sq_sqrt hb.le
  have ha32 : a ^ (3 / 2 : ℝ) = sa ^ 3 := by
    rw [rpow_three_halves_eq_sqrt_mul ha.le]
    change sa * a = sa ^ 3
    rw [← hsa2]; ring
  have hnum : c * sa ^ 3 ≤ sa ^ 2 - sb ^ 2 := by rw [← ha32, hsa2, hsb2]; linarith
  have hden_pos : 0 < sa * sb * (sa + sb) := by positivity
  have hden_le : sa * sb * (sa + sb) ≤ 2 * sa ^ 3 := by nlinarith
  have hdiv1 : c * sa ^ 3 / (2 * sa ^ 3) ≤ c * sa ^ 3 / (sa * sb * (sa + sb)) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hdiv2 : c * sa ^ 3 / (sa * sb * (sa + sb)) ≤ (sa ^ 2 - sb ^ 2) / (sa * sb * (sa + sb)) :=
    div_le_div_of_nonneg_right hnum hden_pos.le
  have hid1 : c * sa ^ 3 / (2 * sa ^ 3) = c / 2 := by
    have hsa3 : sa ^ 3 ≠ 0 := pow_ne_zero 3 hsa.ne'
    field_simp [hsa3]
  have hid2 : (sa ^ 2 - sb ^ 2) / (sa * sb * (sa + sb)) = 1 / sb - 1 / sa := by
    have hab_ne : sa + sb ≠ 0 := (add_pos hsa hsb).ne'
    field_simp [hsa.ne', hsb.ne', hab_ne]; ring
  change c / 2 ≤ 1 / sb - 1 / sa
  linarith [hdiv1, hdiv2, hid1, hid2]

/-- **Path-averaged `3/2`-power recurrence lemma**: if `Δ_k ≥ 0`, `c_k ≥ 0`, and
`Δ_{k+1} ≤ Δ_k - c_k Δ_k^{3/2}`, then for all `k ≥ 1` with `∑_{i < k} c_i > 0`,
`Δ_k ≤ 4 / (2 c_0 + ∑_{i < k} c_i)^2 ≤ 4 / (((1 / k) ∑_{i < k} c_i)^2 * k^2)`. -/
theorem lemma_alpha_3div2_recursion {Δ c : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k) (hc : ∀ k, 0 ≤ c k)
    (hrec : ∀ k, Δ (k + 1) ≤ Δ k - c k * Δ k ^ (3 / 2 : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (hsum : 0 < ∑ i ∈ Finset.range k, c i) :
    Δ k ≤ 4 / (2 * c 0 + ∑ i ∈ Finset.range k, c i) ^ 2 ∧
      4 / (2 * c 0 + ∑ i ∈ Finset.range k, c i) ^ 2 ≤
        4 / (((1 / (k : ℝ)) * ∑ i ∈ Finset.range k, c i) ^ 2 * (k : ℝ) ^ 2) := by
  let S : ℝ := ∑ i ∈ Finset.range k, c i
  have hS : 0 < S := hsum
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hsecond :
      4 / (2 * c 0 + S) ^ 2 ≤ 4 / (((1 / (k : ℝ)) * S) ^ 2 * (k : ℝ) ^ 2) := by
    have havg : ((1 / (k : ℝ)) * S) ^ 2 * (k : ℝ) ^ 2 = S ^ 2 := by field_simp [hk_pos.ne']
    rw [havg]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hS)
      (pow_le_pow_left₀ hS.le (by linarith [hc 0]) 2)
  refine ⟨?_, hsecond⟩
  have hanti : Antitone Δ := antitone_nat_of_succ_le fun i ↦ by
    have hpow : 0 ≤ Δ i ^ (3 / 2 : ℝ) := Real.rpow_nonneg (hΔ i) _
    have hmul : 0 ≤ c i * Δ i ^ (3 / 2 : ℝ) := mul_nonneg (hc i) hpow
    linarith [hrec i]
  rcases eq_or_lt_of_le (hΔ k) with hΔk0 | hΔk_pos
  · rw [← hΔk0]; positivity
  · have hpos_le : ∀ i ≤ k, 0 < Δ i := fun i hik ↦ hΔk_pos.trans_le (hanti hik)
    have hΔ0_pos : 0 < Δ 0 := hpos_le 0 (Nat.zero_le k)
    have hc0_le : c 0 ≤ 1 / Real.sqrt (Δ 0) := by
      have h0 := hrec 0
      simp only [zero_add] at h0
      rw [rpow_three_halves_eq_sqrt_mul hΔ0_pos.le] at h0
      have hmul : c 0 * (Real.sqrt (Δ 0) * Δ 0) ≤ Δ 0 := by linarith [hΔ 1]
      have hs0 : 0 < Real.sqrt (Δ 0) := Real.sqrt_pos.mpr hΔ0_pos
      have h1 : c 0 * Real.sqrt (Δ 0) ≤ 1 := by nlinarith
      exact (le_div_iff₀ hs0).mpr h1
    have hstep_sum : S / 2 ≤ 1 / Real.sqrt (Δ k) - 1 / Real.sqrt (Δ 0) := by
      have hterm :
          ∀ i ∈ Finset.range k,
            c i / 2 ≤ 1 / Real.sqrt (Δ (i + 1)) - 1 / Real.sqrt (Δ i) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        exact inv_sqrt_sub_inv_sqrt_ge (hpos_le i hik.le) (hpos_le (i + 1) hik)
          (hanti (Nat.le_succ i)) (hc i) (hrec i)
      have hsum_le := Finset.sum_le_sum hterm
      rwa [← Finset.sum_div, Finset.sum_range_sub (fun i ↦ 1 / Real.sqrt (Δ i)) k] at hsum_le
    have hcomb : (2 * c 0 + S) / 2 ≤ 1 / Real.sqrt (Δ k) := by
      linarith [show (2 * c 0 + S) / 2 = c 0 + S / 2 by ring]
    have hhalf_pos : 0 < (2 * c 0 + S) / 2 := by linarith [hc 0]
    have hsq : ((2 * c 0 + S) / 2) ^ 2 ≤ 1 / Δ k := by
      refine (pow_le_pow_left₀ hhalf_pos.le hcomb 2).trans_eq ?_
      rw [div_pow, one_pow, Real.sq_sqrt hΔk_pos.le]
    have hinv : Δ k ≤ 1 / ((2 * c 0 + S) / 2) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (sq_pos_of_pos hhalf_pos) hsq
      rwa [one_div_one_div] at h1
    refine hinv.trans_eq ?_
    rw [div_pow, one_div, inv_div]
    norm_num
    rfl

/-- **Path-averaged linear recurrence lemma**: if `Δ_k ≥ 0`, `c_k ∈ [0, 1]`, and
`Δ_{k+1} ≤ (1 - c_k) Δ_k`, then for all `k ≥ 1`,
`Δ_k ≤ Δ_0 ∏_{i < k} (1 - c_i) ≤ Δ_0 exp(-∑_{i < k} c_i) = Δ_0 exp(-k * ((1 / k) ∑_{i < k} c_i))`.
-/
theorem lemma_linear_recursion {Δ c : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k)
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (hrec : ∀ k, Δ (k + 1) ≤ (1 - c k) * Δ k)
    {k : ℕ} (hk : 1 ≤ k) :
    Δ k ≤ Δ 0 * ∏ i ∈ Finset.range k, (1 - c i) ∧
      Δ 0 * ∏ i ∈ Finset.range k, (1 - c i) ≤ Δ 0 * Real.exp (-(∑ i ∈ Finset.range k, c i)) ∧
      Δ 0 * Real.exp (-(∑ i ∈ Finset.range k, c i)) =
        Δ 0 * Real.exp (-(k : ℝ) * ((1 / (k : ℝ)) * ∑ i ∈ Finset.range k, c i)) := by
  have hprod_le : ∀ m : ℕ, Δ m ≤ Δ 0 * ∏ i ∈ Finset.range m, (1 - c i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1m : 0 ≤ 1 - c m := sub_nonneg.mpr (hc m).2
      calc
        Δ (m + 1) ≤ (1 - c m) * Δ m := hrec m
        _ ≤ (1 - c m) * (Δ 0 * ∏ i ∈ Finset.range m, (1 - c i)) :=
          mul_le_mul_of_nonneg_left ih h1m
        _ = Δ 0 * ((∏ i ∈ Finset.range m, (1 - c i)) * (1 - c m)) := by ring
        _ = Δ 0 * ∏ i ∈ Finset.range (m + 1), (1 - c i) := by rw [Finset.prod_range_succ]
  have hexp_le :
      ∏ i ∈ Finset.range k, (1 - c i) ≤ Real.exp (-(∑ i ∈ Finset.range k, c i)) := by
    calc
      ∏ i ∈ Finset.range k, (1 - c i)
          ≤ ∏ i ∈ Finset.range k, Real.exp (-c i) :=
        Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hc i).2)
          fun i _ ↦ by simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-c i)
      _ = Real.exp (∑ i ∈ Finset.range k, -c i) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ i ∈ Finset.range k, c i)) := by rw [Finset.sum_neg_distrib]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp hk).ne'
  refine ⟨hprod_le k, mul_le_mul_of_nonneg_left hexp_le (hΔ 0), ?_⟩
  congr 1
  field_simp [hk_ne]

private lemma lemma_linear_recursion_trunc {Δ c : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hΔ : ∀ t ≤ k, 0 ≤ Δ t) (hc : ∀ t < k, 0 ≤ c t ∧ c t ≤ 1)
    (hrec : ∀ t < k, Δ (t + 1) ≤ (1 - c t) * Δ t) :
    Δ k ≤ Δ 0 * Real.exp (-(k : ℝ) * ((1 / (k : ℝ)) * ∑ t ∈ Finset.range k, c t)) := by
  let Δ' : ℕ → ℝ := fun t ↦ if t ≤ k then Δ t else 0
  let c' : ℕ → ℝ := fun t ↦ if t < k then c t else 0
  have hΔ'0 : ∀ t, 0 ≤ Δ' t := fun t ↦ by
    dsimp only [Δ']
    split_ifs with h
    · exact hΔ t h
    · exact le_rfl
  have hc'0 : ∀ t, 0 ≤ c' t ∧ c' t ≤ 1 := fun t ↦ by
    dsimp only [c']
    split_ifs with h
    · exact hc t h
    · exact ⟨le_rfl, zero_le_one⟩
  have hrec' : ∀ t, Δ' (t + 1) ≤ (1 - c' t) * Δ' t := fun t ↦ by
    dsimp only [Δ', c']
    by_cases htk : t < k
    · rw [ite_eq_left (Nat.succ_le_of_lt htk), ite_eq_left htk, ite_eq_left htk.le]
      exact hrec t htk
    · rw [ite_eq_right (fun h ↦ htk (Nat.lt_of_succ_le h)), ite_eq_right htk, sub_zero, one_mul]
      split_ifs with h0
      · exact hΔ t h0
      · exact le_rfl
  have hlin := lemma_linear_recursion hΔ'0 hc'0 hrec' hk
  have hcomb := (hlin.1.trans hlin.2.1).trans_eq hlin.2.2
  have hΔ'k : Δ' k = Δ k := ite_eq_left le_rfl
  have hΔ'0_eq : Δ' 0 = Δ 0 := ite_eq_left (Nat.zero_le k)
  have hsum_eq : ∑ t ∈ Finset.range k, c' t = ∑ t ∈ Finset.range k, c t :=
    Finset.sum_congr rfl fun t ht ↦ ite_eq_left (Finset.mem_range.mp ht)
  rwa [hΔ'k, hΔ'0_eq, hsum_eq] at hcomb

end RecurrenceLemmas

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Uniform local Hessian-norm radius bound `sup_{k ≥ 0} ‖F_k - F^*‖_{H_k} ≤ D` along an iterate
sequence `F : ℕ → E` relative to `Fstar : E`. -/
def HasBoundedLocalRadius (L : E → ℝ) (F : ℕ → E) (Fstar : E) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ k : ℕ, hessianNorm (TauCeti.hessianOperator L (F k)) (F k - Fstar) ≤ D

/-- Unfolding lemma for `HasBoundedLocalRadius`. -/
theorem hasBoundedLocalRadius_def (L : E → ℝ) (F : ℕ → E) (Fstar : E) (D : ℝ) :
    HasBoundedLocalRadius L F Fstar D ↔
      0 ≤ D ∧ ∀ k : ℕ, hessianNorm (TauCeti.hessianOperator L (F k)) (F k - Fstar) ≤ D :=
  Iff.rfl

/-- Nonnegativity of the local radius bound `D`. -/
theorem HasBoundedLocalRadius.nonneg {L : E → ℝ} {F : ℕ → E} {Fstar : E} {D : ℝ}
    (hRad : HasBoundedLocalRadius L F Fstar D) : 0 ≤ D := hRad.1

/-- Pointwise Hessian-norm radius bound at iterate `k`. -/
theorem HasBoundedLocalRadius.bound {L : E → ℝ} {F : ℕ → E} {Fstar : E} {D : ℝ}
    (hRad : HasBoundedLocalRadius L F Fstar D) (k : ℕ) :
    hessianNorm (TauCeti.hessianOperator L (F k)) (F k - Fstar) ≤ D := hRad.2 k

/-- Path-averaged squared weak-learner cosine angle
`(1 / (k - k₀)) * ∑_{i ∈ [k₀, k)} Θ_i^2` over the window `[k₀, k)`. -/
def avgThetaSq (L : E → ℝ) (Fset : Set E) (F : ℕ → E) (k₀ k : ℕ) : ℝ :=
  (1 / ((k : ℝ) - (k₀ : ℝ))) *
    ∑ i ∈ Finset.Ico k₀ k,
      weakCosineAngle (TauCeti.hessianOperator L (F i)) Fset (∇ L (F i)) ^ 2

/-- Unfolding lemma for `avgThetaSq`. -/
theorem avgThetaSq_def (L : E → ℝ) (Fset : Set E) (F : ℕ → E) (k₀ k : ℕ) :
    avgThetaSq L Fset F k₀ k =
      (1 / ((k : ℝ) - (k₀ : ℝ))) *
        ∑ i ∈ Finset.Ico k₀ k,
          weakCosineAngle (TauCeti.hessianOperator L (F i)) Fset (∇ L (F i)) ^ 2 := rfl

/-- `avgThetaSq` starting at `0` simplifies to an average over `Finset.range k`. -/
theorem avgThetaSq_zero_eq (L : E → ℝ) (Fset : Set E) (F : ℕ → E) (k : ℕ) :
    avgThetaSq L Fset F 0 k =
      (1 / (k : ℝ)) *
        ∑ i ∈ Finset.range k,
          weakCosineAngle (TauCeti.hessianOperator L (F i)) Fset (∇ L (F i)) ^ 2 := by
  rw [avgThetaSq_def, Nat.cast_zero, sub_zero, Nat.Ico_zero_eq_range]

/-- Shifted-range representation of `avgThetaSq L Fset F k₀ k` for `k₀ ≤ k`. -/
theorem avgThetaSq_shift (L : E → ℝ) (Fset : Set E) (F : ℕ → E) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    avgThetaSq L Fset F k₀ k =
      (1 / ((k - k₀ : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (k - k₀),
          weakCosineAngle (TauCeti.hessianOperator L (F (k₀ + j))) Fset
            (∇ L (F (k₀ + j))) ^ 2 := by
  rw [avgThetaSq_def, Nat.cast_sub hk, Finset.sum_Ico_eq_sum_range]

/-- Nonnegativity of `avgThetaSq` for all window indices `k₀, k : ℕ`. -/
theorem avgThetaSq_nonneg (L : E → ℝ) (Fset : Set E) (F : ℕ → E) (k₀ k : ℕ) :
    0 ≤ avgThetaSq L Fset F k₀ k := by
  rw [avgThetaSq_def]
  rcases le_or_gt k k₀ with hle | hlt
  · have hemp : Finset.Ico k₀ k = ∅ := Finset.Ico_eq_empty_of_le hle
    simp [hemp]
  · have hden : 0 < (k : ℝ) - (k₀ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    exact mul_nonneg (one_div_nonneg.mpr hden.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound `avgThetaSq L Fset F k₀ k ≤ 1` when `L` is semi-strongly self-concordant and
`Fset` is scalable. -/
theorem avgThetaSq_le_one {L : E → ℝ} {cSsc : ℝ} (hL : IsSemiStronglySelfConcordant L cSsc)
    {Fset : Set E} (hF : IsScalable Fset) (F : ℕ → E) (k₀ k : ℕ) :
    avgThetaSq L Fset F k₀ k ≤ 1 := by
  rw [avgThetaSq_def]
  rcases le_or_gt k k₀ with hle | hlt
  · have hemp : Finset.Ico k₀ k = ∅ := Finset.Ico_eq_empty_of_le hle
    simp [hemp]
  · have hden : 0 < (k : ℝ) - (k₀ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have hsum_le :
        (∑ i ∈ Finset.Ico k₀ k,
          weakCosineAngle (TauCeti.hessianOperator L (F i)) Fset (∇ L (F i)) ^ 2) ≤
          (k : ℝ) - (k₀ : ℝ) := by
      calc
        (∑ i ∈ Finset.Ico k₀ k,
            weakCosineAngle (TauCeti.hessianOperator L (F i)) Fset (∇ L (F i)) ^ 2)
            ≤ ∑ _i ∈ Finset.Ico k₀ k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hHi := hL.isStrictlyPositive_hessian (F i)
          have hle1 := weakCosineAngle_le_one hHi Fset (∇ L (F i))
          have hge0 := weakCosineAngle_nonneg hHi hF (∇ L (F i))
          nlinarith
        _ = (k : ℝ) - (k₀ : ℝ) := by
          simp [Nat.cast_sub hlt.le]
    rw [one_div_mul_eq_div]
    exact (div_le_one hden).mpr hsum_le

private lemma step_eq_self_of_weakCosineAngle_eq_zero {L : E → ℝ} {cSsc cEst η : ℝ}
    {Fset : Set E} {Fk Fnext : E} (hL : IsSemiStronglySelfConcordant L cSsc)
    (hF : IsScalable Fset) (hc : cSsc ≤ cEst)
    (hStep : IsWeakAICNStep L Fset cEst η Fk Fnext)
    (hΘ0 : weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) = 0) :
    Fnext = Fk := by
  let Hk := TauCeti.hessianOperator L Fk
  let gk := ∇ L Fk
  have hHk : IsStrictlyPositive Hk := hL.isStrictlyPositive_hessian Fk
  have hc_nonneg : 0 ≤ cEst := hL.pos.le.trans hc
  have hδ0 : maxDirectionalImprovement Hk Fset gk = 0 := by
    rw [← weakCosineAngle_mul_hessianDualNorm hHk Fset gk, hΘ0, zero_mul]
  obtain ⟨f, hf, hmin, rfl⟩ := (isWeakAICNStep_def L Fset cEst η Fk Fnext).mp hStep
  obtain ⟨f_wN, hf_wN, hmin_Q, hf_eq⟩ :=
    (isMinOn_cubicModel_iff_exists_isMinOn_quadraticModel hHk hF gk hc_nonneg f).mp ⟨hf, hmin⟩
  have hnorm0 : hessianNorm Hk f_wN = 0 := by
    rw [hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hHk hF gk hf_wN hmin_Q,
      hδ0]
  have hfwN0 : f_wN = 0 := (hessianNorm_eq_zero_iff hHk f_wN).mp hnorm0
  simp [hf_eq, hfwN0]

private lemma iterate_eq_zero_of_weakCosineAngle_zero_zero {L : E → ℝ} {cSsc cEst η : ℝ}
    {Fset : Set E} {F : ℕ → E} (hL : IsSemiStronglySelfConcordant L cSsc)
    (hF : IsScalable Fset) (hc : cSsc ≤ cEst) (hSeq : IsWeakAICNSeq L Fset cEst η F)
    (hΘ0 : weakCosineAngle (TauCeti.hessianOperator L (F 0)) Fset (∇ L (F 0)) = 0) :
    ∀ m : ℕ, F m = F 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (step_eq_self_of_weakCosineAngle_eq_zero hL hF hc (hSeq.step m) (ih ▸ hΘ0)).trans ih

private lemma global_convex_step_bound {L : E → ℝ} {cSsc cEst η D : ℝ} {Fset : Set E}
    {Fk Fnext Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hStep : IsWeakAICNStep L Fset cEst η Fk Fnext)
    (hRad_k : hessianNorm (TauCeti.hessianOperator L Fk) (Fk - Fstar) ≤ D)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    L Fnext - L Fstar ≤
      (1 - η * weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2 * β) *
          (L Fk - L Fstar) +
        η * weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2 *
          (cEst / 3) * β ^ 3 * D ^ 3 := by
  let Hk := TauCeti.hessianOperator L Fk
  let Θk := weakCosineAngle Hk Fset (∇ L Fk)
  let Y := (1 - β) • Fk + β • Fstar
  have hc_pos : 0 < cEst := hL.pos.trans_le hc
  have hY_conv : L Y ≤ (1 - β) * L Fk + β * L Fstar := by
    simpa only [smul_eq_mul] using
      hL.convexOn.2 (Set.mem_univ Fk) (Set.mem_univ Fstar) (sub_nonneg.mpr hβ₁) hβ₀
        (sub_add_cancel 1 β)
  have hY_sub : Y - Fk = β • (Fstar - Fk) := by
    calc
      (1 - β) • Fk + β • Fstar - Fk
          = (1 - β) • Fk + β • Fstar - (1 : ℝ) • Fk := by rw [one_smul]
      _ = β • (Fstar - Fk) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hnorm_le : hessianNorm Hk (Y - Fk) ≤ β * D := by
    rw [hY_sub, hessianNorm_smul, abs_of_nonneg hβ₀, ← neg_sub Fk Fstar, hessianNorm_neg]
    exact mul_le_mul_of_nonneg_left hRad_k hβ₀
  have hcube_le : hessianNorm Hk (Y - Fk) ^ 3 ≤ β ^ 3 * D ^ 3 :=
    (pow_le_pow_left₀ (hessianNorm_nonneg _ _) hnorm_le 3).trans_eq (mul_pow β D 3)
  have hcp := weak_aicn_contracting_point hL hF hc hη₀ hη₁ hStep Y
  have hηΘ : 0 ≤ η * Θk ^ 2 := mul_nonneg hη₀.le (sq_nonneg Θk)
  have hinner_le :
      L Y + (cEst / 3) * hessianNorm Hk (Y - Fk) ^ 3 ≤
        L Fstar + (1 - β) * (L Fk - L Fstar) + (cEst / 3) * (β ^ 3 * D ^ 3) := by
    have hc3 : (cEst / 3) * hessianNorm Hk (Y - Fk) ^ 3 ≤ (cEst / 3) * (β ^ 3 * D ^ 3) :=
      mul_le_mul_of_nonneg_left hcube_le (by positivity)
    linarith [hY_conv, hc3,
      show (1 - β) * L Fk + β * L Fstar = L Fstar + (1 - β) * (L Fk - L Fstar) by ring]
  have hmul_le := mul_le_mul_of_nonneg_left hinner_le hηΘ
  change L Fnext ≤ (1 - η * Θk ^ 2) * L Fk +
    η * Θk ^ 2 * (L Y + (cEst / 3) * hessianNorm Hk (Y - Fk) ^ 3) at hcp
  linarith [hcp, hmul_le,
    show (1 - η * Θk ^ 2) * L Fk +
      η * Θk ^ 2 * (L Fstar + (1 - β) * (L Fk - L Fstar) + (cEst / 3) * (β ^ 3 * D ^ 3)) -
      L Fstar =
      (1 - η * Θk ^ 2 * β) * (L Fk - L Fstar) + η * Θk ^ 2 * (cEst / 3) * β ^ 3 * D ^ 3 by ring]

private lemma global_linear_step {L : E → ℝ} {cSsc cEst η D : ℝ} {Fset : Set E}
    {Fk Fnext Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hStep : IsWeakAICNStep L Fset cEst η Fk Fnext)
    (hRad_k : hessianNorm (TauCeti.hessianOperator L Fk) (Fk - Fstar) ≤ D)
    (hge : cEst * D ^ 3 ≤ L Fk - L Fstar) :
    L Fnext - L Fstar ≤
      (1 - (2 / 3 : ℝ) * η *
        weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2) * (L Fk - L Fstar) := by
  let Θk := weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk)
  have h1 := global_convex_step_bound hL hF hc hη₀ hη₁ hStep hRad_k zero_le_one le_rfl
  change L Fnext - L Fstar ≤
    (1 - η * Θk ^ 2 * 1) * (L Fk - L Fstar) + η * Θk ^ 2 * (cEst / 3) * 1 ^ 3 * D ^ 3 at h1
  have hηΘ : 0 ≤ η * Θk ^ 2 := mul_nonneg hη₀.le (sq_nonneg Θk)
  have hterm :
      η * Θk ^ 2 * (cEst / 3) * 1 ^ 3 * D ^ 3 ≤ (1 / 3 : ℝ) * η * Θk ^ 2 * (L Fk - L Fstar) := by
    calc
      η * Θk ^ 2 * (cEst / 3) * 1 ^ 3 * D ^ 3
          = (1 / 3 : ℝ) * (η * Θk ^ 2) * (cEst * D ^ 3) := by ring
      _ ≤ (1 / 3 : ℝ) * (η * Θk ^ 2) * (L Fk - L Fstar) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      _ = (1 / 3 : ℝ) * η * Θk ^ 2 * (L Fk - L Fstar) := by ring
  linarith [h1, hterm,
    show (1 - η * Θk ^ 2 * 1) * (L Fk - L Fstar) + (1 / 3 : ℝ) * η * Θk ^ 2 * (L Fk - L Fstar) =
      (1 - (2 / 3 : ℝ) * η * Θk ^ 2) * (L Fk - L Fstar) by ring]

private lemma global_cubic_step {L : E → ℝ} {cSsc cEst η D : ℝ} {Fset : Set E}
    {Fk Fnext Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hStep : IsWeakAICNStep L Fset cEst η Fk Fnext)
    (hRad_k : hessianNorm (TauCeti.hessianOperator L Fk) (Fk - Fstar) ≤ D)
    (hD_pos : 0 < D) (hΔ_nonneg : 0 ≤ L Fk - L Fstar) (hle : L Fk - L Fstar ≤ cEst * D ^ 3) :
    L Fnext - L Fstar ≤
      (L Fk - L Fstar) -
        ((2 * η * weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk) ^ 2) /
          (3 * Real.sqrt (cEst * D ^ 3))) * (L Fk - L Fstar) ^ (3 / 2 : ℝ) := by
  let Δk := L Fk - L Fstar
  let A := cEst * D ^ 3
  let Θk := weakCosineAngle (TauCeti.hessianOperator L Fk) Fset (∇ L Fk)
  have hc_pos : 0 < cEst := hL.pos.trans_le hc
  have hA_pos : 0 < A := mul_pos hc_pos (pow_pos hD_pos 3)
  let β := Real.sqrt (Δk / A)
  have hβ₀ : 0 ≤ β := Real.sqrt_nonneg _
  have hβ₁ : β ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hA_pos).mpr hle)
  have h1 := global_convex_step_bound hL hF hc hη₀ hη₁ hStep hRad_k hβ₀ hβ₁
  change L Fnext - L Fstar ≤
    (1 - η * Θk ^ 2 * β) * Δk + η * Θk ^ 2 * (cEst / 3) * β ^ 3 * D ^ 3 at h1
  have hβ_sq : β ^ 2 = Δk / A := Real.sq_sqrt (div_nonneg hΔ_nonneg hA_pos.le)
  have hAβ3 : A * β ^ 3 = Δk * β := by
    calc
      A * β ^ 3 = A * β ^ 2 * β := by ring
      _ = A * (Δk / A) * β := by rw [hβ_sq]
      _ = Δk * β := by field_simp [hA_pos.ne']
  have hβΔ : β * Δk = Δk ^ (3 / 2 : ℝ) / Real.sqrt A := by
    rw [rpow_three_halves_eq_sqrt_mul hΔ_nonneg]
    dsimp only [β]
    rw [Real.sqrt_div hΔ_nonneg A]
    ring
  have hcalc :
      (1 - η * Θk ^ 2 * β) * Δk + η * Θk ^ 2 * (cEst / 3) * β ^ 3 * D ^ 3 =
        Δk - ((2 * η * Θk ^ 2) / (3 * Real.sqrt A)) * Δk ^ (3 / 2 : ℝ) := by
    have hrew : η * Θk ^ 2 * (cEst / 3) * β ^ 3 * D ^ 3 =
        (1 / 3 : ℝ) * η * Θk ^ 2 * (A * β ^ 3) := by
      dsimp only [A]; ring
    rw [hrew, hAβ3]
    have hrew2 :
        (1 - η * Θk ^ 2 * β) * Δk + (1 / 3 : ℝ) * η * Θk ^ 2 * (Δk * β) =
          Δk - (2 / 3 : ℝ) * η * Θk ^ 2 * (β * Δk) := by ring
    rw [hrew2, hβΔ]
    ring
  exact h1.trans_eq hcalc

/-- **Global convergence theorem for weak-AICN**: under semi-strong self-concordance and a
uniform local Hessian-norm radius bound `HasBoundedLocalRadius L F Fstar D`, the optimality gap
`Δ_k = L(F_k) - L(F^*)` decreases monotonically and exhibits an initial linear phase (with
explicit phase-length bound when `1 < k₀`) followed by a global
`O(1 / (η^2 * avgThetaSq^2 * (k - k₀)^2))` phase. -/
theorem thm_aicn_global_rate {L : E → ℝ} {cSsc cEst η D : ℝ} {Fset : Set E} {F : ℕ → E}
    {Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (hMin : IsMinOn L Set.univ Fstar)
    (hRad : HasBoundedLocalRadius L F Fstar D) :
    (∀ k, 0 ≤ L (F k) - L Fstar ∧ L (F (k + 1)) - L Fstar ≤ L (F k) - L Fstar) ∧
    ∀ k₀ : ℕ, L (F k₀) - L Fstar ≤ cEst * D ^ 3 →
      (∀ j < k₀, cEst * D ^ 3 < L (F j) - L Fstar) →
      (L (F 0) - L Fstar ≤ cEst * D ^ 3 → k₀ = 0) ∧
      (1 < k₀ → 0 < D ∧ 0 < avgThetaSq L Fset F 0 (k₀ - 1) ∧
        (k₀ : ℝ) < (3 / (2 * η * avgThetaSq L Fset F 0 (k₀ - 1))) *
          Real.log ((L (F 0) - L Fstar) / (cEst * D ^ 3)) + 1) ∧
      (∀ k, 1 ≤ k → k < k₀ →
        L (F k) - L Fstar ≤
          (L (F 0) - L Fstar) *
            Real.exp (-(2 / 3 : ℝ) * η * (k : ℝ) * avgThetaSq L Fset F 0 k)) ∧
      (∀ k, k₀ < k →
        avgThetaSq L Fset F k₀ k ^ 2 * (L (F k) - L Fstar) ≤
          9 * cEst * D ^ 3 / (η ^ 2 * ((k : ℝ) - (k₀ : ℝ)) ^ 2)) ∧
      (∀ k, k₀ < k → 0 < avgThetaSq L Fset F k₀ k →
        L (F k) - L Fstar ≤
          9 * cEst * D ^ 3 /
            (η ^ 2 * avgThetaSq L Fset F k₀ k ^ 2 * ((k : ℝ) - (k₀ : ℝ)) ^ 2)) := by
  let Δ : ℕ → ℝ := fun k ↦ L (F k) - L Fstar
  let Θ : ℕ → ℝ := fun k ↦ weakCosineAngle (TauCeti.hessianOperator L (F k)) Fset (∇ L (F k))
  have hc_pos : 0 < cEst := hL.pos.trans_le hc
  have hAnti := antitone_of_isWeakAICNSeq hL hF hc hη₀ hη₁ hSeq
  have hMono : ∀ k, 0 ≤ Δ k ∧ Δ (k + 1) ≤ Δ k := fun k ↦
    ⟨sub_nonneg.mpr (hMin (Set.mem_univ (F k))), sub_le_sub_right (hAnti (Nat.le_succ k)) (L Fstar)⟩
  refine ⟨hMono, fun k₀ hk₀_le hk₀_min ↦ ?_⟩
  have hLinearPhase :
      ∀ k, 1 ≤ k → k < k₀ →
        Δ k ≤ Δ 0 * Real.exp (-(2 / 3 : ℝ) * η * (k : ℝ) * avgThetaSq L Fset F 0 k) := by
    intro k hk1 hkk₀
    let c' : ℕ → ℝ := fun i ↦ (2 / 3 : ℝ) * η * Θ i ^ 2
    have hlin := lemma_linear_recursion_trunc hk1 (fun i _ ↦ (hMono i).1)
      (fun i _ ↦ by
        have hHi := hL.isStrictlyPositive_hessian (F i)
        have hΘ0 := weakCosineAngle_nonneg hHi hF (∇ L (F i))
        have hΘ1 := weakCosineAngle_le_one hHi Fset (∇ L (F i))
        refine ⟨by positivity, ?_⟩
        nlinarith [sq_nonneg (weakCosineAngle (TauCeti.hessianOperator L (F i)) Fset (∇ L (F i)))])
      (fun i hik ↦ global_linear_step hL hF hc hη₀ hη₁ (hSeq.step i) (hRad.bound i)
        (hk₀_min i (hik.trans hkk₀)).le)
    refine hlin.trans_eq ?_
    have hsum_eq :
        ∑ i ∈ Finset.range k, c' i = (2 / 3 : ℝ) * η * ∑ i ∈ Finset.range k, Θ i ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hsum_eq, avgThetaSq_zero_eq]
    dsimp only [Θ]
    ring_nf
  have hD_pos_of_pos : 0 < k₀ → 0 < D := by
    intro hk₀_pos
    rcases eq_or_lt_of_le hRad.nonneg with hD0 | hD_pos
    · exfalso
      have hnorm0 : hessianNorm (TauCeti.hessianOperator L (F 0)) (F 0 - Fstar) = 0 :=
        le_antisymm (hD0 ▸ hRad.bound 0) (hessianNorm_nonneg _ _)
      have hF0 : F 0 = Fstar :=
        sub_eq_zero.mp ((hessianNorm_eq_zero_iff (hL.isStrictlyPositive_hessian (F 0)) _).mp hnorm0)
      have hΔ0 : Δ 0 = 0 := by dsimp only [Δ]; rw [hF0, sub_self]
      have hlt := hk₀_min 0 hk₀_pos
      rw [← hD0] at hlt
      linarith
    · exact hD_pos
  have hQuotPhase :
      ∀ k, k₀ < k → 0 < avgThetaSq L Fset F k₀ k →
        Δ k ≤
          9 * cEst * D ^ 3 /
            (η ^ 2 * avgThetaSq L Fset F k₀ k ^ 2 * ((k : ℝ) - (k₀ : ℝ)) ^ 2) := by
    intro k hk₀k hθ_pos
    rcases eq_or_lt_of_le hRad.nonneg with hD0 | hD_pos
    · have hnorm_k : hessianNorm (TauCeti.hessianOperator L (F k)) (F k - Fstar) = 0 :=
        le_antisymm (hD0 ▸ hRad.bound k) (hessianNorm_nonneg _ _)
      have hFk : F k = Fstar := sub_eq_zero.mp
        ((hessianNorm_eq_zero_iff (hL.isStrictlyPositive_hessian (F k)) _).mp hnorm_k)
      have hΔk0 : Δ k = 0 := by dsimp only [Δ]; rw [hFk, sub_self]
      rw [hΔk0, ← hD0]
      positivity
    · let t : ℕ := k - k₀
      have ht_pos : 1 ≤ t := by omega
      have ht_cast : (t : ℝ) = (k : ℝ) - (k₀ : ℝ) := Nat.cast_sub hk₀k.le
      have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      let A : ℝ := cEst * D ^ 3
      have hA_pos : 0 < A := mul_pos hc_pos (pow_pos hD_pos 3)
      let γ : ℕ → ℝ := fun j ↦ Δ (k₀ + j)
      let c_seq : ℕ → ℝ := fun j ↦ (2 * η * Θ (k₀ + j) ^ 2) / (3 * Real.sqrt A)
      have hγ0 : ∀ j, 0 ≤ γ j := fun j ↦ (hMono (k₀ + j)).1
      have hc0 : ∀ j, 0 ≤ c_seq j := fun j ↦ by dsimp only [c_seq]; positivity
      have hγ_le_A : ∀ j, γ j ≤ A := fun j ↦
        (sub_le_sub_right (hAnti (Nat.le_add_right k₀ j)) (L Fstar)).trans hk₀_le
      have hrec_γ : ∀ j, γ (j + 1) ≤ γ j - c_seq j * γ j ^ (3 / 2 : ℝ) := fun j ↦ by
        have hstep_j := global_cubic_step hL hF hc hη₀ hη₁ (hSeq.step (k₀ + j))
          (hRad.bound (k₀ + j)) hD_pos (hγ0 j) (hγ_le_A j)
        simpa only [γ, c_seq, Θ, A, Nat.add_assoc] using hstep_j
      have hsum_c :
          ∑ j ∈ Finset.range t, c_seq j =
            (2 * η * (t : ℝ) * avgThetaSq L Fset F k₀ k) / (3 * Real.sqrt A) := by
        have hsum_θ :
            ∑ j ∈ Finset.range t, Θ (k₀ + j) ^ 2 = (t : ℝ) * avgThetaSq L Fset F k₀ k := by
          rw [avgThetaSq_shift L Fset F hk₀k.le]
          dsimp only [t, Θ]
          rw [← mul_assoc, mul_one_div_cancel ht_real_pos.ne', one_mul]
        calc
          ∑ j ∈ Finset.range t, c_seq j
              = (2 * η / (3 * Real.sqrt A)) * ∑ j ∈ Finset.range t, Θ (k₀ + j) ^ 2 := by
            dsimp only [c_seq]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          _ = (2 * η * (t : ℝ) * avgThetaSq L Fset F k₀ k) / (3 * Real.sqrt A) := by
            rw [hsum_θ]; ring
      have hsum_pos : 0 < ∑ j ∈ Finset.range t, c_seq j := by rw [hsum_c]; positivity
      have h32 := lemma_alpha_3div2_recursion hγ0 hc0 hrec_γ ht_pos hsum_pos
      have hγt : γ t ≤ 4 / (((1 / (t : ℝ)) * ∑ j ∈ Finset.range t, c_seq j) ^ 2 * (t : ℝ) ^ 2) :=
        h32.1.trans h32.2
      have hγt_eq : γ t = Δ k := by dsimp only [γ]; rw [Nat.add_sub_of_le hk₀k.le]
      rw [hγt_eq, hsum_c] at hγt
      have hden_eq :
          ((1 / (t : ℝ)) * ((2 * η * (t : ℝ) * avgThetaSq L Fset F k₀ k) / (3 * Real.sqrt A))) ^ 2 *
              (t : ℝ) ^ 2 =
            (4 * η ^ 2 * avgThetaSq L Fset F k₀ k ^ 2 * ((k : ℝ) - (k₀ : ℝ)) ^ 2) / (9 * A) := by
        have hsqrtA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
        rw [← ht_cast]
        have h1 :
            (1 / (t : ℝ)) * ((2 * η * (t : ℝ) * avgThetaSq L Fset F k₀ k) / (3 * Real.sqrt A)) =
              (2 * η * avgThetaSq L Fset F k₀ k) / (3 * Real.sqrt A) := by
          field_simp [ht_real_pos.ne']
        rw [h1, div_pow, mul_pow, show (3 * Real.sqrt A) ^ 2 = 9 * Real.sqrt A ^ 2 by ring, hsqrtA]
        ring
      rw [hden_eq] at hγt
      refine hγt.trans_eq ?_
      dsimp only [A]
      have hden_ne : η ^ 2 * avgThetaSq L Fset F k₀ k ^ 2 * ((k : ℝ) - (k₀ : ℝ)) ^ 2 ≠ 0 := by
        rw [← ht_cast]; positivity
      field_simp [hden_ne, hc_pos.ne', (pow_pos hD_pos 3).ne']
  refine ⟨?_, ?_, hLinearPhase, ?_, hQuotPhase⟩
  · intro hΔ0
    by_contra hk₀_ne
    linarith [hk₀_min 0 (Nat.pos_of_ne_zero hk₀_ne)]
  · intro hk₀_gt1
    have hD_pos : 0 < D := hD_pos_of_pos (zero_lt_one.trans hk₀_gt1)
    have hθ_pos : 0 < avgThetaSq L Fset F 0 (k₀ - 1) := by
      rcases eq_or_lt_of_le (avgThetaSq_nonneg L Fset F 0 (k₀ - 1)) with hθ0 | hθ_pos
      · exfalso
        have hk1_pos : 0 < k₀ - 1 := by omega
        have hden_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1_pos
        rw [avgThetaSq_zero_eq] at hθ0
        have hsum0 : ∑ i ∈ Finset.range (k₀ - 1), Θ i ^ 2 = 0 := by
          rcases mul_eq_zero.mp hθ0.symm with hinv | hsum
          · exact False.elim ((one_div_pos.mpr hden_pos).ne' hinv)
          · exact hsum
        have hΘ0 : Θ 0 = 0 := sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (Θ i)).mp hsum0 0
            (Finset.mem_range.mpr hk1_pos))
        have hconst := iterate_eq_zero_of_weakCosineAngle_zero_zero hL hF hc hSeq hΘ0
        have hΔ_eq : Δ k₀ = Δ 0 := by dsimp only [Δ]; rw [hconst k₀]
        linarith [hk₀_min 0 (zero_lt_one.trans hk₀_gt1)]
      · exact hθ_pos
    refine ⟨hD_pos, hθ_pos, ?_⟩
    have hlin_prev := hLinearPhase (k₀ - 1) (by omega) (by omega)
    have hgt_prev : cEst * D ^ 3 < Δ (k₀ - 1) := hk₀_min (k₀ - 1) (by omega)
    have hA_pos : 0 < cEst * D ^ 3 := mul_pos hc_pos (pow_pos hD_pos 3)
    have hΔ_prev_le_0 : Δ (k₀ - 1) ≤ Δ 0 :=
      sub_le_sub_right (hAnti (Nat.zero_le (k₀ - 1))) (L Fstar)
    have hΔ0_pos : 0 < Δ 0 := hA_pos.trans (hgt_prev.trans_le hΔ_prev_le_0)
    have hexp_gt :
        (cEst * D ^ 3) / Δ 0 <
          Real.exp (-(2 / 3 : ℝ) * η * ((k₀ - 1 : ℕ) : ℝ) * avgThetaSq L Fset F 0 (k₀ - 1)) :=
      (div_lt_iff₀ hΔ0_pos).mpr (by
        have h := hgt_prev.trans_le hlin_prev
        linarith [show Δ 0 * Real.exp (-(2 / 3 : ℝ) * η * ((k₀ - 1 : ℕ) : ℝ) *
            avgThetaSq L Fset F 0 (k₀ - 1)) =
          Real.exp (-(2 / 3 : ℝ) * η * ((k₀ - 1 : ℕ) : ℝ) *
            avgThetaSq L Fset F 0 (k₀ - 1)) * Δ 0 by ring])
    have hlog := Real.log_lt_log (div_pos hA_pos hΔ0_pos) hexp_gt
    rw [Real.log_exp] at hlog
    have hlog_neg :
        Real.log ((cEst * D ^ 3) / Δ 0) = -Real.log (Δ 0 / (cEst * D ^ 3)) := by
      rw [Real.log_div hA_pos.ne' hΔ0_pos.ne', Real.log_div hΔ0_pos.ne' hA_pos.ne']; ring
    rw [hlog_neg, Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one] at hlog
    have hcoeff_pos : 0 < (2 / 3 : ℝ) * η * avgThetaSq L Fset F 0 (k₀ - 1) := by positivity
    have hprod_lt :
        ((k₀ : ℝ) - 1) * ((2 / 3 : ℝ) * η * avgThetaSq L Fset F 0 (k₀ - 1)) <
          Real.log (Δ 0 / (cEst * D ^ 3)) := by
      linarith [show -(2 / 3 : ℝ) * η * ((k₀ : ℝ) - 1) * avgThetaSq L Fset F 0 (k₀ - 1) =
        -((k₀ : ℝ) - 1) * ((2 / 3 : ℝ) * η * avgThetaSq L Fset F 0 (k₀ - 1)) by ring]
    have hdiv_lt := (lt_div_iff₀ hcoeff_pos).mpr hprod_lt
    have hdiv_eq :
        Real.log (Δ 0 / (cEst * D ^ 3)) / ((2 / 3 : ℝ) * η * avgThetaSq L Fset F 0 (k₀ - 1)) =
          (3 / (2 * η * avgThetaSq L Fset F 0 (k₀ - 1))) * Real.log (Δ 0 / (cEst * D ^ 3)) := by
      field_simp [hη₀.ne', hθ_pos.ne']
    linarith
  · intro k hk₀k
    rcases eq_or_lt_of_le (avgThetaSq_nonneg L Fset F k₀ k) with hθ0 | hθ_pos
    · rw [← hθ0, sq, zero_mul, zero_mul]
      have hD0 : 0 ≤ D := hRad.nonneg
      positivity
    · have hq := hQuotPhase k hk₀k hθ_pos
      have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg (avgThetaSq L Fset F k₀ k))
      refine hmul.trans_eq ?_
      have hθ_ne : avgThetaSq L Fset F k₀ k ^ 2 ≠ 0 := pow_ne_zero 2 hθ_pos.ne'
      have hk_sub_ne : ((k : ℝ) - (k₀ : ℝ)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (sub_pos.mpr (Nat.cast_lt.mpr hk₀k)).ne'
      field_simp [hη₀.ne', hθ_ne, hk_sub_ne]

private lemma norm_sub_le_sqrt_two_div_mu_of_stronglyConvex {L : E → ℝ} {cSsc cEst η μ : ℝ}
    {Fset : Set E} {F : ℕ → E} {Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc)
    (hF : IsScalable Fset) (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (hμ₀ : 0 < μ)
    (hμ : ∀ x, (μ / 2) * ‖x - Fstar‖ ^ 2 ≤ L x - L Fstar) (k : ℕ) :
    ‖F k - Fstar‖ ≤ Real.sqrt ((2 / μ) * (L (F 0) - L Fstar)) := by
  have hAnti := antitone_of_isWeakAICNSeq hL hF hc hη₀ hη₁ hSeq
  have hquad := (hμ (F k)).trans (sub_le_sub_right (hAnti (Nat.zero_le k)) (L Fstar))
  have hsq_le : ‖F k - Fstar‖ ^ 2 ≤ (2 / μ) * (L (F 0) - L Fstar) := by
    have hmul := mul_le_mul_of_nonneg_left hquad (div_nonneg zero_le_two hμ₀.le)
    refine (le_of_eq ?_).trans hmul
    field_simp [hμ₀.ne']
  calc
    ‖F k - Fstar‖ = Real.sqrt (‖F k - Fstar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 / μ) * (L (F 0) - L Fstar)) := Real.sqrt_le_sqrt hsq_le

/-- Sufficient condition for `HasBoundedLocalRadius` under `μ`-strong convexity and `S`-smoothness
(`⟪∇²L(x) v, v⟫ ≤ S ‖v‖^2`). -/
theorem hasBoundedLocalRadius_of_smooth {L : E → ℝ} {cSsc cEst η μ S : ℝ} {Fset : Set E}
    {F : ℕ → E} {Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (hμ₀ : 0 < μ)
    (hμ : ∀ x, (μ / 2) * ‖x - Fstar‖ ^ 2 ≤ L x - L Fstar)
    (hS₀ : 0 < S) (hS : ∀ x v, ⟪TauCeti.hessianOperator L x v, v⟫_ℝ ≤ S * ‖v‖ ^ 2) :
    HasBoundedLocalRadius L F Fstar
      (Real.sqrt S * Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))) := by
  let R₀ := Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))
  have hR₀_nonneg : 0 ≤ R₀ := Real.sqrt_nonneg _
  refine ⟨mul_nonneg (Real.sqrt_nonneg S) hR₀_nonneg, fun k ↦ ?_⟩
  let Hk := TauCeti.hessianOperator L (F k)
  let v := F k - Fstar
  have hHk : IsStrictlyPositive Hk := hL.isStrictlyPositive_hessian (F k)
  have hv_le : ‖v‖ ≤ R₀ :=
    norm_sub_le_sqrt_two_div_mu_of_stronglyConvex hL hF hc hη₀ hη₁ hSeq hμ₀ hμ k
  have hsq : hessianNorm Hk v ^ 2 ≤ (Real.sqrt S * R₀) ^ 2 := by
    rw [hessianNorm_sq hHk v, hessianInner_def, real_inner_comm]
    calc
      ⟪Hk v, v⟫_ℝ ≤ S * ‖v‖ ^ 2 := hS (F k) v
      _ ≤ S * R₀ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv_le 2) hS₀.le
      _ = (Real.sqrt S * R₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hS₀.le]
  calc
    hessianNorm Hk v = Real.sqrt (hessianNorm Hk v ^ 2) :=
      (Real.sqrt_sq (hessianNorm_nonneg Hk v)).symm
    _ ≤ Real.sqrt ((Real.sqrt S * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt S * R₀ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg S) hR₀_nonneg)

/-- Sufficient condition for `HasBoundedLocalRadius` under `μ`-strong convexity and `M`-Lipschitz
Hessian operator (`‖∇²L(x) - ∇²L(y)‖ ≤ M ‖x - y‖`). -/
theorem hasBoundedLocalRadius_of_lipschitz_hessian {L : E → ℝ} {cSsc cEst η μ M : ℝ}
    {Fset : Set E} {F : ℕ → E} {Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc)
    (hF : IsScalable Fset) (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (hμ₀ : 0 < μ)
    (hμ : ∀ x, (μ / 2) * ‖x - Fstar‖ ^ 2 ≤ L x - L Fstar)
    (hM₀ : 0 ≤ M)
    (hM : ∀ x y, ‖TauCeti.hessianOperator L x - TauCeti.hessianOperator L y‖ ≤ M * ‖x - y‖) :
    HasBoundedLocalRadius L F Fstar
      (Real.sqrt (‖TauCeti.hessianOperator L Fstar‖ +
          M * Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))) *
        Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))) := by
  let R₀ := Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))
  let C := ‖TauCeti.hessianOperator L Fstar‖ + M * R₀
  have hR₀_nonneg : 0 ≤ R₀ := Real.sqrt_nonneg _
  have hC_nonneg : 0 ≤ C := add_nonneg (norm_nonneg _) (mul_nonneg hM₀ hR₀_nonneg)
  refine ⟨mul_nonneg (Real.sqrt_nonneg C) hR₀_nonneg, fun k ↦ ?_⟩
  let Hk := TauCeti.hessianOperator L (F k)
  let Hstar := TauCeti.hessianOperator L Fstar
  let v := F k - Fstar
  have hHk : IsStrictlyPositive Hk := hL.isStrictlyPositive_hessian (F k)
  have hv_le : ‖F k - Fstar‖ ≤ R₀ :=
    norm_sub_le_sqrt_two_div_mu_of_stronglyConvex hL hF hc hη₀ hη₁ hSeq hμ₀ hμ k
  have hOp_le : ‖Hk‖ ≤ C := by
    have htri := norm_add_le Hstar (Hk - Hstar)
    have hsum : Hstar + (Hk - Hstar) = Hk := add_sub_cancel Hstar Hk
    rw [hsum] at htri
    linarith [htri, hM (F k) Fstar, mul_le_mul_of_nonneg_left hv_le hM₀]
  have hsq : hessianNorm Hk v ^ 2 ≤ (Real.sqrt C * R₀) ^ 2 := by
    rw [hessianNorm_sq hHk v, hessianInner_def, real_inner_comm]
    calc
      ⟪Hk v, v⟫_ℝ ≤ ‖Hk v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (‖Hk‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (Hk.le_opNorm v) (norm_nonneg v)
      _ = ‖Hk‖ * ‖v‖ ^ 2 := by ring
      _ ≤ C * R₀ ^ 2 :=
        mul_le_mul hOp_le (pow_le_pow_left₀ (norm_nonneg v) hv_le 2) (sq_nonneg _) hC_nonneg
      _ = (Real.sqrt C * R₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC_nonneg]
  calc
    hessianNorm Hk v = Real.sqrt (hessianNorm Hk v ^ 2) :=
      (Real.sqrt_sq (hessianNorm_nonneg Hk v)).symm
    _ ≤ Real.sqrt ((Real.sqrt C * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * R₀ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) hR₀_nonneg)

/-- Combined sufficient conditions for `HasBoundedLocalRadius` under `μ`-strong convexity when
`L` is either `S`-smooth or has `M`-Lipschitz Hessian operator. -/
theorem remark_sufficient_condition_for_bounded_local_radius {L : E → ℝ} {cSsc cEst η μ : ℝ}
    {Fset : Set E} {F : ℕ → E} {Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc)
    (hF : IsScalable Fset) (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (hμ₀ : 0 < μ)
    (hμ : ∀ x, (μ / 2) * ‖x - Fstar‖ ^ 2 ≤ L x - L Fstar) :
    (∀ {S : ℝ}, 0 < S →
      (∀ x v, ⟪TauCeti.hessianOperator L x v, v⟫_ℝ ≤ S * ‖v‖ ^ 2) →
      HasBoundedLocalRadius L F Fstar
        (Real.sqrt S * Real.sqrt ((2 / μ) * (L (F 0) - L Fstar)))) ∧
    (∀ {M : ℝ}, 0 ≤ M →
      (∀ x y, ‖TauCeti.hessianOperator L x - TauCeti.hessianOperator L y‖ ≤ M * ‖x - y‖) →
      HasBoundedLocalRadius L F Fstar
        (Real.sqrt (‖TauCeti.hessianOperator L Fstar‖ +
            M * Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))) *
          Real.sqrt ((2 / μ) * (L (F 0) - L Fstar)))) :=
  ⟨fun hS₀ hS ↦ hasBoundedLocalRadius_of_smooth hL hF hc hη₀ hη₁ hSeq hμ₀ hμ hS₀ hS,
   fun hM₀ hM ↦ hasBoundedLocalRadius_of_lipschitz_hessian hL hF hc hη₀ hη₁ hSeq hμ₀ hμ hM₀ hM⟩

end GlobalConvergence

section LocalAndHessianDominatedLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma linear_term_dual_norm_le {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (g f_wN : E) (hf_wN : f_wN ∈ Fset)
    (hmin_Q : IsMinOn (quadraticModel H g) Fset f_wN) {η α : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    hessianDualNorm H (g + H ((η * α) • f_wN)) ≤
      hessianDualNorm H g *
        (1 - weakCosineAngle H Fset g ^ 2 * η * α / 2) := by
  let δ := maxDirectionalImprovement H Fset g
  let Θ := weakCosineAngle H Fset g
  let u := η * α
  have hu₀ : 0 < u := mul_pos hη₀ hα₀
  have hu₁ : u ≤ 1 := mul_le_one_of_nonneg hη₀.le hη₁ hα₁
  have hΘ₀ : 0 ≤ Θ := weakCosineAngle_nonneg hH hF g
  have hΘ₁ : Θ ≤ 1 := weakCosineAngle_le_one hH Fset g
  have hnorm_fwN : hessianNorm H f_wN = δ :=
    hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g hf_wN hmin_Q
  have hinner_N_wN : hessianInner H (exactNewtonStep H g) f_wN = δ ^ 2 := by
    rw [hessianInner_exactNewtonStep_eq_of_isMinOn_quadraticModel hH hF g hf_wN hmin_Q, hnorm_fwN]
  have hnorm_N : hessianNorm H (exactNewtonStep H g) = hessianDualNorm H g :=
    hessianNorm_exactNewtonStep hH g
  have hδ_eq : δ = Θ * hessianDualNorm H g := (weakCosineAngle_mul_hessianDualNorm hH Fset g).symm
  have hv_eq : g + H (u • f_wN) = H (u • f_wN - exactNewtonStep H g) := by
    rw [map_sub, H_exactNewtonStep hH g, sub_neg_eq_add, add_comm]
  have hdual_eq : hessianDualNorm H (g + H (u • f_wN)) =
      hessianNorm H (u • f_wN - exactNewtonStep H g) := by
    rw [hv_eq, hessianDualNorm_apply_H hH]
  have hsq_eq :
      hessianDualNorm H (g + H (u • f_wN)) ^ 2 =
        hessianDualNorm H g ^ 2 * (1 - Θ ^ 2 * u * (2 - u)) := by
    rw [hdual_eq, hessianNorm_sq hH, hessianInner_sub_left, hessianInner_sub_right,
      hessianInner_sub_right, hessianInner_smul_left, hessianInner_smul_right,
      hessianInner_smul_right, hessianInner_smul_left,
      hessianInner_symm hH f_wN (exactNewtonStep H g), hinner_N_wN,
      ← hessianNorm_sq hH f_wN, hnorm_fwN, ← hessianNorm_sq hH (exactNewtonStep H g), hnorm_N,
      hδ_eq]
    ring
  have hfac_le : 1 - Θ ^ 2 * u * (2 - u) ≤ (1 - Θ ^ 2 * u / 2) ^ 2 := by
    have hdiff :
        (1 - Θ ^ 2 * u / 2) ^ 2 - (1 - Θ ^ 2 * u * (2 - u)) =
          Θ ^ 2 * u * (1 - u) + (Θ ^ 2 * u) ^ 2 / 4 := by ring
    have hnonneg : 0 ≤ Θ ^ 2 * u * (1 - u) + (Θ ^ 2 * u) ^ 2 / 4 := by
      have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu₁
      positivity
    linarith
  have hrhs_fac : 0 ≤ 1 - Θ ^ 2 * u / 2 := by
    have hΘ2 : Θ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsq_le :
      hessianDualNorm H (g + H (u • f_wN)) ^ 2 ≤
        (hessianDualNorm H g * (1 - Θ ^ 2 * u / 2)) ^ 2 := by
    rw [hsq_eq, mul_pow]
    exact mul_le_mul_of_nonneg_left hfac_le (sq_nonneg _)
  calc
    hessianDualNorm H (g + H (u • f_wN))
        = Real.sqrt (hessianDualNorm H (g + H (u • f_wN)) ^ 2) :=
      (Real.sqrt_sq (hessianDualNorm_nonneg _ _)).symm
    _ ≤ Real.sqrt ((hessianDualNorm H g * (1 - Θ ^ 2 * u / 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = hessianDualNorm H g * (1 - Θ ^ 2 * u / 2) :=
      Real.sqrt_sq (mul_nonneg (hessianDualNorm_nonneg _ _) hrhs_fac)
    _ = hessianDualNorm H g * (1 - weakCosineAngle H Fset g ^ 2 * η * α / 2) := by
      dsimp only [Θ, u]; ring

private lemma integral_hessian_error_dual_norm_le {L : E → ℝ} {cSsc cEst : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hc : cSsc ≤ cEst) (Ft u : E) :
    hessianDualNorm (TauCeti.hessianOperator L Ft)
        (∫ s in (0 : ℝ)..1,
          (TauCeti.hessianOperator L (Ft + s • u) - TauCeti.hessianOperator L Ft) u) ≤
      (1 / 2 : ℝ) * cEst * hessianNorm (TauCeti.hessianOperator L Ft) u ^ 2 := by
  let Ht := TauCeti.hessianOperator L Ft
  have hHt : IsStrictlyPositive Ht := hL.isStrictlyPositive_hessian Ft
  have hc_nonneg : 0 ≤ cEst := hL.pos.le.trans hc
  have hcont_diff :
      Continuous fun s : ℝ ↦ (TauCeti.hessianOperator L (Ft + s • u) - Ht) u :=
    (ContinuousLinearMap.apply ℝ E u).continuous.comp
      ((hL.continuous_hessianOperator.comp (by fun_prop)).sub continuous_const)
  have hint_diff :
      IntervalIntegrable
        (fun s : ℝ ↦ (TauCeti.hessianOperator L (Ft + s • u) - Ht) u)
        MeasureTheory.volume 0 1 :=
    hcont_diff.intervalIntegrable 0 1
  have hint_rhs :
      IntervalIntegrable (fun s : ℝ ↦ (cEst * hessianNorm Ht u ^ 2) * s)
        MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hbound :
      ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖invSqrtOp Ht ((TauCeti.hessianOperator L (Ft + s • u) - Ht) u)‖ ≤
          (cEst * hessianNorm Ht u ^ 2) * s := by
    intro s hs
    rw [← hessianDualNorm_eq_norm_invSqrtOp hHt]
    have h1 := hessianDualNorm_apply_le_affOpNorm hHt
      (TauCeti.hessianOperator L (Ft + s • u) - Ht) u
    have h2 :
        affOpNorm Ht (TauCeti.hessianOperator L (Ft + s • u) - Ht) ≤
          cSsc * (s * hessianNorm Ht u) := by
      have h := hL.affOpNorm_hessian_sub_le Ft (s • u)
      rwa [hessianNorm_smul Ht s u, abs_of_pos hs.1] at h
    have h3 :
        cSsc * (s * hessianNorm Ht u) ≤ cEst * (s * hessianNorm Ht u) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hs.1.le (hessianNorm_nonneg Ht u))
    calc
      hessianDualNorm Ht ((TauCeti.hessianOperator L (Ft + s • u) - Ht) u)
          ≤ affOpNorm Ht (TauCeti.hessianOperator L (Ft + s • u) - Ht) * hessianNorm Ht u := h1
      _ ≤ (cEst * (s * hessianNorm Ht u)) * hessianNorm Ht u :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (hessianNorm_nonneg Ht u)
      _ = (cEst * hessianNorm Ht u ^ 2) * s := by ring
  calc
    hessianDualNorm Ht
        (∫ s in (0 : ℝ)..1, (TauCeti.hessianOperator L (Ft + s • u) - Ht) u)
        = ‖invSqrtOp Ht
            (∫ s in (0 : ℝ)..1, (TauCeti.hessianOperator L (Ft + s • u) - Ht) u)‖ :=
      hessianDualNorm_eq_norm_invSqrtOp hHt _
    _ = ‖∫ s in (0 : ℝ)..1,
          invSqrtOp Ht ((TauCeti.hessianOperator L (Ft + s • u) - Ht) u)‖ := by
      rw [← (invSqrtOp Ht).intervalIntegral_comp_comm hint_diff]
    _ ≤ ∫ s in (0 : ℝ)..1, (cEst * hessianNorm Ht u ^ 2) * s :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall hbound) hint_rhs
    _ = (cEst * hessianNorm Ht u ^ 2) * ∫ s in (0 : ℝ)..1, s :=
      intervalIntegral.integral_const_mul _ _
    _ = (1 / 2 : ℝ) * cEst * hessianNorm Ht u ^ 2 := by
      rw [integral_id]; norm_num; ring

/-- **One-step local dual-gradient contraction**: if `‖g_t‖_{H_t}^* ≤ Θ_t / (6 C_{est})`, then
`‖g_{t+1}‖_{H_{t+1}}^* ≤ (1 - (1 / 4) η α_t Θ_t^2) ‖g_t‖_{H_t}^*`. -/
theorem thm_local_linear_step {L : E → ℝ} {cSsc cEst η : ℝ} {Fset : Set E} {F : ℕ → E}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (t : ℕ)
    (hloc :
      hessianDualNorm (TauCeti.hessianOperator L (F t)) (∇ L (F t)) ≤
        weakCosineAngle (TauCeti.hessianOperator L (F t)) Fset (∇ L (F t)) / (6 * cEst)) :
    hessianDualNorm (TauCeti.hessianOperator L (F (t + 1))) (∇ L (F (t + 1))) ≤
      (1 -
        (1 / 4 : ℝ) * η *
          weakAICNAlpha cEst
            (maxDirectionalImprovement (TauCeti.hessianOperator L (F t)) Fset (∇ L (F t))) *
          weakCosineAngle (TauCeti.hessianOperator L (F t)) Fset (∇ L (F t)) ^ 2) *
        hessianDualNorm (TauCeti.hessianOperator L (F t)) (∇ L (F t)) := by
  let Ft := F t
  let Fnext := F (t + 1)
  let Ht := TauCeti.hessianOperator L Ft
  let Hnext := TauCeti.hessianOperator L Fnext
  let gt := ∇ L Ft
  let gnext := ∇ L Fnext
  let Θt := weakCosineAngle Ht Fset gt
  let δt := maxDirectionalImprovement Ht Fset gt
  let αt := weakAICNAlpha cEst δt
  let ρt := (1 / 4 : ℝ) * η * αt * Θt ^ 2
  have hHt : IsStrictlyPositive Ht := hL.isStrictlyPositive_hessian Ft
  have hc_pos : 0 < cEst := hL.pos.trans_le hc
  have hδ₀ : 0 ≤ δt := maxDirectionalImprovement_nonneg hHt hF gt
  have hα₀ : 0 < αt := weakAICNAlpha_pos hc_pos.le hδ₀
  have hα₁ : αt ≤ 1 := weakAICNAlpha_le_one hc_pos.le hδ₀
  have hΘ₀ : 0 ≤ Θt := weakCosineAngle_nonneg hHt hF gt
  have hΘ₁ : Θt ≤ 1 := weakCosineAngle_le_one hHt Fset gt
  rcases eq_or_lt_of_le hΘ₀ with hΘ_zero | hΘ_pos
  · have hdual_le0 : hessianDualNorm Ht gt ≤ 0 := by
      have h := hloc
      change hessianDualNorm Ht gt ≤ Θt / (6 * cEst) at h
      rw [← hΘ_zero, zero_div] at h
      exact h
    have hdual0 : hessianDualNorm Ht gt = 0 :=
      le_antisymm hdual_le0 (hessianDualNorm_nonneg Ht gt)
    have hgt0 : gt = 0 := (hessianDualNorm_eq_zero_iff hHt gt).mp hdual0
    have hstep_eq : Fnext = Ft :=
      step_eq_self_of_weakCosineAngle_eq_zero hL hF hc (hSeq.step t) hΘ_zero.symm
    have hgnext0 : gnext = 0 := by
      dsimp only [gnext]; rw [hstep_eq]; exact hgt0
    change hessianDualNorm Hnext gnext ≤ (1 - ρt) * hessianDualNorm Ht gt
    rw [hgnext0, hessianDualNorm_zero, hdual0, mul_zero]
  · obtain ⟨f_wAICN, hf_wAICN, hmin_M, hFnext_eq⟩ :=
      (isWeakAICNStep_def L Fset cEst η Ft Fnext).mp (hSeq.step t)
    obtain ⟨f_wN, hf_wN, hmin_Q, hf_eq⟩ :=
      (isMinOn_cubicModel_iff_exists_isMinOn_quadraticModel hHt hF gt hc_pos.le f_wAICN).mp
        ⟨hf_wAICN, hmin_M⟩
    let u := (η * αt) • f_wN
    have hFnext_u : Fnext = Ft + u := by
      rw [hFnext_eq, hf_eq, smul_smul]
    have hnorm_fwN : hessianNorm Ht f_wN = δt :=
      hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hHt hF gt hf_wN hmin_Q
    have hnorm_u : hessianNorm Ht u = η * αt * δt := by
      dsimp only [u]
      rw [hessianNorm_smul, abs_of_nonneg (mul_nonneg hη₀.le hα₀.le), hnorm_fwN]
    have hδ_eq : δt = Θt * hessianDualNorm Ht gt :=
      (weakCosineAngle_mul_hessianDualNorm hHt Fset gt).symm
    have hδ_le_Θ2 : δt ≤ Θt ^ 2 / (6 * cEst) := by
      rw [hδ_eq]
      calc
        Θt * hessianDualNorm Ht gt ≤ Θt * (Θt / (6 * cEst)) :=
          mul_le_mul_of_nonneg_left hloc hΘ₀
        _ = Θt ^ 2 / (6 * cEst) := by ring
    have hcδ_le : cEst * δt ≤ Θt ^ 2 / 6 := by
      have hmul := mul_le_mul_of_nonneg_left hδ_le_Θ2 hc_pos.le
      refine hmul.trans_eq ?_
      field_simp [hc_pos.ne']
    have hΘ2_le1 : Θt ^ 2 ≤ 1 := by nlinarith
    have hηα_le1 : η * αt ≤ 1 := mul_le_one_of_nonneg hη₀.le hη₁ hα₁
    have hEst_r_le : cEst * (η * αt * δt) ≤ 1 / 6 := by
      have h1 : cEst * δt ≤ 1 / 6 := by linarith
      calc
        cEst * (η * αt * δt) = (η * αt) * (cEst * δt) := by ring
        _ ≤ 1 * (1 / 6 : ℝ) := mul_le_mul hηα_le1 h1 (by positivity) zero_le_one
        _ = 1 / 6 := one_mul _
    have hEst_r_lt : cEst * (η * αt * δt) < 1 := hEst_r_le.trans_lt (by norm_num)
    have hSsc_r_le : cSsc * hessianNorm Ht u ≤ cEst * (η * αt * δt) := by
      rw [hnorm_u]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hSsc_r_lt : cSsc * hessianNorm Ht u < 1 := hSsc_r_le.trans_lt hEst_r_lt
    let v_lin := gt + Ht u
    let e_t := ∫ s in (0 : ℝ)..1, (TauCeti.hessianOperator L (Ft + s • u) - Ht) u
    have hgnext_decomp : gnext = v_lin + e_t := by
      have hgrad_inc := grad_sub_eq_integral_hessian hL Ft u
      have hcont1 : Continuous fun s : ℝ ↦ TauCeti.hessianOperator L (Ft + s • u) u :=
        (ContinuousLinearMap.apply ℝ E u).continuous.comp
          (hL.continuous_hessianOperator.comp (by fun_prop))
      have hint1 :
          IntervalIntegrable (fun s : ℝ ↦ TauCeti.hessianOperator L (Ft + s • u) u)
            MeasureTheory.volume 0 1 := hcont1.intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun _ : ℝ ↦ Ht u) MeasureTheory.volume 0 1 :=
        intervalIntegrable_const
      have hsub_int :
          e_t = (∫ s in (0 : ℝ)..1, TauCeti.hessianOperator L (Ft + s • u) u) - Ht u := by
        have hcongr :
            e_t =
              ∫ s in (0 : ℝ)..1,
                (TauCeti.hessianOperator L (Ft + s • u) u - Ht u) :=
          intervalIntegral.integral_congr fun s _ ↦ rfl
        rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const]
        simp
      have hgrad_eq :
          ∇ L (Ft + u) =
            gt + ∫ s in (0 : ℝ)..1, TauCeti.hessianOperator L (Ft + s • u) u := by
        dsimp only [gt]; rw [← hgrad_inc]; abel
      dsimp only [gnext, v_lin]
      rw [hFnext_u, hsub_int, hgrad_eq]
      abel
    have hv_lin_le :
        hessianDualNorm Ht v_lin ≤
          hessianDualNorm Ht gt * (1 - Θt ^ 2 * η * αt / 2) :=
      linear_term_dual_norm_le hHt hF gt f_wN hf_wN hmin_Q hη₀ hη₁ hα₀ hα₁
    have he_le :
        hessianDualNorm Ht e_t ≤
          hessianDualNorm Ht gt * ((1 / 2 : ℝ) * cEst * δt * Θt * η ^ 2 * αt ^ 2) := by
      have h1 := integral_hessian_error_dual_norm_le hL hc Ft u
      change hessianDualNorm Ht e_t ≤ (1 / 2 : ℝ) * cEst * hessianNorm Ht u ^ 2 at h1
      refine h1.trans_eq ?_
      rw [hnorm_u, hδ_eq]
      ring
    have hmetric :
        hessianDualNorm Hnext gnext ≤
          (1 - cEst * (η * αt * δt))⁻¹ * hessianDualNorm Ht (v_lin + e_t) := by
      have h1 :
          hessianDualNorm (TauCeti.hessianOperator L (Ft + u)) (v_lin + e_t) ≤
            (1 - cSsc * hessianNorm (TauCeti.hessianOperator L Ft) u)⁻¹ *
              hessianDualNorm (TauCeti.hessianOperator L Ft) (v_lin + e_t) :=
        hessianDualNorm_le_of_ssc hL Ft u hSsc_r_lt (v_lin + e_t)
      have hinv_le : (1 - cSsc * hessianNorm Ht u)⁻¹ ≤ (1 - cEst * (η * αt * δt))⁻¹ :=
        inv_anti₀ (sub_pos.mpr hEst_r_lt) (sub_le_sub_left hSsc_r_le 1)
      have h1' :
          hessianDualNorm Hnext gnext ≤
            (1 - cSsc * hessianNorm Ht u)⁻¹ * hessianDualNorm Ht (v_lin + e_t) := by
        dsimp only [Hnext, Ht]; rw [hFnext_u, hgnext_decomp]; exact h1
      exact h1'.trans (mul_le_mul_of_nonneg_right hinv_le (hessianDualNorm_nonneg _ _))
    have htri :
        hessianDualNorm Ht (v_lin + e_t) ≤
          hessianDualNorm Ht gt *
            (1 - Θt ^ 2 * η * αt / 2 + (1 / 2 : ℝ) * cEst * δt * Θt * η ^ 2 * αt ^ 2) := by
      calc
        hessianDualNorm Ht (v_lin + e_t)
            ≤ hessianDualNorm Ht v_lin + hessianDualNorm Ht e_t :=
          hessianDualNorm_add_le hHt v_lin e_t
        _ ≤ hessianDualNorm Ht gt * (1 - Θt ^ 2 * η * αt / 2) +
              hessianDualNorm Ht gt * ((1 / 2 : ℝ) * cEst * δt * Θt * η ^ 2 * αt ^ 2) :=
          add_le_add hv_lin_le he_le
        _ = hessianDualNorm Ht gt *
              (1 - Θt ^ 2 * η * αt / 2 + (1 / 2 : ℝ) * cEst * δt * Θt * η ^ 2 * αt ^ 2) := by
          ring
    let num : ℝ := 1 - Θt ^ 2 * η * αt / 2 + (1 / 2 : ℝ) * cEst * δt * Θt * η ^ 2 * αt ^ 2
    let den : ℝ := 1 - cEst * (η * αt * δt)
    have hden_pos : 0 < den := sub_pos.mpr hEst_r_lt
    have hden_le1 : den ≤ 1 := by
      dsimp only [den]
      have hnonneg : 0 ≤ cEst * (η * αt * δt) := by positivity
      linarith
    have hdiff_ge : ρt ≤ den - num := by
      have hfac_le : 1 + η * αt * Θt / 2 ≤ 3 / 2 := by
        have hprod_le : η * αt * Θt ≤ 1 :=
          mul_le_one_of_nonneg (mul_nonneg hη₀.le hα₀.le) hηα_le1 hΘ₁
        linarith
      have hcδ_prod : cEst * δt * (1 + η * αt * Θt / 2) ≤ (3 / 2 : ℝ) * (cEst * δt) := by
        linarith [mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hc_pos.le hδ₀)]
      have hcδ_bound : (3 / 2 : ℝ) * (cEst * δt) ≤ Θt ^ 2 / 4 := by linarith
      have hbrack :
          Θt ^ 2 / 4 ≤ Θt ^ 2 / 2 - cEst * δt * (1 + η * αt * Θt / 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hbrack (mul_nonneg hη₀.le hα₀.le)
      have hid1 : ρt = η * αt * (Θt ^ 2 / 4) := by dsimp only [ρt]; ring
      have hid2 :
          den - num = η * αt * (Θt ^ 2 / 2 - cEst * δt * (1 + η * αt * Θt / 2)) := by
        dsimp only [den, num]; ring
      rw [hid1, hid2]
      exact hmul
    have hρ_nonneg : 0 ≤ ρt := by dsimp only [ρt]; positivity
    have hnum_le : num ≤ (1 - ρt) * den := by
      have hρ_den : ρt * den ≤ ρt * 1 := mul_le_mul_of_nonneg_left hden_le1 hρ_nonneg
      linarith
    have hfrac_le : num / den ≤ 1 - ρt := (div_le_iff₀ hden_pos).mpr hnum_le
    calc
      hessianDualNorm Hnext gnext
          ≤ (1 - cEst * (η * αt * δt))⁻¹ * hessianDualNorm Ht (v_lin + e_t) := hmetric
      _ ≤ den⁻¹ * (hessianDualNorm Ht gt * num) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hden_pos.le)
      _ = hessianDualNorm Ht gt * (num / den) := by ring
      _ ≤ hessianDualNorm Ht gt * (1 - ρt) :=
        mul_le_mul_of_nonneg_left hfrac_le (hessianDualNorm_nonneg Ht gt)
      _ = (1 - ρt) * hessianDualNorm Ht gt := by ring

private lemma convex_sub_le_inner_grad {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (x y : E) :
    L x - L y ≤ ⟪∇ L x, x - y⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ L (x + t • (y - x))
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcomb : x + (a * s + b * t) • (y - x) =
        a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
      calc
        x + (a * s + b * t) • (y - x)
            = (a + b) • x + (a * s + b * t) • (y - x) := by rw [hab, one_smul]
        _ = a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
            rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
    dsimp only [φ]
    rw [hcomb]
    exact hL.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa only [id_eq, zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hφ_deriv : HasDerivAt φ ⟪∇ L x, y - x⟫_ℝ 0 := by
    have hL_fderiv : HasFDerivAt L (InnerProductSpace.toDual ℝ E (∇ L x))
        (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using
        hasGradientAt_iff_hasFDerivAt.mp (hL.hasGradientAt x)
    have h1 := hL_fderiv.comp_hasDerivAt 0 hγ
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h1
  have hslope := hφ_conv.deriv_le_slope (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_lt_one
    hφ_deriv.differentiableAt
  rw [hφ_deriv.deriv, slope_def_field] at hslope
  simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
  have hneg : -⟪∇ L x, y - x⟫_ℝ = ⟪∇ L x, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- **Local linear convergence rate for weak-AICN**: if
`‖g_t‖_{H_t}^* ≤ Θ_t / (6 C_{est})` for all `t < k` (`k ≥ 1`), then
`L(F_k) - L(F^*) ≤ ‖g_k‖_{H_k}^* D ≤ ‖g_0‖_{H_0}^* D exp(-k * ((1 / k) ∑_{t < k} ρ_t))`,
where `ρ_t = (1 / 4) η α_t Θ_t^2`. -/
theorem thm_local_linear {L : E → ℝ} {cSsc cEst η D : ℝ} {Fset : Set E} {F : ℕ → E}
    {Fstar : E} (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F)
    (hRad : HasBoundedLocalRadius L F Fstar D) {k : ℕ} (hk : 1 ≤ k)
    (hloc :
      ∀ t < k,
        hessianDualNorm (TauCeti.hessianOperator L (F t)) (∇ L (F t)) ≤
          weakCosineAngle (TauCeti.hessianOperator L (F t)) Fset (∇ L (F t)) / (6 * cEst)) :
    L (F k) - L Fstar ≤
      hessianDualNorm (TauCeti.hessianOperator L (F k)) (∇ L (F k)) * D ∧
    hessianDualNorm (TauCeti.hessianOperator L (F k)) (∇ L (F k)) * D ≤
      hessianDualNorm (TauCeti.hessianOperator L (F 0)) (∇ L (F 0)) * D *
        Real.exp
          (-(k : ℝ) *
            ((1 / (k : ℝ)) *
              ∑ t ∈ Finset.range k,
                (1 / 4 : ℝ) * η *
                  weakAICNAlpha cEst
                    (maxDirectionalImprovement (TauCeti.hessianOperator L (F t)) Fset
                      (∇ L (F t))) *
                  weakCosineAngle (TauCeti.hessianOperator L (F t)) Fset (∇ L (F t)) ^ 2)) := by
  let H : ℕ → (E →L[ℝ] E) := fun t ↦ TauCeti.hessianOperator L (F t)
  let g : ℕ → E := fun t ↦ ∇ L (F t)
  let Θ : ℕ → ℝ := fun t ↦ weakCosineAngle (H t) Fset (g t)
  let δ : ℕ → ℝ := fun t ↦ maxDirectionalImprovement (H t) Fset (g t)
  let α : ℕ → ℝ := fun t ↦ weakAICNAlpha cEst (δ t)
  let ρ : ℕ → ℝ := fun t ↦ (1 / 4 : ℝ) * η * α t * Θ t ^ 2
  have hc_pos : 0 < cEst := hL.pos.trans_le hc
  have hpart1 : L (F k) - L Fstar ≤ hessianDualNorm (H k) (g k) * D := by
    have hconv := convex_sub_le_inner_grad hL (F k) Fstar
    have hcs := abs_inner_le_hessianDualNorm_mul_hessianNorm (hL.isStrictlyPositive_hessian (F k))
      (g k) (F k - Fstar)
    have hinner :
        ⟪g k, F k - Fstar⟫_ℝ ≤ hessianDualNorm (H k) (g k) * hessianNorm (H k) (F k - Fstar) :=
      (le_abs_self _).trans hcs
    have hrad := mul_le_mul_of_nonneg_left (hRad.bound k) (hessianDualNorm_nonneg (H k) (g k))
    exact hconv.trans (hinner.trans hrad)
  refine ⟨hpart1, ?_⟩
  have hlin := lemma_linear_recursion_trunc (Δ := fun t ↦ hessianDualNorm (H t) (g t)) (c := ρ) hk
    (fun t _ ↦ hessianDualNorm_nonneg _ _)
    (fun t _ ↦ by
      have hHt := hL.isStrictlyPositive_hessian (F t)
      have hδ₀ := maxDirectionalImprovement_nonneg hHt hF (g t)
      have hα₀ := weakAICNAlpha_pos hc_pos.le hδ₀
      have hα₁ := weakAICNAlpha_le_one hc_pos.le hδ₀
      have hΘ₀ := weakCosineAngle_nonneg hHt hF (g t)
      have hΘ₁ := weakCosineAngle_le_one hHt Fset (g t)
      refine ⟨by dsimp only [ρ]; positivity, ?_⟩
      dsimp only [ρ]
      have hηα : η * α t ≤ 1 := mul_le_one_of_nonneg hη₀.le hη₁ hα₁
      have hΘ2 : Θ t ^ 2 ≤ 1 := by nlinarith
      nlinarith)
    (fun t htk ↦ thm_local_linear_step hL hF hc hη₀ hη₁ hSeq t (hloc t htk))
  have hmul_D := mul_le_mul_of_nonneg_right hlin hRad.nonneg
  refine hmul_D.trans_eq ?_
  dsimp only [ρ, α, δ, Θ, H, g]
  ring

/-- **Global linear convergence rate for Hessian-dominated losses**: if `L` is semi-strongly
self-concordant and Hessian-dominated along the weak-AICN sequence `F` with constant `c > 0`,
then for any learning rate `η ∈ (0, 1]` and `C_{est} ≥ C_{ssc}`,
`L(F_{k+1}) - L_* ≤ (1 - ρ_k) (L(F_k) - L_*)`, where `ρ_k = c η Θ_k^2 (1 - η / 2) α_k`. -/
theorem thm_hessDominatedLinear {L : E → ℝ} {cSsc cEst η c : ℝ} {Fset : Set E} {F : ℕ → E}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hF : IsScalable Fset)
    (hc : cSsc ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (hDom : HasHessianDominance L F c) (k : ℕ) :
    L (F (k + 1)) - sInf (Set.range L) ≤
      (1 -
        c * η * weakCosineAngle (TauCeti.hessianOperator L (F k)) Fset (∇ L (F k)) ^ 2 *
          (1 - η / 2) *
          weakAICNAlpha cEst
            (maxDirectionalImprovement (TauCeti.hessianOperator L (F k)) Fset (∇ L (F k)))) *
        (L (F k) - sInf (Set.range L)) := by
  let Fk := F k
  let Fnext := F (k + 1)
  let Hk := TauCeti.hessianOperator L Fk
  let gk := ∇ L Fk
  let Θk := weakCosineAngle Hk Fset gk
  let δk := maxDirectionalImprovement Hk Fset gk
  let αk := weakAICNAlpha cEst δk
  let ρk := c * η * Θk ^ 2 * (1 - η / 2) * αk
  let Lstar := sInf (Set.range L)
  have hHk : IsStrictlyPositive Hk := hL.isStrictlyPositive_hessian Fk
  have hc_pos : 0 < cEst := hL.pos.trans_le hc
  have hδ₀ : 0 ≤ δk := maxDirectionalImprovement_nonneg hHk hF gk
  have hα₀ : 0 < αk := weakAICNAlpha_pos hc_pos.le hδ₀
  have hα₁ : αk ≤ 1 := weakAICNAlpha_le_one hc_pos.le hδ₀
  obtain ⟨f, hf, hmin_M, hFnext_eq⟩ :=
    (isWeakAICNStep_def L Fset cEst η Fk Fnext).mp (hSeq.step k)
  obtain ⟨f_wN, hf_wN, hmin_Q, hf_eq⟩ :=
    (isMinOn_cubicModel_iff_exists_isMinOn_quadraticModel hHk hF gk hc_pos.le f).mp ⟨hf, hmin_M⟩
  let u := (η * αk) • f_wN
  have hFnext_u : Fnext = Fk + u := by rw [hFnext_eq, hf_eq, smul_smul]
  have hnorm_fwN : hessianNorm Hk f_wN = δk :=
    hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hHk hF gk hf_wN hmin_Q
  have hinner_fwN : ⟪f_wN, gk⟫_ℝ = -δk ^ 2 := by
    have h := neg_inner_eq_hessianNorm_sq_of_isMinOn_quadraticModel hHk hF gk hf_wN hmin_Q
    rw [hnorm_fwN] at h
    linarith
  have hquad_fwN : hessianInner Hk f_wN f_wN = δk ^ 2 := by
    rw [← hessianNorm_sq hHk f_wN, hnorm_fwN]
  have hcubic_eval :
      cubicModel Hk gk cEst u =
        -(η * αk * δk ^ 2 * (1 - (1 / 2 : ℝ) * η * αk - η ^ 2 * ((1 - αk) / 3))) := by
    dsimp only [u]
    rw [cubicModel_smul_of_nonneg Hk gk cEst (mul_nonneg hη₀.le hα₀.le) f_wN,
      hinner_fwN, hquad_fwN, hnorm_fwN]
    have hid := weakAICNAlpha_quadratic_identity hc_pos.le hδ₀
    change (1 / 2 : ℝ) * cEst * δk * αk ^ 2 = 1 - αk at hid
    have hcube :
        (cEst / 6) * (η * αk) ^ 3 * δk ^ 3 = η * αk * δk ^ 2 * (η ^ 2 * ((1 - αk) / 3)) := by
      calc
        (cEst / 6) * (η * αk) ^ 3 * δk ^ 3
            = η * αk * δk ^ 2 * (η ^ 2 * (((1 / 2 : ℝ) * cEst * δk * αk ^ 2) / 3)) := by ring
        _ = η * αk * δk ^ 2 * (η ^ 2 * ((1 - αk) / 3)) := by rw [hid]
    rw [hcube]; ring
  have hbrack_ge : 1 - η / 2 ≤ 1 - (1 / 2 : ℝ) * η * αk - η ^ 2 * ((1 - αk) / 3) := by
    have hprod : 0 ≤ (1 - αk) * (η / 2 - η ^ 2 / 3) :=
      mul_nonneg (sub_nonneg.mpr hα₁) (by nlinarith)
    linarith [show (1 - (1 / 2 : ℝ) * η * αk - η ^ 2 * ((1 - αk) / 3)) - (1 - η / 2) =
      (1 - αk) * (η / 2 - η ^ 2 / 3) by ring]
  have hcubic_le : cubicModel Hk gk cEst u ≤ -(η * αk * δk ^ 2 * (1 - η / 2)) := by
    rw [hcubic_eval]
    linarith [mul_le_mul_of_nonneg_left hbrack_ge (by positivity : 0 ≤ η * αk * δk ^ 2)]
  have hstep_le : L Fnext ≤ L Fk - η * αk * δk ^ 2 * (1 - η / 2) := by
    rw [hFnext_u]
    linarith [le_add_quadraticModel_add_cubic hL Fk u,
      add_le_add_right (cubicModel_mono_cEst Hk gk hc u) (L Fk), hcubic_le]
  have hδ_eq : δk = Θk * hessianDualNorm Hk gk :=
    (weakCosineAngle_mul_hessianDualNorm hHk Fset gk).symm
  have hδ_sq_ge : Θk ^ 2 * (c * (L Fk - Lstar)) ≤ δk ^ 2 := by
    rw [hδ_eq, mul_pow]
    exact mul_le_mul_of_nonneg_left (hDom.hessianDualNorm_sq_ge k hHk) (sq_nonneg Θk)
  have hηα_fac : 0 ≤ η * αk * (1 - η / 2) := by
    have hhalf : 0 ≤ 1 - η / 2 := by linarith
    positivity
  have hdec_ge : ρk * (L Fk - Lstar) ≤ η * αk * δk ^ 2 * (1 - η / 2) := by
    linarith [mul_le_mul_of_nonneg_left hδ_sq_ge hηα_fac,
      show ρk * (L Fk - Lstar) = η * αk * (1 - η / 2) * (Θk ^ 2 * (c * (L Fk - Lstar))) by
        dsimp only [ρk]; ring,
      show η * αk * (1 - η / 2) * δk ^ 2 = η * αk * δk ^ 2 * (1 - η / 2) by ring]
  change L Fnext - Lstar ≤ (1 - ρk) * (L Fk - Lstar)
  linarith [hstep_le, hdec_ge,
    show L Fk - ρk * (L Fk - Lstar) - Lstar = (1 - ρk) * (L Fk - Lstar) by ring]

end LocalAndHessianDominatedLinear

end Papers.arxiv_2610_33516
