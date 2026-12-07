module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengwei Tian, Ravi Tandon, "Inference
   Privacy: Properties and Mechanisms", arXiv:2411.18746 (v1), https://arxiv.org/abs/2411.18746.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18746.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.GeomSum

/-!
# Chaining Property of Inference Privacy in Normed and Euclidean $\ell_p$ Spaces

This module formalizes Proposition 4 and Appendix D of Fengwei Tian and Ravi Tandon,
*Inference Privacy: Properties and Mechanisms* (`arXiv:2411.18746v1`):

1. **Collinear geodesic segment points (Appendix D, Figure 7 & equations (25)–(30))**:
   - `chainingPoint x_a x_b α i`: the $i$-th intermediate point
     $u_i = x_a + \frac{i \alpha}{\Vert x_a - x_b\Vert}(x_b - x_a)$ along the linear segment from
     $x_a$ to $x_b$ at step size $\alpha$.
   - `norm_sub_chainingPoint`, `norm_chainingPoint_sub_succ`, `norm_add_norm_chainingPoint_eq`,
     `norm_chainingPoint_last_sub_le`, `norm_add_norm_chainingPoint_last_eq`: exact distance and
     collinear additivity identities matching equations (26)–(30) of Appendix D.
2. **Multi-step recurrence and closed-form geometric series (Appendix D, equations (31)–(33))**:
   - `sum_exp_mul_range`: $\sum_{j=0}^{h-1} e^{j \varepsilon} = \frac{e^{h \varepsilon} - 1}
     {e^\varepsilon - 1}$ for $\varepsilon \neq 0$.
   - `IsApproxInferencePrivate.chaining_nat_pos`, `IsApproxInferencePrivate.chaining_nat`:
     $h$-step radius expansion from $\alpha$ to $h \alpha$.
3. **Proposition 4 (Chaining Property in Normed and Euclidean $\ell_p$ Spaces)**:
   - `IsApproxInferencePrivate.chaining_geomSum`: radius expansion from $\alpha > 0$ to any
     $\beta \in \mathbb{R}$ with privacy parameters $\bigl(\lceil \beta / \alpha \rceil_+
     \varepsilon, (\sum_{j < \lceil \beta / \alpha \rceil_+} e^{j \varepsilon}) \delta\bigr)$
     (valid for all $\varepsilon \in \mathbb{R}$, including $\varepsilon = 0$).
   - `IsApproxInferencePrivate.chaining`, `IsApproxInferencePrivate.chaining_intCeil`,
     `isApproxInferencePrivate_chaining_piLp`: Proposition 4 in closed form
     $\bigl\{\bigl(\lceil \frac{\beta}{\alpha} \rceil \varepsilon,
     \frac{e^{\lceil \beta / \alpha \rceil \varepsilon} - 1}{e^\varepsilon - 1} \delta\bigr),
     \beta\bigr\}$ Inference Privacy for $\varepsilon \neq 0$ (in particular $\varepsilon > 0$) and
     $\alpha > 0$ (with $\beta \ge 0$ for the integer ceiling form `chaining_intCeil`).

## Main declarations

- `Papers.arxiv_2411_18746.chainingPoint`,
  `Papers.arxiv_2411_18746.norm_sub_chainingPoint`,
  `Papers.arxiv_2411_18746.norm_chainingPoint_sub_succ`,
  `Papers.arxiv_2411_18746.norm_add_norm_chainingPoint_eq`,
  `Papers.arxiv_2411_18746.norm_chainingPoint_last_sub_le`,
  `Papers.arxiv_2411_18746.norm_add_norm_chainingPoint_last_eq`:
  collinear segment points and Appendix D distance identities (26)–(30).
- `Papers.arxiv_2411_18746.sum_exp_mul_range`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_nat_pos`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_nat`:
  geometric-series evaluation and $h$-step radius chaining.
- `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_geomSum`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_intCeil`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_chaining_piLp`:
  Proposition 4 (chaining property of Inference Privacy in normed and Euclidean $\ell_p$ spaces).

## Source correspondence

From `main.tex` (`arXiv:2411.18746v1`), Section III and Appendix D:

- Proposition 4 & Appendix D (lines 291–295, 649–730):
  `Papers.arxiv_2411_18746.chainingPoint`,
  `Papers.arxiv_2411_18746.norm_sub_chainingPoint`,
  `Papers.arxiv_2411_18746.norm_chainingPoint_sub_succ`,
  `Papers.arxiv_2411_18746.norm_add_norm_chainingPoint_eq`,
  `Papers.arxiv_2411_18746.norm_chainingPoint_last_sub_le`,
  `Papers.arxiv_2411_18746.norm_add_norm_chainingPoint_last_eq`,
  `Papers.arxiv_2411_18746.sum_exp_mul_range`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_nat_pos`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_nat`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_geomSum`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining`,
  `Papers.arxiv_2411_18746.IsApproxInferencePrivate.chaining_intCeil`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_chaining_piLp`.
-/

@[expose] public section

namespace Papers.arxiv_2411_18746

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Collinear Segment Points and Appendix D Distance Identities -/

section CollinearSegment

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $i$-th intermediate collinear point $u_i = x_a + \frac{i \alpha}{\Vert x_a - x_b\Vert}
(x_b - x_a)$ along the ray from $x_a$ to $x_b$ at step size $\alpha$ (Appendix D, Figure 7 and
lines 670–698). -/
noncomputable def chainingPoint (x_a x_b : E) (α : ℝ) (i : ℕ) : E :=
  x_a + ((i : ℝ) * α / ‖x_a - x_b‖) • (x_b - x_a)

/-- Unfolding formula for `chainingPoint`. -/
lemma chainingPoint_def (x_a x_b : E) (α : ℝ) (i : ℕ) :
    chainingPoint x_a x_b α i = x_a + ((i : ℝ) * α / ‖x_a - x_b‖) • (x_b - x_a) := rfl

/-- At index $i = 0$, `chainingPoint x_a x_b α 0 = x_a`. -/
@[simp, grind =]
lemma chainingPoint_zero (x_a x_b : E) (α : ℝ) :
    chainingPoint x_a x_b α 0 = x_a := by
  simp [chainingPoint]

/-- Appendix D distance identity: for $\Vert x_a - x_b\Vert \neq 0$ and $\alpha \ge 0$, the
distance from $x_a$ to $u_i$ is $\Vert x_a - u_i\Vert = i \alpha$. -/
theorem norm_sub_chainingPoint {x_a x_b : E} {α : ℝ} (hα : 0 ≤ α)
    (hne : ‖x_a - x_b‖ ≠ 0) (i : ℕ) :
    ‖x_a - chainingPoint x_a x_b α i‖ = (i : ℝ) * α := by
  have hsub : x_a - chainingPoint x_a x_b α i =
      ((i : ℝ) * α / ‖x_a - x_b‖) • (x_a - x_b) := by
    rw [chainingPoint_def, sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub]
  have hpos : 0 ≤ (i : ℝ) * α / ‖x_a - x_b‖ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg i) hα) (norm_nonneg _)
  rw [hsub, norm_smul, Real.norm_of_nonneg hpos, div_mul_cancel₀ _ hne]

/-- Appendix D step-distance identity (equations (28)–(29)): for $\Vert x_a - x_b\Vert \neq 0$ and
$\alpha \ge 0$, consecutive points satisfy $\Vert u_i - u_{i+1}\Vert = \alpha$. -/
theorem norm_chainingPoint_sub_succ {x_a x_b : E} {α : ℝ} (hα : 0 ≤ α)
    (hne : ‖x_a - x_b‖ ≠ 0) (i : ℕ) :
    ‖chainingPoint x_a x_b α i - chainingPoint x_a x_b α (i + 1)‖ = α := by
  have hsub : chainingPoint x_a x_b α i - chainingPoint x_a x_b α (i + 1) =
      (α / ‖x_a - x_b‖) • (x_a - x_b) := by
    simp only [chainingPoint_def, Nat.cast_add, Nat.cast_one]
    have hcoeff : ((i : ℝ) * α / ‖x_a - x_b‖) - (((i : ℝ) + 1) * α / ‖x_a - x_b‖) =
        -(α / ‖x_a - x_b‖) := by ring
    rw [add_sub_add_left_eq_sub, ← sub_smul, hcoeff, neg_smul, ← smul_neg, neg_sub]
  have hpos : 0 ≤ α / ‖x_a - x_b‖ := div_nonneg hα (norm_nonneg _)
  rw [hsub, norm_smul, Real.norm_of_nonneg hpos, div_mul_cancel₀ _ hne]

/-- Appendix D collinear additivity identity (equations (28)–(29)):
$\Vert x_a - u_i\Vert + \Vert u_i - u_{i+1}\Vert = \Vert x_a - u_{i+1}\Vert$. -/
theorem norm_add_norm_chainingPoint_eq {x_a x_b : E} {α : ℝ} (hα : 0 ≤ α)
    (hne : ‖x_a - x_b‖ ≠ 0) (i : ℕ) :
    ‖x_a - chainingPoint x_a x_b α i‖ +
      ‖chainingPoint x_a x_b α i - chainingPoint x_a x_b α (i + 1)‖ =
      ‖x_a - chainingPoint x_a x_b α (i + 1)‖ := by
  rw [norm_sub_chainingPoint hα hne i, norm_chainingPoint_sub_succ hα hne i,
    norm_sub_chainingPoint hα hne (i + 1), Nat.cast_add, Nat.cast_one]
  ring

/-- Appendix D terminal-step identity (equation (30)): when
$(h - 1)\alpha \le \Vert x_a - x_b\Vert \le h \alpha$, the final segment point $u_{h-1}$ satisfies
$\Vert u_{h-1} - x_b\Vert = \Vert x_a - x_b\Vert - (h - 1)\alpha \le \alpha$. -/
theorem norm_chainingPoint_last_sub_le {x_a x_b : E} {α : ℝ} {k : ℕ}
    (hlow : (k : ℝ) * α ≤ ‖x_a - x_b‖) (hhigh : ‖x_a - x_b‖ ≤ ((k + 1 : ℕ) : ℝ) * α)
    (hne : ‖x_a - x_b‖ ≠ 0) :
    ‖chainingPoint x_a x_b α k - x_b‖ = ‖x_a - x_b‖ - (k : ℝ) * α ∧
      ‖chainingPoint x_a x_b α k - x_b‖ ≤ α := by
  have hsub : chainingPoint x_a x_b α k - x_b =
      (1 - (k : ℝ) * α / ‖x_a - x_b‖) • (x_a - x_b) := by
    calc
      chainingPoint x_a x_b α k - x_b
          = (x_a - x_b) + ((k : ℝ) * α / ‖x_a - x_b‖) • (x_b - x_a) := by
        rw [chainingPoint_def, add_sub_right_comm]
      _ = (1 : ℝ) • (x_a - x_b) - ((k : ℝ) * α / ‖x_a - x_b‖) • (x_a - x_b) := by
        rw [one_smul, ← neg_sub x_a x_b, smul_neg, ← sub_eq_add_neg]
      _ = (1 - (k : ℝ) * α / ‖x_a - x_b‖) • (x_a - x_b) :=
        (sub_smul 1 ((k : ℝ) * α / ‖x_a - x_b‖) (x_a - x_b)).symm
  have hpos_norm : 0 < ‖x_a - x_b‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hcoeff_nonneg : 0 ≤ 1 - (k : ℝ) * α / ‖x_a - x_b‖ := by
    rw [sub_nonneg, div_le_one hpos_norm]
    exact hlow
  have hEq : ‖chainingPoint x_a x_b α k - x_b‖ = ‖x_a - x_b‖ - (k : ℝ) * α := by
    rw [hsub, norm_smul, Real.norm_of_nonneg hcoeff_nonneg, sub_mul, one_mul,
      div_mul_cancel₀ _ hne]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  push_cast at hhigh
  linarith

/-- Appendix D terminal-segment additivity identity (equation (30), first line):
$\Vert x_a - u_{h-1}\Vert + \Vert u_{h-1} - x_b\Vert = \Vert x_a - x_b\Vert$. -/
theorem norm_add_norm_chainingPoint_last_eq {x_a x_b : E} {α : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hlow : (k : ℝ) * α ≤ ‖x_a - x_b‖)
    (hhigh : ‖x_a - x_b‖ ≤ ((k + 1 : ℕ) : ℝ) * α) (hne : ‖x_a - x_b‖ ≠ 0) :
    ‖x_a - chainingPoint x_a x_b α k‖ + ‖chainingPoint x_a x_b α k - x_b‖ = ‖x_a - x_b‖ := by
  rw [norm_sub_chainingPoint hα hne k, (norm_chainingPoint_last_sub_le hlow hhigh hne).1,
    add_sub_cancel]

end CollinearSegment

/-! ### Multi-Step Recurrence and Proposition 4 (Chaining Property) -/

section ChainingRecurrence

variable {E Y : Type*} [MeasurableSpace Y]

/-- Closed-form geometric sum identity used in Appendix D (equations (31)–(33)): for
$\varepsilon \neq 0$ and any $h \in \mathbb{N}$,
$\sum_{j \in \mathrm{Finset.range}\,h} e^{j \varepsilon} =
\frac{e^{h \varepsilon} - 1}{e^\varepsilon - 1}$. -/
theorem sum_exp_mul_range {ε : ℝ} (hε : ε ≠ 0) (h : ℕ) :
    ∑ j ∈ Finset.range h, Real.exp ((j : ℝ) * ε) =
      (Real.exp ((h : ℝ) * ε) - 1) / (Real.exp ε - 1) := by
  have hpow : ∀ j : ℕ, Real.exp ((j : ℝ) * ε) = (Real.exp ε) ^ j :=
    fun j ↦ Real.exp_nat_mul ε j
  simp_rw [hpow]
  rw [geom_sum_eq (by simpa using hε), ← hpow h]

section SeminormedChaining

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma chaining_measureReal_le_of_pos {M : E → Measure Y} {ε δ α : ℝ}
    (hM : IsApproxInferencePrivate M ε δ α) :
    ∀ {h : ℕ}, 1 ≤ h → ∀ {x_a x_b : E}, dist x_a x_b ≤ (h : ℝ) * α →
      ∀ {S : Set Y}, MeasurableSet S →
        (M x_a).real S ≤ Real.exp ((h : ℝ) * ε) * (M x_b).real S +
          (∑ j ∈ Finset.range h, Real.exp ((j : ℝ) * ε)) * δ
  | 0, hh, _, _, _, _, _ => absurd hh (Nat.not_succ_le_zero 0)
  | 1, _, _, _, hdist, _, hS => by
    simp only [Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      zero_mul, Real.exp_zero] at hdist ⊢
    exact hM.measureReal_le hdist hS
  | k + 2, _, x_a, x_b, hdist, S, hS => by
    let m : ℕ := k + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
    let r : ℝ := ((m + 1 : ℕ) : ℝ)
    have hr_pos : 0 < r := by positivity
    let u : E := x_a + r⁻¹ • (x_b - x_a)
    have hsub1 : x_a - u = r⁻¹ • (x_a - x_b) := by
      simp only [u, sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub]
    have hdist1 : dist x_a u ≤ α := by
      rw [dist_eq_norm, hsub1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        ← dist_eq_norm, inv_mul_le_iff₀ hr_pos]
      exact hdist
    have hsub2 : u - x_b = ((m : ℝ) / r) • (x_a - x_b) := by
      have hcoeff : 1 - r⁻¹ = (m : ℝ) / r := by
        have hr_ne : r ≠ 0 := hr_pos.ne'
        rw [eq_div_iff hr_ne, sub_mul, one_mul, inv_mul_cancel₀ hr_ne]
        simp [r]
      calc
        u - x_b = x_a - x_b + r⁻¹ • (x_b - x_a) := by simp only [u, add_sub_right_comm]
        _ = (1 : ℝ) • (x_a - x_b) - r⁻¹ • (x_a - x_b) := by
          rw [one_smul, ← neg_sub x_a x_b, smul_neg, ← sub_eq_add_neg]
        _ = (1 - r⁻¹) • (x_a - x_b) := (sub_smul 1 r⁻¹ (x_a - x_b)).symm
        _ = ((m : ℝ) / r) • (x_a - x_b) := by rw [hcoeff]
    have hdist2 : dist u x_b ≤ (m : ℝ) * α := by
      have hnonneg : 0 ≤ (m : ℝ) / r := div_nonneg (Nat.cast_nonneg m) hr_pos.le
      rw [dist_eq_norm, hsub2, norm_smul, Real.norm_of_nonneg hnonneg, ← dist_eq_norm,
        div_mul_eq_mul_div, div_le_iff₀ hr_pos]
      calc
        (m : ℝ) * dist x_a x_b ≤ (m : ℝ) * (r * α) :=
          mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg m)
        _ = (m : ℝ) * α * r := by ring
    have hstep1 : (M x_a).real S ≤ Real.exp ε * (M u).real S + δ :=
      hM.measureReal_le hdist1 hS
    have hstep2 : (M u).real S ≤ Real.exp ((m : ℝ) * ε) * (M x_b).real S +
        (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ :=
      chaining_measureReal_le_of_pos hM hm hdist2 hS
    have hsum_step :
        Real.exp ε * (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) + 1 =
          ∑ j ∈ Finset.range (m + 1), Real.exp ((j : ℝ) * ε) := by
      rw [Finset.sum_range_succ' _ m, Nat.cast_zero, zero_mul, Real.exp_zero, Finset.mul_sum]
      refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc
      (M x_a).real S ≤ Real.exp ε * (M u).real S + δ := hstep1
      _ ≤ Real.exp ε * (Real.exp ((m : ℝ) * ε) * (M x_b).real S +
            (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ) + δ := by
        gcongr
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * ε) * (M x_b).real S +
            (Real.exp ε * (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) + 1) * δ := by
        have hexp : Real.exp ε * Real.exp ((m : ℝ) * ε) = Real.exp (((m + 1 : ℕ) : ℝ) * ε) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        calc
          Real.exp ε * (Real.exp ((m : ℝ) * ε) * (M x_b).real S +
              (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ) + δ
              = (Real.exp ε * Real.exp ((m : ℝ) * ε)) * (M x_b).real S +
                  (Real.exp ε * (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) + 1) * δ := by ring
          _ = Real.exp (((m + 1 : ℕ) : ℝ) * ε) * (M x_b).real S +
                (Real.exp ε * (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) + 1) * δ := by
            rw [hexp]
      _ = Real.exp (((k + 2 : ℕ) : ℝ) * ε) * (M x_b).real S +
            (∑ j ∈ Finset.range (k + 2), Real.exp ((j : ℝ) * ε)) * δ := by
        rw [hsum_step]

/-- Multi-step chaining along $h \ge 1$ segments in a seminormed space: if $M : E \to
\mathrm{Measure}\,Y$ satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy and
$1 \le h$, then $M$ satisfies $\bigl\{\bigl(h \varepsilon, (\sum_{j < h} e^{j \varepsilon})
\delta\bigr), h \alpha\bigr\}$ Inference Privacy. -/
theorem IsApproxInferencePrivate.chaining_nat_pos {M : E → Measure Y} {ε δ α : ℝ}
    (hM : IsApproxInferencePrivate M ε δ α) {h : ℕ} (hh : 1 ≤ h) :
    IsApproxInferencePrivate M ((h : ℝ) * ε)
      ((∑ j ∈ Finset.range h, Real.exp ((j : ℝ) * ε)) * δ) ((h : ℝ) * α) := by
  intro x_a x_b hdist
  have hα : 0 ≤ α := by
    have hpos : (0 : ℝ) < h := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hh)
    exact nonneg_of_mul_nonneg_right (dist_nonneg.trans hdist) hpos
  have _ : IsFiniteMeasure (M x_a) := (hM x_a x_a (by simpa using hα)).isFiniteMeasure_left
  have _ : IsFiniteMeasure (M x_b) := (hM x_b x_b (by simpa using hα)).isFiniteMeasure_left
  rw [isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [approxIndistinguishableReal_iff]
  exact ⟨chaining_measureReal_le_of_pos hM hh hdist hS,
    chaining_measureReal_le_of_pos hM hh (by rwa [dist_comm]) hS⟩

end SeminormedChaining

section NormedChaining

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multi-step chaining along $h \in \mathbb{N}$ segments in a normed space: if $M : E \to
\mathrm{Measure}\,Y$ is a finite-measure-valued mechanism satisfying
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy, then for every $h \in \mathbb{N}$, $M$
satisfies $\bigl\{\bigl(h \varepsilon, (\sum_{j < h} e^{j \varepsilon}) \delta\bigr),
h \alpha\bigr\}$ Inference Privacy. -/
theorem IsApproxInferencePrivate.chaining_nat {M : E → Measure Y}
    [∀ x, IsFiniteMeasure (M x)] {ε δ α : ℝ}
    (hM : IsApproxInferencePrivate M ε δ α) (h : ℕ) :
    IsApproxInferencePrivate M ((h : ℝ) * ε)
      ((∑ j ∈ Finset.range h, Real.exp ((j : ℝ) * ε)) * δ) ((h : ℝ) * α) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty]
    exact (isPureInferencePrivate_zero_radius M).isApproxInferencePrivate_zero
  · exact hM.chaining_nat_pos hh

/-- **Proposition 4 in geometric-sum form** (valid for all $\varepsilon \in \mathbb{R}$, including
$\varepsilon = 0$): if $M : E \to \mathrm{Measure}\,Y$ on a normed space $E$ satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy with $\alpha > 0$, then for every
$\beta \in \mathbb{R}$, $M$ satisfies
$\bigl\{\bigl(\lceil \frac{\beta}{\alpha} \rceil_+ \varepsilon,
(\sum_{j < \lceil \beta / \alpha \rceil_+} e^{j \varepsilon}) \delta\bigr), \beta\bigr\}$
Inference Privacy. -/
theorem IsApproxInferencePrivate.chaining_geomSum {M : E → Measure Y}
    {ε δ α : ℝ} (hM : IsApproxInferencePrivate M ε δ α) (hα : 0 < α) (β : ℝ) :
    IsApproxInferencePrivate M ((Nat.ceil (β / α) : ℝ) * ε)
      ((∑ j ∈ Finset.range (Nat.ceil (β / α)), Real.exp ((j : ℝ) * ε)) * δ) β := by
  have : ∀ x, IsFiniteMeasure (M x) := fun x ↦
    (hM x x (by simpa using hα.le)).isFiniteMeasure_left
  have hβ_le : β ≤ (Nat.ceil (β / α) : ℝ) * α :=
    (div_le_iff₀ hα).mp (Nat.le_ceil (β / α))
  exact (hM.chaining_nat (Nat.ceil (β / α))).anti_radius hβ_le

/-- **Proposition 4 (Chaining Property of IP Mechanism, Section III & Appendix D)**:
if $M : E \to \mathrm{Measure}\,Y$ on a real normed space $E$ satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy with $\alpha > 0$ and
$\varepsilon \neq 0$ (in particular $\varepsilon > 0$), then for every $\beta \in \mathbb{R}$, $M$
satisfies $\bigl\{\bigl(\lceil \frac{\beta}{\alpha} \rceil_+ \varepsilon,
\frac{e^{\lceil \beta / \alpha \rceil_+ \varepsilon} - 1}{e^\varepsilon - 1} \delta\bigr),
\beta\bigr\}$ Inference Privacy. -/
theorem IsApproxInferencePrivate.chaining {M : E → Measure Y}
    {ε δ α : ℝ} (hM : IsApproxInferencePrivate M ε δ α) (hα : 0 < α) (hε : ε ≠ 0)
    (β : ℝ) :
    IsApproxInferencePrivate M ((Nat.ceil (β / α) : ℝ) * ε)
      (((Real.exp ((Nat.ceil (β / α) : ℝ) * ε) - 1) / (Real.exp ε - 1)) * δ) β := by
  rw [← sum_exp_mul_range hε (Nat.ceil (β / α))]
  exact hM.chaining_geomSum hα β

/-- **Proposition 4 stated with integer ceiling $\lceil \beta / \alpha \rceil \in \mathbb{Z}$**
(matching $\lceil \frac{\beta}{\alpha} \rceil = h \in \mathbb{Z}$ in Appendix D, line 665):
for $\alpha > 0$, $\varepsilon \neq 0$, and $\beta \ge 0$, if $M$ satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy, then $M$ satisfies
$\bigl\{\bigl(\lceil \frac{\beta}{\alpha} \rceil \varepsilon,
\frac{e^{\lceil \beta / \alpha \rceil \varepsilon} - 1}{e^\varepsilon - 1} \delta\bigr),
\beta\bigr\}$ Inference Privacy. -/
theorem IsApproxInferencePrivate.chaining_intCeil {M : E → Measure Y}
    {ε δ α : ℝ} (hM : IsApproxInferencePrivate M ε δ α) (hα : 0 < α) (hε : ε ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) :
    IsApproxInferencePrivate M ((⌈β / α⌉ : ℝ) * ε)
      (((Real.exp ((⌈β / α⌉ : ℝ) * ε) - 1) / (Real.exp ε - 1)) * δ) β := by
  have h1 : (Nat.ceil (β / α) : ℤ) = ⌈β / α⌉ := by
    rw [← Int.ceil_toNat, Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg hβ hα.le))]
  have hcast : ((⌈β / α⌉ : ℤ) : ℝ) = (Nat.ceil (β / α) : ℝ) := by
    exact_mod_cast h1.symm
  rw [hcast]
  exact hM.chaining hα hε β

/-- **Proposition 4 specialized to Euclidean $p$-space $\mathbb{R}^n$ (`PiLp p`)**:
for $1 \le p \le \infty$ and any $\{(\varepsilon, \delta), \alpha\}$ inference-private mechanism
$M : \mathrm{PiLp}\,p\,(\text{fun } _ : \iota \mapsto \mathbb{R}) \to \mathrm{Measure}\,Y$ with
$\alpha > 0$ and $\varepsilon \neq 0$, $M$ satisfies
$\bigl\{\bigl(\lceil \frac{\beta}{\alpha} \rceil_+ \varepsilon,
\frac{e^{\lceil \beta / \alpha \rceil_+ \varepsilon} - 1}{e^\varepsilon - 1} \delta\bigr),
\beta\bigr\}$ Inference Privacy for every $\beta \in \mathbb{R}$. -/
theorem isApproxInferencePrivate_chaining_piLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} [Fintype ι] {M : PiLp p (fun _ : ι ↦ ℝ) → Measure Y}
    {ε δ α : ℝ} (hM : IsApproxInferencePrivate M ε δ α) (hα : 0 < α) (hε : ε ≠ 0)
    (β : ℝ) :
    IsApproxInferencePrivate M ((Nat.ceil (β / α) : ℝ) * ε)
      (((Real.exp ((Nat.ceil (β / α) : ℝ) * ε) - 1) / (Real.exp ε - 1)) * δ) β :=
  hM.chaining hα hε β

end NormedChaining

end ChainingRecurrence

end Papers.arxiv_2411_18746
