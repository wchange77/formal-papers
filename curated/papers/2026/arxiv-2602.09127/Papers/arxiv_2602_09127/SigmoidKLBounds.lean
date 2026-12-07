module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.InformationTools
public import Papers.arxiv_2602_09127.OrderQuantiles

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Quantitative Logistic and Binary-KL Expansions and Unshifted Intercept Obstruction

Quadratic and cubic Taylor bounds for `Real.sigmoid` and `InformationTheory.binaryKLDiv`, together
with the literal unshifted log-odds weak-screening predicate `IsUnshiftedWeakScreening`, the
near-zero obstruction for $p \neq 1 / 2$, and an explicit continuous counterexample for
`arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.abs_sigmoid_sub_le`, `sigmoid_taylor_bound`,
  `binaryKLDiv_upper_bound`, `binaryKLDiv_quadratic_bound`: quantitative Lipschitz, quadratic,
  and cubic Taylor bounds for `Real.sigmoid` and `InformationTheory.binaryKLDiv`.
- `Papers.arxiv_2602_09127.mem_Ioo_and_logit_eq_iff_eq_sigmoid`,
  `IsUnshiftedWeakScreening`, `integral_sigmoid_logit_ne_self_near_zero`,
  `not_exists_unshiftedWeakScreening_near_zero`,
  `exists_unshiftedWeakScreening_counterexample`: literal unshifted weak-screening predicate,
  general near-zero obstruction for $p \neq 1 / 2$, and explicit uniform-score witness.

## Source correspondence

- `sections/theory.tex`: weak screening `\label{asmp:weak-screening}`.
- `sections/appendices.tex`: logistic and binary-KL Taylor expansions in the proof of
  `\label{thm:score-achievability}` (lines 387–397 and `\label{eq:kl-taylor-app}`).

## Formalization Notes

- Unshifted log-odds intercept in `\label{asmp:weak-screening}` (`sections/theory.tex:121-128`):
  for any standardized score law $\mu_G$ ($\mathbb{E}[G] = 0$,
  $\mathbb{E}[G^2] = 1$, $\mathbb{E}[|G|^3] < \infty$) and any $p \in (0, 1)$ with $p \neq 1 / 2$,
  $\mathbb{E}[\sigma(\mathrm{logit}(p) + \varepsilon G)] = p + \frac{1}{2} p (1 - p) (1 - 2 p)
  \varepsilon^2 + O(\varepsilon^3) \neq p$ for all sufficiently small $\varepsilon > 0$,
  contradicting $\mathbb{E}[\eta(Z)] = \mathbb{P}(T = 1) = p$.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Quantitative Taylor bounds for `Real.sigmoid` and `binaryKLDiv` -/

section AnalyticExpansions

private noncomputable def sigmoidDeriv1 (x : ℝ) : ℝ := Real.sigmoid x * (1 - Real.sigmoid x)
private noncomputable def sigmoidDeriv2 (x : ℝ) : ℝ := sigmoidDeriv1 x * (1 - 2 * Real.sigmoid x)
private noncomputable def sigmoidDeriv3 (x : ℝ) : ℝ :=
  sigmoidDeriv1 x * (1 - 6 * Real.sigmoid x + 6 * Real.sigmoid x ^ 2)

private lemma hasDerivAt_sigmoidDeriv1 (x : ℝ) : HasDerivAt sigmoidDeriv1 (sigmoidDeriv2 x) x :=
  ((Real.hasDerivAt_sigmoid x).fun_mul
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_sigmoid x))).congr_deriv
    (by simp [sigmoidDeriv2, sigmoidDeriv1]; ring)

private lemma hasDerivAt_sigmoidDeriv2 (x : ℝ) : HasDerivAt sigmoidDeriv2 (sigmoidDeriv3 x) x :=
  ((hasDerivAt_sigmoidDeriv1 x).fun_mul
    ((hasDerivAt_const x (1 : ℝ)).fun_sub ((Real.hasDerivAt_sigmoid x).const_mul 2))).congr_deriv
    (by simp [sigmoidDeriv3, sigmoidDeriv2, sigmoidDeriv1]; ring)

private lemma iteratedDeriv_sigmoid_123 :
    iteratedDeriv 1 Real.sigmoid = sigmoidDeriv1 ∧
      iteratedDeriv 2 Real.sigmoid = sigmoidDeriv2 ∧
      iteratedDeriv 3 Real.sigmoid = sigmoidDeriv3 := by
  have h1 : iteratedDeriv 1 Real.sigmoid = sigmoidDeriv1 := by
    ext x; rw [iteratedDeriv_one, Real.deriv_sigmoid]; rfl
  have h2 : iteratedDeriv 2 Real.sigmoid = sigmoidDeriv2 := by
    ext x; rw [iteratedDeriv_succ, h1]; exact (hasDerivAt_sigmoidDeriv1 x).deriv
  have h3 : iteratedDeriv 3 Real.sigmoid = sigmoidDeriv3 := by
    ext x; rw [iteratedDeriv_succ, h2]; exact (hasDerivAt_sigmoidDeriv2 x).deriv
  exact ⟨h1, h2, h3⟩

private lemma sigmoidDeriv1_le_quarter (x : ℝ) : sigmoidDeriv1 x ≤ 1 / 4 := by
  dsimp [sigmoidDeriv1]; nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

private lemma abs_sigmoidDeriv2_le_quarter (x : ℝ) : |sigmoidDeriv2 x| ≤ 1 / 4 := by
  have hd1 : 0 ≤ sigmoidDeriv1 x :=
    mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.2 (Real.sigmoid_le_one x))
  have h2 : |1 - 2 * Real.sigmoid x| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.sigmoid_le_one x], by linarith [Real.sigmoid_nonneg x]⟩
  dsimp [sigmoidDeriv2]; rw [abs_mul, abs_of_nonneg hd1]; nlinarith [sigmoidDeriv1_le_quarter x]

private lemma abs_sigmoidDeriv3_le_one (x : ℝ) : |sigmoidDeriv3 x| ≤ 1 := by
  have h0 := Real.sigmoid_nonneg x; have h1 := Real.sigmoid_le_one x
  have hd1 : 0 ≤ sigmoidDeriv1 x := mul_nonneg h0 (sub_nonneg.2 h1)
  have hpoly : |1 - 6 * Real.sigmoid x + 6 * Real.sigmoid x ^ 2| ≤ 1 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)], by nlinarith⟩
  dsimp [sigmoidDeriv3]; rw [abs_mul, abs_of_nonneg hd1]; nlinarith [sigmoidDeriv1_le_quarter x]

/-- First-order Lipschitz bound $|\sigma(y) - \sigma(x)| \le |y - x|$. -/
theorem abs_sigmoid_sub_le (x y : ℝ) : |Real.sigmoid y - Real.sigmoid x| ≤ |y - x| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := Real.sigmoid) (x := x) (y := y) (C := 1)
    (fun z _ ↦ (Real.hasDerivAt_sigmoid z).differentiableAt)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, Real.deriv_sigmoid, abs_of_nonneg
        (mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.2 (Real.sigmoid_le_one z)))]
      exact (sigmoidDeriv1_le_quarter z).trans (by norm_num))
    trivial trivial

/-- Quadratic Taylor bound for the logistic function (`appendices.tex:390-396`):
$|\sigma(s + t) - \sigma(s) - \sigma(s)(1 - \sigma(s)) t| \le \frac{1}{8} t^2$ for all
$s, t \in \mathbb{R}$. -/
theorem sigmoid_taylor_bound (s t : ℝ) :
    |Real.sigmoid (s + t) - Real.sigmoid s -
      Real.sigmoid s * (1 - Real.sigmoid s) * t| ≤ (1 / 8) * t ^ 2 := by
  have h := TauCeti.abs_sub_taylorWithinEval_le (f := Real.sigmoid) (n := 1) (M := 1 / 4)
    (x₀ := s) (x := s + t) (fun _ _ ↦ contDiff_sigmoid.contDiffAt.of_le le_top)
    (fun y _ ↦ by simpa [iteratedDeriv_sigmoid_123.2.1] using abs_sigmoidDeriv2_le_quarter y)
  have hpoly : taylorWithinEval Real.sigmoid 1 Set.univ s (s + t) =
      Real.sigmoid s + Real.sigmoid s * (1 - Real.sigmoid s) * t := by
    simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one, Real.deriv_sigmoid]
    ring
  rw [hpoly, show Real.sigmoid (s + t) - (Real.sigmoid s + Real.sigmoid s *
      (1 - Real.sigmoid s) * t) = Real.sigmoid (s + t) - Real.sigmoid s -
      Real.sigmoid s * (1 - Real.sigmoid s) * t by ring,
    show s + t - s = t by ring, Nat.factorial] at h
  norm_num at h; linarith [sq_abs t]

private lemma sigmoid_cubic_taylor_bound (s t : ℝ) :
    |Real.sigmoid (s + t) - Real.sigmoid s - Real.sigmoid s * (1 - Real.sigmoid s) * t -
      (1 / 2) * (Real.sigmoid s * (1 - Real.sigmoid s) * (1 - 2 * Real.sigmoid s)) * t ^ 2| ≤
        (1 / 6) * |t| ^ 3 := by
  have h := TauCeti.abs_sub_taylorWithinEval_le (f := Real.sigmoid) (n := 2) (M := 1)
    (x₀ := s) (x := s + t) (fun _ _ ↦ contDiff_sigmoid.contDiffAt.of_le le_top)
    (fun y _ ↦ by simpa [iteratedDeriv_sigmoid_123.2.2] using abs_sigmoidDeriv3_le_one y)
  have hpoly : taylorWithinEval Real.sigmoid 2 Set.univ s (s + t) =
      Real.sigmoid s + Real.sigmoid s * (1 - Real.sigmoid s) * t +
        (1 / 2) * (Real.sigmoid s * (1 - Real.sigmoid s) * (1 - 2 * Real.sigmoid s)) * t ^ 2 := by
    rw [TauCeti.taylorWithinEval_univ_two, Real.deriv_sigmoid]; dsimp only
    rw [show (fun x : ℝ ↦ Real.sigmoid x * (1 - Real.sigmoid x)) = sigmoidDeriv1 from rfl,
      (hasDerivAt_sigmoidDeriv1 s).deriv]; simp [sigmoidDeriv2, sigmoidDeriv1]
  rw [hpoly, show Real.sigmoid (s + t) - (Real.sigmoid s + Real.sigmoid s *
      (1 - Real.sigmoid s) * t + 1 / 2 * (Real.sigmoid s * (1 - Real.sigmoid s) *
      (1 - 2 * Real.sigmoid s)) * t ^ 2) = Real.sigmoid (s + t) - Real.sigmoid s -
      Real.sigmoid s * (1 - Real.sigmoid s) * t - 1 / 2 * (Real.sigmoid s *
      (1 - Real.sigmoid s) * (1 - 2 * Real.sigmoid s)) * t ^ 2 by ring,
    show s + t - s = t by ring, Nat.factorial] at h
  norm_num at h; linarith

/-- Uniform upper bound $\mathrm{kl}(u \Vert p) \le -\ln p - \ln(1 - p)$ for
$u \in [0, 1]$ and $p \in (0, 1)$. -/
theorem binaryKLDiv_upper_bound {u p : ℝ} (hu : u ∈ Set.Icc 0 1) (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.binaryKLDiv u p ≤ -Real.log p - Real.log (1 - p) := by
  have hmd : ∀ {x y : ℝ}, y ≠ 0 → x * Real.log (x / y) = x * Real.log x - x * Real.log y :=
    fun {x y} hy ↦ by by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hy]; ring)]
  rw [InformationTheory.binaryKLDiv_def, hmd hp.1.ne', hmd (sub_pos.2 hp.2).ne']
  linarith [mul_nonpos_of_nonneg_of_nonpos hu.1 (Real.log_nonpos hu.1 hu.2),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2)
      (Real.log_nonpos (sub_nonneg.2 hu.2) (by linarith [hu.1])),
    mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 (Real.log_nonpos hp.1.le hp.2.le)),
    mul_nonneg hu.1 (neg_nonneg.2 (Real.log_nonpos (sub_pos.2 hp.2).le (by linarith [hp.1])))]

/-- Global cubic remainder bound for binary relative entropy (`eq:kl-taylor-app`): for any fixed
$p \in (0, 1)$, there exists $C > 0$ such that for all $u \in [0, 1]$,
$|\mathrm{binaryKLDiv}(u, p) - \frac{(u - p)^2}{2 p (1 - p)}| \le C |u - p|^3$. -/
theorem binaryKLDiv_quadratic_bound {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ u ∈ Set.Icc 0 1,
      |InformationTheory.binaryKLDiv u p - (u - p) ^ 2 / (2 * p * (1 - p))| ≤
        C * |u - p| ^ 3 := by
  let δ : ℝ := min p (1 - p) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hp.1 (sub_pos.2 hp.2))
  have h2δ_p : 2 * δ ≤ p := by dsimp [δ]; linarith [min_le_left p (1 - p)]
  have h2δ_1p : 2 * δ ≤ 1 - p := by dsimp [δ]; linarith [min_le_right p (1 - p)]
  let C_in : ℝ := (2 / δ ^ 2) / 6
  let C_out : ℝ := (-Real.log p - Real.log (1 - p) + 1 / (2 * p * (1 - p))) / δ ^ 3
  refine ⟨max C_in C_out + 1, by dsimp [C_in]; positivity, fun u hu ↦ ?_⟩
  by_cases hu_mid : u ∈ Set.Icc δ (1 - δ)
  · let f : ℝ → ℝ := fun x ↦ InformationTheory.binaryKLDiv x p
    let f' : ℝ → ℝ := fun x ↦ Real.log (x / p) - Real.log ((1 - x) / (1 - p))
    let f'' : ℝ → ℝ := fun x ↦ x⁻¹ + (1 - x)⁻¹
    let f''' : ℝ → ℝ := fun x ↦ -(x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹
    have hsub_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := fun x ↦
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hcd : ∀ x ∈ Set.Ioo 0 1, ContDiffAt ℝ 3 f x ∧
        deriv f x = f' x ∧ deriv f' x = f'' x ∧ deriv f'' x = f''' x := fun x hx ↦ by
      have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.2 hx.2
      have hd1 : HasDerivAt f (f' x) x :=
        ((((hasDerivAt_id x).fun_mul (((hasDerivAt_id x).div_const p).log
            (div_pos hx0 hp.1).ne')).congr_deriv (by
              simp only [id_eq]; field_simp [hx0.ne', hp.1.ne'] :
                _ = Real.log (x / p) + 1)).fun_add
          (((hsub_d x).fun_mul (((hsub_d x).div_const (1 - p)).log
            (div_pos hx1 (sub_pos.2 hp.2)).ne')).congr_deriv
            (by field_simp [hx1.ne', (sub_pos.2 hp.2).ne']; ring :
              _ = -Real.log ((1 - x) / (1 - p)) - 1))).congr_deriv (by dsimp [f']; ring)
      have hd2 : HasDerivAt f' (f'' x) x :=
        ((((hasDerivAt_id x).div_const p).log (div_pos hx0 hp.1).ne').congr_deriv
          (by simp only [id_eq]; field_simp [hx0.ne', hp.1.ne'] : _ = x⁻¹)).fun_sub
          ((((hsub_d x).div_const (1 - p)).log (div_pos hx1 (sub_pos.2 hp.2)).ne').congr_deriv
            (by field_simp [hx1.ne', (sub_pos.2 hp.2).ne'] : _ = -(1 - x)⁻¹)) |>.congr_deriv
          (by dsimp [f'']; ring)
      have hd3 : HasDerivAt f'' (f''' x) x :=
        (hasDerivAt_inv hx0.ne').fun_add
          (((hsub_d x).fun_inv hx1.ne').congr_deriv (by field_simp [hx1.ne']))
      have hcd_f : ContDiffAt ℝ 3 f x :=
        (contDiffAt_id.mul ((contDiffAt_id.div_const p).log (div_pos hx0 hp.1).ne')).add
          ((contDiffAt_const.sub contDiffAt_id).mul
            (((contDiffAt_const.sub contDiffAt_id).div_const (1 - p)).log
              (div_pos hx1 (sub_pos.2 hp.2)).ne'))
      exact ⟨hcd_f, hd1.deriv, hd2.deriv, hd3.deriv⟩
    have hsub : Set.uIcc p u ⊆ Set.Icc δ (1 - δ) :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hu_mid
    have hIcc_sub : Set.Icc δ (1 - δ) ⊆ Set.Ioo 0 1 :=
      fun x hx ↦ ⟨lt_of_lt_of_le hδ_pos hx.1, by linarith [hx.2]⟩
    have hcub := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 2) (M := 2 / δ ^ 2)
      (x₀ := p) (x := u) (fun t ht ↦ (hcd t (hIcc_sub (hsub ht))).1) (fun t ht ↦ by
        have ht_mid := hsub (Set.uIoo_subset_uIcc_self ht)
        have ht_in := hIcc_sub ht_mid
        have hderiv2 : iteratedDeriv 2 f =ᶠ[𝓝 t] f'' := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_in.1 ht_in.2)
            fun y hy ↦ (hcd y hy).2.1).deriv.trans (Filter.eventuallyEq_of_mem
              (Ioo_mem_nhds ht_in.1 ht_in.2) fun y hy ↦ (hcd y hy).2.2.1)
        rw [iteratedDeriv_succ, hderiv2.deriv_eq, (hcd t ht_in).2.2.2]
        have hx0 := ht_in.1; have hx1 := sub_pos.2 ht_in.2
        calc |f''' t| ≤ |-(t ^ 2)⁻¹| + |((1 - t) ^ 2)⁻¹| := abs_add_le _ _
          _ = (t ^ 2)⁻¹ + ((1 - t) ^ 2)⁻¹ := by
              rw [abs_neg, abs_of_pos (inv_pos.2 (sq_pos_of_pos hx0)),
                abs_of_pos (inv_pos.2 (sq_pos_of_pos hx1))]
          _ ≤ (δ ^ 2)⁻¹ + (δ ^ 2)⁻¹ := add_le_add
              (inv_anti₀ (sq_pos_of_pos hδ_pos) (pow_le_pow_left₀ hδ_pos.le ht_mid.1 2))
              (inv_anti₀ (sq_pos_of_pos hδ_pos)
                (pow_le_pow_left₀ hδ_pos.le (by linarith [ht_mid.2]) 2))
          _ = 2 / δ ^ 2 := by ring)
    have hderiv1p : deriv f p = 0 := by
      rw [(hcd p hp).2.1]; dsimp [f']
      rw [div_self hp.1.ne', div_self (sub_pos.2 hp.2).ne', Real.log_one, sub_self]
    have hderiv2p : deriv (deriv f) p = (p * (1 - p))⁻¹ := by
      rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hp.1 hp.2) fun y hy ↦ (hcd y hy).2.1).deriv_eq,
        (hcd p hp).2.2.1]; dsimp [f'']; field_simp [hp.1.ne', (sub_pos.2 hp.2).ne']; ring
    rw [TauCeti.taylorWithinEval_univ_two, hderiv1p, hderiv2p] at hcub; dsimp [f] at hcub
    rw [InformationTheory.binaryKLDiv_self p, zero_mul, add_zero, zero_add,
      show (1 / 2 : ℝ) * (p * (1 - p))⁻¹ * (u - p) ^ 2 = (u - p) ^ 2 / (2 * p * (1 - p)) by
        field_simp [hp.1.ne', (sub_pos.2 hp.2).ne'],
      show (2 / δ ^ 2) * |u - p| ^ (2 + 1) / ((Nat.factorial (2 + 1) : ℕ) : ℝ) =
        C_in * |u - p| ^ 3 by dsimp [C_in]; rw [Nat.factorial]; norm_num; ring] at hcub
    exact hcub.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C_in C_out] : C_in ≤ max C_in C_out + 1) (by positivity))
  · have hdist : δ ≤ |u - p| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu_mid
      rcases hu_mid with hlt | hgt <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
    have hkl_nn := InformationTheory.binaryKLDiv_nonneg hu hp
    have hkl_ub := binaryKLDiv_upper_bound hu hp
    have hsq_le : (u - p) ^ 2 ≤ 1 := by
      have : |u - p| ≤ 1 := abs_le.2 ⟨by linarith [hu.1, hp.2], by linarith [hu.2, hp.1]⟩
      nlinarith [abs_nonneg (u - p), sq_abs (u - p)]
    have hquad_nn : 0 ≤ (u - p) ^ 2 / (2 * p * (1 - p)) :=
      div_nonneg (sq_nonneg _) (by nlinarith [hp.1, hp.2])
    have hquad_ub : (u - p) ^ 2 / (2 * p * (1 - p)) ≤ 1 / (2 * p * (1 - p)) :=
      div_le_div_of_nonneg_right hsq_le (by nlinarith [hp.1, hp.2])
    have hlhs : |InformationTheory.binaryKLDiv u p - (u - p) ^ 2 / (2 * p * (1 - p))| ≤
        -Real.log p - Real.log (1 - p) + 1 / (2 * p * (1 - p)) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h1_le : 1 ≤ |u - p| ^ 3 / δ ^ 3 :=
      (one_le_div (pow_pos hδ_pos 3)).2 (pow_le_pow_left₀ hδ_pos.le hdist 3)
    calc |InformationTheory.binaryKLDiv u p - (u - p) ^ 2 / (2 * p * (1 - p))|
        ≤ (-Real.log p - Real.log (1 - p) + 1 / (2 * p * (1 - p))) * (|u - p| ^ 3 / δ ^ 3) :=
          (hlhs.trans_eq (mul_one _).symm).trans (mul_le_mul_of_nonneg_left h1_le (by linarith))
      _ = C_out * |u - p| ^ 3 := by dsimp [C_out]; ring
      _ ≤ (max C_in C_out + 1) * |u - p| ^ 3 := mul_le_mul_of_nonneg_right
          (by linarith [le_max_right C_in C_out] : C_out ≤ max C_in C_out + 1) (by positivity)

end AnalyticExpansions

/-! ### 2. Weak screening, unshifted-intercept obstruction, and Bayes-consistent intercept -/

section WeakScreeningAndIntercept

/-- Totalization-safe equivalence between `0 < u ∧ u < 1 ∧ logit u = x` and
`u = Real.sigmoid x`. -/
@[simp]
theorem mem_Ioo_and_logit_eq_iff_eq_sigmoid {u x : ℝ} :
    (0 < u ∧ u < 1) ∧ logit u = x ↔ u = Real.sigmoid x := by
  refine ⟨fun ⟨hu, hlog⟩ ↦ by rw [← hlog, sigmoid_logit hu], fun heq ↦ ?_⟩
  subst heq; exact ⟨⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩, logit_sigmoid x⟩

/-- Literal unshifted weak-screening assumption (`asmp:weak-screening`, `eq:logit-local`):
$\eta(Z) \in (0, 1)$ and $\mathrm{logit}(\eta(Z)) = \mathrm{logit}(p) + \varepsilon G$ almost
surely with $\mathbb{P}(T = \mathrm{true}) = p \in (0, 1)$, $\mathbb{E}[G] = 0$,
$\mathbb{E}[G^2] = 1$, $\mathbb{E}[|G|^3] < \infty$, and atomless score law $P_\# G$. -/
def IsUnshiftedWeakScreening {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (G : Ω → ℝ) (p ε : ℝ) : Prop :=
  p ∈ Set.Ioo 0 1 ∧ 0 ≤ ε ∧ Measurable T ∧ Measurable Z ∧ Measurable G ∧
    P.real {ω | T ω = true} = p ∧
    (∀ᵐ ω ∂P, bayesScore P T Z (Z ω) ∈ Set.Ioo 0 1 ∧
      logit (bayesScore P T Z (Z ω)) = logit p + ε * G ω) ∧
    (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
    Integrable (fun ω ↦ |G ω| ^ 3) P ∧ Continuous (cdf (P.map G))

lemma isUnshiftedWeakScreening_def {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (G : Ω → ℝ) (p ε : ℝ) :
    IsUnshiftedWeakScreening P T Z G p ε =
      (p ∈ Set.Ioo 0 1 ∧ 0 ≤ ε ∧ Measurable T ∧ Measurable Z ∧ Measurable G ∧
        P.real {ω | T ω = true} = p ∧
        (∀ᵐ ω ∂P, bayesScore P T Z (Z ω) ∈ Set.Ioo 0 1 ∧
          logit (bayesScore P T Z (Z ω)) = logit p + ε * G ω) ∧
        (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
        Integrable (fun ω ↦ |G ω| ^ 3) P ∧ Continuous (cdf (P.map G))) := by rfl

@[simp]
theorem isUnshiftedWeakScreening_iff {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    {P : Measure Ω} {T : Ω → Bool} {Z : Ω → 𝓩} {G : Ω → ℝ} {p ε : ℝ} :
    IsUnshiftedWeakScreening P T Z G p ε ↔
      p ∈ Set.Ioo 0 1 ∧ 0 ≤ ε ∧ Measurable T ∧ Measurable Z ∧ Measurable G ∧
        P.real {ω | T ω = true} = p ∧
        (∀ᵐ ω ∂P, bayesScore P T Z (Z ω) ∈ Set.Ioo 0 1 ∧
          logit (bayesScore P T Z (Z ω)) = logit p + ε * G ω) ∧
        (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
        Integrable (fun ω ↦ |G ω| ^ 3) P ∧ Continuous (cdf (P.map G)) := by rfl

private lemma integrable_id_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hcube : Integrable (fun g : ℝ ↦ |g| ^ 3) μ) : Integrable (fun g : ℝ ↦ g) μ :=
  ((integrable_const (1 : ℝ)).add hcube).mono' aestronglyMeasurable_id
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]
      by_cases hg : |g| ≤ 1
      · linarith [pow_nonneg (abs_nonneg g) 3]
      · push Not at hg; linarith [pow_le_pow_right₀ hg.le (by norm_num : 1 ≤ 3)])

private lemma integrable_sq_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hcube : Integrable (fun g : ℝ ↦ |g| ^ 3) μ) : Integrable (fun g : ℝ ↦ g ^ 2) μ :=
  ((integrable_const (1 : ℝ)).add hcube).mono' (continuous_pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g), Pi.add_apply, ← sq_abs]
      by_cases hg : |g| ≤ 1
      · have hle : |g| ^ 2 ≤ 1 := by nlinarith [abs_nonneg g]
        linarith [pow_nonneg (abs_nonneg g) 3]
      · push Not at hg; linarith [pow_le_pow_right₀ hg.le (by norm_num : 2 ≤ 3)])

private lemma integrable_sigmoid_affine (μ : Measure ℝ) [IsFiniteMeasure μ] (s ε : ℝ) :
    Integrable (fun g : ℝ ↦ Real.sigmoid (s + ε * g)) μ :=
  Integrable.of_bound (continuous_sigmoid.comp
    (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g ↦
      by rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _)

/-- Under any standardized score law $\mu_G$ with $\mathbb{E}[G] = 0$, $\mathbb{E}[G^2] = 1$, and
$\mathbb{E}[|G|^3] < \infty$, if $p \in (0, 1)$ and $p \neq 1 / 2$, then
$\int \sigma(\mathrm{logit}(p) + \varepsilon g) \, d\mu_G(g) \neq p$ for all sufficiently small
$\varepsilon > 0$. -/
theorem integral_sigmoid_logit_ne_self_near_zero {μ_G : Measure ℝ} [IsProbabilityMeasure μ_G]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hp_ne : p ≠ 1 / 2)
    (hmean : ∫ g, g ∂μ_G = 0) (hsq : ∫ g, g ^ 2 ∂μ_G = 1)
    (hcube : Integrable (fun g ↦ |g| ^ 3) μ_G) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∫ g, Real.sigmoid (logit p + ε * g) ∂μ_G ≠ p := by
  have hint1 := integrable_id_of_integrable_abs_cube hcube
  have hint2 := integrable_sq_of_integrable_abs_cube hcube
  let κ : ℝ := p * (1 - p) * (1 - 2 * p)
  have hκ_pos : 0 < |κ| := abs_pos.2 (mul_ne_zero (mul_ne_zero hp.1.ne' (sub_pos.2 hp.2).ne')
    (fun h ↦ hp_ne (by linarith)))
  let M3 : ℝ := ∫ g, |g| ^ 3 ∂μ_G
  have hM3_nn : 0 ≤ M3 := integral_nonneg fun _ ↦ by positivity
  refine ⟨|κ| / (M3 + 1), div_pos hκ_pos (by linarith), fun ε hε heq ↦ ?_⟩
  let R : ℝ → ℝ := fun g ↦ Real.sigmoid (logit p + ε * g) - p -
    p * (1 - p) * (ε * g) - (1 / 2) * κ * (ε * g) ^ 2
  have hR_bound : ∀ g : ℝ, |R g| ≤ (1 / 6) * ε ^ 3 * |g| ^ 3 := fun g ↦ by
    have hc := sigmoid_cubic_taylor_bound (logit p) (ε * g)
    rw [sigmoid_logit hp, abs_mul, abs_of_pos hε.1] at hc
    have : (1 / 6) * (ε * |g|) ^ 3 = (1 / 6) * ε ^ 3 * |g| ^ 3 := by ring
    dsimp [R, κ]; linarith
  have hi_sig := integrable_sigmoid_affine μ_G (logit p) ε
  have hi_lin : Integrable (fun g ↦ (p * (1 - p) * ε) * g) μ_G := hint1.const_mul _
  have hi_quad : Integrable (fun g ↦ ((1 / 2) * κ * ε ^ 2) * g ^ 2) μ_G := hint2.const_mul _
  have h12 : Integrable (fun g ↦ Real.sigmoid (logit p + ε * g) - p) μ_G :=
    hi_sig.sub (integrable_const p)
  have h123 : Integrable (fun g ↦ Real.sigmoid (logit p + ε * g) - p - (p * (1 - p) * ε) * g)
      μ_G := h12.sub hi_lin
  have hR_int : Integrable R μ_G :=
    (h123.sub hi_quad).congr (Filter.Eventually.of_forall fun g ↦ by dsimp [R]; ring)
  have hR_eq : ∫ g, R g ∂μ_G =
      (∫ g, Real.sigmoid (logit p + ε * g) ∂μ_G) - p - (1 / 2) * κ * ε ^ 2 := by
    rw [show R = fun g ↦ (Real.sigmoid (logit p + ε * g) - p - (p * (1 - p) * ε) * g) -
        ((1 / 2) * κ * ε ^ 2) * g ^ 2 by ext g; dsimp [R]; ring,
      integral_sub h123 hi_quad, integral_sub h12 hi_lin,
      integral_sub hi_sig (integrable_const p), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hmean, hsq]
    ring
  have habs_int : |∫ g, R g ∂μ_G| ≤ (1 / 6) * ε ^ 3 * M3 :=
    (show |∫ g, R g ∂μ_G| ≤ ∫ g, |R g| ∂μ_G by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R).trans
      ((integral_mono hR_int.abs (hcube.const_mul _) hR_bound).trans_eq (integral_const_mul _ _))
  rw [hR_eq, heq, sub_self, zero_sub, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (sq_pos_of_pos hε.1)] at habs_int
  have hεM3 : ε * M3 < |κ| := by
    nlinarith [(lt_div_iff₀ (by linarith : 0 < M3 + 1)).1 hε.2, hε.1, hM3_nn]
  nlinarith [sq_pos_of_pos hε.1, mul_lt_mul_of_pos_left hεM3 (sq_pos_of_pos hε.1)]

/-- Near-zero obstruction to literal unshifted weak screening (`asmp:weak-screening`): for any
$p \in (0, 1)$ with $p \neq 1 / 2$ and any standardized score distribution $\mu_G$, there exists
$\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$, no probability space
$(\Omega, P)$ and variables $(T, Z, G)$ with $P_\# G = \mu_G$ can satisfy
`IsUnshiftedWeakScreening P T Z G p ε`. -/
theorem not_exists_unshiftedWeakScreening_near_zero {μ_G : Measure ℝ} [IsProbabilityMeasure μ_G]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hp_ne : p ≠ 1 / 2)
    (hmean : ∫ g, g ∂μ_G = 0) (hsq : ∫ g, g ^ 2 ∂μ_G = 1)
    (hcube : Integrable (fun g ↦ |g| ^ 3) μ_G) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      ∀ {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
        (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Bool) (Z : Ω → 𝓩) (G : Ω → ℝ),
        P.map G = μ_G → ¬ IsUnshiftedWeakScreening P T Z G p ε := by
  obtain ⟨ε₀, hε₀, hne⟩ := integral_sigmoid_logit_ne_self_near_zero hp hp_ne hmean hsq hcube
  refine ⟨ε₀, hε₀, fun ε hε {Ω 𝓩} _ _ P _ T Z G hmap hunsh ↦ hne ε hε ?_⟩
  rcases isUnshiftedWeakScreening_iff.1 hunsh with ⟨_, _, hT, hZ, hG, hp_eq, hlog_ae, _⟩
  have hae : (fun ω ↦ bayesScore P T Z (Z ω)) =ᵐ[P] fun ω ↦ Real.sigmoid (logit p + ε * G ω) :=
    hlog_ae.mono fun ω hω ↦ mem_Ioo_and_logit_eq_iff_eq_sigmoid.1 hω
  rw [← hmap, integral_map hG.aemeasurable (by fun_prop), ← integral_congr_ae hae,
    integral_bayesScore_eq P hT hZ, hp_eq]

/-- Explicit continuous counterexample to unshifted `eq:logit-local` at $p = 1 / 4$ and
$\varepsilon = 1 / 4$ under $G \sim \mathrm{Uniform}[-\sqrt{3}, \sqrt{3}]$: $\mu_G$ is a
continuous standardized score law ($\mathbb{E}[G] = 0$, $\mathbb{E}[G^2] = 1$,
$\mathbb{E}[|G|^3] < \infty$), yet $\int \sigma(\mathrm{logit}(1 / 4) + \frac{1}{4} g) \,
d\mu_G(g) > 1 / 4$, ruling out `IsUnshiftedWeakScreening` at $(p, \varepsilon) = (1 / 4, 1 / 4)$.
-/
theorem exists_unshiftedWeakScreening_counterexample :
    ∃ μ_G : Measure ℝ, IsProbabilityMeasure μ_G ∧ Continuous (cdf μ_G) ∧
      (∫ g, g ∂μ_G = 0) ∧ (∫ g, g ^ 2 ∂μ_G = 1) ∧ Integrable (fun g ↦ |g| ^ 3) μ_G ∧
      (1 / 4 : ℝ) < ∫ g, Real.sigmoid (logit (1 / 4) + (1 / 4) * g) ∂μ_G ∧
      ∀ {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
        (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Bool) (Z : Ω → 𝓩) (G : Ω → ℝ),
        P.map G = μ_G → ¬ IsUnshiftedWeakScreening P T Z G (1 / 4) (1 / 4) := by
  let r : ℝ := √3
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_lt_two : r < 2 := by nlinarith [hr_pos, hr_sq]
  let S : Set ℝ := Set.Icc (-r) r
  let μ_G : Measure ℝ := (ENNReal.ofReal (2 * r))⁻¹ • volume.restrict S
  have hvol_S : volume S = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc, show r - -r = 2 * r by ring]
  have hprob : IsProbabilityMeasure μ_G := ⟨by
    simp only [μ_G, smul_apply, Measure.restrict_apply_univ, hvol_S, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top⟩
  have hcont_cdf : Continuous (cdf μ_G) := (continuous_cdf_iff_nullSingletonClass μ_G).2 ⟨fun x ↦
    by
      rw [show μ_G = (ENNReal.ofReal (2 * r))⁻¹ • volume.restrict S from rfl, smul_apply,
        Measure.restrict_apply (measurableSet_singleton x), smul_eq_mul, mul_eq_zero]
      exact Or.inr (measure_mono_null Set.inter_subset_left (measure_singleton x))⟩
  have hint_eq : ∀ {f : ℝ → ℝ}, Continuous f →
      ∫ g, f g ∂μ_G = (2 * r)⁻¹ * ∫ g in -r..r, f g := fun {f} _ ↦ by
    rw [show μ_G = (ENNReal.ofReal (2 * r))⁻¹ • volume.restrict (Set.Icc (-r) r) from rfl,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hmean : ∫ g, g ∂μ_G = 0 := by
    rw [hint_eq (f := fun g ↦ g) continuous_id, integral_id, show r ^ 2 - (-r) ^ 2 = 0 by ring]
    simp
  have hsq : ∫ g, g ^ 2 ∂μ_G = 1 := by
    rw [hint_eq (f := fun g ↦ g ^ 2) (continuous_pow 2), integral_pow,
      show r ^ (2 + 1) = 3 * r by rw [pow_succ, hr_sq],
      show (-r) ^ (2 + 1) = -(3 * r) by rw [pow_succ, neg_sq, hr_sq]; ring]
    field_simp [hr_pos.ne']; ring
  have hcube : Integrable (fun g ↦ |g| ^ 3) μ_G :=
    ((continuous_abs.pow 3).integrableOn_Icc : Integrable (fun g ↦ |g| ^ 3) (volume.restrict S))
      |>.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by linarith)).ne')
  have hp_mem : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let s0 : ℝ := logit (1 / 4)
  have hs0_eq : s0 = -Real.log 3 := by
    dsimp [s0]; rw [logit_def, show (1 / 4 : ℝ) / (1 - 1 / 4) = 3⁻¹ by norm_num, Real.log_inv]
  have hlog3_gt_one : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hlog3_lt_two : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  let m0 : ℝ := Real.sigmoid (-3) * (1 - Real.sigmoid (-1 / 2)) * (1 - 2 * Real.sigmoid (-1 / 2))
  have hsig_half_lt : Real.sigmoid (-1 / 2) < 1 / 2 := by
    simpa [Real.sigmoid_zero] using Real.sigmoid_strictMono (by norm_num : (-1 / 2 : ℝ) < 0)
  have hm0_pos : 0 < m0 := mul_pos (mul_pos (Real.sigmoid_pos _) (by linarith)) (by linarith)
  have hm0_le : ∀ x ∈ Set.Icc (-3) (-1 / 2), m0 ≤ sigmoidDeriv2 x := fun x hx ↦ by
    have hx_ge := Real.sigmoid_monotone hx.1; have hx_le := Real.sigmoid_monotone hx.2
    dsimp [m0, sigmoidDeriv2, sigmoidDeriv1]
    exact mul_le_mul (mul_le_mul hx_ge (by linarith) (by linarith) (Real.sigmoid_nonneg x))
      (by linarith) (by linarith) (mul_nonneg (Real.sigmoid_nonneg x)
        (sub_nonneg.2 (Real.sigmoid_le_one x)))
  have hlow_pt : ∀ g ∈ S, (1 / 4 : ℝ) + (3 / 16 : ℝ) * ((1 / 4) * g) +
      (m0 / 2) * ((1 / 4) * g) ^ 2 ≤ Real.sigmoid (s0 + (1 / 4) * g) := fun g hg ↦ by
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero, add_zero, zero_pow (by norm_num), mul_zero, add_zero, mul_zero, add_zero]
      dsimp [s0]; rw [sigmoid_logit hp_mem]
    · have hne : s0 ≠ s0 + (1 / 4) * g := fun h ↦ hg0 (by linarith)
      obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
        (contDiff_sigmoid.contDiffOn.of_le le_top)
      have hpoly : taylorWithinEval Real.sigmoid 1 (Set.uIcc s0 (s0 + (1 / 4) * g)) s0
          (s0 + (1 / 4) * g) = (1 / 4 : ℝ) + (3 / 16 : ℝ) * ((1 / 4) * g) := by
        rw [TauCeti.taylorWithinEval_uIcc_eq_univ hne (contDiff_sigmoid.contDiffAt.of_le le_top)]
        simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial_zero,
          Nat.cast_one, zero_add, pow_one, smul_eq_mul, add_sub_cancel_left,
          iteratedDerivWithin_univ, iteratedDeriv_one, Real.deriv_sigmoid]
        dsimp [s0]; rw [sigmoid_logit hp_mem]; ring
      have hc_in : c ∈ Set.Icc (-3) (-1 / 2) := Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith [hg.1, hg.2], by linarith [hg.1, hg.2]⟩ (Set.uIoo_subset_uIcc_self hc)
      have h2_ge : m0 ≤ iteratedDeriv 2 Real.sigmoid c :=
        iteratedDeriv_sigmoid_123.2.1 ▸ hm0_le c hc_in
      rw [hpoly, sub_eq_iff_eq_add, show iteratedDeriv (1 + 1) Real.sigmoid c *
          (s0 + (1 / 4) * g - s0) ^ (1 + 1) / ((Nat.factorial (1 + 1) : ℕ) : ℝ) =
          (iteratedDeriv 2 Real.sigmoid c / 2) * ((1 / 4) * g) ^ 2 by
        rw [Nat.factorial]; norm_num; ring] at hrem
      nlinarith [sq_nonneg ((1 / 4) * g)]
  have hae_S : ∀ᵐ g ∂μ_G, g ∈ S := by
    rw [ae_iff, show μ_G = (ENNReal.ofReal (2 * r))⁻¹ • volume.restrict S from rfl, smul_apply,
      Measure.restrict_apply' measurableSet_Icc, smul_eq_mul, mul_eq_zero]
    exact Or.inr (by rw [show {a : ℝ | a ∉ S} ∩ S = ∅ from Set.compl_inter_self S, measure_empty])
  have hint_low : (1 / 4 : ℝ) + (m0 / 32) ≤ ∫ g, Real.sigmoid (s0 + (1 / 4) * g) ∂μ_G := by
    let L : ℝ → ℝ := fun g ↦ (1 / 4 : ℝ) + (3 / 64) * g + (m0 / 32) * g ^ 2
    have h1 : Integrable (fun g : ℝ ↦ (3 / 64) * g) μ_G :=
      (integrable_id_of_integrable_abs_cube hcube).const_mul (3 / 64)
    have h2 : Integrable (fun g : ℝ ↦ (m0 / 32) * g ^ 2) μ_G :=
      (integrable_sq_of_integrable_abs_cube hcube).const_mul (m0 / 32)
    have ha1 : Integrable (fun g : ℝ ↦ (1 / 4 : ℝ) + (3 / 64) * g) μ_G :=
      (integrable_const (1 / 4 : ℝ)).add h1
    have hL_val : ∫ g, L g ∂μ_G = (1 / 4 : ℝ) + m0 / 32 := by
      dsimp [L]; rw [integral_add ha1 h2, integral_add (integrable_const _) h1, integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul, hmean, hsq]; ring
    exact hL_val ▸ integral_mono_ae (ha1.add h2) (integrable_sigmoid_affine μ_G s0 (1 / 4))
      (hae_S.mono fun g hg ↦ by have h := hlow_pt g hg; dsimp [L]; linarith)
  have hstrict : (1 / 4 : ℝ) < ∫ g, Real.sigmoid (logit (1 / 4) + (1 / 4) * g) ∂μ_G := by
    linarith [hm0_pos, hint_low]
  refine ⟨μ_G, hprob, hcont_cdf, hmean, hsq, hcube, hstrict,
    fun {Ω 𝓩} _ _ P _ T Z G hmap hunsh ↦ hstrict.ne' ?_⟩
  rcases isUnshiftedWeakScreening_iff.1 hunsh with ⟨_, _, hT, hZ, hG, hp_eq, hlog_ae, _⟩
  rw [← hmap, integral_map hG.aemeasurable (by fun_prop),
    ← integral_congr_ae (hlog_ae.mono fun ω hω ↦ mem_Ioo_and_logit_eq_iff_eq_sigmoid.1 hω),
    integral_bayesScore_eq P hT hZ, hp_eq]


end WeakScreeningAndIntercept

end Papers.arxiv_2602_09127
