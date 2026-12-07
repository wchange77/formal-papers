module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A.
   Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Beamforming Design for
   Pinching Antenna Systems with Multiple Receive Antennas", arXiv:2509.02166 (v1),
   https://arxiv.org/abs/2509.02166. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2509_02166.CentralPlacement
public import Papers.arxiv_2509_02166.PhaseAlignment
public import Papers.arxiv_2509_02166.SlidingWindow
public import Papers.arxiv_2509_02166.SystemModel
public import Papers.arxiv_2509_02166.TwoStagePlacement

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Cone Bounds and Simulation Geometry Estimates

This module establishes polar-angle clustering bounds, sliding-window pair selection identities,
and concrete phase-delay bounds for the numerical simulation configuration ($N = 3$, $M = 2$,
$c = 3 \times 10^8\,\mathrm{m/s}$, $f_c = 30\,\mathrm{GHz}$, $n_{\mathrm{eff}} = 1.5$,
$d = 4\,\mathrm{m}$, $\tilde{x} = [9.9, 10.1]$) in Zhou, Xiao, Liu, Tegos, Diamantoulakis, and
Karagiannidis (`arXiv:2509.02166v1`), under standard Lean axioms.

## Main declarations

* `sum_exp_polar_bound`, `lt_of_im_mul_conj_pos`,
  `select_pair_eq_midpoint_of_isMinRangeSelection`, `selectList_pair_eq_midpoint`,
  `select_pair_eq_midpoint`: complex phasor cone-preservation bounds, cross-product phase
  ordering, and exact two-antenna midpoint selection for `IsMinRangeSelection`,
  `slidingWindowSelectList`, and `slidingWindowSelect`.
* `simC`, `simFc`, `simNeff`, `simD`, `simXTilde`, `simIdeal`, `simPhi`, `simF`, `simStepBound`:
  simulation parameters, ideal guided-wavelength target coordinates, exact phase expansion, and
  stepwise convergence tolerances.
* `simThetaDeriv_bounds`, `simF_sum_bounds`, `simF_diff_strictMono`, `simF_abs_le_of_dist`,
  `simOrder_props`, `zStart_right_of_sub`, `zStart_left_of_add`: `phaseDerivApprox` slope bounds,
  channel amplitude symmetry, and branch-index evaluations used in the simulation convergence proof.

## Source correspondence

* Two-antenna clustered phase-alignment and simulation configuration: Section III.B–C and
  Section IV of `arXiv:2509.02166v1`.
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators

/-! ### Complex Phasor Cone Bounds and Pair Midpoint Selection -/

private lemma exp_neg_I_re (x : ℝ) : (Complex.exp (-Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma exp_neg_I_im (x : ℝ) : (Complex.exp (-Complex.I * (x : ℂ))).im = -Real.sin x := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma exp_I_im (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

private lemma abs_sin_le_tan_mul_cos {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hδ : |δ| ≤ α) : |Real.sin δ| ≤ Real.tan α * Real.cos δ := by
  rcases abs_le.mp hδ with ⟨h1, h2⟩
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan : |Real.tan δ| ≤ Real.tan α := by
    refine abs_le.mpr ⟨?_,
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hα⟩ h2⟩
    simpa [Real.tan_neg] using
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  rw [show Real.sin δ = Real.tan δ * Real.cos δ by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne'], abs_mul, abs_of_pos hcos]
  exact mul_le_mul_of_nonneg_right htan hcos.le

private lemma cone_polar_bound {α Θ : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) {w : ℂ}
    (hre : 0 < w.re) (him : |w.im| ≤ Real.tan α * w.re)
    (hw : w = (‖w‖ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ))) :
    ∃ q : ℤ, |Θ - 2 * (q : ℝ) * Real.pi| ≤ α := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set q₀ : ℤ := ⌊Θ / (2 * Real.pi)⌋; set φ : ℝ := Θ - 2 * (q₀ : ℝ) * Real.pi
  have hφ0 : 0 ≤ φ := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (Θ / (2 * Real.pi)))]
  have hφ2pi : φ < 2 * Real.pi := by
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (Θ / (2 * Real.pi)))]
  have hwφ : w = (‖w‖ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := hw.trans <| by
    rw [show -Complex.I * (Θ : ℂ) =
        -Complex.I * (φ : ℂ) + ((-q₀ : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
      dsimp only [φ]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hre_eq : w.re = ‖w‖ * Real.cos φ := by
    conv_lhs => rw [hwφ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_neg_I_re]
    ring
  have him_eq : w.im = -(‖w‖ * Real.sin φ) := by
    conv_lhs => rw [hwφ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_neg_I_re,
      exp_neg_I_im]
    ring
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
  have hcos : 0 < Real.cos φ := by nlinarith
  have hsin_le : |Real.sin φ| ≤ Real.tan α * Real.cos φ := by
    rw [hre_eq, him_eq, abs_neg, abs_mul, abs_of_pos hnorm] at him
    exact le_of_mul_le_mul_left (by linarith) hnorm
  by_cases hφ : φ ≤ Real.pi / 2
  · have hφ_lt : φ < Real.pi / 2 := lt_of_le_of_ne hφ fun h ↦ by simp [h] at hcos
    have htan : Real.tan φ ≤ Real.tan α := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos]; linarith [(abs_le.mp hsin_le).2]
    exact ⟨q₀, by rw [abs_of_nonneg hφ0]; exact
      (Real.strictMonoOn_tan.le_iff_le ⟨by linarith, hφ_lt⟩ ⟨by linarith, hα⟩).mp htan⟩
  · have h3pi : 3 * Real.pi / 2 < φ := by
      by_contra hle; push Not at hle
      linarith [Real.cos_nonneg_of_mem_Icc (x := Real.pi - φ) ⟨by linarith, by linarith⟩,
        Real.cos_pi_sub φ]
    have hcos' : 0 < Real.cos (φ - 2 * Real.pi) := by rwa [Real.cos_sub_two_pi]
    have htan : Real.tan (-α) ≤ Real.tan (φ - 2 * Real.pi) := by
      rw [Real.tan_neg, neg_le, Real.tan_eq_sin_div_cos, Real.sin_sub_two_pi,
        Real.cos_sub_two_pi, ← neg_div, div_le_iff₀ hcos]
      linarith [(abs_le.mp hsin_le).1]
    have hge := (Real.strictMonoOn_tan.le_iff_le ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).mp htan
    refine ⟨q₀ + 1, ?_⟩
    rw [show Θ - 2 * ((q₀ + 1 : ℤ) : ℝ) * Real.pi = φ - 2 * Real.pi by
      dsimp only [φ]; push_cast; ring, abs_of_neg (by linarith)]; linarith

private lemma exp_cone_term {α l δ : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hl : 0 < l) (hδ : |δ| ≤ α) :
    0 < ((l : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))).re ∧
    |((l : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))).im| ≤
      Real.tan α * ((l : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))).re := by
  rcases abs_le.mp hδ with ⟨h1, h2⟩
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have habs := abs_sin_le_tan_mul_cos hα0 hα hδ
  rw [show ((l : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))).re = l * Real.cos δ by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_neg_I_re]; ring,
    show ((l : ℂ) * Complex.exp (-Complex.I * (δ : ℂ))).im = -(l * Real.sin δ) by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_neg_I_re, exp_neg_I_im]; ring,
    abs_neg, abs_mul, abs_of_pos hl]
  exact ⟨mul_pos hl hcos, by nlinarith⟩

/-- Polar angle localization for finite phasor sums whose phases all lie within `α < π / 2` of
a reference angle `c`. -/
theorem sum_exp_polar_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {α l c : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) (hl : 0 < l) {θ : ι → ℝ}
    (hθ : ∀ i ∈ s, |θ i - c| ≤ α) :
    let w := ∑ i ∈ s, (l : ℂ) * Complex.exp (-Complex.I * (θ i : ℂ))
    0 < ‖w‖ ∧
      ∃ q : ℤ, |Classical.choose (exists_polar_neg_I w) - c - 2 * (q : ℝ) * Real.pi| ≤ α := by
  intro w; set W : ℂ := Complex.exp (Complex.I * (c : ℂ)) * w
  have hW_eq : W = ∑ i ∈ s, (l : ℂ) * Complex.exp (-Complex.I * ((θ i - c : ℝ) : ℂ)) := by
    dsimp only [W, w]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hre : 0 < W.re := by
    rw [hW_eq, Complex.re_sum]
    exact Finset.sum_pos (fun i hi ↦ (exp_cone_term hα0 hα hl (hθ i hi)).1) hs
  have him : |W.im| ≤ Real.tan α * W.re := by
    rw [hW_eq, Complex.im_sum, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦
      (exp_cone_term hα0 hα hl (hθ i hi)).2).trans_eq (Finset.mul_sum _ _ _).symm)
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [W, h0] at hre
  set Θ := Classical.choose (exists_polar_neg_I w)
  have hW_pol : W = (‖W‖ : ℂ) * Complex.exp (-Complex.I * ((Θ - c : ℝ) : ℂ)) := by
    have h0 := (exists_polar_neg_I w).choose_spec.2.2
    rw [show ‖W‖ = ‖w‖ by dsimp only [W]; rw [norm_mul,
      show Complex.I * (c : ℂ) = (c : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]]
    dsimp only [W]; conv_lhs => rw [h0]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  exact ⟨norm_pos_iff.mpr hw_ne, cone_polar_bound hα0 hα hre him hW_pol⟩

/-- Ordering of resultant phases of two equal-amplitude phasor sums when pairwise angle
differences satisfy positive sine and cosine bounds. -/
theorem lt_of_im_mul_conj_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {l : ℝ}
    (hl : 0 < l) {u v : ι → ℝ}
    (huv_pos : ∀ i ∈ s, ∀ j ∈ s, 0 < (u i - v i + (u j - v j)) / 2)
    (huv_lt : ∀ i ∈ s, ∀ j ∈ s, (u i - v i + (u j - v j)) / 2 < Real.pi)
    (huv_cos : ∀ i ∈ s, ∀ j ∈ s, |(u i + v i - (u j + v j)) / 2| ≤ Real.pi / 3)
    {r₀ r₁ φ₀ φ₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hz₀ : (∑ i ∈ s, (l : ℂ) * Complex.exp (Complex.I * (u i : ℂ))) =
      (r₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)))
    (hz₁ : (∑ i ∈ s, (l : ℂ) * Complex.exp (Complex.I * (v i : ℂ))) =
      (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hφ_diff : |φ₀ - φ₁| < Real.pi) : φ₁ < φ₀ := by
  set z₀ := ∑ i ∈ s, (l : ℂ) * Complex.exp (Complex.I * (u i : ℂ))
  set z₁ := ∑ i ∈ s, (l : ℂ) * Complex.exp (Complex.I * (v i : ℂ))
  have hstar : star z₁ = ∑ i ∈ s, (l : ℂ) * Complex.exp (-Complex.I * (v i : ℂ)) := by
    dsimp only [z₁]; rw [star_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]; ring
  have hprod : z₀ * star z₁ = ∑ i ∈ s, ∑ j ∈ s, ((l ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((u i - v j : ℝ) : ℂ)) := by
    rw [hstar]; dsimp only [z₀]; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_mul_mul_comm, ← Complex.exp_add, sq]; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hdouble : 2 * (z₀ * star z₁) = ∑ i ∈ s, ∑ j ∈ s, ((l ^ 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((u i - v j : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((u j - v i : ℝ) : ℂ))) := by
    rw [hprod, two_mul]; conv_lhs => arg 2; rw [Finset.sum_comm (s := s)]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have him_pos : 0 < (z₀ * star z₁).im := by
    have h2 : 0 < (2 * (z₀ * star z₁)).im := by
      rw [hdouble]; simp only [Complex.im_sum]
      refine Finset.sum_pos (fun i hi ↦ Finset.sum_pos (fun j hj ↦ ?_) hs) hs
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, exp_I_im, exp_I_im]
      simp only [zero_mul, add_zero]
      rw [Real.sin_add_sin, show (u i - v j + (u j - v i)) / 2 = (u i - v i + (u j - v j)) / 2 by
        ring, show (u i - v j - (u j - v i)) / 2 = (u i + v i - (u j + v j)) / 2 by ring]
      have hs_pos := Real.sin_pos_of_pos_of_lt_pi (huv_pos i hi j hj) (huv_lt i hi j hj)
      have hc := abs_le.mp (huv_cos i hi j hj)
      have hc_pos := Real.cos_pos_of_mem_Ioo
        (x := (u i + v i - (u j + v j)) / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      positivity
    linarith [show (2 * (z₀ * star z₁)).im = 2 * (z₀ * star z₁).im by simp [Complex.mul_im]]
  have hpolar_im : (z₀ * star z₁).im = r₀ * r₁ * Real.sin (φ₀ - φ₁) := by
    change z₀ = _ at hz₀; change z₁ = _ at hz₁
    rw [hz₀, hz₁, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    rw [show (r₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) *
        (Complex.exp (-Complex.I * (φ₁ : ℂ)) * (r₁ : ℂ)) =
        ((r₀ * r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ₀ - φ₁ : ℝ) : ℂ)) by
      rw [show (r₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) *
          (Complex.exp (-Complex.I * (φ₁ : ℂ)) * (r₁ : ℂ)) = ((r₀ : ℂ) * (r₁ : ℂ)) *
            (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₁ : ℂ))) by ring,
        ← Complex.exp_add]; congr 1
      · push_cast; ring
      · congr 1; push_cast; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_im]; ring
  have hsin_pos : 0 < Real.sin (φ₀ - φ₁) := by
    rw [hpolar_im] at him_pos; exact pos_of_mul_pos_right him_pos (mul_pos hr₀ hr₁).le
  by_contra hle; push Not at hle
  linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (sub_nonpos.mpr hle) (by linarith [(abs_lt.mp hφ_diff).1])]

/-- Exact two-antenna midpoint identification for any subset `S` solving `IsMinRangeSelection`
and lying in `⋃ m, X m`: when candidate sets `X 0`, `X 1` form 3-element arithmetic
progressions with closely spaced initial elements `a₀, a₁`, `S` equals `{a₀, a₁}` with midpoint
`(a₀ + a₁) / 2`. -/
theorem select_pair_eq_midpoint_of_isMinRangeSelection (X : Fin 2 → Finset ℝ) {S : Finset ℝ}
    {a₀ a₁ δ₀ δ₁ sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (_hδ₀ : 0 < δ₀) (hδ_lt : δ₀ < δ₁)
    (ha₀ : a₀ ∈ X 0) (ha₁ : a₁ ∈ X 1)
    (hX₀ : ∀ y ∈ X 0, ∃ j : Fin 3, y = a₀ + sgn * (j.1 : ℝ) * δ₀)
    (hX₁ : ∀ y ∈ X 1, ∃ j : Fin 3, y = a₁ + sgn * (j.1 : ℝ) * δ₁)
    (hord : 0 < sgn * (a₁ - a₀)) (hclose : 2 * (sgn * (a₁ - a₀)) < δ₀ - 2 * (δ₁ - δ₀))
    (hMin : IsMinRangeSelection X S)
    (hSub : (S : Set ℝ) ⊆ ⋃ m : Fin 2, (X m : Set ℝ))
    (hS : S.Nonempty) :
    midpointOfFinset S hS = (a₀ + a₁) / 2 := by
  set P : Finset ℝ := {a₀, a₁}
  have ha₀P : a₀ ∈ P := Finset.mem_insert_self a₀ _
  have ha₁P : a₁ ∈ P := Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)
  have hPcov : CoversAll X P := ⟨⟨a₀, ha₀P⟩, fun m ↦ by
    fin_cases m
    · exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀, ha₀P⟩⟩
    · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, ha₁P⟩⟩⟩
  have hPspan : finsetSpan P = sgn * (a₁ - a₀) := by
    rcases hsgn with rfl | rfl
    · refine (finsetSpan_eq_of_mem_bounds ha₀P ha₁P (fun x hx ↦ ?_) (fun x hx ↦ ?_)).trans (by ring)
      all_goals simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      all_goals rcases hx with rfl | rfl <;> linarith
    · refine (finsetSpan_eq_of_mem_bounds ha₁P ha₀P (fun x hx ↦ ?_) (fun x hx ↦ ?_)).trans (by ring)
      all_goals simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      all_goals rcases hx with rfl | rfl <;> linarith
  obtain ⟨hScov, hSmin⟩ := hMin
  have hSspan : finsetSpan S ≤ sgn * (a₁ - a₀) := (hSmin P hPcov).trans_eq hPspan
  obtain ⟨y₀, hy₀⟩ := hScov.2 0; rw [Finset.mem_inter] at hy₀
  obtain ⟨y₁, hy₁⟩ := hScov.2 1; rw [Finset.mem_inter] at hy₁
  obtain ⟨j₀, hj₀⟩ := hX₀ y₀ hy₀.1; obtain ⟨j₁, hj₁⟩ := hX₁ y₁ hy₁.1
  have hsgn_le : ∀ {u B : ℝ}, |u| ≤ B → sgn * u ≤ B := fun h ↦ by
    rcases hsgn with rfl | rfl <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have habs_y : |y₁ - y₀| ≤ sgn * (a₁ - a₀) := (abs_sub_le_finsetSpan hy₁.2 hy₀.2).trans hSspan
  have hle1 : sgn * (y₁ - y₀) ≤ sgn * (a₁ - a₀) := hsgn_le habs_y
  have hle2 : sgn * (y₀ - y₁) ≤ sgn * (a₁ - a₀) := hsgn_le (by rwa [abs_sub_comm])
  rw [hj₀, hj₁] at hle1 hle2
  rw [show sgn * ((a₁ + sgn * (j₁.1 : ℝ) * δ₁) - (a₀ + sgn * (j₀.1 : ℝ) * δ₀)) =
      sgn * (a₁ - a₀) + ((j₁.1 : ℝ) * δ₁ - (j₀.1 : ℝ) * δ₀) by rcases hsgn with rfl | rfl <;> ring]
    at hle1
  rw [show sgn * ((a₀ + sgn * (j₀.1 : ℝ) * δ₀) - (a₁ + sgn * (j₁.1 : ℝ) * δ₁)) =
      -(sgn * (a₁ - a₀)) + ((j₀.1 : ℝ) * δ₀ - (j₁.1 : ℝ) * δ₁) by
    rcases hsgn with rfl | rfl <;> ring] at hle2
  have hj_zero : j₀ = 0 ∧ j₁ = 0 := by
    fin_cases j₀ <;> fin_cases j₁ <;> simp at hle1 hle2 ⊢ <;> nlinarith
  rcases hj_zero with ⟨rfl, rfl⟩
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
    at hj₀ hj₁
  rcases hj₀ with rfl; rcases hj₁ with rfl
  have hSP : S = P := by
    ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hSub hw)
      fin_cases m
      · obtain ⟨j, rfl⟩ := hX₀ w hm
        have hwa' := hsgn_le ((abs_sub_le_finsetSpan hw hy₀.2).trans hSspan)
        rw [show sgn * ((y₀ + sgn * (j.1 : ℝ) * δ₀) - y₀) = (j.1 : ℝ) * δ₀ by
          rcases hsgn with rfl | rfl <;> ring] at hwa'
        fin_cases j; · simpa using ha₀P
        all_goals simp at hwa'; nlinarith
      · obtain ⟨j, rfl⟩ := hX₁ w hm
        have hwa' := hsgn_le ((abs_sub_le_finsetSpan hw hy₀.2).trans hSspan)
        rw [show sgn * ((y₁ + sgn * (j.1 : ℝ) * δ₁) - y₀) =
            sgn * (y₁ - y₀) + (j.1 : ℝ) * δ₁ by rcases hsgn with rfl | rfl <;> ring] at hwa'
        fin_cases j; · simpa using ha₁P
        all_goals simp at hwa'; nlinarith
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hy₀.2
      · exact hy₁.2
  have hpair : ∀ {u v : ℝ}, S = {u, v} → u ≤ v → midpointOfFinset S hS = (u + v) / 2 := by
    intro u v hSuv huv
    have hu : u ∈ S := hSuv ▸ Finset.mem_insert_self u _
    have hv : v ∈ S := hSuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hmax : S.max' hS = v := le_antisymm (Finset.max'_le S hS _ fun x hx ↦ by
        rw [hSuv] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> linarith) (Finset.le_max' S v hv)
    have hmin : S.min' hS = u := le_antisymm (Finset.min'_le S u hu)
      (Finset.le_min' S hS _ fun x hx ↦ by
        rw [hSuv] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> linarith)
    rw [midpointOfFinset_def, hmax, hmin]; ring
  rcases hsgn with rfl | rfl
  · exact hpair hSP (by linarith)
  · exact (hpair (hSP.trans (Finset.pair_comm y₀ y₁)) (by linarith)).trans (by ring)

/-- Exact two-antenna midpoint identification for `slidingWindowSelectList arr` on any sorted
permutation `arr` of `taggedCandidates X`. -/
theorem selectList_pair_eq_midpoint (X : Fin 2 → Finset ℝ) {arr : List (ℝ × Fin 2)}
    {a₀ a₁ δ₀ δ₁ sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hδ₀ : 0 < δ₀) (hδ_lt : δ₀ < δ₁)
    (ha₀ : a₀ ∈ X 0) (ha₁ : a₁ ∈ X 1)
    (hX₀ : ∀ y ∈ X 0, ∃ j : Fin 3, y = a₀ + sgn * (j.1 : ℝ) * δ₀)
    (hX₁ : ∀ y ∈ X 1, ∃ j : Fin 3, y = a₁ + sgn * (j.1 : ℝ) * δ₁)
    (hord : 0 < sgn * (a₁ - a₀)) (hclose : 2 * (sgn * (a₁ - a₀)) < δ₀ - 2 * (δ₁ - δ₀))
    (hPerm : arr.Perm (taggedCandidates X))
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hS : (slidingWindowSelectList arr).Nonempty) :
    midpointOfFinset (slidingWindowSelectList arr) hS = (a₀ + a₁) / 2 :=
  select_pair_eq_midpoint_of_isMinRangeSelection X hsgn hδ₀ hδ_lt ha₀ ha₁ hX₀ hX₁ hord hclose
    (isMinRangeSelection_slidingWindowSelectList (by decide : 0 < 2)
      (fun m ↦ by
        fin_cases m
        · exact ⟨a₀, ha₀⟩
        · exact ⟨a₁, ha₁⟩)
      hPerm hSorted)
    (slidingWindowSelectList_subset_iUnion hPerm) hS

/-- Exact two-antenna midpoint identification: when candidate sets `X 0`, `X 1` form 3-element
arithmetic progressions with closely spaced initial elements `a₀, a₁`, `slidingWindowSelect X`
returns `{a₀, a₁}` with midpoint `(a₀ + a₁) / 2`. -/
theorem select_pair_eq_midpoint (X : Fin 2 → Finset ℝ) {a₀ a₁ δ₀ δ₁ sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hδ₀ : 0 < δ₀) (hδ_lt : δ₀ < δ₁)
    (ha₀ : a₀ ∈ X 0) (ha₁ : a₁ ∈ X 1)
    (hX₀ : ∀ y ∈ X 0, ∃ j : Fin 3, y = a₀ + sgn * (j.1 : ℝ) * δ₀)
    (hX₁ : ∀ y ∈ X 1, ∃ j : Fin 3, y = a₁ + sgn * (j.1 : ℝ) * δ₁)
    (hord : 0 < sgn * (a₁ - a₀)) (hclose : 2 * (sgn * (a₁ - a₀)) < δ₀ - 2 * (δ₁ - δ₀))
    (hS : (slidingWindowSelect X).Nonempty) :
    midpointOfFinset (slidingWindowSelect X) hS = (a₀ + a₁) / 2 :=
  selectList_pair_eq_midpoint X hsgn hδ₀ hδ_lt ha₀ ha₁ hX₀ hX₁ hord hclose
    (sortedCandidates_perm X) (pairwise_sortedCandidates X) hS

/-! ### Simulation Configuration Constants and Geometry Bounds -/

/-- Simulation speed of light `3 × 10^8` m/s. -/
noncomputable def simC : ℝ := 3e8
/-- Simulation carrier frequency `30` GHz. -/
noncomputable def simFc : ℝ := 3e10
/-- Simulation waveguide effective refractive index `1.5`. -/
noncomputable def simNeff : ℝ := 3 / 2
/-- Simulation user vertical distance `4` m. -/
noncomputable def simD : ℝ := 4
/-- Simulation two-antenna receive array `![9.9, 10.1]`. -/
noncomputable def simXTilde : Fin 2 → ℝ := ![9.9, 10.1]
/-- Ideal guided-wavelength grid positions `10 + (n - 1) / 150`. -/
noncomputable def simIdeal (n : Fin 3) : ℝ := 10 + ((n.1 : ℝ) - 1) * (1 / 150)

/-- Exact channel phase delay at user antenna `m` for the simulation configuration. -/
noncomputable def simPhi (m : Fin 2) (y : ℝ) : ℝ :=
  channelPhaseDelay simC simFc simNeff simD 0 y (simXTilde m)

/-- Nonlinear free-space path-length phase residual relative to `y = 10`. -/
noncomputable def simF (m : Fin 2) (y : ℝ) : ℝ :=
  200 * Real.pi *
    (Real.sqrt ((simXTilde m - y) ^ 2 + 16) - Real.sqrt ((simXTilde m - 10) ^ 2 + 16))

/-- Stepwise deviation tolerance bound for the `N = 3` simulation placement. -/
noncomputable def simStepBound : ℕ → ℝ
  | 0 => 0
  | 1 => 2 / 10000
  | _ => 5 / 10000

/-- Definitional unfolding of `simC`. -/
theorem simC_def : simC = 3e8 := rfl
/-- Definitional unfolding of `simFc`. -/
theorem simFc_def : simFc = 3e10 := rfl
/-- Definitional unfolding of `simNeff`. -/
theorem simNeff_def : simNeff = 3 / 2 := rfl
/-- Definitional unfolding of `simD`. -/
theorem simD_def : simD = 4 := rfl
/-- Definitional unfolding of `simXTilde`. -/
theorem simXTilde_def : simXTilde = ![9.9, 10.1] := rfl
/-- Definitional unfolding of `simIdeal`. -/
theorem simIdeal_def (n : Fin 3) : simIdeal n = 10 + ((n.1 : ℝ) - 1) * (1 / 150) := rfl
/-- Definitional unfolding of `simPhi`. -/
theorem simPhi_def (m : Fin 2) (y : ℝ) :
    simPhi m y = channelPhaseDelay simC simFc simNeff simD 0 y (simXTilde m) := rfl
/-- Definitional unfolding of `simF`. -/
theorem simF_def (m : Fin 2) (y : ℝ) :
    simF m y = 200 * Real.pi *
      (Real.sqrt ((simXTilde m - y) ^ 2 + 16) - Real.sqrt ((simXTilde m - 10) ^ 2 + 16)) := rfl

/-- Value of `simStepBound` at `0`. -/
@[simp] theorem simStepBound_zero : simStepBound 0 = 0 := rfl
/-- Value of `simStepBound` at `1`. -/
@[simp] theorem simStepBound_one : simStepBound 1 = 2 / 10000 := rfl
/-- Value of `simStepBound` at `2`. -/
@[simp] theorem simStepBound_two : simStepBound 2 = 5 / 10000 := rfl

/-- Positivity and basic parameter bounds for the simulation constants. -/
theorem simParams_pos : 0 < simC ∧ 0 < simFc ∧ 1 ≤ simNeff ∧ 0 < simD := by
  rw [simC_def, simFc_def, simNeff_def, simD_def]; norm_num

/-- Free-space wavelength `λ = 1 / 100` m for the simulation constants. -/
theorem simLambda_eq : freeSpaceWavelength simC simFc = 1 / 100 := by
  rw [freeSpaceWavelength_def]; unfold simC simFc; norm_num

/-- Guided wavelength `λ_g = 1 / 150` m for the simulation constants. -/
theorem simLambdaG_eq : guidedWavelength simC simFc simNeff = 1 / 150 := by
  rw [guidedWavelength_def, freeSpaceWavelength_def]; unfold simC simFc simNeff; norm_num

/-- Linear-plus-residual decomposition of `simPhi m y` around `y = 10`. -/
theorem simPhi_eq (m : Fin 2) (y : ℝ) :
    simPhi m y = simPhi 0 10 + 300 * Real.pi * (y - 10) + simF m y := by
  have h10 : simPhi m 10 = simPhi 0 10 := by
    fin_cases m
    · rfl
    · unfold simPhi; rw [channelPhaseDelay_eq_sqrt, channelPhaseDelay_eq_sqrt]
      norm_num [simXTilde, simD]
  rw [← h10]
  unfold simPhi simF
  rw [channelPhaseDelay_eq_sqrt, channelPhaseDelay_eq_sqrt, simLambda_eq, simLambdaG_eq]
  simp only [simD, sub_zero]; ring_nf

private lemma abs_sqrt_sub_sqrt_le {A B : ℝ} (hA : 16 ≤ A) (hB : 16 ≤ B) :
    |Real.sqrt A - Real.sqrt B| ≤ |A - B| / 8 := by
  have hrA : 4 ≤ Real.sqrt A := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hrB : 4 ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hprod : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ A), Real.sq_sqrt (by linarith : 0 ≤ B)]
  have habs : |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) = |A - B| := by
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt A + Real.sqrt B), ← abs_mul, hprod]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  nlinarith [abs_nonneg (Real.sqrt A - Real.sqrt B)]

/-- Quadratic upper and nonnegativity lower bounds on `simF 0 y + simF 1 y`. -/
theorem simF_sum_bounds (y : ℝ) :
    0 ≤ simF 0 y + simF 1 y ∧ simF 0 y + simF 1 y ≤ 50 * Real.pi * (y - 10) ^ 2 := by
  set A := (99 / 10 - y) ^ 2 + 16; set B := (101 / 10 - y) ^ 2 + 16; set C : ℝ := 1601 / 100
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by norm_num [C]
  have hsum_eq : A + B = 2 * C + 2 * (y - 10) ^ 2 := by dsimp only [A, B, C]; ring
  have hAB : C ^ 2 ≤ A * B := by
    rw [show A * B = C ^ 2 + (3198 / 100) * (y - 10) ^ 2 + (y - 10) ^ 4 by
      dsimp only [A, B, C]; ring]
    nlinarith [sq_nonneg (y - 10), sq_nonneg ((y - 10) ^ 2)]
  have hsqrtAB : C ≤ Real.sqrt (A * B) := (Real.sqrt_sq hC0).symm.trans_le (Real.sqrt_le_sqrt hAB)
  have hlow : 2 * Real.sqrt C ≤ Real.sqrt A + Real.sqrt B := by
    have hsq : (2 * Real.sqrt C) ^ 2 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
      calc (2 * Real.sqrt C) ^ 2 = 4 * C := by rw [mul_pow, Real.sq_sqrt hC0]; ring
        _ ≤ A + B + 2 * Real.sqrt (A * B) := by nlinarith [sq_nonneg (y - 10)]
        _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0, Real.sqrt_mul hA0]; ring
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B, Real.sqrt_nonneg C]
  have hC4 : 4 ≤ Real.sqrt C :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt (by norm_num [C]))
  have hhigh : Real.sqrt A + Real.sqrt B ≤ 2 * Real.sqrt C + (y - 10) ^ 2 / 4 := by
    have hsq : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ (2 * Real.sqrt C + (y - 10) ^ 2 / 4) ^ 2 := by
      calc (Real.sqrt A + Real.sqrt B) ^ 2 ≤ 2 * (A + B) := by
            nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B), Real.sq_sqrt hA0, Real.sq_sqrt hB0]
        _ = 4 * Real.sqrt C ^ 2 + 4 * (y - 10) ^ 2 := by rw [hsum_eq, Real.sq_sqrt hC0]; ring
        _ ≤ (2 * Real.sqrt C + (y - 10) ^ 2 / 4) ^ 2 := by
            nlinarith [sq_nonneg (y - 10), sq_nonneg ((y - 10) ^ 2)]
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B, Real.sqrt_nonneg C, sq_nonneg (y - 10)]
  rw [show simF 0 y + simF 1 y = 200 * Real.pi * ((Real.sqrt A + Real.sqrt B) - 2 * Real.sqrt C) by
    unfold simF; norm_num [simXTilde]; dsimp only [A, B, C]; norm_num; ring]
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma slope_diff_pos (y : ℝ) :
    0 < (y - 99 / 10) / Real.sqrt ((99 / 10 - y) ^ 2 + 16) -
      (y - 101 / 10) / Real.sqrt ((101 / 10 - y) ^ 2 + 16) := by
  set a := y - 99 / 10; set b := y - 101 / 10
  set r₀ := Real.sqrt ((99 / 10 - y) ^ 2 + 16); set r₁ := Real.sqrt ((101 / 10 - y) ^ 2 + 16)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hsq₀ : r₀ ^ 2 = a ^ 2 + 16 := by dsimp only [r₀, a]; rw [Real.sq_sqrt (by positivity)]; ring
  have hsq₁ : r₁ ^ 2 = b ^ 2 + 16 := by dsimp only [r₁, b]; rw [Real.sq_sqrt (by positivity)]; ring
  have hba : b < a := by dsimp only [a, b]; linarith
  rw [sub_pos, div_lt_div_iff₀ hr₁ hr₀]
  by_cases hb : 0 < b
  · have : (b * r₀) ^ 2 < (a * r₁) ^ 2 := by rw [mul_pow, mul_pow, hsq₀, hsq₁]; nlinarith
    nlinarith [mul_pos hb hr₀, mul_pos (by linarith : 0 < a) hr₁]
  · by_cases ha : 0 ≤ a
    · rcases eq_or_lt_of_le (not_lt.mp hb) with hb0 | hb0
      · rw [hb0, zero_mul]; exact mul_pos (by linarith) hr₁
      · nlinarith [mul_neg_of_neg_of_pos hb0 hr₀, mul_nonneg ha hr₁.le]
    · push Not at ha
      have : (a * r₁) ^ 2 < (b * r₀) ^ 2 := by rw [mul_pow, mul_pow, hsq₀, hsq₁]; nlinarith
      nlinarith [mul_neg_of_neg_of_pos ha hr₁, mul_neg_of_neg_of_pos (by linarith : b < 0) hr₀,
        show b < 0 by linarith]

/-- Strict monotonicity of the inter-antenna phase residual difference `simF 0 - simF 1`. -/
theorem simF_diff_strictMono : StrictMono (fun y ↦ simF 0 y - simF 1 y) := by
  rw [show (fun y ↦ simF 0 y - simF 1 y) = (fun y ↦ simPhi 0 y - simPhi 1 y) from by
    ext y; rw [simPhi_eq 0 y, simPhi_eq 1 y]; ring]
  refine strictMono_of_deriv_pos fun y ↦ ?_
  have hp := simParams_pos
  have hneff : 0 < simNeff := by linarith [hp.2.2.1]
  have hd0 := hasDerivAt_channelPhaseDelay simC simFc simNeff simD 0 (simXTilde 0)
    hp.1 hp.2.1 hneff hp.2.2.2 y
  have hd1 := hasDerivAt_channelPhaseDelay simC simFc simNeff simD 0 (simXTilde 1)
    hp.1 hp.2.1 hneff hp.2.2.2 y
  rw [show (fun y ↦ simPhi 0 y - simPhi 1 y) =
      (fun y ↦ channelPhaseDelay simC simFc simNeff simD 0 y (simXTilde 0)) -
      (fun y ↦ channelPhaseDelay simC simFc simNeff simD 0 y (simXTilde 1)) from rfl,
    (hd0.sub hd1).deriv]
  rw [phaseDerivExact_def, phaseDerivExact_def]
  rw [dist_paPoint_uePoint, dist_paPoint_uePoint, simLambda_eq, simLambdaG_eq]
  simp only [simD]; norm_num [simXTilde]; have hsd := slope_diff_pos y; nlinarith [Real.pi_pos]

/-- Approximated phase-derivative bounds (`phaseDerivApprox`) and ordering near `x = 10` for the
simulation array. -/
theorem simThetaDeriv_bounds {y : ℝ} (hy1 : 9979 / 1000 ≤ y) (hy2 : y ≤ 10028 / 1000) :
    let θ' := fun m : Fin 2 ↦ phaseDerivApprox simC simFc simNeff simD y (simXTilde m)
    (∀ m : Fin 2, |θ' m - 300 * Real.pi| ≤ 7 * Real.pi) ∧
      (∀ m : Fin 2, 293 * Real.pi ≤ θ' m ∧ θ' m ≤ 307 * Real.pi) ∧ θ' 1 < θ' 0 := by
  intro θ'
  have hθ'_eq : ∀ m : Fin 2, θ' m = 50 * Real.pi * (y - simXTilde m) + 300 * Real.pi := by
    intro m; dsimp only [θ']; rw [phaseDerivApprox_def, simLambda_eq, simLambdaG_eq]
    simp only [simD]; ring_nf
  have habs : ∀ m : Fin 2, |θ' m - 300 * Real.pi| ≤ 7 * Real.pi := by
    intro m; rw [hθ'_eq m, add_sub_cancel_right, abs_mul, abs_of_pos (by positivity)]
    have hym : |y - simXTilde m| ≤ 14 / 100 := by
      fin_cases m <;> norm_num [simXTilde] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [Real.pi_pos]
  refine ⟨habs, fun m ↦ ⟨by linarith [(abs_le.mp (habs m)).1],
    by linarith [(abs_le.mp (habs m)).2]⟩, ?_⟩
  rw [hθ'_eq 0, hθ'_eq 1]; norm_num [simXTilde]; linarith [Real.pi_pos]

/-- Linear bound on `|simF m y|` in terms of distance `|y - 10| ≤ B ≤ 15 / 1000`. -/
theorem simF_abs_le_of_dist {y B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ 15 / 1000)
    (hy : |y - 10| ≤ B) (m : Fin 2) :
    |simF m y| ≤ ((11 / 2) * B) * Real.pi := by
  unfold simF; rw [abs_mul, abs_of_pos (by positivity)]
  have hsq := abs_sqrt_sub_sqrt_le
    (by linarith [sq_nonneg (simXTilde m - y)] : 16 ≤ (simXTilde m - y) ^ 2 + 16)
    (by linarith [sq_nonneg (simXTilde m - 10)] : 16 ≤ (simXTilde m - 10) ^ 2 + 16)
  have hy_b := abs_le.mp hy
  have hid : ((simXTilde m - y) ^ 2 + 16) - ((simXTilde m - 10) ^ 2 + 16) =
      (y - 10) * (y + 10 - 2 * simXTilde m) := by ring
  have h2 : |y + 10 - 2 * simXTilde m| ≤ 22 / 100 := by
    fin_cases m <;> norm_num [simXTilde] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum : |((simXTilde m - y) ^ 2 + 16) - ((simXTilde m - 10) ^ 2 + 16)| ≤ (22 / 100) * B := by
    rw [hid, abs_mul]; exact (mul_le_mul hy h2 (abs_nonneg _) hB0).trans_eq (by ring)
  nlinarith [Real.pi_pos]

/-- Monotonicity of `simStepBound` on `0 ≤ j ≤ k ≤ 2`. -/
theorem simStepBound_mono {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2) :
    simStepBound j ≤ simStepBound k := by
  interval_cases k <;> interval_cases j <;> norm_num [simStepBound]

/-- Explicit values of `placementOrder 3`. -/
theorem simOrder_val (j : Fin 3) :
    placementOrder 3 j = match j.1 with
      | 0 => ⟨1, by omega⟩
      | 1 => ⟨2, by omega⟩
      | _ => ⟨0, by omega⟩ := by
  fin_cases j <;> decide

/-- Placement order, inward neighbor, and sign properties for steps `k = 0, 1` with `N = 3`. -/
theorem simOrder_props {k : ℕ} (hk : k ≤ 1) :
    let kFin : Fin 3 := ⟨k + 1, by omega⟩
    let n := placementOrder 3 kFin
    let prev := inwardNeighborIndex n (placementOrder_ne_centerIndex (Nat.succ_pos k))
    prev = ⟨1, by omega⟩ ∧
    (k = 0 → centerIndex 3 < n.1 ∧ n = ⟨2, by omega⟩ ∧ (n.1 : ℤ) - 1 = 1) ∧
    (k = 1 → n.1 < centerIndex 3 ∧ n = ⟨0, by omega⟩ ∧ (n.1 : ℤ) - 1 = -1) := by
  have hc3 : centerIndex 3 = 1 := by decide
  interval_cases k
  · have hn : placementOrder 3 ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
      (simOrder_val ⟨1, by omega⟩).trans rfl
    dsimp only; rw [inwardNeighborIndex_of_gt _ _ (by rw [hn, hc3]; decide)]
    refine ⟨by ext; dsimp only; rw [hn]; decide, fun _ ↦ ⟨?_, hn, ?_⟩, fun h ↦ by omega⟩
    · rw [hn, hc3]; decide
    · rw [hn]; decide
  · have hn : placementOrder 3 ⟨2, by omega⟩ = ⟨0, by omega⟩ :=
      (simOrder_val ⟨2, by omega⟩).trans rfl
    dsimp only; rw [inwardNeighborIndex_of_lt _ _ (by rw [hn, hc3]; decide)]
    refine ⟨by ext; dsimp only; rw [hn], fun h ↦ by omega, fun _ ↦ ⟨?_, hn, ?_⟩⟩
    · rw [hn, hc3]; decide
    · rw [hn]; decide

/-- Range of the first two ideal grid coordinates `simIdeal (placementOrder 3 j)` (`j ≤ 1`). -/
theorem simOrder_past_props {j : ℕ} (hj : j ≤ 1) :
    let n := placementOrder 3 ⟨j, by omega⟩
    10 ≤ simIdeal n ∧ simIdeal n ≤ 10 + 1 / 150 := by
  dsimp only; rw [simOrder_val]; interval_cases j <;> norm_num [simIdeal]

/-- Evaluation of `zStart` on the right branch from a residue representation
`θs - Θ = -2 q π - Δ`. -/
theorem zStart_right_of_sub (Θ θs Δ : ℝ) (q : ℤ)
    (hΔ0 : 0 < Δ) (hΔ2 : Δ < 2 * Real.pi)
    (heq : θs - Θ = 2 * ((-q : ℤ) : ℝ) * Real.pi - Δ) :
    zStart Θ θs true = -q := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl : ⌊(θs - Θ) / (2 * Real.pi)⌋ = -q - 1 := by
    rw [Int.floor_eq_iff, le_div_iff₀ h2pi, div_lt_iff₀ h2pi, heq]
    push_cast; constructor <;> linarith
  rw [zStart_def]
  simp only [↓reduceIte, hfl]
  ring

/-- Evaluation of `zStart` on the left branch from a residue representation
`θs - Θ = -2 q π + Δ`. -/
theorem zStart_left_of_add (Θ θs Δ : ℝ) (q : ℤ)
    (hΔ0 : 0 < Δ) (hΔ2 : Δ < 2 * Real.pi)
    (heq : θs - Θ = 2 * ((-q : ℤ) : ℝ) * Real.pi + Δ) :
    zStart Θ θs false = -q := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hcl : ⌈(θs - Θ) / (2 * Real.pi)⌉ = -q + 1 := by
    rw [Int.ceil_eq_iff, div_le_iff₀ h2pi, lt_div_iff₀ h2pi, heq]
    push_cast; constructor <;> linarith
  rw [zStart_def]
  simp only [Bool.false_eq_true, ↓reduceIte, hcl]
  ring

/-- Symmetry of approximated path losses across the two simulation user antennas. -/
theorem simPathLoss_eq :
    ∀ m : Fin 2, approxPathLoss simC simFc simD 10 (simXTilde m) =
      approxPathLoss simC simFc simD 10 (simXTilde 0) := fun m ↦ by
  fin_cases m
  · rfl
  · rw [approxPathLoss_def, approxPathLoss_def]; norm_num [simXTilde]

/-- Symmetric array verification for `simXTilde` around `x = 10` on `[9.9, 10.1]`. -/
theorem simXTilde_props :
    (∀ m : Fin 2, simXTilde m ∈ Set.Icc (99 / 10 : ℝ) (101 / 10)) ∧
    IsSymmetricArray simXTilde 10 := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;> fin_cases m <;> norm_num [simXTilde, Fin.rev]

end Papers.arxiv_2509_02166
