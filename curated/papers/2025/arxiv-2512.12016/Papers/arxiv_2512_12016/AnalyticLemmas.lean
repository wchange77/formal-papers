module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v2),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12016.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PaperLib.Statistics.Sequential.InformationBound
import Mathlib.Tactic

/-!
# Binary KL Divergence, Bounded-Increment Sequence Norms, and Analytic Envelopes

This module establishes the binary Kullback–Leibler divergence properties of Appendix B, the
bounded-increment `ℓ^p`-to-`ℓ^1` sequence inequality, the algebraic bootstrap lemma, and the
real-analytic optimization bounds (including counterexamples and sharp repairs for the log-power
optimization lemma) used across Sections II–IV of Mevan Wijewardena, Kamiar Asgari, and Michael J.
Neely, *Bandit-Based Rate Adaptation for a Single-Server Queue* (`arXiv:2512.12016v2`).

## Main declarations

* `Papers.«arxiv-2512.12016».binaryKLDiv_antitoneOn_Icc_left`,
  `binaryKLDiv_monotoneOn_Icc_left`, `binaryKLDiv_le_sq_div`, `binaryKLDiv_le_sq_div_two_mul`:
  Monotonicity and quadratic upper bounds for binary KL divergence.
* `Papers.«arxiv-2512.12016».rpow_sum_rpow_le_of_step_le_one`: `ℓ^p`-to-`ℓ^1` inequality for
  nonnegative sequences starting at `0` with unit-bounded increments.
* `Papers.«arxiv-2512.12016».rpow_le_of_rpow_le_add_mul`: Algebraic bootstrap inequality for
  `X^d ≤ a + b X^(d-1)`.
* `Papers.«arxiv-2512.12016».logPowDiv_le_global`, `isGreatest_logPowDiv_Ici_one`,
  `counterexample_max_expabc_gt_exp`, `counterexample_max_expabc_lt_one`: Repaired optimization of
  `log^a(bx) / x^c` on `[1, ∞)` together with counterexamples to the unamended appendix formula.
* `Papers.«arxiv-2512.12016».stage2_log_poly_le`, `strictAntiOn_eightyTwo_log_pow_four_div`,
  `log_inv_pow_four_div_rpow_le`: Logarithmic envelope and monotonicity bounds for the known-slack
  analysis.

## Source correspondence

* Lemma `\label{lemma:bern_KL}` (`main.tex:1095-1111`) -> `binaryKLDiv_antitoneOn_Icc_left`,
  `binaryKLDiv_monotoneOn_Icc_left`, `binaryKLDiv_le_sq_div`
* Lemma `\label{lemma:max_expabc}` (`main.tex:1115-1117`) -> `logPowDiv_le_global`,
  `isGreatest_logPowDiv_Ici_one`, `counterexample_max_expabc_gt_exp`,
  `counterexample_max_expabc_lt_one`
* Lemma `\label{lemma:q_pow_bnd}` (`main.tex:524-530`, `1286-1322`) ->
  `rpow_sum_rpow_le_of_step_le_one`
* Lemma `\label{lemma:abX_lemma}` (`main.tex:554-559`, `1331-1338`) ->
  `rpow_le_of_rpow_le_add_mul`
* Lemma `\label{lem:decreasing-for-H-large}` (`main.tex:2294-2332`) ->
  `stage2_log_poly_le`, `strictAntiOn_eightyTwo_log_pow_four_div`
* Lemma `\label{lem:log4}` (`main.tex:2384-2425`) -> `log_inv_pow_four_div_rpow_le`

## Formalization notes

* In Lemma `\label{lemma:max_expabc}` (`main.tex:1115-1117`), the stated maximum of
  `f(x) = log^a(bx) / x^c` on `[1, ∞)` is `max{log^a(b)/c, b^c (a/(ce))^a}`. When `b > e^(a/c)`
  (for example `a = 1, b = e^2, c = 2`), `f` is strictly decreasing on `[1, ∞)` so its true maximum
  is `f(1) = log^a(b)`, whereas the unconstrained stationary value `b^c (a/(ce))^a` occurs at
  `x = e^(a/c)/b < 1` and strictly exceeds `f(1)` (and the first branch also carries a stray `/c`);
  when `0 < b < 1` and `a` is an even integer (for example `a = 2, b = e^(-2), c = 2`), `f(1)` can
  strictly exceed the claimed formula as well. All downstream applications in Appendix C.1 evaluate
  `b = 2` with `2 x ≥ 1` and require only the universal upper bound `f(x) ≤ b^c (a/(ce))^a`, which
  holds unconditionally whenever `b x ≥ 1` (`logPowDiv_le_global`), alongside the exact maximum on
  `[1, ∞)` for `b ≥ 1` (`isGreatest_logPowDiv_Ici_one`).
-/

public section

namespace Papers.arxiv_2512_12016

open MeasureTheory ProbabilityTheory Finset

/-! ### Binary Kullback–Leibler divergence monotonicity and quadratic bounds -/

private lemma convexOn_binaryKLDiv_left {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ InformationTheory.binaryKLDiv x c) := by
  have heq : Set.EqOn (fun x ↦ InformationTheory.binaryKLDiv x c)
      (fun x ↦ x * Real.log x + (1 - x) * Real.log (1 - x) +
        ((-Real.log c) * x + (-Real.log (1 - c)) * (1 - x))) (Set.Icc 0 1) := by
    intro x hx
    dsimp only
    rw [InformationTheory.binaryKLDiv_def]
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [Real.log_inv]
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · simp [Real.log_inv]
      · rw [Real.log_div hx0.ne' hc0.ne', Real.log_div (by linarith) (by linarith)]
        ring
  refine ConvexOn.congr ?_ heq.symm
  have hconv_s : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have h1 : ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ x * Real.log x) :=
    Real.convexOn_mul_log.subset Set.Icc_subset_Ici_self hconv_s
  have h2 : ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ (1 - x) * Real.log (1 - x)) := by
    refine ⟨hconv_s, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hx.2])
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hy.2])
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination -hab
    dsimp only
    simp only [smul_eq_mul]
    rw [hlin]
    simpa [smul_eq_mul] using Real.convexOn_mul_log.2 hx' hy' ha hb hab
  have h3 : ConvexOn ℝ (Set.Icc 0 1)
      (fun x ↦ (-Real.log c) * x + (-Real.log (1 - c)) * (1 - x)) := by
    refine ⟨hconv_s, fun x _ y _ a b _ _ hab ↦ ?_⟩
    dsimp only
    simp only [smul_eq_mul]
    have hlin : (-Real.log c) * (a * x + b * y) + (-Real.log (1 - c)) * (1 - (a * x + b * y)) =
        a * ((-Real.log c) * x + (-Real.log (1 - c)) * (1 - x)) +
        b * ((-Real.log c) * y + (-Real.log (1 - c)) * (1 - y)) := by
      linear_combination Real.log (1 - c) * hab
    exact hlin.le
  exact (h1.add h2).add h3

/-- For fixed `c ∈ (0, 1)`, `x ↦ binaryKLDiv x c` is nonincreasing on `[0, c]`. -/
theorem binaryKLDiv_antitoneOn_Icc_left {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    AntitoneOn (fun x ↦ InformationTheory.binaryKLDiv x c) (Set.Icc 0 c) := by
  have hconv := convexOn_binaryKLDiv_left hc0 hc1
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (hx.2.trans_eq rfl) with rfl | hxc
  · have : y = x := le_antisymm hy.2 hxy
    subst this
    exact le_rfl
  · let θ : ℝ := (y - x) / (c - x)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hy.2])
    have hy_comb : (1 - θ) * x + θ * c = y := by
      dsimp [θ]
      have hne : c - x ≠ 0 := by linarith
      field_simp
      ring
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hc1.le⟩
    have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hsum1 : (1 - θ) + θ = 1 := by ring
    have hle := hconv.2 hx_mem hc_mem h1θ hθ0 hsum1
    simp only [smul_eq_mul, hy_comb, InformationTheory.binaryKLDiv_self, mul_zero, add_zero] at hle
    have hnn : 0 ≤ InformationTheory.binaryKLDiv x c :=
      InformationTheory.binaryKLDiv_nonneg hx_mem ⟨hc0, hc1⟩
    calc InformationTheory.binaryKLDiv y c
        ≤ (1 - θ) * InformationTheory.binaryKLDiv x c := hle
      _ ≤ 1 * InformationTheory.binaryKLDiv x c :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = InformationTheory.binaryKLDiv x c := one_mul _

/-- For fixed `c ∈ (0, 1)`, `x ↦ binaryKLDiv x c` is nondecreasing on `[c, 1]`. -/
theorem binaryKLDiv_monotoneOn_Icc_left {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    MonotoneOn (fun x ↦ InformationTheory.binaryKLDiv x c) (Set.Icc c 1) := by
  have hconv := convexOn_binaryKLDiv_left hc0 hc1
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (hx.1.trans hxy) with hyc | hcy
  · have : x = y := by linarith [hx.1]
    subst this
    exact le_rfl
  · let θ : ℝ := (x - c) / (y - c)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hx.1]) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hx_comb : (1 - θ) * c + θ * y = x := by
      dsimp [θ]
      have hne : y - c ≠ 0 := by linarith
      field_simp
      ring
    have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le.trans hy.1, hy.2⟩
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hsum1 : (1 - θ) + θ = 1 := by ring
    have hle := hconv.2 hc_mem hy_mem h1θ hθ0 hsum1
    simp only [smul_eq_mul, hx_comb, InformationTheory.binaryKLDiv_self, mul_zero, zero_add] at hle
    have hnn : 0 ≤ InformationTheory.binaryKLDiv y c :=
      InformationTheory.binaryKLDiv_nonneg hy_mem ⟨hc0, hc1⟩
    calc InformationTheory.binaryKLDiv x c
        ≤ θ * InformationTheory.binaryKLDiv y c := hle
      _ ≤ 1 * InformationTheory.binaryKLDiv y c :=
          mul_le_mul_of_nonneg_right hθ1 hnn
      _ = InformationTheory.binaryKLDiv y c := one_mul _

/-- Chi-squared upper bound `binaryKLDiv a b ≤ (a - b)^2 / (b (1 - b))` for `a, b ∈ (0, 1)`. -/
theorem binaryKLDiv_le_sq_div {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    InformationTheory.binaryKLDiv a b ≤ (a - b) ^ 2 / (b * (1 - b)) := by
  rw [InformationTheory.binaryKLDiv_def]
  have hlog1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have hlog2 : Real.log ((1 - a) / (1 - b)) ≤ (1 - a) / (1 - b) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  calc a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))
      ≤ a * (a / b - 1) + (1 - a) * ((1 - a) / (1 - b) - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog1 ha0.le)
          (mul_le_mul_of_nonneg_left hlog2 (by linarith))
    _ = (a - b) ^ 2 / (b * (1 - b)) := by
        have hb0' : b ≠ 0 := hb0.ne'
        have hb1' : 1 - b ≠ 0 := by linarith
        field_simp
        ring

/-- Refined quadratic upper bound `binaryKLDiv a b ≤ (b - a)^2 / (2 a (1 - b))` for
`0 < a ≤ b < 1`. -/
theorem binaryKLDiv_le_sq_div_two_mul {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    InformationTheory.binaryKLDiv a b ≤ (b - a) ^ 2 / (2 * a * (1 - b)) := by
  let g : ℝ → ℝ := fun t ↦ (t - a) ^ 2 / (2 * a * (1 - b)) - InformationTheory.binaryKLDiv a t
  have hg_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt g ((t - a) / (a * (1 - b)) - (t - a) / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hquad : HasDerivAt (fun x ↦ (x - a) ^ 2 / (2 * a * (1 - b)))
        ((t - a) / (a * (1 - b))) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 := (h1.pow 2).div_const (2 * a * (1 - b))
      have hval : (2 : ℕ) * (t - a) ^ (2 - 1) * 1 / (2 * a * (1 - b)) =
          (t - a) / (a * (1 - b)) := by
        have ha_ne : a ≠ 0 := ha0.ne'
        have hb_ne : 1 - b ≠ 0 := by linarith
        push_cast
        field_simp
      rw [hval] at h2
      exact h2
    have hkl_eq : ∀ᶠ x in nhds t,
        InformationTheory.binaryKLDiv a x =
          a * Real.log a - a * Real.log x + (1 - a) * Real.log (1 - a) -
            (1 - a) * Real.log (1 - x) := by
      have hopen : Set.Ioo (0 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds ht0 ht1
      filter_upwards [hopen] with x hx
      rw [InformationTheory.binaryKLDiv_def, Real.log_div ha0.ne' hx.1.ne',
        Real.log_div (by linarith) (by linarith [hx.2])]
      ring
    have hkl_deriv : HasDerivAt (InformationTheory.binaryKLDiv a) ((t - a) / (t * (1 - t))) t := by
      have h1 : HasDerivAt (fun x ↦ a * Real.log a - a * Real.log x +
          (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - x))
          ((t - a) / (t * (1 - t))) t := by
        have hd1 := ((hasDerivAt_const t (a * Real.log a)).sub
          ((Real.hasDerivAt_log ht0.ne').const_mul a)).add
          (hasDerivAt_const t ((1 - a) * Real.log (1 - a)))
        have hd2 : HasDerivAt (fun x ↦ (1 - a) * Real.log (1 - x))
            ((1 - a) * (-1 / (1 - t))) t := by
          have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
            have h0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
            have h0' : (0 : ℝ) - 1 = -1 := by norm_num
            rw [h0'] at h0
            exact h0
          have hlog := (Real.hasDerivAt_log (by linarith : 1 - t ≠ 0)).comp t hsub
          have hmul := hlog.const_mul (1 - a)
          have hval : (1 - a) * ((1 - t)⁻¹ * -1) = (1 - a) * (-1 / (1 - t)) := by ring
          rw [hval] at hmul
          exact hmul
        have hsub12 := hd1.sub hd2
        have hval : 0 - a * t⁻¹ + 0 - (1 - a) * (-1 / (1 - t)) = (t - a) / (t * (1 - t)) := by
          have ht0' : t ≠ 0 := ht0.ne'
          have ht1' : 1 - t ≠ 0 := by linarith
          field_simp
          ring
        rw [hval] at hsub12
        exact hsub12
      exact h1.congr_of_eventuallyEq hkl_eq
    exact hquad.sub hkl_deriv
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc a b := interior_subset ht
    rw [(hg_deriv t ht_mem).deriv, sub_nonneg]
    have hta : 0 ≤ t - a := by linarith [ht_mem.1]
    have hden1 : 0 < a * (1 - b) := mul_pos ha0 (by linarith)
    have hden2 : a * (1 - b) ≤ t * (1 - t) :=
      mul_le_mul ht_mem.1 (by linarith [ht_mem.2]) (by linarith) (by linarith [ht_mem.1])
    exact div_le_div_of_nonneg_left hta hden1 hden2
  have hga : g a = 0 := by simp [g, InformationTheory.binaryKLDiv_self]
  have hgb := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rw [hga] at hgb
  dsimp [g] at hgb
  linarith

/-! ### Bounded-increment `ℓ^p`-to-`ℓ^1` inequality and polynomial bootstrap -/

/-- For a nonnegative sequence `x_1, ..., x_n` with `x_1 = 0`, `|x_i - x_{i+1}| ≤ 1`, and `p ≥ 2`,
`(∑_{t=1}^n x_t^p)^(1/p) ≤ 2^((p-1)/(2p)) (∑_{t=1}^n x_t)^((p+1)/(2p))`. -/
theorem rpow_sum_rpow_le_of_step_le_one {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} {p : ℝ}
    (hp : 2 ≤ p) (hx_nn : ∀ t ∈ Icc 1 n, 0 ≤ x t) (hx1 : x 1 = 0)
    (hstep : ∀ i, 1 ≤ i → i < n → |x i - x (i + 1)| ≤ 1) :
    (∑ t ∈ Icc 1 n, x t ^ p) ^ (1 / p) ≤
      (2 : ℝ) ^ ((p - 1) / (2 * p)) *
        (∑ t ∈ Icc 1 n, x t) ^ ((p + 1) / (2 * p)) := by
  let S : ℝ := ∑ t ∈ Icc 1 n, x t
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun t ht ↦ hx_nn t ht
  obtain ⟨tStar, htStar_mem, htStar_max⟩ :=
    exists_mem_eq_sup' (nonempty_Icc.mpr hn) x
  let M : ℝ := x tStar
  have hM_le : ∀ t ∈ Icc 1 n, x t ≤ M := fun t ht ↦ by
    dsimp [M]
    rw [← htStar_max]
    exact le_sup' x ht
  have hM_nn : 0 ≤ M := hx_nn tStar htStar_mem
  have hback : ∀ k < tStar, M - (k : ℝ) ≤ x (tStar - k) := by
    intro k hk
    induction k with
    | zero => simp [M]
    | succ j ih =>
      have hj_lt : j < tStar := by omega
      have hprev := ih hj_lt
      have hidx1 : 1 ≤ tStar - (j + 1) := by omega
      have hidx2 : tStar - (j + 1) < n := by
        obtain ⟨_, ht2⟩ := mem_Icc.mp htStar_mem
        omega
      have hsucc : tStar - (j + 1) + 1 = tStar - j := by omega
      have habs := hstep (tStar - (j + 1)) hidx1 hidx2
      rw [hsucc, abs_le] at habs
      push_cast
      linarith [habs.1]
  have hM_lt_tStar : M ≤ ((tStar - 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le (mem_Icc.mp htStar_mem).1 with h1 | hgt
    · have : tStar = 1 := h1.symm
      simp [M, this, hx1]
    · have hb := hback (tStar - 1) (by omega)
      have hsub : tStar - (tStar - 1) = 1 := by omega
      rw [hsub, hx1] at hb
      linarith
  let s : ℕ := Nat.ceil M
  have hs_le : s ≤ tStar - 1 := Nat.ceil_le.mpr hM_lt_tStar
  have hM_sq_le : M ^ 2 ≤ 2 * S := by
    let emb : ℕ ↪ ℕ :=
      ⟨fun k ↦ if k < s then tStar - k else k + tStar + 1, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb <;> omega⟩
    have hemb_apply : ∀ k < s, emb k = tStar - k := fun k hk ↦ by
      change (if k < s then tStar - k else k + tStar + 1) = tStar - k
      simp [hk]
    have hmap_sub : (range s).map emb ⊆ Icc 1 n := by
      intro idx hidx
      simp only [Finset.mem_map, Finset.mem_range] at hidx
      obtain ⟨k, hk, rfl⟩ := hidx
      rw [hemb_apply k hk]
      obtain ⟨ht1, ht2⟩ := mem_Icc.mp htStar_mem
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_sub : ∑ k ∈ range s, x (tStar - k) ≤ S := by
      calc ∑ k ∈ range s, x (tStar - k)
          = ∑ k ∈ range s, x (emb k) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              rw [hemb_apply k hk]
        _ = ∑ idx ∈ (range s).map emb, x idx := (Finset.sum_map _ _ _).symm
        _ ≤ ∑ t ∈ Icc 1 n, x t := Finset.sum_le_sum_of_subset_of_nonneg hmap_sub
              fun t ht _ ↦ hx_nn t ht
    have hsum_arith :
        (∑ k ∈ range s, (M - (k : ℝ))) = (s : ℝ) * M - (s : ℝ) * ((s : ℝ) - 1) / 2 := by
      induction s with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hlower : (s : ℝ) * M - (s : ℝ) * ((s : ℝ) - 1) / 2 ≤ S := by
      rw [← hsum_arith]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hsum_sub
      rw [Finset.mem_range] at hk
      exact hback k (by omega)
    have hs_ge : M ≤ (s : ℝ) := Nat.le_ceil M
    have hs_lt : (s : ℝ) ≤ M + 1 := by
      rcases eq_or_lt_of_le hM_nn with h0 | hpos
      · have hs0 : s = 0 := by simp [s, ← h0]
        simp [hs0, ← h0]
      · exact (Nat.ceil_lt_add_one hM_nn).le
    have hquad : M ^ 2 ≤ 2 * ((s : ℝ) * M - (s : ℝ) * ((s : ℝ) - 1) / 2) := by
      have hprod : 0 ≤ ((s : ℝ) - M) * (M + 1 - (s : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  have hsum_p : ∑ t ∈ Icc 1 n, x t ^ p ≤ (2 : ℝ) ^ ((p - 1) / 2) * S ^ ((p + 1) / 2) := by
    have hM_pow : M ^ (p - 1) ≤ (2 * S) ^ ((p - 1) / 2) := by
      have hp1 : 0 ≤ (p - 1) / 2 := by linarith
      calc M ^ (p - 1) = (M ^ 2) ^ ((p - 1) / 2) := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_nn]
            congr 1
            push_cast
            ring
        _ ≤ (2 * S) ^ ((p - 1) / 2) := Real.rpow_le_rpow (sq_nonneg M) hM_sq_le hp1
    calc ∑ t ∈ Icc 1 n, x t ^ p
        ≤ ∑ t ∈ Icc 1 n, M ^ (p - 1) * x t := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hxt := hx_nn t ht
          rcases eq_or_lt_of_le hxt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
          · calc x t ^ p = x t ^ (p - 1) * x t ^ (1 : ℝ) := by
                  rw [← Real.rpow_add hpos]
                  congr 1
                  ring
              _ = x t ^ (p - 1) * x t := by rw [Real.rpow_one]
              _ ≤ M ^ (p - 1) * x t :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hxt (hM_le t ht) (by linarith)) hxt
      _ = M ^ (p - 1) * S := by rw [← Finset.mul_sum]
      _ ≤ (2 * S) ^ ((p - 1) / 2) * S := mul_le_mul_of_nonneg_right hM_pow hS_nn
      _ = (2 : ℝ) ^ ((p - 1) / 2) * S ^ ((p + 1) / 2) := by
          rw [Real.mul_rpow (by norm_num) hS_nn]
          rcases eq_or_lt_of_le hS_nn with h0 | hpos
          · rw [← h0, mul_zero, Real.zero_rpow (by linarith), mul_zero]
          · rw [mul_assoc]
            congr 1
            calc S ^ ((p - 1) / 2) * S
                = S ^ ((p - 1) / 2) * S ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = S ^ ((p - 1) / 2 + 1) := (Real.rpow_add hpos _ _).symm
              _ = S ^ ((p + 1) / 2) := by congr 1; ring
  have hp_pos : 0 < p := by linarith
  have hsum_p_nn : 0 ≤ ∑ t ∈ Icc 1 n, x t ^ p :=
    Finset.sum_nonneg fun t ht ↦ Real.rpow_nonneg (hx_nn t ht) p
  calc (∑ t ∈ Icc 1 n, x t ^ p) ^ (1 / p)
      ≤ ((2 : ℝ) ^ ((p - 1) / 2) * S ^ ((p + 1) / 2)) ^ (1 / p) :=
        Real.rpow_le_rpow hsum_p_nn hsum_p (by positivity)
    _ = (2 : ℝ) ^ ((p - 1) / (2 * p)) * S ^ ((p + 1) / (2 * p)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hS_nn _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hS_nn]
        congr 2 <;> ring

/-- Convexity inequality `(u + v)^d ≤ 2^(d - 1) (u^d + v^d)` for `u, v ≥ 0` and `d ≥ 1`. -/
theorem add_rpow_le_two_rpow_mul {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 1 ≤ d) :
    (u + v) ^ d ≤ (2 : ℝ) ^ (d - 1) * (u ^ d + v ^ d) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ d) := convexOn_rpow hd
  have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_sum : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have hmid := hconv.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv) hhalf_nn hhalf_nn hhalf_sum
  simp only [smul_eq_mul] at hmid
  have hrew : ((1 : ℝ) / 2 * u + 1 / 2 * v) ^ d = (u + v) ^ d / (2 : ℝ) ^ d := by
    have : (1 : ℝ) / 2 * u + 1 / 2 * v = (u + v) / 2 := by ring
    rw [this, Real.div_rpow (by linarith) (by norm_num)]
  rw [hrew] at hmid
  have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    rw [← Real.rpow_one_add' (by norm_num) (by linarith)]
    congr 1
    ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d
  have hmul := mul_le_mul_of_nonneg_left hmid hpos.le
  rw [mul_div_cancel₀ _ hpos.ne'] at hmul
  calc (u + v) ^ d
      ≤ (2 : ℝ) ^ d * (1 / 2 * u ^ d + 1 / 2 * v ^ d) := hmul
    _ = (2 : ℝ) ^ (d - 1) * (u ^ d + v ^ d) := by rw [h2d]; ring

/-- If `a, b, X ≥ 0`, `d ≥ 1`, and `X^d ≤ a + b X^(d - 1)`, then
`X^d ≤ (a^(1/d) + b)^d ≤ 2^(d - 1) a + 2^(d - 1) b^d`. -/
theorem rpow_le_of_rpow_le_add_mul {a b X d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X) (hd : 1 ≤ d)
    (hineq : X ^ d ≤ a + b * X ^ (d - 1)) :
    X ^ d ≤ (a ^ (1 / d) + b) ^ d ∧
      (a ^ (1 / d) + b) ^ d ≤ (2 : ℝ) ^ (d - 1) * a + (2 : ℝ) ^ (d - 1) * b ^ d := by
  have hd_pos : 0 < d := by linarith
  have hfirst : X ≤ a ^ (1 / d) + b := by
    by_contra hgt
    push Not at hgt
    have hX_pos : 0 < X := lt_of_le_of_lt (by positivity) hgt
    have hX_gt_a : a ^ (1 / d) < X := by linarith
    have hXb : a ^ (1 / d) < X - b := by linarith
    have hpow_d1 : (a ^ (1 / d)) ^ (d - 1) ≤ X ^ (d - 1) :=
      Real.rpow_le_rpow (Real.rpow_nonneg ha _) hX_gt_a.le (by linarith)
    have hprod_lt : (a ^ (1 / d)) ^ (d - 1) * a ^ (1 / d) < X ^ (d - 1) * (X - b) := by
      rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ d - 1) with hd1 | hd1_pos
      · have hd_eq : d = 1 := by linarith
        subst hd_eq
        simp only [sub_self, Real.rpow_zero, one_mul, div_one, Real.rpow_one] at hXb ⊢
        exact hXb
      · have hX_d1_pos : 0 < X ^ (d - 1) := Real.rpow_pos_of_pos hX_pos _
        calc (a ^ (1 / d)) ^ (d - 1) * a ^ (1 / d)
            ≤ X ^ (d - 1) * a ^ (1 / d) :=
              mul_le_mul_of_nonneg_right hpow_d1 (Real.rpow_nonneg ha _)
          _ < X ^ (d - 1) * (X - b) := mul_lt_mul_of_pos_left hXb hX_d1_pos
    have h_lhs : (a ^ (1 / d)) ^ (d - 1) * a ^ (1 / d) = a := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [Real.zero_rpow (by positivity), mul_zero]
      · have ha1d_pos : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos ha_pos _
        rw [← Real.rpow_add_one ha1d_pos.ne', sub_add_cancel, ← Real.rpow_mul ha,
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have h_rhs : X ^ (d - 1) * (X - b) = X ^ d - b * X ^ (d - 1) := by
      have : X ^ (d - 1) * X = X ^ d := by
        rw [← Real.rpow_add_one hX_pos.ne', sub_add_cancel]
      linarith
    linarith
  refine ⟨Real.rpow_le_rpow hX hfirst hd_pos.le, ?_⟩
  have hconv := add_rpow_le_two_rpow_mul (Real.rpow_nonneg ha (1 / d)) hb hd
  have ha_id : (a ^ (1 / d)) ^ d = a := by
    rw [← Real.rpow_mul ha, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  rw [ha_id] at hconv
  linarith

/-! ### Optimization of `log^a(b x) / x^c` and counterexamples to unamended appendix claim -/

/-- Function `f(x) = (log (b x))^a / x^c` studied in the optimization appendix. -/
noncomputable def logPowDiv (a b c x : ℝ) : ℝ :=
  (Real.log (b * x)) ^ a / x ^ c

/-- Universal upper bound `(log (b x))^a / x^c ≤ b^c (a / (c e))^a` valid for all `a, b, c, x > 0`
satisfying `b x ≥ 1`. -/
theorem logPowDiv_le_global {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hbx : 1 ≤ b * x) :
    logPowDiv a b c x ≤ b ^ c * (a / (c * Real.exp 1)) ^ a := by
  have hbx_pos : 0 < b * x := lt_of_lt_of_le zero_lt_one hbx
  have hlog_nn : 0 ≤ Real.log (b * x) := Real.log_nonneg hbx
  let y : ℝ := (b * x) ^ (c / a)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hbx_pos _
  have hlog_y : Real.log y ≤ y / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy_pos (Real.exp_pos 1))
    rw [Real.log_div hy_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have hlog_bx : Real.log (b * x) ≤ (a / (c * Real.exp 1)) * (b * x) ^ (c / a) := by
    have hlog_eq : Real.log y = (c / a) * Real.log (b * x) :=
      Real.log_rpow hbx_pos (c / a)
    rw [hlog_eq] at hlog_y
    have hmul := mul_le_mul_of_nonneg_left hlog_y (div_nonneg ha.le hc.le)
    have hleft : (a / c) * ((c / a) * Real.log (b * x)) = Real.log (b * x) := by
      field_simp
    rw [hleft] at hmul
    calc Real.log (b * x) ≤ (a / c) * (y / Real.exp 1) := hmul
      _ = (a / (c * Real.exp 1)) * (b * x) ^ (c / a) := by
          dsimp [y]
          field_simp
  have hpow := Real.rpow_le_rpow hlog_nn hlog_bx ha.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hbx_pos.le _),
    ← Real.rpow_mul hbx_pos.le, div_mul_cancel₀ _ ha.ne',
    Real.mul_rpow hb.le hx.le] at hpow
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  rw [logPowDiv, div_le_iff₀ hxc_pos]
  linarith

/-- Repaired exact maximum of `logPowDiv a b c` on `[1, ∞)` for `a, c > 0` and `b ≥ 1`:
the maximum is `b^c (a / (c e))^a` when `b ≤ e^(a / c)` (attained at `x = e^(a / c) / b ≥ 1`)
and `(log b)^a` when `b > e^(a / c)` (attained at the boundary `x = 1`). -/
theorem isGreatest_logPowDiv_Ici_one {a b c : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hc : 0 < c) :
    IsGreatest (logPowDiv a b c '' Set.Ici 1)
      (if b ≤ Real.exp (a / c) then b ^ c * (a / (c * Real.exp 1)) ^ a
       else (Real.log b) ^ a) := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  split_ifs with hle
  · constructor
    · let x0 : ℝ := Real.exp (a / c) / b
      have hx0_ge : 1 ≤ x0 := (one_le_div hb_pos).mpr hle
      refine ⟨x0, Set.mem_Ici.mpr hx0_ge, ?_⟩
      dsimp [logPowDiv, x0]
      have hbx0 : b * (Real.exp (a / c) / b) = Real.exp (a / c) := mul_div_cancel₀ _ hb_pos.ne'
      rw [hbx0, Real.log_exp, Real.div_rpow (Real.exp_pos _).le hb_pos.le,
        ← Real.exp_mul, div_mul_cancel₀ _ hc.ne', div_div_eq_mul_div, mul_comm ((a / c) ^ a)]
      have hdiv_rpow : (a / (c * Real.exp 1)) ^ a = (a / c) ^ a / Real.exp a := by
        rw [show a / (c * Real.exp 1) = (a / c) / Real.exp 1 by ring,
          Real.div_rpow (div_nonneg ha.le hc.le) (Real.exp_pos 1).le, ← Real.exp_mul, one_mul]
      rw [hdiv_rpow]
      ring
    · rintro _ ⟨x, hx, rfl⟩
      have hx1 : 1 ≤ x := hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hbx : 1 ≤ b * x := one_le_mul_of_one_le_of_one_le hb hx1
      exact logPowDiv_le_global ha hb_pos hc hx_pos hbx
  · push Not at hle
    constructor
    · refine ⟨1, Set.mem_Ici.mpr le_rfl, ?_⟩
      simp [logPowDiv]
    · rintro _ ⟨x, hx, rfl⟩
      have hx1 : 1 ≤ x := hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      let φ : ℝ → ℝ := fun t ↦ a * Real.log (Real.log (b * t)) - c * Real.log t
      have hlog_b_pos : 0 < Real.log b := by
        have : 1 < Real.exp (a / c) := Real.one_lt_exp_iff.mpr (div_pos ha hc)
        exact Real.log_pos (lt_trans this hle)
      have hφ_deriv : ∀ t ∈ Set.Ici (1 : ℝ),
          HasDerivAt φ ((a - c * Real.log (b * t)) / (t * Real.log (b * t))) t := by
        intro t ht
        have ht1 : 1 ≤ t := ht
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        have hbt_gt : Real.exp (a / c) < b * t := by
          calc Real.exp (a / c) < b * 1 := by simpa using hle
            _ ≤ b * t := mul_le_mul_of_nonneg_left ht1 hb_pos.le
        have hlog_bt_pos : 0 < Real.log (b * t) := by
          have : 1 < Real.exp (a / c) := Real.one_lt_exp_iff.mpr (div_pos ha hc)
          exact Real.log_pos (lt_trans this hbt_gt)
        have hd_bt : HasDerivAt (fun s ↦ b * s) b t := by
          simpa using (hasDerivAt_id t).const_mul b
        have hd_log1 : HasDerivAt (fun s ↦ Real.log (b * s)) (1 / t) t := by
          have h1 := (Real.hasDerivAt_log (mul_pos hb_pos ht_pos).ne').comp t hd_bt
          have hval : (b * t)⁻¹ * b = 1 / t := by
            have hb_ne : b ≠ 0 := hb_pos.ne'
            have ht_ne : t ≠ 0 := ht_pos.ne'
            field_simp
          rw [hval] at h1
          exact h1
        have hd_log2 : HasDerivAt (fun s ↦ a * Real.log (Real.log (b * s)))
            (a / (t * Real.log (b * t))) t := by
          have h2 := ((Real.hasDerivAt_log hlog_bt_pos.ne').comp t hd_log1).const_mul a
          have hval : a * ((Real.log (b * t))⁻¹ * (1 / t)) = a / (t * Real.log (b * t)) := by
            ring
          rw [hval] at h2
          exact h2
        have hd_c : HasDerivAt (fun s ↦ c * Real.log s) (c / t) t := by
          have h3 := (Real.hasDerivAt_log ht_pos.ne').const_mul c
          have hval : c * t⁻¹ = c / t := by ring
          rw [hval] at h3
          exact h3
        have hsub := hd_log2.sub hd_c
        have hval : a / (t * Real.log (b * t)) - c / t =
            (a - c * Real.log (b * t)) / (t * Real.log (b * t)) := by
          have hlog_ne : Real.log (b * t) ≠ 0 := hlog_bt_pos.ne'
          rw [sub_div, mul_div_mul_right c t hlog_ne]
        rw [hval] at hsub
        exact hsub
      have hanti : AntitoneOn φ (Set.Ici 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
          (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        have ht_mem : t ∈ Set.Ici (1 : ℝ) := interior_subset ht
        have ht1 : 1 ≤ t := ht_mem
        rw [(hφ_deriv t ht_mem).deriv]
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        have hbt_gt : Real.exp (a / c) < b * t := by
          calc Real.exp (a / c) < b * 1 := by simpa using hle
            _ ≤ b * t := mul_le_mul_of_nonneg_left ht1 hb_pos.le
        have hlog_gt : a / c < Real.log (b * t) := by
          rw [← Real.log_exp (a / c)]
          exact Real.log_lt_log (Real.exp_pos _) hbt_gt
        have hnum_neg : a - c * Real.log (b * t) < 0 := by
          have := (div_lt_iff₀ hc).mp hlog_gt
          linarith
        have hlog_pos : 0 < Real.log (b * t) := lt_trans (div_pos ha hc) hlog_gt
        exact div_nonpos_of_nonpos_of_nonneg hnum_neg.le (mul_pos ht_pos hlog_pos).le
      have hφ_le := hanti (Set.mem_Ici.mpr le_rfl) hx hx1
      have hexp_eq : ∀ t : ℝ, 1 ≤ t →
          logPowDiv a b c t = Real.exp (φ t) := fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
        have hbt_ge : b ≤ b * t := le_mul_of_one_le_right hb_pos.le ht
        have hlog_pos : 0 < Real.log (b * t) :=
          lt_of_lt_of_le hlog_b_pos (Real.log_le_log hb_pos hbt_ge)
        dsimp [logPowDiv, φ]
        rw [Real.exp_sub, mul_comm a, ← Real.rpow_def_of_pos hlog_pos,
          mul_comm c, ← Real.rpow_def_of_pos ht_pos]
      rw [hexp_eq x hx1]
      have h1_eq : (Real.log b) ^ a = Real.exp (φ 1) := by
        have := hexp_eq 1 le_rfl
        simpa [logPowDiv] using this
      rw [h1_eq]
      exact Real.exp_le_exp.mpr hφ_le

/-- Counterexample 1 to the unamended statement of `lemma:max_expabc` (`main.tex:1115-1117`):
at `a = 1, b = e^2, c = 2` (with `b ≥ 1`), the true maximum of `logPowDiv a b c` on `[1, ∞)` is
`2`, strictly below the unamended formula `max{(log b)^a / c, b^c (a / (c e))^a} = e^3 / 2`. -/
theorem counterexample_max_expabc_gt_exp :
    let a : ℝ := 1
    let b : ℝ := Real.exp 2
    let c : ℝ := 2
    0 < a ∧ 1 ≤ b ∧ 0 < c ∧
      (∀ x ≥ 1, logPowDiv a b c x ≤ 2) ∧
      logPowDiv a b c 1 = 2 ∧
      2 < max ((Real.log b) ^ a / c) (b ^ c * (a / (c * Real.exp 1)) ^ a) := by
  dsimp only
  refine ⟨by norm_num, Real.one_le_exp (by norm_num), by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    have hgt := isGreatest_logPowDiv_Ici_one (a := 1) (b := Real.exp 2) (c := 2)
      (by norm_num) (Real.one_le_exp (by norm_num)) (by norm_num)
    have hnot : ¬ Real.exp 2 ≤ Real.exp ((1 : ℝ) / 2) := by
      rw [Real.exp_le_exp]
      norm_num
    have hle := hgt.2 ⟨x, Set.mem_Ici.mpr hx, rfl⟩
    simp only [hnot, ↓reduceIte, Real.log_exp, Real.rpow_one] at hle
    exact hle
  · simp [logPowDiv, Real.log_exp]
  · refine lt_max_of_lt_right ?_
    rw [Real.rpow_one, ← Real.exp_mul]
    have h22 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [h22]
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have he3 : (8 : ℝ) < Real.exp 3 := by
      have he3_eq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [he3_eq]
      nlinarith [mul_lt_mul he1 he1.le (by norm_num) hpos.le]
    have he4_eq : Real.exp 4 = Real.exp 3 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he4_eq, mul_one_div, lt_div_iff₀ (by positivity)]
    nlinarith

/-- Counterexample 2 to the unamended statement of `lemma:max_expabc` (`main.tex:1115-1117`):
at `a = 2, b = e^(-2), c = 2` (all positive, with `b < 1`), evaluating at `x = 1 ∈ [1, ∞)` gives
`logPowDiv a b c 1 = 4`, strictly exceeding `max{(log b)^a / c, b^c (a / (c e))^a} = 2`. -/
theorem counterexample_max_expabc_lt_one :
    let a : ℝ := 2
    let b : ℝ := Real.exp (-2)
    let c : ℝ := 2
    0 < a ∧ 0 < b ∧ 0 < c ∧
      max ((Real.log b) ^ a / c) (b ^ c * (a / (c * Real.exp 1)) ^ a) < logPowDiv a b c 1 := by
  dsimp only
  refine ⟨by norm_num, Real.exp_pos _, by norm_num, ?_⟩
  have hval : logPowDiv 2 (Real.exp (-2)) 2 1 = 4 := by
    simp [logPowDiv, Real.log_exp]
    norm_num
  rw [hval, max_lt_iff]
  constructor
  · rw [Real.log_exp]
    norm_num
  · have hb_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h1 : (Real.exp (-2)) ^ (2 : ℝ) < 1 :=
      Real.rpow_lt_one (Real.exp_pos _).le hb_lt (by norm_num)
    have h2 : ((2 : ℝ) / (2 * Real.exp 1)) ^ (2 : ℝ) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
      rw [div_le_one (by positivity)]
      linarith [Real.one_le_exp (x := (1 : ℝ)) (by norm_num)]
    have h1_nn : 0 ≤ (Real.exp (-2)) ^ (2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le 2
    have h2_nn : 0 ≤ ((2 : ℝ) / (2 * Real.exp 1)) ^ (2 : ℝ) := by positivity
    have hprod : (Real.exp (-2)) ^ (2 : ℝ) * ((2 : ℝ) / (2 * Real.exp 1)) ^ (2 : ℝ) ≤ 1 * 1 :=
      mul_le_mul h1.le h2 h2_nn zero_le_one
    linarith

/-! ### Logarithmic envelope and monotonicity bounds for the known-slack analysis -/

/-- For all `x ≥ e^8`, `((1/3 + 8 (1 + log x) log x)^2) / x ≤ 82 (log x)^4 / x`. -/
theorem stage2_log_poly_le {x : ℝ} (hx : Real.exp 8 ≤ x) :
    (1 / 3 + 8 * (1 + Real.log x) * Real.log x) ^ 2 / x ≤
      82 * (Real.log x) ^ 4 / x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) hx
  have hlog_ge : 8 ≤ Real.log x := by
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos 8) hx
  have hinner : 1 / 3 + 8 * (1 + Real.log x) * Real.log x ≤
      (9 + 1 / 192) * (Real.log x) ^ 2 := by
    nlinarith
  have hnn : 0 ≤ 1 / 3 + 8 * (1 + Real.log x) * Real.log x := by nlinarith
  have hsq : (1 / 3 + 8 * (1 + Real.log x) * Real.log x) ^ 2 ≤ 82 * (Real.log x) ^ 4 := by
    calc (1 / 3 + 8 * (1 + Real.log x) * Real.log x) ^ 2
        ≤ ((9 + 1 / 192) * (Real.log x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hnn hinner 2
      _ ≤ 82 * (Real.log x) ^ 4 := by
          have hpow4 : 0 ≤ (Real.log x) ^ 4 := by positivity
          nlinarith
  exact div_le_div_of_nonneg_right hsq hx_pos.le

/-- The function `x ↦ 82 (log x)^4 / x` is strictly decreasing on `[e^8, ∞)`. -/
theorem strictAntiOn_eightyTwo_log_pow_four_div :
    StrictAntiOn (fun x : ℝ ↦ 82 * (Real.log x) ^ 4 / x) (Set.Ici (Real.exp 8)) := by
  let g : ℝ → ℝ := fun x ↦ 82 * (Real.log x) ^ 4 / x
  have hg_deriv : ∀ x ∈ Set.Ici (Real.exp 8),
      HasDerivAt g (82 * (Real.log x) ^ 3 * (4 - Real.log x) / x ^ 2) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) hx
    have hd_num : HasDerivAt (fun t ↦ 82 * (Real.log t) ^ 4)
        (82 * (4 * (Real.log x) ^ 3 * x⁻¹)) x := by
      have hpow := (Real.hasDerivAt_log hx_pos.ne').pow 4
      simpa [mul_assoc] using hpow.const_mul 82
    have hdiv : HasDerivAt g
        ((82 * (4 * (Real.log x) ^ 3 * x⁻¹) * x - 82 * (Real.log x) ^ 4 * 1) / x ^ 2) x :=
      hd_num.div (hasDerivAt_id x) hx_pos.ne'
    have hval : (82 * (4 * (Real.log x) ^ 3 * x⁻¹) * x - 82 * (Real.log x) ^ 4 * 1) / x ^ 2 =
        82 * (Real.log x) ^ 3 * (4 - Real.log x) / x ^ 2 := by
      have hx_ne : x ≠ 0 := hx_pos.ne'
      field_simp
    rw [hval] at hdiv
    exact hdiv
  refine strictAntiOn_of_deriv_neg (convex_Ici (Real.exp 8))
    (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx_mem : x ∈ Set.Ici (Real.exp 8) := interior_subset hx
  rw [(hg_deriv x hx_mem).deriv]
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) hx_mem
  have hlog_ge : 8 ≤ Real.log x := by
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos 8) hx_mem
  have hnum_neg : 82 * (Real.log x) ^ 3 * (4 - Real.log x) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hx_pos)

/-- For all `x ∈ (0, 1]`, `(log (1 / x))^4 / x^(3/2) ≤ 11 log (1 / x) / x^2`. -/
theorem log_inv_pow_four_div_rpow_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (Real.log (1 / x)) ^ 4 / x ^ ((3 : ℝ) / 2) ≤ 11 * Real.log (1 / x) / x ^ 2 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · simp
  · have h1x : 1 < 1 / x := (one_lt_div hx0).mpr hx_lt
    have hlog_pos : 0 < Real.log (1 / x) := Real.log_pos h1x
    let t : ℝ := Real.log (1 / x) / 6
    have ht_pos : 0 < t := by positivity
    have hte : t * Real.exp (-t) ≤ Real.exp (-1) := by
      have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
      calc t * Real.exp (-t)
          ≤ Real.exp (t - 1) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    have he_gt : (27 : ℝ) / 10 < Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hcube_le : (6 * t * Real.exp (-t)) ^ 3 ≤ 11 := by
      have h6te : 6 * t * Real.exp (-t) ≤ 6 / Real.exp 1 := by
        calc 6 * t * Real.exp (-t)
            = 6 * (t * Real.exp (-t)) := by ring
          _ ≤ 6 * Real.exp (-1) := mul_le_mul_of_nonneg_left hte (by norm_num)
          _ = 6 / Real.exp 1 := by rw [Real.exp_neg, div_eq_mul_inv]
      have hnn : 0 ≤ 6 * t * Real.exp (-t) := by positivity
      calc (6 * t * Real.exp (-t)) ^ 3
          ≤ (6 / Real.exp 1) ^ 3 := pow_le_pow_left₀ hnn h6te 3
        _ ≤ (6 / (27 / 10 : ℝ)) ^ 3 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 3
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he_gt.le
        _ ≤ 11 := by norm_num
    -- Translate `(6 t e^(-t))^3 ≤ 11` back to `x`
    have hexp_neg_3t : Real.exp (-3 * t) = x ^ ((1 : ℝ) / 2) := by
      dsimp [t]
      have hx_eq : Real.log (1 / x) = -Real.log x := by simp [Real.log_inv]
      rw [hx_eq, Real.rpow_def_of_pos hx0]
      congr 1
      ring
    have hprod_eq : (6 * t * Real.exp (-t)) ^ 3 =
        (Real.log (1 / x)) ^ 3 * x ^ ((1 : ℝ) / 2) := by
      have h6t : 6 * t = Real.log (1 / x) := by dsimp [t]; ring
      rw [mul_pow, h6t, ← Real.exp_nat_mul, ← hexp_neg_3t]
      congr 2
      push_cast
      ring
    rw [hprod_eq] at hcube_le
    have hmul_log := mul_le_mul_of_nonneg_right hcube_le hlog_pos.le
    have hlhs : (Real.log (1 / x)) ^ 3 * x ^ ((1 : ℝ) / 2) * Real.log (1 / x) =
        (Real.log (1 / x)) ^ 4 * x ^ ((1 : ℝ) / 2) := by ring
    rw [hlhs] at hmul_log
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hx32_pos : 0 < x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
    rw [div_le_div_iff₀ hx32_pos hx2_pos]
    have hx_split : x ^ 2 = x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx0]
      congr 1
      norm_num
    rw [hx_split]
    calc (Real.log (1 / x)) ^ 4 * (x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2))
        = ((Real.log (1 / x)) ^ 4 * x ^ ((1 : ℝ) / 2)) * x ^ ((3 : ℝ) / 2) := by ring
      _ ≤ (11 * Real.log (1 / x)) * x ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hmul_log hx32_pos.le

end Papers.arxiv_2512_12016
