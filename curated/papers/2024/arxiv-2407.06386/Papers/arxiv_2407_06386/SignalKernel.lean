module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Deterministic Signal Kernel and Goursat Integral Equation

This module formalizes the two-parameter iterated kernel `J_n F`, the Riemann / Peano–Baker
resolvent kernel `riemannKernel`, and the Goursat integral equation from Section 3 of
`arXiv:2407.06386`:

1. **Iterated integral kernels**: `iteratedKernel`, the shifted indexing `iteratedKernelShifted`
   documenting the 1-off indexing typo in `main.tex:288,302,334`
   (`not_solves_pde_iteratedKernelShifted`), nonnegativity, factorial-squared upper bounds,
   absolute summability, and `riemannKernel` with its boundary normalization
   `riemannKernel_zero_bound`.
2. **Goursat integral equation**: Lipschitz bounds on `iteratedKernel`
   (`abs_iteratedKernel_sub_le`), `riemannKernel_eq_one_add_integral`, and the integral form
   `riemannKernel_integral_eq` of Lemma `\ref{pde0}`(i) with boundary normalizations
   `riemannKernel_mul_zero_left` and `riemannKernel_mul_zero_right`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2407_06386

/-! ### 1. Iterated integral kernels and the Riemann kernel -/

section IteratedKernel

private def rect (ζ z : ℝ≥0 × ℝ≥0) : Set (ℝ × ℝ) :=
  Icc (ζ.1 : ℝ) (z.1 : ℝ) ×ˢ Icc (ζ.2 : ℝ) (z.2 : ℝ)

private def toNN (p : ℝ × ℝ) : ℝ≥0 × ℝ≥0 :=
  (p.1.toNNReal, p.2.toNNReal)

private lemma rect_measurableSet (ζ z : ℝ≥0 × ℝ≥0) : MeasurableSet (rect ζ z) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurable_toNN : Measurable toNN :=
  (continuous_real_toNNReal.prodMap continuous_real_toNNReal).measurable

private lemma toNN_mem_Icc {ζ z : ℝ≥0 × ℝ≥0} {p : ℝ × ℝ} (hp : p ∈ rect ζ z) :
    ζ ≤ toNN p ∧ toNN p ≤ z := by
  rcases hp with ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [toNN] using Real.toNNReal_mono hp1l
  · simpa [toNN] using Real.toNNReal_mono hp2l
  · simpa [toNN] using Real.toNNReal_mono hp1u
  · simpa [toNN] using Real.toNNReal_mono hp2u

private lemma coe_toNN_of_mem {ζ z : ℝ≥0 × ℝ≥0} {p : ℝ × ℝ} (hp : p ∈ rect ζ z) :
    ((toNN p).1 : ℝ) = p.1 ∧ ((toNN p).2 : ℝ) = p.2 := by
  rcases hp with ⟨⟨hp1l, _⟩, ⟨hp2l, _⟩⟩
  exact ⟨Real.coe_toNNReal _ (le_trans ζ.1.2 hp1l),
    Real.coe_toNNReal _ (le_trans ζ.2.2 hp2l)⟩

private lemma volume_rect_lt_top (ζ z : ℝ≥0 × ℝ≥0) : volume (rect ζ z) < ⊤ := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Iterated two-parameter integral kernel `J_n F(ζ; z)` starting from `J_0 F(ζ; z) = 1`
on `ζ ≤ z`. -/
def iteratedKernel (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ : ℝ≥0 × ℝ≥0) : ℕ → ℝ≥0 × ℝ≥0 → ℝ
  | 0, z => if ζ.1 ≤ z.1 ∧ ζ.2 ≤ z.2 then 1 else 0
  | n + 1, z =>
      if ζ.1 ≤ z.1 ∧ ζ.2 ≤ z.2 then
        ∫ p in Icc (ζ.1 : ℝ) (z.1 : ℝ) ×ˢ Icc (ζ.2 : ℝ) (z.2 : ℝ),
          F (p.1.toNNReal, p.2.toNNReal) *
            iteratedKernel F ζ n (p.1.toNNReal, p.2.toNNReal) ∂volume
      else 0

/-- Base case of `iteratedKernel`. -/
@[simp]
theorem iteratedKernel_zero (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ z : ℝ≥0 × ℝ≥0) :
    iteratedKernel F ζ 0 z = if ζ.1 ≤ z.1 ∧ ζ.2 ≤ z.2 then 1 else 0 := by rfl

/-- Recursive unfolding of `iteratedKernel` at `n + 1`. -/
theorem iteratedKernel_succ_def (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ : ℝ≥0 × ℝ≥0) (n : ℕ)
    (z : ℝ≥0 × ℝ≥0) :
    iteratedKernel F ζ (n + 1) z =
      if ζ.1 ≤ z.1 ∧ ζ.2 ≤ z.2 then
        ∫ p in Icc (ζ.1 : ℝ) (z.1 : ℝ) ×ˢ Icc (ζ.2 : ℝ) (z.2 : ℝ),
          F (p.1.toNNReal, p.2.toNNReal) *
            iteratedKernel F ζ n (p.1.toNNReal, p.2.toNNReal) ∂volume
      else 0 := by rfl

/-- Base case of `iteratedKernel` on `ζ ≤ z`. -/
theorem iteratedKernel_zero_of_le (F : ℝ≥0 × ℝ≥0 → ℝ) {ζ z : ℝ≥0 × ℝ≥0} (h : ζ ≤ z) :
    iteratedKernel F ζ 0 z = 1 := by
  rw [iteratedKernel_zero]
  exact ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨h.1, h.2⟩)

/-- Recursive step of `iteratedKernel` on `ζ ≤ z`. -/
theorem iteratedKernel_succ_of_le (F : ℝ≥0 × ℝ≥0 → ℝ) {ζ z : ℝ≥0 × ℝ≥0} (h : ζ ≤ z) (n : ℕ) :
    iteratedKernel F ζ (n + 1) z =
      ∫ p in Icc (ζ.1 : ℝ) (z.1 : ℝ) ×ˢ Icc (ζ.2 : ℝ) (z.2 : ℝ),
        F (p.1.toNNReal, p.2.toNNReal) *
          iteratedKernel F ζ n (p.1.toNNReal, p.2.toNNReal) ∂volume := by
  rw [iteratedKernel_succ_def]
  exact ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨h.1, h.2⟩)

/-- Vanishing of `iteratedKernel` outside the upper-right quadrant `{z | ζ ≤ z}`. -/
theorem iteratedKernel_of_not_le (F : ℝ≥0 × ℝ≥0 → ℝ) {ζ z : ℝ≥0 × ℝ≥0} (h : ¬(ζ ≤ z))
    (n : ℕ) : iteratedKernel F ζ n z = 0 := by
  have h' : ¬(ζ.1 ≤ z.1 ∧ ζ.2 ≤ z.2) := fun hc ↦ h ⟨hc.1, hc.2⟩
  cases n with
  | zero =>
      rw [iteratedKernel_zero]
      exact ite_eq_right_iff.mpr fun hc ↦ False.elim (h' hc)
  | succ n =>
      rw [iteratedKernel_succ_def]
      exact ite_eq_right_iff.mpr fun hc ↦ False.elim (h' hc)

/-- Shifted iterated kernel corresponding to the literal 1-off indexing in the paper's display
formulas (`n + 1` integrals at index `n`). -/
def iteratedKernelShifted (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ : ℝ≥0 × ℝ≥0) (n : ℕ)
    (z : ℝ≥0 × ℝ≥0) : ℝ :=
  iteratedKernel F ζ (n + 1) z

/-- Definitional unfolding of `iteratedKernelShifted`. -/
theorem iteratedKernelShifted_def (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ : ℝ≥0 × ℝ≥0) (n : ℕ)
    (z : ℝ≥0 × ℝ≥0) :
    iteratedKernelShifted F ζ n z = iteratedKernel F ζ (n + 1) z := by rfl

/-- Simplification of `iteratedKernelShifted`. -/
@[simp]
theorem iteratedKernelShifted_apply (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ : ℝ≥0 × ℝ≥0) (n : ℕ)
    (z : ℝ≥0 × ℝ≥0) :
    iteratedKernelShifted F ζ n z = iteratedKernel F ζ (n + 1) z := by rfl

private lemma volume_rect_eq_zero_of_eq {ζ z : ℝ≥0 × ℝ≥0} (hb : z.1 = ζ.1 ∨ z.2 = ζ.2) :
    volume (rect ζ z) = 0 := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rcases hb with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Every shifted term vanishes at `z = (0, 0)`. -/
theorem iteratedKernelShifted_zero_point (F : ℝ≥0 × ℝ≥0 → ℝ) (n : ℕ) :
    iteratedKernelShifted F (0, 0) n (0, 0) = 0 := by
  rw [iteratedKernelShifted_apply, iteratedKernel_succ_of_le F le_rfl n]
  exact setIntegral_measure_zero _ (volume_rect_eq_zero_of_eq (Or.inl rfl))

/-- Refutation of the shifted 1-off indexing: for `h ≡ 1` and `y₀ = 1` at `z = (0, 0)`, the
shifted series evaluates to `0 ≠ 1`, violating the boundary condition `y(0, 0) = y₀`. -/
theorem not_solves_pde_iteratedKernelShifted :
    (1 : ℝ) * ∑' n, iteratedKernelShifted (fun _ ↦ 1) (0, 0) n (0, 0) ≠ 1 := by
  simp_rw [iteratedKernelShifted_zero_point]
  simp

/-- Nonnegativity of `iteratedKernel` for nonnegative kernels `F`. -/
theorem iteratedKernel_nonneg {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0}
    (hF : ∀ u, ζ ≤ u → u ≤ z → 0 ≤ F u) (n : ℕ) :
    0 ≤ iteratedKernel F ζ n z := by
  suffices h : ∀ (m : ℕ) (w : ℝ≥0 × ℝ≥0), w ≤ z → 0 ≤ iteratedKernel F ζ m w from
    h n z le_rfl
  intro m
  induction m with
  | zero =>
      intro w _
      rw [iteratedKernel_zero]
      split_ifs <;> norm_num
  | succ m ih =>
      intro w hwz
      by_cases hζw : ζ ≤ w
      · rw [iteratedKernel_succ_of_le F hζw m]
        refine setIntegral_nonneg (rect_measurableSet ζ w) fun p hp ↦ ?_
        rcases toNN_mem_Icc hp with ⟨hζp, hpw⟩
        exact mul_nonneg (hF _ hζp (le_trans hpw hwz)) (ih _ (le_trans hpw hwz))
      · rw [iteratedKernel_of_not_le F hζw]

private lemma setIntegral_Icc_sub_pow (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    ∫ u in Icc a b, (u - a) ^ n ∂volume = (b - a) ^ (n + 1) / (n + 1 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ n) a, sub_self, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma integrableOn_prod_sub_pow (ζ z : ℝ≥0 × ℝ≥0) (n : ℕ) (C : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n)) (rect ζ z)
      volume := by
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
  exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n)).continuousOn

/-- Factorial-squared bound on `|iteratedKernel F ζ n z|` for bounded `F` on `Iic z`. -/
theorem abs_iteratedKernel_le {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0} {M : ℝ}
    (hζz : ζ ≤ z) (hF : ∀ u ≤ z, |F u| ≤ M) :
    ∀ n : ℕ, |iteratedKernel F ζ n z| ≤
      M ^ n * ((z.1 : ℝ) - ζ.1) ^ n * ((z.2 : ℝ) - ζ.2) ^ n /
        ((Nat.factorial n : ℝ) ^ 2) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (F z)) (hF z le_rfl)
  suffices h : ∀ (n : ℕ) (w : ℝ≥0 × ℝ≥0), ζ ≤ w → w ≤ z →
      |iteratedKernel F ζ n w| ≤
        M ^ n * ((w.1 : ℝ) - ζ.1) ^ n * ((w.2 : ℝ) - ζ.2) ^ n /
          ((Nat.factorial n : ℝ) ^ 2) from
    fun n ↦ h n z hζz le_rfl
  intro n
  induction n with
  | zero =>
      intro w hζw _
      rw [iteratedKernel_zero_of_le F hζw]
      simp
  | succ n ih =>
      intro w hζw hwz
      rw [iteratedKernel_succ_of_le F hζw n]
      let C : ℝ := M ^ (n + 1) / ((Nat.factorial n : ℝ) ^ 2)
      have hC_int : IntegrableOn (fun p : ℝ × ℝ ↦ C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n))
          (rect ζ w) volume := integrableOn_prod_sub_pow ζ w n C
      have hint_le :
          ‖∫ p in rect ζ w, F (toNN p) * iteratedKernel F ζ n (toNN p) ∂volume‖ ≤
            ∫ p in rect ζ w, C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n) ∂volume := by
        refine norm_integral_le_of_norm_le hC_int ?_
        filter_upwards [ae_restrict_mem (rect_measurableSet ζ w)] with p hp
        rcases toNN_mem_Icc hp with ⟨hζp, hpw⟩
        rcases coe_toNN_of_mem hp with ⟨hp1, hp2⟩
        have hF_bd : |F (toNN p)| ≤ M := hF _ (le_trans hpw hwz)
        have ih_bd : |iteratedKernel F ζ n (toNN p)| ≤
            M ^ n * (p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n /
              ((Nat.factorial n : ℝ) ^ 2) := by
          simpa [hp1, hp2] using ih (toNN p) hζp (le_trans hpw hwz)
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |F (toNN p)| * |iteratedKernel F ζ n (toNN p)|
              ≤ M * (M ^ n * (p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n /
                  ((Nat.factorial n : ℝ) ^ 2)) :=
                mul_le_mul hF_bd ih_bd (abs_nonneg _) hM
          _ = C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n) := by
              simp [C, pow_succ']; ring
      have heval : ∫ p in rect ζ w, C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n) ∂volume =
          M ^ (n + 1) * ((w.1 : ℝ) - ζ.1) ^ (n + 1) * ((w.2 : ℝ) - ζ.2) ^ (n + 1) /
            ((Nat.factorial (n + 1) : ℝ) ^ 2) := by
        rw [integral_const_mul, rect, Measure.volume_eq_prod,
          setIntegral_prod_mul (fun u ↦ (u - (ζ.1 : ℝ)) ^ n) (fun v ↦ (v - (ζ.2 : ℝ)) ^ n),
          setIntegral_Icc_sub_pow _ _ (NNReal.coe_le_coe.mpr hζw.1) n,
          setIntegral_Icc_sub_pow _ _ (NNReal.coe_le_coe.mpr hζw.2) n]
        have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hfac]
        simp only [C]
        field_simp
      rw [← Real.norm_eq_abs]
      exact hint_le.trans_eq heval

private lemma fact_le_fact_sq (n : ℕ) :
    (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  nlinarith

/-- Absolute summability of `iteratedKernel F ζ n z` for bounded `F` on `Iic z`. -/
theorem summable_norm_iteratedKernel {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0} {M : ℝ}
    (hF : ∀ u ≤ z, |F u| ≤ M) :
    Summable (fun n ↦ ‖iteratedKernel F ζ n z‖) := by
  by_cases hζz : ζ ≤ z
  · have hM : 0 ≤ M := le_trans (abs_nonneg (F z)) (hF z le_rfl)
    let r : ℝ := M * ((z.1 : ℝ) - ζ.1) * ((z.2 : ℝ) - ζ.2)
    have hr : 0 ≤ r :=
      mul_nonneg (mul_nonneg hM (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζz.1)))
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζz.2))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial r)
    rw [Real.norm_eq_abs]
    refine (abs_iteratedKernel_le hζz hF n).trans ?_
    have hrn : M ^ n * ((z.1 : ℝ) - ζ.1) ^ n * ((z.2 : ℝ) - ζ.2) ^ n = r ^ n := by
      simp [r, mul_pow]
    rw [hrn]
    exact div_le_div_of_nonneg_left (pow_nonneg hr n) (by positivity) (fact_le_fact_sq n)
  · simp [iteratedKernel_of_not_le F hζz]

/-- Summability of `iteratedKernel F ζ n z` for bounded `F` on `Iic z`. -/
theorem summable_iteratedKernel {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0} {M : ℝ}
    (hF : ∀ u ≤ z, |F u| ≤ M) :
    Summable (fun n ↦ iteratedKernel F ζ n z) :=
  (summable_norm_iteratedKernel hF).of_norm

/-- Riemann / Peano–Baker two-parameter resolvent kernel `R(ζ; z) = ∑' n, J_n F(ζ; z)`. -/
def riemannKernel (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ z : ℝ≥0 × ℝ≥0) : ℝ :=
  ∑' n, iteratedKernel F ζ n z

/-- Definitional unfolding of `riemannKernel`. -/
theorem riemannKernel_def (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ z : ℝ≥0 × ℝ≥0) :
    riemannKernel F ζ z = ∑' n, iteratedKernel F ζ n z := by rfl

/-- Nonnegativity of `riemannKernel` when `F` is nonnegative on `Icc ζ z`. -/
theorem riemannKernel_nonneg {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0}
    (hF : ∀ u, ζ ≤ u → u ≤ z → 0 ≤ F u) : 0 ≤ riemannKernel F ζ z := by
  rw [riemannKernel_def]
  exact tsum_nonneg (iteratedKernel_nonneg hF)

/-- Vanishing of `riemannKernel` outside `{z | ζ ≤ z}`. -/
theorem riemannKernel_of_not_le (F : ℝ≥0 × ℝ≥0 → ℝ) {ζ z : ℝ≥0 × ℝ≥0} (h : ¬(ζ ≤ z)) :
    riemannKernel F ζ z = 0 := by
  simp [riemannKernel_def, iteratedKernel_of_not_le F h]

/-- Boundary normalization `riemannKernel F ζ z = 1` when `ζ ≤ z` and `z.1 = ζ.1 ∨ z.2 = ζ.2`.
-/
theorem riemannKernel_zero_bound {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0} (hζz : ζ ≤ z)
    (hb : z.1 = ζ.1 ∨ z.2 = ζ.2) : riemannKernel F ζ z = 1 := by
  rw [riemannKernel_def]
  have hsucc : ∀ n : ℕ, iteratedKernel F ζ (n + 1) z = 0 := fun n ↦ by
    rw [iteratedKernel_succ_of_le F hζz n]
    exact setIntegral_measure_zero _ (volume_rect_eq_zero_of_eq hb)
  have hsum : Summable (fun n ↦ iteratedKernel F ζ n z) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.mp hn)
    exact hsucc m
  rw [hsum.tsum_eq_zero_add, iteratedKernel_zero_of_le F hζz]
  simp [hsucc]

/-- Diagonal normalization `riemannKernel F ζ ζ = 1`. -/
@[simp]
theorem riemannKernel_self (F : ℝ≥0 × ℝ≥0 → ℝ) (ζ : ℝ≥0 × ℝ≥0) :
    riemannKernel F ζ ζ = 1 :=
  riemannKernel_zero_bound le_rfl (Or.inl rfl)

/-- Left-axis normalization `riemannKernel F (0, 0) (0, x) = 1`. -/
@[simp]
theorem riemannKernel_zero_left (F : ℝ≥0 × ℝ≥0 → ℝ) (x : ℝ≥0) :
    riemannKernel F (0, 0) (0, x) = 1 :=
  riemannKernel_zero_bound ⟨bot_le, bot_le⟩ (Or.inl rfl)

/-- Bottom-axis normalization `riemannKernel F (0, 0) (t, 0) = 1`. -/
@[simp]
theorem riemannKernel_zero_right (F : ℝ≥0 × ℝ≥0 → ℝ) (t : ℝ≥0) :
    riemannKernel F (0, 0) (t, 0) = 1 :=
  riemannKernel_zero_bound ⟨bot_le, bot_le⟩ (Or.inr rfl)

end IteratedKernel

/-! ### 2. Integral equation and Lipschitz bounds -/

section GoursatIntegral

private lemma rect_symmDiff_subset (ζ z w Z : ℝ≥0 × ℝ≥0)
    (hzZ : z ≤ Z) :
    rect ζ z \ rect ζ w ⊆
      (Icc (min (z.1 : ℝ) w.1) (max (z.1 : ℝ) w.1) ×ˢ Icc (ζ.2 : ℝ) Z.2) ∪
        (Icc (ζ.1 : ℝ) Z.1 ×ˢ Icc (min (z.2 : ℝ) w.2) (max (z.2 : ℝ) w.2)) := by
  rintro ⟨p1, p2⟩ ⟨⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩, hnw⟩
  simp only [rect, mem_prod, mem_Icc, not_and_or, not_le] at hnw
  rcases hnw with (h1 | h1) | (h2 | h2)
  · exact False.elim (not_lt.mpr hp1l h1)
  · left
    exact ⟨⟨le_trans (min_le_right _ _) h1.le, le_trans hp1u (le_max_left _ _)⟩,
      ⟨hp2l, le_trans hp2u (NNReal.coe_le_coe.mpr hzZ.2)⟩⟩
  · exact False.elim (not_lt.mpr hp2l h2)
  · right
    exact ⟨⟨hp1l, le_trans hp1u (NNReal.coe_le_coe.mpr hzZ.1)⟩,
      ⟨le_trans (min_le_right _ _) h2.le, le_trans hp2u (le_max_left _ _)⟩⟩

private lemma volume_real_Icc_min_max (a b : ℝ) :
    volume.real (Icc (min a b) (max a b)) = |a - b| := by
  rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max)]
  rcases le_total a b with hab | hab
  · simp only [min_eq_left hab, max_eq_right hab]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  · simp [min_eq_right hab, max_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]

private lemma setIntegral_sub_rect_le {g : ℝ × ℝ → ℝ} {ζ z w Z : ℝ≥0 × ℝ≥0}
    (hζz : ζ ≤ z) (hzZ : z ≤ Z) (hwZ : w ≤ Z)
    {C : ℝ} (hC : 0 ≤ C) (hg_meas : AEStronglyMeasurable g (volume.restrict (rect ζ Z)))
    (hg_bd : ∀ p ∈ rect ζ Z, |g p| ≤ C) :
    |∫ p in rect ζ z, g p ∂volume - ∫ p in rect ζ w, g p ∂volume| ≤
      C * (|(z.1 : ℝ) - w.1| * Z.2 + Z.1 * |(z.2 : ℝ) - w.2|) := by
  have hfinZ : HasFiniteIntegral (fun _ : ℝ × ℝ ↦ C) (volume.restrict (rect ζ Z)) :=
    (integrableOn_const (C := C) (volume_rect_lt_top ζ Z).ne).hasFiniteIntegral
  have hintZ : IntegrableOn g (rect ζ Z) volume := by
    refine ⟨hg_meas, hfinZ.mono' ?_⟩
    filter_upwards [ae_restrict_mem (rect_measurableSet ζ Z)] with p hp
    rw [Real.norm_eq_abs]
    exact hg_bd p hp
  have hsub_z : rect ζ z ⊆ rect ζ Z := by
    rintro ⟨p1, p2⟩ ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
    exact ⟨⟨hp1l, le_trans hp1u (NNReal.coe_le_coe.mpr hzZ.1)⟩,
      ⟨hp2l, le_trans hp2u (NNReal.coe_le_coe.mpr hzZ.2)⟩⟩
  have hsub_w : rect ζ w ⊆ rect ζ Z := by
    rintro ⟨p1, p2⟩ ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
    exact ⟨⟨hp1l, le_trans hp1u (NNReal.coe_le_coe.mpr hwZ.1)⟩,
      ⟨hp2l, le_trans hp2u (NNReal.coe_le_coe.mpr hwZ.2)⟩⟩
  have hint_z : IntegrableOn g (rect ζ z) volume := hintZ.mono_set hsub_z
  have hint_w : IntegrableOn g (rect ζ w) volume := hintZ.mono_set hsub_w
  have hint_eq :
      ∫ p in rect ζ z, g p ∂volume - ∫ p in rect ζ w, g p ∂volume =
        ∫ p, ((rect ζ z).indicator g p - (rect ζ w).indicator g p) ∂volume := by
    rw [← integral_indicator (rect_measurableSet ζ z),
      ← integral_indicator (rect_measurableSet ζ w),
      ← integral_sub (hint_z.integrable_indicator (rect_measurableSet ζ z))
        (hint_w.integrable_indicator (rect_measurableSet ζ w))]
  let S₁ : Set (ℝ × ℝ) := Icc (min (z.1 : ℝ) w.1) (max (z.1 : ℝ) w.1) ×ˢ Icc (ζ.2 : ℝ) Z.2
  let S₂ : Set (ℝ × ℝ) := Icc (ζ.1 : ℝ) Z.1 ×ˢ Icc (min (z.2 : ℝ) w.2) (max (z.2 : ℝ) w.2)
  let S : Set (ℝ × ℝ) := S₁ ∪ S₂
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)
  have hS₁_fin : volume S₁ < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hS₂_fin : volume S₂ < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_union_le S₁ S₂) (ENNReal.add_lt_top.mpr ⟨hS₁_fin, hS₂_fin⟩)
  have hS_int : Integrable (S.indicator (fun _ ↦ C)) volume :=
    (integrableOn_const (C := C) hS_fin.ne).integrable_indicator hS_meas
  have hbd : ∀ p, ‖(rect ζ z).indicator g p - (rect ζ w).indicator g p‖ ≤
      S.indicator (fun _ ↦ C) p := by
    intro p
    rw [Real.norm_eq_abs]
    by_cases hpz : p ∈ rect ζ z <;> by_cases hpw : p ∈ rect ζ w
    · simp [hpz, hpw, indicator_nonneg (fun _ _ ↦ hC)]
    · have hpS : p ∈ S := rect_symmDiff_subset ζ z w Z hzZ ⟨hpz, hpw⟩
      simp [hpz, hpw, hpS, hg_bd p (hsub_z hpz)]
    · have hpS : p ∈ S := by
        have h' := rect_symmDiff_subset ζ w z Z hwZ ⟨hpw, hpz⟩
        simpa [S, S₁, S₂, min_comm, max_comm] using h'
      simp [hpz, hpw, hpS, hg_bd p (hsub_w hpw)]
    · simp [hpz, hpw, indicator_nonneg (fun _ _ ↦ hC)]
  have hint_le :
      ‖∫ p, ((rect ζ z).indicator g p - (rect ζ w).indicator g p) ∂volume‖ ≤
        ∫ p, S.indicator (fun _ ↦ C) p ∂volume :=
    norm_integral_le_of_norm_le hS_int (Eventually.of_forall hbd)
  have hS₁_real : volume.real S₁ ≤ |(z.1 : ℝ) - w.1| * Z.2 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    rw [← Measure.real_def, ← Measure.real_def, volume_real_Icc_min_max]
    rw [Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (le_trans hζz.2 hzZ.2)))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ζ.2.2) (abs_nonneg _)
  have hS₂_real : volume.real S₂ ≤ Z.1 * |(z.2 : ℝ) - w.2| := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    rw [← Measure.real_def, ← Measure.real_def, volume_real_Icc_min_max]
    rw [Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (le_trans hζz.1 hzZ.1)))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ ζ.1.2) (abs_nonneg _)
  have hS_real : volume.real S ≤ |(z.1 : ℝ) - w.1| * Z.2 + Z.1 * |(z.2 : ℝ) - w.2| := by
    have hmu : volume.real S ≤ volume.real S₁ + volume.real S₂ :=
      measureReal_union_le S₁ S₂
    linarith
  calc
    |∫ p in rect ζ z, g p ∂volume - ∫ p in rect ζ w, g p ∂volume|
        = ‖∫ p, ((rect ζ z).indicator g p - (rect ζ w).indicator g p) ∂volume‖ := by
          rw [hint_eq, Real.norm_eq_abs]
    _ ≤ ∫ p, S.indicator (fun _ ↦ C) p ∂volume := hint_le
    _ = volume.real S * C := by
          rw [integral_indicator_const C hS_meas, smul_eq_mul]
    _ = C * volume.real S := mul_comm _ _
    _ ≤ C * (|(z.1 : ℝ) - w.1| * Z.2 + Z.1 * |(z.2 : ℝ) - w.2|) :=
          mul_le_mul_of_nonneg_left hS_real hC

private lemma iteratedKernel_succ_lipschitz_Icc {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ Z : ℝ≥0 × ℝ≥0}
    {M : ℝ} (hζZ : ζ ≤ Z) (hFm : Measurable F) (hFb : ∀ u ≤ Z, |F u| ≤ M) :
    ∀ n : ℕ, ContinuousOn (iteratedKernel F ζ n) (Icc ζ Z) ∧
      AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ F (toNN p) * iteratedKernel F ζ n (toNN p))
        (volume.restrict (rect ζ Z)) ∧
      (∀ z ∈ Icc ζ Z, ∀ w ∈ Icc ζ Z, n ≠ 0 →
        |iteratedKernel F ζ n z - iteratedKernel F ζ n w| ≤
          (M ^ n * ((Z.1 : ℝ) - ζ.1) ^ (n - 1) * ((Z.2 : ℝ) - ζ.2) ^ (n - 1) /
            ((Nat.factorial (n - 1) : ℝ) ^ 2)) *
            (|(z.1 : ℝ) - w.1| * Z.2 + Z.1 * |(z.2 : ℝ) - w.2|)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (F Z)) (hFb Z le_rfl)
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, fun _ _ _ _ h ↦ False.elim (h rfl)⟩
      · refine (continuousOn_const (c := (1 : ℝ))).congr fun z hz ↦ ?_
        exact iteratedKernel_zero_of_le F hz.1
      · have heq : EqOn (fun p : ℝ × ℝ ↦ F (toNN p) * iteratedKernel F ζ 0 (toNN p))
            (fun p : ℝ × ℝ ↦ F (toNN p)) (rect ζ Z) := by
          intro p hp
          dsimp only
          rw [iteratedKernel_zero_of_le F (toNN_mem_Icc hp).1, mul_one]
        exact ((hFm.comp measurable_toNN).aestronglyMeasurable.restrict).congr
          (ae_restrict_of_forall_mem (rect_measurableSet ζ Z) fun p hp ↦ (heq hp).symm)
  | succ n ih =>
      let C : ℝ :=
        M ^ (n + 1) * ((Z.1 : ℝ) - ζ.1) ^ n * ((Z.2 : ℝ) - ζ.2) ^ n /
          ((Nat.factorial n : ℝ) ^ 2)
      have hC : 0 ≤ C := by
        refine div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hM _) ?_) ?_) (by positivity)
        · exact pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζZ.1)) _
        · exact pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζZ.2)) _
      have hbd : ∀ p ∈ rect ζ Z, |F (toNN p) * iteratedKernel F ζ n (toNN p)| ≤ C := by
        intro p hp
        rcases toNN_mem_Icc hp with ⟨hζp, hpZ⟩
        rw [abs_mul]
        have hF_p : |F (toNN p)| ≤ M := hFb _ hpZ
        have hJ_p : |iteratedKernel F ζ n (toNN p)| ≤
            M ^ n * ((Z.1 : ℝ) - ζ.1) ^ n * ((Z.2 : ℝ) - ζ.2) ^ n /
              ((Nat.factorial n : ℝ) ^ 2) := by
          refine (abs_iteratedKernel_le hζp (fun u hu ↦ hFb u (le_trans hu hpZ)) n).trans ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM _)) ?_
            (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.2)) _)
            (mul_nonneg (pow_nonneg hM _)
              (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζZ.1)) _))
          · exact pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.1))
              (sub_le_sub_right (NNReal.coe_le_coe.mpr hpZ.1) _) _
          · exact pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.2))
              (sub_le_sub_right (NNReal.coe_le_coe.mpr hpZ.2) _) _
        calc
          |F (toNN p)| * |iteratedKernel F ζ n (toNN p)|
              ≤ M * (M ^ n * ((Z.1 : ℝ) - ζ.1) ^ n * ((Z.2 : ℝ) - ζ.2) ^ n /
                  ((Nat.factorial n : ℝ) ^ 2)) :=
                mul_le_mul hF_p hJ_p (abs_nonneg _) hM
          _ = C := by simp [C, pow_succ']; ring
      have hLip : ∀ z ∈ Icc ζ Z, ∀ w ∈ Icc ζ Z,
          |iteratedKernel F ζ (n + 1) z - iteratedKernel F ζ (n + 1) w| ≤
            C * (|(z.1 : ℝ) - w.1| * Z.2 + Z.1 * |(z.2 : ℝ) - w.2|) := by
        intro z hz w hw
        rw [iteratedKernel_succ_of_le F hz.1 n, iteratedKernel_succ_of_le F hw.1 n]
        exact setIntegral_sub_rect_le hz.1 hz.2 hw.2 hC ih.2.1 hbd
      have hCont : ContinuousOn (iteratedKernel F ζ (n + 1)) (Icc ζ Z) := by
        intro z hz
        rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
        let g : ℝ≥0 × ℝ≥0 → ℝ :=
          fun w ↦ C * (|(w.1 : ℝ) - z.1| * Z.2 + Z.1 * |(w.2 : ℝ) - z.2|)
        refine squeeze_zero' (g := g) (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_nhdsWithin_of_forall fun w hw ↦ ?_) ?_
        · rw [Real.norm_eq_abs]
          exact hLip w hw z hz
        · have hlim : Tendsto g (𝓝 z) (𝓝 (g z)) :=
            (by fun_prop : Continuous g).continuousAt
          simp only [g, sub_self, abs_zero, zero_mul, mul_zero, add_zero] at hlim
          exact hlim.mono_left nhdsWithin_le_nhds
      have hMeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ F (toNN p) * iteratedKernel F ζ (n + 1) (toNN p))
          (volume.restrict (rect ζ Z)) := by
        have hJ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedKernel F ζ (n + 1) (toNN p))
            (rect ζ Z) :=
          hCont.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal).continuousOn
            fun p hp ↦ toNN_mem_Icc hp
        exact ((hFm.comp measurable_toNN).aestronglyMeasurable.restrict).mul
          (hJ_cont.aestronglyMeasurable (rect_measurableSet ζ Z))
      refine ⟨hCont, hMeas, fun z hz w hw _ ↦ ?_⟩
      simpa [C] using hLip z hz w hw

/-- Lipschitz bound on `Icc ζ Z` for `iteratedKernel F ζ (n + 1)`. -/
theorem abs_iteratedKernel_sub_le {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ Z : ℝ≥0 × ℝ≥0} {M : ℝ}
    (hζZ : ζ ≤ Z) (hFm : Measurable F) (hFb : ∀ u ≤ Z, |F u| ≤ M) (n : ℕ)
    {z w : ℝ≥0 × ℝ≥0} (hz : z ∈ Icc ζ Z) (hw : w ∈ Icc ζ Z) :
    |iteratedKernel F ζ (n + 1) z - iteratedKernel F ζ (n + 1) w| ≤
      (M ^ (n + 1) * ((Z.1 : ℝ) - ζ.1) ^ n * ((Z.2 : ℝ) - ζ.2) ^ n /
        ((Nat.factorial n : ℝ) ^ 2)) *
        (|(z.1 : ℝ) - w.1| * Z.2 + Z.1 * |(z.2 : ℝ) - w.2|) := by
  simpa using (iteratedKernel_succ_lipschitz_Icc hζZ hFm hFb (n + 1)).2.2 z hz w hw
    (Nat.succ_ne_zero n)

private lemma integrableOn_F_mul_iteratedKernel {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0}
    {M : ℝ} (hζz : ζ ≤ z) (hFm : Measurable F) (hFb : ∀ u ≤ z, |F u| ≤ M) (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ F (toNN p) * iteratedKernel F ζ n (toNN p))
      (rect ζ z) volume := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (F z)) (hFb z le_rfl)
  have hmeas := (iteratedKernel_succ_lipschitz_Icc hζz hFm hFb n).2.1
  let C : ℝ :=
    M ^ (n + 1) * ((z.1 : ℝ) - ζ.1) ^ n * ((z.2 : ℝ) - ζ.2) ^ n /
      ((Nat.factorial n : ℝ) ^ 2)
  have hfin : HasFiniteIntegral (fun _ : ℝ × ℝ ↦ C) (volume.restrict (rect ζ z)) :=
    (integrableOn_const (C := C) (volume_rect_lt_top ζ z).ne).hasFiniteIntegral
  refine ⟨hmeas, hfin.mono' ?_⟩
  filter_upwards [ae_restrict_mem (rect_measurableSet ζ z)] with p hp
  rcases toNN_mem_Icc hp with ⟨hζp, hpz⟩
  rw [Real.norm_eq_abs, abs_mul]
  have hJ : |iteratedKernel F ζ n (toNN p)| ≤
      M ^ n * ((z.1 : ℝ) - ζ.1) ^ n * ((z.2 : ℝ) - ζ.2) ^ n /
        ((Nat.factorial n : ℝ) ^ 2) := by
    refine (abs_iteratedKernel_le hζp (fun u hu ↦ hFb u (le_trans hu hpz)) n).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM _)) ?_
      (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.2)) _)
      (mul_nonneg (pow_nonneg hM _)
        (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζz.1)) _))
    · exact pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.1))
        (sub_le_sub_right (NNReal.coe_le_coe.mpr hpz.1) _) _
    · exact pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.2))
        (sub_le_sub_right (NNReal.coe_le_coe.mpr hpz.2) _) _
  calc
    |F (toNN p)| * |iteratedKernel F ζ n (toNN p)|
        ≤ M * (M ^ n * ((z.1 : ℝ) - ζ.1) ^ n * ((z.2 : ℝ) - ζ.2) ^ n /
            ((Nat.factorial n : ℝ) ^ 2)) := mul_le_mul (hFb _ hpz) hJ (abs_nonneg _) hM
    _ = C := by simp [C, pow_succ']; ring

/-- Integral equation for `riemannKernel F ζ` on `ζ ≤ z`. -/
theorem riemannKernel_eq_one_add_integral {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ z : ℝ≥0 × ℝ≥0} {M : ℝ}
    (hζz : ζ ≤ z) (hFm : Measurable F) (hFb : ∀ u ≤ z, |F u| ≤ M) :
    riemannKernel F ζ z =
      1 + ∫ p in Icc (ζ.1 : ℝ) (z.1 : ℝ) ×ˢ Icc (ζ.2 : ℝ) (z.2 : ℝ),
        F (p.1.toNNReal, p.2.toNNReal) *
          riemannKernel F ζ (p.1.toNNReal, p.2.toNNReal) ∂volume := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (F z)) (hFb z le_rfl)
  rw [riemannKernel_def, (summable_iteratedKernel hFb).tsum_eq_zero_add,
    iteratedKernel_zero_of_le F hζz]
  congr 1
  have hsucc : ∀ n : ℕ, iteratedKernel F ζ (n + 1) z =
      ∫ p in rect ζ z, F (toNN p) * iteratedKernel F ζ n (toNN p) ∂volume :=
    fun n ↦ iteratedKernel_succ_of_le F hζz n
  simp_rw [hsucc]
  have hF_int : ∀ n : ℕ, Integrable (fun p : ℝ × ℝ ↦ F (toNN p) * iteratedKernel F ζ n (toNN p))
      (volume.restrict (rect ζ z)) :=
    fun n ↦ integrableOn_F_mul_iteratedKernel hζz hFm hFb n
  let r : ℝ := M * ((z.1 : ℝ) - ζ.1) * ((z.2 : ℝ) - ζ.2)
  have hr : 0 ≤ r :=
    mul_nonneg (mul_nonneg hM (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζz.1)))
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζz.2))
  have hF_sum : Summable (fun n : ℕ ↦
      ∫ p in rect ζ z, ‖F (toNN p) * iteratedKernel F ζ n (toNN p)‖ ∂volume) := by
    let V : ℝ := volume.real (rect ζ z)
    have hV : 0 ≤ V := measureReal_nonneg
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((Real.summable_pow_div_factorial r).mul_left (M * V))
    let C : ℝ := M * r ^ n / (Nat.factorial n : ℝ)
    have hC_bd : ∀ᵐ p ∂(volume.restrict (rect ζ z)),
        ‖‖F (toNN p) * iteratedKernel F ζ n (toNN p)‖‖ ≤ C := by
      filter_upwards [ae_restrict_mem (rect_measurableSet ζ z)] with p hp
      rcases toNN_mem_Icc hp with ⟨hζp, hpz⟩
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul]
      have hJ : |iteratedKernel F ζ n (toNN p)| ≤ r ^ n / (Nat.factorial n : ℝ) := by
        refine (abs_iteratedKernel_le hζp (fun u hu ↦ hFb u (le_trans hu hpz)) n).trans ?_
        have h1 : M ^ n * (((toNN p).1 : ℝ) - ζ.1) ^ n * (((toNN p).2 : ℝ) - ζ.2) ^ n ≤
            r ^ n := by
          have : r ^ n = M ^ n * ((z.1 : ℝ) - ζ.1) ^ n * ((z.2 : ℝ) - ζ.2) ^ n := by
            simp [r, mul_pow]
          rw [this]
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM _)) ?_
            (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.2)) _)
            (mul_nonneg (pow_nonneg hM _)
              (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζz.1)) _))
          · exact pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.1))
              (sub_le_sub_right (NNReal.coe_le_coe.mpr hpz.1) _) _
          · exact pow_le_pow_left₀ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζp.2))
              (sub_le_sub_right (NNReal.coe_le_coe.mpr hpz.2) _) _
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
          (div_le_div_of_nonneg_left (pow_nonneg hr n) (by positivity) (fact_le_fact_sq n))
      calc
        |F (toNN p)| * |iteratedKernel F ζ n (toNN p)|
            ≤ M * (r ^ n / (Nat.factorial n : ℝ)) :=
              mul_le_mul (hFb _ hpz) hJ (abs_nonneg _) hM
        _ = C := by ring
    have hfin : IsFiniteMeasure (volume.restrict (rect ζ z)) :=
      ⟨by simpa using volume_rect_lt_top ζ z⟩
    have hle := norm_integral_le_of_norm_le_const hC_bd
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      Measure.real_def, Measure.restrict_apply_univ] at hle
    refine hle.trans_eq ?_
    simp only [C, V, Measure.real_def]
    ring
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine setIntegral_congr_fun (rect_measurableSet ζ z) fun p _ ↦ ?_
  dsimp only [toNN]
  rw [tsum_mul_left, riemannKernel_def]

/-- Solution formula and integral equation for Lemma `\ref{pde0}`(i) (`main.tex:275-289`):
for bounded measurable `h` and `y₀ : ℝ`, `y z := y₀ * riemannKernel h (0, 0) z` solves
`y z = y₀ + ∫ p in [0, t] × [0, x], h(p) y(p) dp` with `y(0, x) = y(t, 0) = y₀`. -/
theorem riemannKernel_integral_eq {h : ℝ≥0 × ℝ≥0 → ℝ} {z : ℝ≥0 × ℝ≥0} {M : ℝ}
    (hhm : Measurable h) (hhb : ∀ u ≤ z, |h u| ≤ M) (y₀ : ℝ) :
    y₀ * riemannKernel h (0, 0) z =
      y₀ + ∫ p in Icc (0 : ℝ) (z.1 : ℝ) ×ˢ Icc (0 : ℝ) (z.2 : ℝ),
        h (p.1.toNNReal, p.2.toNNReal) *
          (y₀ * riemannKernel h (0, 0) (p.1.toNNReal, p.2.toNNReal)) ∂volume := by
  have heq := riemannKernel_eq_one_add_integral (ζ := (0, 0)) ⟨bot_le, bot_le⟩ hhm hhb
  calc
    y₀ * riemannKernel h (0, 0) z
        = y₀ * (1 + ∫ p in Icc (0 : ℝ) (z.1 : ℝ) ×ˢ Icc (0 : ℝ) (z.2 : ℝ),
            h (p.1.toNNReal, p.2.toNNReal) *
              riemannKernel h (0, 0) (p.1.toNNReal, p.2.toNNReal) ∂volume) := by
          simpa using congrArg (y₀ * ·) heq
    _ = y₀ + ∫ p in Icc (0 : ℝ) (z.1 : ℝ) ×ˢ Icc (0 : ℝ) (z.2 : ℝ),
          y₀ * (h (p.1.toNNReal, p.2.toNNReal) *
            riemannKernel h (0, 0) (p.1.toNNReal, p.2.toNNReal)) ∂volume := by
          rw [mul_add, mul_one, integral_const_mul]
    _ = y₀ + ∫ p in Icc (0 : ℝ) (z.1 : ℝ) ×ˢ Icc (0 : ℝ) (z.2 : ℝ),
          h (p.1.toNNReal, p.2.toNNReal) *
            (y₀ * riemannKernel h (0, 0) (p.1.toNNReal, p.2.toNNReal)) ∂volume := by
          congr 1
          refine setIntegral_congr_fun (rect_measurableSet (0, 0) z) fun p _ ↦ ?_
          ring

/-- Boundary value of `y z = y₀ * riemannKernel h (0, 0) z` on `{t = 0}`. -/
theorem riemannKernel_mul_zero_left (h : ℝ≥0 × ℝ≥0 → ℝ) (y₀ : ℝ) (x : ℝ≥0) :
    y₀ * riemannKernel h (0, 0) (0, x) = y₀ := by
  rw [riemannKernel_zero_left, mul_one]

/-- Boundary value of `y z = y₀ * riemannKernel h (0, 0) z` on `{x = 0}`. -/
theorem riemannKernel_mul_zero_right (h : ℝ≥0 × ℝ≥0 → ℝ) (y₀ : ℝ) (t : ℝ≥0) :
    y₀ * riemannKernel h (0, 0) (t, 0) = y₀ := by
  rw [riemannKernel_zero_right, mul_one]

end GoursatIntegral

end Papers.arxiv_2407_06386
