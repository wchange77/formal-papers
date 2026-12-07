module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Suddhasattwa Das, "Image
   denoising as a conditional expectation", arXiv:2505.21546 (v1),
   https://arxiv.org/abs/2505.21546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21546.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Polynomial

/-!
# Non-Universal Continuous SPD Kernel Counterexample for `arXiv:2505.21546v1`

Constructs an explicit jointly continuous, symmetric, strictly positive definite kernel
`nonUnivZeroMeanCosKernel : unitSquare → unitSquare → ℝ` satisfying Assumption 5 (`A:5`,
`IsContinuousSPD`) on `[0, 1]²`, such that every kernel section `y ↦ k(x, y)` has zero integral
against the uniform Lebesgue probability measure `uniformUnitSquare`. Consequently, no finite
linear combination of kernel sections can approximate the constant true image `1` within `< 1` in
supremum norm.

## Main declarations

- `cosSeries1D`: one-dimensional dyadic cosine-series Mercer kernel on `ℝ × ℝ` omitting the
  constant mode `m = 0`.
- `nonUnivZeroMeanCosKernel`: tensor-product kernel on `unitSquare × unitSquare`.
- `isStrictlyPosDef_nonUnivZeroMeanCosKernel`, `isContinuousSPD_nonUnivZeroMeanCosKernel`:
  proofs that `nonUnivZeroMeanCosKernel` is strictly positive definite and satisfies
  `IsContinuousSPD`.
- `integral_nonUnivZeroMeanCosKernel_eq_zero`: vanishing of every kernel section's spatial mean
  against `uniformUnitSquare`.
- `exists_one_sub_span_ge_one`: uniform `L^∞` non-approximability of the constant image `1` by the
  linear span of kernel sections on `unitSquare`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_21546

/-! ### Dyadic Cosine-Series Mercer Kernel on `[0, 1]²` -/

/-- One-dimensional dyadic cosine-series kernel omitting the constant mode:
`∑_{m ≥ 0} 2^{-(m + 1)} cos((m + 1) π u) cos((m + 1) π v)`. -/
def cosSeries1D (u v : ℝ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) *
    Real.cos ((m + 1 : ℕ) * Real.pi * u) * Real.cos ((m + 1 : ℕ) * Real.pi * v)

/-- Unfolding identity for `cosSeries1D`. -/
theorem cosSeries1D_def (u v : ℝ) :
    cosSeries1D u v =
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) *
        Real.cos ((m + 1 : ℕ) * Real.pi * u) * Real.cos ((m + 1 : ℕ) * Real.pi * v) := by
  rfl

/-- Pointwise evaluation of `cosSeries1D`. -/
@[simp, grind =]
theorem cosSeries1D_apply (u v : ℝ) :
    cosSeries1D u v =
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) *
        Real.cos ((m + 1 : ℕ) * Real.pi * u) * Real.cos ((m + 1 : ℕ) * Real.pi * v) := by
  rfl

/-- Tensor-product dyadic cosine-series kernel on `unitSquare` (`[0, 1]²`). -/
def nonUnivZeroMeanCosKernel (x y : unitSquare) : ℝ :=
  cosSeries1D (x.1 0) (y.1 0) * cosSeries1D (x.1 1) (y.1 1)

/-- Unfolding identity for `nonUnivZeroMeanCosKernel`. -/
theorem nonUnivZeroMeanCosKernel_def (x y : unitSquare) :
    nonUnivZeroMeanCosKernel x y = cosSeries1D (x.1 0) (y.1 0) * cosSeries1D (x.1 1) (y.1 1) := by
  rfl

/-- Pointwise evaluation of `nonUnivZeroMeanCosKernel`. -/
@[simp, grind =]
theorem nonUnivZeroMeanCosKernel_apply (x y : unitSquare) :
    nonUnivZeroMeanCosKernel x y = cosSeries1D (x.1 0) (y.1 0) * cosSeries1D (x.1 1) (y.1 1) := by
  rfl

/-! ### Summability, Continuity, and Symmetry -/

private noncomputable def cosMode (m : ℕ) (u : ℝ) : ℝ :=
  Real.cos ((m + 1 : ℕ) * Real.pi * u)

private theorem summable_half_pow : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) := by
  have h : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) = fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    ext m; ring
  rw [h]
  exact summable_geometric_two.mul_left (1 / 2 : ℝ)

private theorem norm_cosTerm_le (m : ℕ) (u v : ℝ) :
    ‖(1 / 2 : ℝ) ^ (m + 1) * cosMode m u * cosMode m v‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
  have hc1 := Real.abs_cos_le_one ((m + 1 : ℕ) * Real.pi * u)
  have hc2 := Real.abs_cos_le_one ((m + 1 : ℕ) * Real.pi * v)
  have h12 : |cosMode m u| * |cosMode m v| ≤ 1 :=
    (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  calc (1 / 2 : ℝ) ^ (m + 1) * |cosMode m u| * |cosMode m v|
      = (1 / 2 : ℝ) ^ (m + 1) * (|cosMode m u| * |cosMode m v|) := by ring
    _ ≤ (1 / 2 : ℝ) ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left h12 (pow_nonneg (by norm_num) _)
    _ = (1 / 2 : ℝ) ^ (m + 1) := mul_one _

/-- Summability of the defining series of `cosSeries1D`. -/
private theorem summable_cosSeries1D (u v : ℝ) :
    Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) *
      Real.cos ((m + 1 : ℕ) * Real.pi * u) * Real.cos ((m + 1 : ℕ) * Real.pi * v) :=
  Summable.of_norm_bounded summable_half_pow fun m ↦ norm_cosTerm_le m u v

/-- Joint continuity of `cosSeries1D` on `ℝ × ℝ`. -/
theorem continuous_uncurry_cosSeries1D : Continuous (Function.uncurry cosSeries1D) := by
  refine continuous_tsum (fun m ↦ ?_) summable_half_pow (fun m p ↦ norm_cosTerm_le m p.1 p.2)
  exact ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))

/-- Joint continuity of `nonUnivZeroMeanCosKernel` on `unitSquare × unitSquare`. -/
theorem continuous_uncurry_nonUnivZeroMeanCosKernel :
    Continuous (Function.uncurry nonUnivZeroMeanCosKernel) := by
  have hx0 : Continuous fun p : unitSquare × unitSquare ↦ p.1.1 0 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val).comp
      continuous_fst
  have hy0 : Continuous fun p : unitSquare × unitSquare ↦ p.2.1 0 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val).comp
      continuous_snd
  have hx1 : Continuous fun p : unitSquare × unitSquare ↦ p.1.1 1 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val).comp
      continuous_fst
  have hy1 : Continuous fun p : unitSquare × unitSquare ↦ p.2.1 1 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val).comp
      continuous_snd
  exact (continuous_uncurry_cosSeries1D.comp (hx0.prodMk hy0)).mul
    (continuous_uncurry_cosSeries1D.comp (hx1.prodMk hy1))

/-- Symmetry of `nonUnivZeroMeanCosKernel`. -/
theorem nonUnivZeroMeanCosKernel_symm (x y : unitSquare) :
    nonUnivZeroMeanCosKernel x y = nonUnivZeroMeanCosKernel y x := by
  simp only [nonUnivZeroMeanCosKernel_apply, cosSeries1D_apply]
  congr 1 <;> congr 1 <;> ext m <;> ring

/-! ### Strict Positive Definiteness via Chebyshev Polynomials -/

private theorem summable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable fun m : ℕ ↦ ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem quadForm_nonUnivZeroMeanCosKernel {n : ℕ} (x : Fin n → unitSquare)
    (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * nonUnivZeroMeanCosKernel (x i) (x j) * c j =
      ∑' m : ℕ, ∑' r : ℕ,
        (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (r + 1) *
          (∑ i, c i * cosMode m ((x i).1 0) * cosMode r ((x i).1 1)) ^ 2 := by
  let w (m r : ℕ) : ℝ := (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (r + 1)
  let φ (m r : ℕ) (i : Fin n) : ℝ := c i * cosMode m ((x i).1 0) * cosMode r ((x i).1 1)
  have hinner (m : ℕ) (i j : Fin n) :
      (∑' r : ℕ, w m r * φ m r i * φ m r j) =
        ((1 / 2 : ℝ) ^ (m + 1) * cosMode m ((x i).1 0) * cosMode m ((x j).1 0)) *
          (c i * cosSeries1D ((x i).1 1) ((x j).1 1) * c j) := by
    have heq : (fun r : ℕ ↦ w m r * φ m r i * φ m r j) = fun r : ℕ ↦
        (((1 / 2 : ℝ) ^ (m + 1) * cosMode m ((x i).1 0) * cosMode m ((x j).1 0)) * c i * c j) *
        ((1 / 2 : ℝ) ^ (r + 1) *
          Real.cos ((r + 1 : ℕ) * Real.pi * (x i).1 1) *
          Real.cos ((r + 1 : ℕ) * Real.pi * (x j).1 1)) := by
      ext r; dsimp only [w, φ, cosMode]; ring
    rw [heq, (summable_cosSeries1D ((x i).1 1) ((x j).1 1)).tsum_mul_left, cosSeries1D_apply]
    ring
  have hsum_r (m : ℕ) (i j : Fin n) : Summable fun r : ℕ ↦ w m r * φ m r i * φ m r j := by
    have heq : (fun r : ℕ ↦ w m r * φ m r i * φ m r j) = fun r : ℕ ↦
        (((1 / 2 : ℝ) ^ (m + 1) * cosMode m ((x i).1 0) * cosMode m ((x j).1 0)) * c i * c j) *
        ((1 / 2 : ℝ) ^ (r + 1) *
          Real.cos ((r + 1 : ℕ) * Real.pi * (x i).1 1) *
          Real.cos ((r + 1 : ℕ) * Real.pi * (x j).1 1)) := by
      ext r; dsimp only [w, φ, cosMode]; ring
    rw [heq]; exact (summable_cosSeries1D ((x i).1 1) ((x j).1 1)).mul_left _
  have hsum_m (i j : Fin n) : Summable fun m : ℕ ↦ ∑' r : ℕ, w m r * φ m r i * φ m r j := by
    simp_rw [hinner]
    have heq :
        (fun m : ℕ ↦
          ((1 / 2 : ℝ) ^ (m + 1) * cosMode m ((x i).1 0) * cosMode m ((x j).1 0)) *
            (c i * cosSeries1D ((x i).1 1) ((x j).1 1) * c j)) =
        fun m : ℕ ↦
          ((1 / 2 : ℝ) ^ (m + 1) *
            Real.cos ((m + 1 : ℕ) * Real.pi * (x i).1 0) *
            Real.cos ((m + 1 : ℕ) * Real.pi * (x j).1 0)) *
            (c i * cosSeries1D ((x i).1 1) ((x j).1 1) * c j) := rfl
    rw [heq]; exact (summable_cosSeries1D ((x i).1 0) ((x j).1 0)).mul_right _
  have hterm (i j : Fin n) :
      c i * nonUnivZeroMeanCosKernel (x i) (x j) * c j =
        ∑' m : ℕ, ∑' r : ℕ, w m r * φ m r i * φ m r j := by
    simp_rw [hinner]
    have heq :
        (fun m : ℕ ↦
          ((1 / 2 : ℝ) ^ (m + 1) * cosMode m ((x i).1 0) * cosMode m ((x j).1 0)) *
            (c i * cosSeries1D ((x i).1 1) ((x j).1 1) * c j)) =
        fun m : ℕ ↦
          ((1 / 2 : ℝ) ^ (m + 1) *
            Real.cos ((m + 1 : ℕ) * Real.pi * (x i).1 0) *
            Real.cos ((m + 1 : ℕ) * Real.pi * (x j).1 0)) *
            (c i * cosSeries1D ((x i).1 1) ((x j).1 1) * c j) := rfl
    rw [heq, (summable_cosSeries1D ((x i).1 0) ((x j).1 0)).tsum_mul_right,
      nonUnivZeroMeanCosKernel_apply, cosSeries1D_apply]
    ring
  simp_rw [hterm]
  simp_rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_m _ j)]
  rw [← Summable.tsum_finsetSum (fun i _ ↦
    summable_finset_sum_real Finset.univ _ fun j _ ↦ hsum_m i j)]
  congr 1; ext m
  simp_rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_r m _ j)]
  rw [← Summable.tsum_finsetSum (fun i _ ↦
    summable_finset_sum_real Finset.univ _ fun j _ ↦ hsum_r m i j)]
  congr 1; ext r
  change ∑ i, ∑ j, w m r * φ m r i * φ m r j = w m r * (∑ i, φ m r i) ^ 2
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
  ring

private theorem cos_pi_injOn_Icc :
    Set.InjOn (fun t : ℝ ↦ Real.cos (Real.pi * t)) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : Real.pi * t₁ ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₁.1, mul_le_of_le_one_right Real.pi_pos.le ht₁.2⟩
  have h2 : Real.pi * t₂ ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₂.1, mul_le_of_le_one_right Real.pi_pos.le ht₂.2⟩
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.strictAntiOn_cos.injOn h1 h2 heq)

private theorem integral_cosMode_eq_zero (m : ℕ) :
    ∫ t in (0 : ℝ)..1, cosMode m t = 0 := by
  set ω : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi
  have hω : ω ≠ 0 := by positivity
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (cosMode m t) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t h1
    convert h2.div_const ω using 1
    dsimp only [cosMode, ω]
    field_simp
  have hcont : Continuous fun t : ℝ ↦ cosMode m t := by unfold cosMode; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have h1 : ω * 1 = ((m + 1 : ℕ) : ℝ) * Real.pi := by simp [ω]
  have h0 : ω * 0 = 0 := by simp [ω]
  rw [h1, h0, Real.sin_nat_mul_pi, Real.sin_zero, zero_div, sub_self]

private theorem poly_decomp_chebyshev (p : Polynomial ℝ) :
    ∃ (α₀ : ℝ) (g : ℝ → ℝ),
      (∀ u : ℝ, p.eval u = α₀ + g u) ∧
      (∫ t in (0 : ℝ)..1, g (Real.cos (Real.pi * t)) = 0) ∧
      (∀ (ι : Type*) (s : Finset ι) (t : ι → ℝ) (d : ι → ℝ),
        (∀ m : ℕ, ∑ i ∈ s, d i * cosMode m (t i) = 0) →
        ∑ i ∈ s, d i * g (Real.cos (Real.pi * t i)) = 0) := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
      refine ⟨p.coeff 0, fun _ ↦ 0, fun u ↦ by rw [hp]; simp, by simp, fun _ _ _ _ _ ↦ by simp⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
      let T : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (k + 1)
      have hT_deg : T.natDegree = k + 1 := Polynomial.Chebyshev.natDegree_T ℝ (k + 1)
      have hT_lc : T.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [T, h] at hT_deg)
      let a : ℝ := p.leadingCoeff / T.leadingCoeff
      let p' : Polynomial ℝ := p - Polynomial.C a * T
      have hp'_deg : p'.natDegree < k + 1 := by
        refine lt_of_le_of_ne ?_ ?_
        · exact le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (le_of_eq hd) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hT_deg)))
        · intro heq
          have hcoeff0 : (p - Polynomial.C a * T).coeff (k + 1) = 0 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hp_c : p.coeff (k + 1) = p.leadingCoeff := by
              change p.coeff k.succ = p.leadingCoeff
              rw [← hd]
              rfl
            have hT_c : T.coeff (k + 1) = T.leadingCoeff := by rw [← hT_deg]; rfl
            rw [hp_c, hT_c]
            dsimp only [a]
            rw [div_mul_cancel₀ _ hT_lc, sub_self]
          have hne : p'.coeff p'.natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at heq)
          rw [heq] at hne
          exact hne hcoeff0
      obtain ⟨α₀, g', heval', hint', hann'⟩ := ih p'.natDegree hp'_deg p' rfl
      refine ⟨α₀, fun u ↦ g' u + a * T.eval u, fun u ↦ ?_, ?_, fun ι s t d hw ↦ ?_⟩
      · have hsub : p'.eval u = p.eval u - a * T.eval u := by simp [p']
        linarith [heval' u]
      · have hT_cos : ∀ u : ℝ, T.eval (Real.cos (Real.pi * u)) = cosMode k u := by
          intro u; simp only [T, cosMode, Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring
        have hint_g : IntervalIntegrable (fun u ↦ g' (Real.cos (Real.pi * u))) volume 0 1 := by
          have hcont : Continuous fun u : ℝ ↦ p'.eval (Real.cos (Real.pi * u)) - α₀ :=
            ((p'.continuous_eval₂ (RingHom.id ℝ)).comp
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
              continuous_const
          have heq : (fun u ↦ g' (Real.cos (Real.pi * u))) =
              fun u ↦ p'.eval (Real.cos (Real.pi * u)) - α₀ := by
            ext u; linarith [heval' (Real.cos (Real.pi * u))]
          rw [heq]; exact hcont.intervalIntegrable 0 1
        have hint_T :
            IntervalIntegrable (fun u ↦ a * T.eval (Real.cos (Real.pi * u))) volume 0 1 :=
          (continuous_const.mul ((T.continuous_eval₂ (RingHom.id ℝ)).comp
            (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hint_g hint_T, hint', zero_add,
          intervalIntegral.integral_const_mul]
        simp_rw [hT_cos, integral_cosMode_eq_zero k, mul_zero]
      · have hT_cos : ∀ i : ι, T.eval (Real.cos (Real.pi * t i)) = cosMode k (t i) := by
          intro i; simp only [T, cosMode, Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring
        have hsplit : (∑ i ∈ s, d i * (g' (Real.cos (Real.pi * t i)) +
              a * T.eval (Real.cos (Real.pi * t i)))) =
            (∑ i ∈ s, d i * g' (Real.cos (Real.pi * t i))) +
            a * (∑ i ∈ s, d i * cosMode k (t i)) := by
          simp_rw [hT_cos, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
          congr 1; ext i; ring
        rw [hsplit, hann' ι s t d hw, hw k, mul_zero, add_zero]

private theorem eq_zero_of_sum_cosMode_eq_zero {ι : Type*}
    (s : Finset ι) (t : ι → ℝ) (ht_mem : ∀ i ∈ s, t i ∈ Icc (0 : ℝ) 1)
    (ht_inj : Set.InjOn t s) (d : ι → ℝ)
    (horth : ∀ m : ℕ, ∑ i ∈ s, d i * cosMode m (t i) = 0) :
    ∀ i ∈ s, d i = 0 := by
  classical
  intro i₀ hi₀
  let w : ι → ℝ := fun i ↦ Real.cos (Real.pi * t i)
  have hw_inj : Set.InjOn w s := cos_pi_injOn_Icc.comp ht_inj ht_mem
  let q : Polynomial ℝ := ∏ i ∈ s.erase i₀, (Polynomial.X - Polynomial.C (w i)) ^ 2
  let W : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (w i)) ^ 2
  have hW_nonneg : ∀ u : ℝ, 0 ≤ W.eval (Real.cos (Real.pi * u)) := by
    intro u
    simp only [W, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_nonneg fun i _ ↦ sq_nonneg _
  have hW_pos_at : ∃ u ∈ Ioo (0 : ℝ) 1, 0 < W.eval (Real.cos (Real.pi * u)) := by
    have hfin : (s.image t : Set ℝ).Finite := Finset.finite_toSet _
    have hsub : ¬ (Ioo (0 : ℝ) 1 ⊆ (s.image t : Set ℝ)) := fun hsub ↦
      (Set.Ioo_infinite zero_lt_one) (hfin.subset hsub)
    obtain ⟨u, hu_mem, hu_not⟩ := Set.not_subset.mp hsub
    refine ⟨u, hu_mem, lt_of_le_of_ne (hW_nonneg u) (Ne.symm ?_)⟩
    simp only [W, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    intro hprod0
    obtain ⟨i, hi, hzero⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hcos_eq : Real.cos (Real.pi * u) = Real.cos (Real.pi * t i) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    exact hu_not (Finset.mem_image.mpr ⟨i, hi,
      (cos_pi_injOn_Icc (Ioo_subset_Icc_self hu_mem) (ht_mem i hi) hcos_eq).symm⟩)
  have hW_int_pos : 0 < ∫ u in (0 : ℝ)..1, W.eval (Real.cos (Real.pi * u)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcont : Continuous fun u : ℝ ↦ W.eval (Real.cos (Real.pi * u)) :=
      (W.continuous_eval₂ (RingHom.id ℝ)).comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    obtain ⟨u₀, hu₀_mem, hu₀_pos⟩ := hW_pos_at
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (W.eval (Real.cos (Real.pi * u₀)) / 2) (half_pos hu₀_pos)
    let a : ℝ := max (1 / 4 * u₀) (u₀ - δ / 2)
    let b : ℝ := min ((u₀ + 1) / 2) (u₀ + δ / 2)
    have ha_pos : 0 < a := lt_max_of_lt_left (by linarith [hu₀_mem.1])
    have ha_lt_u₀ : a < u₀ := max_lt (by linarith [hu₀_mem.1]) (by linarith)
    have hu₀_lt_b : u₀ < b := lt_min (by linarith [hu₀_mem.2]) (by linarith)
    have hb_lt_one : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hu₀_mem.2])
    have hab : a < b := ha_lt_u₀.trans hu₀_lt_b
    let m₀ : ℝ := W.eval (Real.cos (Real.pi * u₀)) / 2
    have hm₀_pos : 0 < m₀ := half_pos hu₀_pos
    have hbound_on : ∀ u ∈ Ioc a b, m₀ ≤ W.eval (Real.cos (Real.pi * u)) := by
      intro u hu
      have hdist : dist u u₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have ha_ge : u₀ - δ / 2 ≤ a := le_max_right _ _
        have hb_le : b ≤ u₀ + δ / 2 := min_le_right _ _
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hnear := Real.dist_eq _ _ ▸ hδ_ball hdist
      have hle := (abs_lt.mp hnear).1
      dsimp only [m₀]; linarith
    have hmono1 : ∫ u in Ioc a b, m₀ ≤ ∫ u in Ioc a b, W.eval (Real.cos (Real.pi * u)) :=
      setIntegral_mono_on (integrableOn_const (by simp))
        (hcont.integrableOn_Ioc) measurableSet_Ioc hbound_on
    have hmono2 : ∫ u in Ioc a b, W.eval (Real.cos (Real.pi * u)) ≤
        ∫ u in Ioc 0 1, W.eval (Real.cos (Real.pi * u)) :=
      setIntegral_mono_set (hcont.integrableOn_Ioc) (.of_forall hW_nonneg)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc ha_pos.le hb_lt_one.le))
    have hconst_int : ∫ u in Ioc a b, m₀ = (b - a) * m₀ := by simp [smul_eq_mul, hab.le]
    linarith [mul_pos (sub_pos.mpr hab) hm₀_pos]
  let c_ratio : ℝ := (∫ u in (0 : ℝ)..1, q.eval (Real.cos (Real.pi * u))) /
    (∫ u in (0 : ℝ)..1, W.eval (Real.cos (Real.pi * u)))
  let p : Polynomial ℝ := q - Polynomial.C c_ratio * W
  have hp_int : ∫ u in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * u)) = 0 := by
    have hq_int : IntervalIntegrable (fun u ↦ q.eval (Real.cos (Real.pi * u))) volume 0 1 :=
      ((q.continuous_eval₂ (RingHom.id ℝ)).comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hW_int : IntervalIntegrable
        (fun u ↦ c_ratio * W.eval (Real.cos (Real.pi * u))) volume 0 1 :=
      (continuous_const.mul ((W.continuous_eval₂ (RingHom.id ℝ)).comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
    have heq : (fun u ↦ p.eval (Real.cos (Real.pi * u))) =
        fun u ↦ q.eval (Real.cos (Real.pi * u)) - c_ratio * W.eval (Real.cos (Real.pi * u)) := by
      ext u; simp [p]
    rw [heq, intervalIntegral.integral_sub hq_int hW_int, intervalIntegral.integral_const_mul]
    simp only [c_ratio]
    rw [div_mul_cancel₀ _ hW_int_pos.ne', sub_self]
  obtain ⟨α₀, g, heval, hint_g, hann⟩ := poly_decomp_chebyshev p
  have hα₀ : α₀ = 0 := by
    have hint_p : ∫ u in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * u)) = α₀ := by
      have heq : (fun u ↦ p.eval (Real.cos (Real.pi * u))) =
          fun u ↦ α₀ + g (Real.cos (Real.pi * u)) := funext fun u ↦ heval _
      have hint_g' : IntervalIntegrable (fun u ↦ g (Real.cos (Real.pi * u))) volume 0 1 := by
        have hsub : (fun u ↦ g (Real.cos (Real.pi * u))) =
            fun u ↦ p.eval (Real.cos (Real.pi * u)) - α₀ :=
          funext fun u ↦ by linarith [heval (Real.cos (Real.pi * u))]
        rw [hsub]
        exact (((p.continuous_eval₂ (RingHom.id ℝ)).comp (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).sub continuous_const).intervalIntegrable 0 1
      rw [heq, intervalIntegral.integral_add intervalIntegrable_const hint_g', hint_g, add_zero,
        intervalIntegral.integral_const, sub_zero, one_smul]
    linarith
  have hp_sum : ∑ i ∈ s, d i * p.eval (w i) = 0 := by
    have heq : (fun i ↦ d i * p.eval (w i)) = fun i ↦ d i * g (Real.cos (Real.pi * t i)) := by
      ext i; simp [w, heval, hα₀]
    rw [Finset.sum_congr rfl fun i _ ↦ congrFun heq i]
    exact hann ι s t d horth
  have hW_vanish : ∀ i ∈ s, W.eval (w i) = 0 := by
    intro i hi
    simp only [W, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero hi (by simp)
  have hq_vanish : ∀ i ∈ s, i ≠ i₀ → q.eval (w i) = 0 := by
    intro i hi hne
    simp only [q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hi⟩) (by simp)
  have hsum_single : ∑ i ∈ s, d i * p.eval (w i) = d i₀ * q.eval (w i₀) := by
    rw [Finset.sum_eq_single i₀]
    · simp [p, hW_vanish i₀ hi₀]
    · intro i hi hne; simp [p, hq_vanish i hi hne, hW_vanish i hi]
    · intro hnot; exact False.elim (hnot hi₀)
  have hq_pos : 0 < q.eval (w i₀) := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_pos fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hmem : i ∈ s := (Finset.mem_erase.mp hi).2
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne (hw_inj hmem hi₀ h.symm))
  rw [hsum_single, mul_eq_zero] at hp_sum
  exact hp_sum.resolve_right hq_pos.ne'

/-- `nonUnivZeroMeanCosKernel` is strictly positive definite on `unitSquare`. -/
theorem isStrictlyPosDef_nonUnivZeroMeanCosKernel :
    Matrix.IsStrictlyPosDef nonUnivZeroMeanCosKernel := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos]
  refine ⟨fun x y ↦ ?_, fun n x hx c hc ↦ ?_⟩
  · simp only [starRingEnd_apply, star_trivial]
    exact nonUnivZeroMeanCosKernel_symm x y
  · simp only [starRingEnd_apply, star_trivial]
    have hnonneg : 0 ≤ ∑ i, ∑ j, c i * nonUnivZeroMeanCosKernel (x i) (x j) * c j := by
      rw [quadForm_nonUnivZeroMeanCosKernel]
      exact tsum_nonneg fun m ↦ tsum_nonneg fun r ↦ by positivity
    refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
    intro hzero
    rw [quadForm_nonUnivZeroMeanCosKernel] at hzero
    have horth : ∀ m r : ℕ, ∑ i, c i * cosMode m ((x i).1 0) * cosMode r ((x i).1 1) = 0 := by
      intro m r
      let B : ℝ := (∑ i : Fin n, |c i|) ^ 2
      have hterm_le (m' r' : ℕ) :
          (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) *
            (∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2 ≤
          (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have habs : |∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)| ≤
            ∑ i : Fin n, |c i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul, abs_mul]
          have h1 : |cosMode m' ((x i).1 0)| ≤ 1 := Real.abs_cos_le_one _
          have h2 : |cosMode r' ((x i).1 1)| ≤ 1 := Real.abs_cos_le_one _
          calc |c i| * |cosMode m' ((x i).1 0)| * |cosMode r' ((x i).1 1)|
              ≤ |c i| * 1 * 1 := by gcongr
            _ = |c i| := by ring
        calc (∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2
            = |∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)| ^ 2 := (sq_abs _).symm
          _ ≤ (∑ i : Fin n, |c i|) ^ 2 := by gcongr
      have hsum_inner (m' : ℕ) : Summable fun r' : ℕ ↦
          (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) *
            (∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hterm_le m')
          ((summable_half_pow.mul_left _).mul_right B)
      have hsum_outer : Summable fun m' : ℕ ↦ ∑' r' : ℕ,
          (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) *
            (∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2 := by
        refine Summable.of_nonneg_of_le (fun m' ↦ tsum_nonneg fun _ ↦ by positivity)
          (fun m' ↦ ?_) (summable_half_pow.mul_right ((∑' r' : ℕ, (1 / 2 : ℝ) ^ (r' + 1)) * B))
        calc ∑' r' : ℕ, (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) *
              (∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2
            ≤ ∑' r' : ℕ, (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) * B :=
              (hsum_inner m').tsum_le_tsum (hterm_le m')
                ((summable_half_pow.mul_left _).mul_right B)
          _ = (1 / 2 : ℝ) ^ (m' + 1) * ((∑' r' : ℕ, (1 / 2 : ℝ) ^ (r' + 1)) * B) := by
              have heq : (fun r' : ℕ ↦ (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) * B) =
                  fun r' ↦ (1 / 2 : ℝ) ^ (m' + 1) * ((1 / 2 : ℝ) ^ (r' + 1) * B) := by
                ext r'; ring
              rw [heq, (summable_half_pow.mul_right B).tsum_mul_left,
                summable_half_pow.tsum_mul_right]
      by_contra hne
      have hpos_term :
          0 < (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (r + 1) *
            (∑ i, c i * cosMode m ((x i).1 0) * cosMode r ((x i).1 1)) ^ 2 := by
        positivity
      have hle_inner :
          (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (r + 1) *
            (∑ i, c i * cosMode m ((x i).1 0) * cosMode r ((x i).1 1)) ^ 2 ≤
          ∑' r' : ℕ, (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (r' + 1) *
            (∑ i, c i * cosMode m ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2 :=
        (hsum_inner m).le_tsum r fun _ _ ↦ by positivity
      have hle_outer :
          (∑' r' : ℕ, (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (r' + 1) *
            (∑ i, c i * cosMode m ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2) ≤
          ∑' m' : ℕ, ∑' r' : ℕ, (1 / 2 : ℝ) ^ (m' + 1) * (1 / 2 : ℝ) ^ (r' + 1) *
            (∑ i, c i * cosMode m' ((x i).1 0) * cosMode r' ((x i).1 1)) ^ 2 :=
        hsum_outer.le_tsum m fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity
      linarith
    let V : Finset ℝ := Finset.univ.image (fun i : Fin n ↦ (x i).1 1)
    have hV_mem : ∀ v ∈ V, v ∈ Icc (0 : ℝ) 1 := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_unitSquare_iff.mp (x i).2).2
    have hd_zero : ∀ m : ℕ, ∀ v ∈ V,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (x i).1 1 = v),
          c i * cosMode m ((x i).1 0) = 0 := by
      intro m
      refine eq_zero_of_sum_cosMode_eq_zero V (fun v ↦ v) hV_mem (fun _ _ _ _ h ↦ h) _ fun r ↦ ?_
      have hfib :
          (∑ v ∈ V,
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (x i).1 1 = v),
              c i * cosMode m ((x i).1 0)) * cosMode r v) =
          ∑ i : Fin n, c i * cosMode m ((x i).1 0) * cosMode r ((x i).1 1) := by
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin n ↦ (x i).1 1)
          (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
        congr 1; ext v
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hfib, horth m r]
    have hc_zero : ∀ i : Fin n, c i = 0 := by
      intro i₀
      let v₀ : ℝ := (x i₀).1 1
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (x i).1 1 = v₀)
      refine eq_zero_of_sum_cosMode_eq_zero S (fun i ↦ (x i).1 0)
        (fun i _ ↦ (mem_unitSquare_iff.mp (x i).2).1)
        (fun i hi j hj h0 ↦ hx (by
          ext k; fin_cases k
          · exact h0
          · exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
        c (fun m ↦ hd_zero m v₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)))
        i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩)
    exact hc (funext hc_zero)

/-- `nonUnivZeroMeanCosKernel` satisfies Assumption 5 (`IsContinuousSPD`) on `unitSquare`. -/
theorem isContinuousSPD_nonUnivZeroMeanCosKernel :
    IsContinuousSPD nonUnivZeroMeanCosKernel := by
  rw [isContinuousSPD_iff]
  exact ⟨continuous_uncurry_nonUnivZeroMeanCosKernel, isStrictlyPosDef_nonUnivZeroMeanCosKernel⟩

/-! ### Vanishing Spatial Mean and Uniform Non-Approximability of Constant `1` -/

/-- Every kernel section `y ↦ nonUnivZeroMeanCosKernel x y` has zero integral against
`uniformUnitSquare`. -/
theorem integral_nonUnivZeroMeanCosKernel_eq_zero (x : unitSquare) :
    ∫ y, nonUnivZeroMeanCosKernel x y ∂uniformUnitSquare = 0 := by
  have hcont_y : Continuous fun y : unitSquare ↦ nonUnivZeroMeanCosKernel x y :=
    continuous_uncurry_nonUnivZeroMeanCosKernel.comp (continuous_const.prodMk continuous_id)
  have hint_y : Integrable (fun y : unitSquare ↦ nonUnivZeroMeanCosKernel x y) uniformUnitSquare :=
    hcont_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_uniformUnitSquare hint_y]
  have hinner :
      (fun t₀ : Icc (0 : ℝ) 1 ↦
        ∫ t₁ : Icc (0 : ℝ) 1,
          nonUnivZeroMeanCosKernel x
            ⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩
          ∂unitIntervalMeasure) =
      fun t₀ : Icc (0 : ℝ) 1 ↦
        cosSeries1D (x.1 0) t₀.1 * ∫ t₁ : Icc (0 : ℝ) 1, cosSeries1D (x.1 1) t₁.1
          ∂unitIntervalMeasure := by
    ext t₀
    simp only [nonUnivZeroMeanCosKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact integral_const_mul _ _
  rw [hinner, integral_mul_const]
  have hcos_int : ∫ t₁ : Icc (0 : ℝ) 1, cosSeries1D (x.1 1) t₁.1 ∂unitIntervalMeasure = 0 := by
    let F : ℕ → Icc (0 : ℝ) 1 → ℝ := fun m t₁ ↦
      (1 / 2 : ℝ) ^ (m + 1) * cosMode m (x.1 1) * cosMode m t₁.1
    have hF_int : ∀ m : ℕ, Integrable (F m) unitIntervalMeasure := by
      intro m
      have hcont : Continuous (F m) := by dsimp only [F, cosMode]; fun_prop
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_norm : Summable fun m : ℕ ↦ ∫ t₁ : Icc (0 : ℝ) 1, ‖F m t₁‖ ∂unitIntervalMeasure := by
      refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) summable_half_pow
      calc ∫ t₁ : Icc (0 : ℝ) 1, ‖F m t₁‖ ∂unitIntervalMeasure
          ≤ ∫ _ : Icc (0 : ℝ) 1, (1 / 2 : ℝ) ^ (m + 1) ∂unitIntervalMeasure :=
            integral_mono (hF_int m).norm (integrable_const _) fun t₁ ↦
              norm_cosTerm_le m (x.1 1) t₁.1
        _ = (1 / 2 : ℝ) ^ (m + 1) := by simp
    have htsum_eq :
        (fun t₁ : Icc (0 : ℝ) 1 ↦ cosSeries1D (x.1 1) t₁.1) = fun t₁ ↦ ∑' m : ℕ, F m t₁ := rfl
    rw [htsum_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_norm]
    have hterm0 : ∀ m : ℕ, ∫ t₁ : Icc (0 : ℝ) 1, F m t₁ ∂unitIntervalMeasure = 0 := by
      intro m
      rw [integral_unitIntervalMeasure (fun t : ℝ ↦
        (1 / 2 : ℝ) ^ (m + 1) * cosMode m (x.1 1) * cosMode m t),
        intervalIntegral.integral_const_mul, integral_cosMode_eq_zero m, mul_zero]
    simp [hterm0]
  rw [hcos_int, mul_zero]

/-- No finite linear combination of sections of `nonUnivZeroMeanCosKernel` can uniformly
approximate the constant true image `1` within `< 1` on `unitSquare`. -/
theorem exists_one_sub_span_ge_one (M : ℕ) (x : Fin M → unitSquare) (a : Fin M → ℝ) :
    ∃ z : unitSquare, 1 ≤ |1 - ∑ m : Fin M, a m * nonUnivZeroMeanCosKernel (x m) z| := by
  by_contra! hlt
  let g : unitSquare → ℝ := fun z ↦ 1 - ∑ m : Fin M, a m * nonUnivZeroMeanCosKernel (x m) z
  have hk_cont (m : Fin M)
    : Continuous fun z : unitSquare ↦ a m * nonUnivZeroMeanCosKernel (x m) z :=
    continuous_const.mul (continuous_uncurry_nonUnivZeroMeanCosKernel.comp
      (continuous_const.prodMk continuous_id))
  have hk_int (m : Fin M) :
      Integrable (fun z : unitSquare ↦ a m * nonUnivZeroMeanCosKernel (x m) z) uniformUnitSquare :=
    (hk_cont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_int : ∀ s : Finset (Fin M),
      Integrable (fun z : unitSquare ↦ ∑ i ∈ s, a i * nonUnivZeroMeanCosKernel (x i) z)
        uniformUnitSquare := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun z : unitSquare ↦ ∑ i ∈ (∅ : Finset (Fin M)),
          a i * nonUnivZeroMeanCosKernel (x i) z) = 0 := by ext z; simp
      rw [h0]; exact integrable_zero _ _ _
    | @insert i s' hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hk_int i).add ih
  have hg_cont : Continuous g := by
    have hsum_cont : Continuous fun z : unitSquare ↦
        ∑ m : Fin M, a m * nonUnivZeroMeanCosKernel (x m) z := by
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert m s hm ih =>
        simp_rw [Finset.sum_insert hm]
        exact (hk_cont m).add ih
    exact continuous_const.sub hsum_cont
  have hg_int : Integrable g uniformUnitSquare :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sum :
      ∫ z : unitSquare, (∑ m : Fin M, a m * nonUnivZeroMeanCosKernel (x m) z) ∂uniformUnitSquare =
        0 := by
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      rw [integral_add (hk_int m) (hsum_int s), integral_const_mul,
        integral_nonUnivZeroMeanCosKernel_eq_zero, mul_zero, zero_add, ih]
  have hint_g : ∫ z, g z ∂uniformUnitSquare = 1 := by
    simp only [g]
    rw [integral_sub (integrable_const _) (hsum_int Finset.univ), integral_const, hint_sum,
      probReal_univ, one_smul, sub_zero]
  obtain ⟨z₀, _, hz₀_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_const.sub hg_cont).continuousOn
  let c₀ : ℝ := 1 - g z₀
  have hc₀_pos : 0 < c₀ := by
    have hz := (abs_lt.mp (hlt z₀)).2
    dsimp only [c₀]; linarith
  have hle : ∀ z : unitSquare, c₀ ≤ 1 - g z := fun z ↦ hz₀_min (Set.mem_univ z)
  have hmono :
      ∫ _ : unitSquare, c₀ ∂uniformUnitSquare ≤ ∫ z : unitSquare, (1 - g z) ∂uniformUnitSquare :=
    integral_mono (integrable_const _) ((integrable_const _).sub hg_int) hle
  rw [integral_const, probReal_univ, one_smul, integral_sub (integrable_const _) hg_int,
    integral_const, probReal_univ, one_smul, hint_g, sub_self] at hmono
  linarith

end Papers.arxiv_2505_21546
