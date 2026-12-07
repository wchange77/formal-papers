module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Residual-based error bound for physics-informed neural networks",
   arXiv:2306.03786 (v1), https://arxiv.org/abs/2306.03786v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2306_03786.LinearODE
public import Papers.arxiv_2306_03786.Operators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Perturbation-Based Nonlinear ODE Error Bounds

This module formalizes Section 5.2 and Algorithm 4 of Shuheng Liu, Xiyue Huang, and Pavlos
Protopapas, *Residual-Based Error Bound for Physics-Informed Neural Networks*
(`arXiv:2306.03786v1`), under standard Lean axioms:

1. **Multinomial Cauchy-product operator** (`nlCoeff`, `nlTerm`, `nlCoeff_eq_sum`,
   `nlCoeff_zero_deg`, `nlCoeff_one_deg`, `nlCoeff_two_deg`): extracts the $j$-th coefficient of
   $(\sum_{m=0}^\infty \phi_m X^m)^k$ and proves its closed forms for $j = 0, 1, 2$.
2. **Perturbation hierarchy, term-by-term differentiation, and analytic nonlinear ODE solution**
   (`perturbationPowerSeries`, `coeff_perturbationPowerSeries_pow`, `hasSum_nlCoeff_pow`,
   `hasSum_realPolyDiffOp_of_bound`, `perturbation_series_solves_nonlinear_ode`,
   `perturbation_series_solves_nonlinear_ode_of_bound`, `iteratedDeriv_perturbation_series_zero`):
   justifies term-by-term differentiation of $\mathcal{L}(\sum_{j=0}^\infty \varepsilon^j v_j)$
   from uniform derivative bounds and proves that an absolutely convergent perturbation series
   solving the linear ODE hierarchy solves
   $\mathcal{L}v(t;\varepsilon) + \varepsilon v(t;\varepsilon)^k = f(t)$ and inherits the $t = 0$
   initial conditions of $v_0$, together with the $\varepsilon = 0$ reduction and explicit orders
   $j = 0, 1, 2, 3$.
3. **Interval-arithmetic bound on $|\mathrm{NL}_j[u] - \mathrm{NL}_j[v]|$ and PINN residual
   bridge** (`nlDiffBound`, `nlDiffBound_nonneg`, `abs_nlCoeff_sub_le_nlDiffBound`,
   `abs_nlCoeff_sub_le_nlDiffBound_of_mem_Icc`, `abs_nlTerm_sub_le_nlDiffBound`,
   `continuousOn_nlDiffBound`, `nonlinearOde_err_eq_physicsResidual`): bounds multinomial
   differences from componentwise bounds $|u_m - v_m| \le B_m$ or interval inclusions
   $v_m \in [u_m - B_m, u_m + B_m]$ for $0 \le m \le j$ and links the nonlinear residual to
   `NeuralNetwork.physicsResidual`.
4. **Iterative tight and loose component bounds, repaired total perturbation bound, and
   non-vacuity witness** (`pertApprox`, `nonlinearCompBound`, `nonlinearLooseCompBound`,
   `nonlinearCompBound_le_nonlinearLooseCompBound`, `abs_component_err_le_nonlinearCompBound_le`,
   `abs_pertApprox_sub_le`, `abs_pertApprox_sub_le_nonlinearCompBound`,
   `abs_pertApprox_sub_le_nonlinearLooseCompBound`,
   `exists_nonlinear_perturbation_solution_witness`): proves recursive component bounds
   $|u_j(t) - v_j(t)| \le \mathcal{B}_j(t)$ under local `ContDiffAt` regularity on $[0, T]$, the
   semi-stable loose bound comparison (Algorithm 4 Note 1), the repaired total error bound using
   $|\varepsilon|^j$ plus the truncation remainder, and an explicit non-vacuity witness with
   nonzero residual and nonzero remainder.

## Main declarations

* `Papers.arxiv_2306_03786.nlCoeff`, `Papers.arxiv_2306_03786.nlTerm`,
  `Papers.arxiv_2306_03786.nlCoeff_eq_sum`, `Papers.arxiv_2306_03786.nlCoeff_zero_deg`,
  `Papers.arxiv_2306_03786.nlCoeff_one_deg`, `Papers.arxiv_2306_03786.nlCoeff_two_deg`.
* `Papers.arxiv_2306_03786.perturbationPowerSeries`,
  `Papers.arxiv_2306_03786.coeff_perturbationPowerSeries_pow`,
  `Papers.arxiv_2306_03786.hasSum_nlCoeff_pow`,
  `Papers.arxiv_2306_03786.hasSum_realPolyDiffOp_of_bound`,
  `Papers.arxiv_2306_03786.perturbation_series_solves_nonlinear_ode`,
  `Papers.arxiv_2306_03786.perturbation_series_solves_nonlinear_ode_of_bound`,
  `Papers.arxiv_2306_03786.iteratedDeriv_perturbation_series_zero`.
* `Papers.arxiv_2306_03786.nlDiffBound`, `Papers.arxiv_2306_03786.nlDiffBound_nonneg`,
  `Papers.arxiv_2306_03786.abs_nlCoeff_sub_le_nlDiffBound`,
  `Papers.arxiv_2306_03786.abs_nlCoeff_sub_le_nlDiffBound_of_mem_Icc`,
  `Papers.arxiv_2306_03786.abs_nlTerm_sub_le_nlDiffBound`,
  `Papers.arxiv_2306_03786.continuousOn_nlDiffBound`,
  `Papers.arxiv_2306_03786.nonlinearOde_err_eq_physicsResidual`.
* `Papers.arxiv_2306_03786.pertApprox`, `Papers.arxiv_2306_03786.nonlinearCompBound`,
  `Papers.arxiv_2306_03786.nonlinearLooseCompBound`,
  `Papers.arxiv_2306_03786.nonlinearCompBound_le_nonlinearLooseCompBound`,
  `Papers.arxiv_2306_03786.abs_component_err_le_nonlinearCompBound_le`,
  `Papers.arxiv_2306_03786.abs_component_err_le_nonlinearCompBound`,
  `Papers.arxiv_2306_03786.abs_pertApprox_sub_le`,
  `Papers.arxiv_2306_03786.abs_pertApprox_sub_le_nonlinearCompBound`,
  `Papers.arxiv_2306_03786.abs_pertApprox_sub_le_nonlinearLooseCompBound`,
  `Papers.arxiv_2306_03786.exists_nonlinear_perturbation_solution_witness`.

## Source correspondence

* `ms.tex` Section 5.2 (`eq:nonlinear-ode-master`, `eq:nonlinear-solution-expansion`,
  `eq:nonlinear-equation-expansion`, `eq:expansion-epsilon-0`..`eq:expansion-epsilon-3`).
* `ms.tex` Section 5.2.2 (`eq:nonlinear-bound-components`, `alg:nonlinear-iterative`, Notes 1–2).

## Formalization Notes

* `ms.tex:475,486` (`alg:nonlinear-iterative`) omits absolute values around $\varepsilon_\ell^j$ in
  $\sum_{j=0}^J \varepsilon_\ell^j \mathcal{B}_j(t_\ell)$ (whereas `ms.tex:464`
  `eq:nonlinear-bound-components` correctly writes $|\varepsilon|^j$) and omits the truncation tail
  $\left|\sum_{j=J+1}^\infty \varepsilon^j v_j(t)\right|$ from `ms.tex:458`.
  `abs_pertApprox_sub_le` formalizes the repaired bound with $|\varepsilon|^j$ and explicit tail
  control (see `README.md` (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Polynomial Set Filter Finset
open scoped ContDiff Topology PowerSeries

/-! ### Private Algebraic, Analytic, and Integral-Operator Helpers -/

private lemma coeff_two_pow {α : Type*} [CommSemiring α] (k : ℕ) (Φ : PowerSeries α) :
    (Φ ^ k).coeff 2 =
      (k.choose 2 : α) * (Φ.coeff 0) ^ (k - 2) * (Φ.coeff 1) ^ 2 +
        (k : α) * (Φ.coeff 0) ^ (k - 1) * Φ.coeff 2 := by
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    have hmul : (Φ ^ (k + 1)).coeff 2 =
        (Φ ^ k).coeff 0 * Φ.coeff 2 + (Φ ^ k).coeff 1 * Φ.coeff 1 +
          (Φ ^ k).coeff 2 * Φ.coeff 0 := by
      have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
      rw [pow_succ, PowerSeries.coeff_mul, hant]; simp [add_assoc]
    have hc0 : (Φ ^ k).coeff 0 = (Φ.coeff 0) ^ k := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff]
    have hc1 : (Φ ^ k).coeff 1 = (k : α) * Φ.coeff 1 * (Φ.coeff 0) ^ (k - 1) := by
      rw [PowerSeries.coeff_one_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hmul, hc0, hc1, ih]
    rcases k with _ | _ | k
    · simp
    · simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
        mul_one, Nat.reduceSubDiff]
      rw [(by decide : Nat.choose 1 2 = 0), (by decide : Nat.choose 2 2 = 1)]; push_cast; ring
    · rw [(by omega : k + 1 + 1 - 1 = k + 1), (by omega : k + 1 + 1 - 2 = k),
        (by omega : k + 1 + 1 + 1 - 1 = k + 1 + 1), (by omega : k + 1 + 1 + 1 - 2 = k + 1),
        Nat.choose_succ_succ (k + 1 + 1) 1, Nat.choose_one_right, add_comm]
      push_cast
      have hp1 : (Φ.coeff 0) ^ (k + 1) * Φ.coeff 0 = (Φ.coeff 0) ^ (k + 1 + 1) := (pow_succ ..).symm
      have hp2 : (Φ.coeff 0) ^ k * Φ.coeff 0 = (Φ.coeff 0) ^ (k + 1) := (pow_succ ..).symm
      calc _ = (Φ.coeff 0) ^ (k + 1 + 1) * Φ.coeff 2 +
              (↑k + 1 + 1) * Φ.coeff 1 ^ 2 * (Φ.coeff 0) ^ (k + 1) +
              ↑((k + 1 + 1).choose 2) * ((Φ.coeff 0) ^ k * Φ.coeff 0) * Φ.coeff 1 ^ 2 +
              (↑k + 1 + 1) * ((Φ.coeff 0) ^ (k + 1) * Φ.coeff 0) * Φ.coeff 2 := by ring
        _ = _ := by rw [hp1, hp2]; ring

private lemma summable_and_tsum_pow_coeff (Φ : PowerSeries ℝ) (eps : ℝ)
    (hsum : Summable (fun j ↦ ‖eps ^ j * Φ.coeff j‖)) (k : ℕ) :
    Summable (fun j ↦ ‖eps ^ j * (Φ ^ k).coeff j‖) ∧
      (∑' j, eps ^ j * Φ.coeff j) ^ k = ∑' j, eps ^ j * (Φ ^ k).coeff j := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero]
      exact summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        simp [PowerSeries.coeff_one, (by simpa using hj : j ≠ 0)]
    · rw [pow_zero, pow_zero, tsum_eq_single 0 fun j hj ↦ by simp [PowerSeries.coeff_one, hj]]
      simp [PowerSeries.coeff_one]
  | succ k ih =>
    obtain ⟨ih_sum, ih_tsum⟩ := ih
    let f : ℕ → ℝ := fun j ↦ eps ^ j * (Φ ^ k).coeff j
    let g : ℕ → ℝ := fun j ↦ eps ^ j * Φ.coeff j
    have hanti : ∀ n : ℕ,
        eps ^ n * (Φ ^ (k + 1)).coeff n = ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
      intro n
      rw [pow_succ, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      dsimp only [f, g]; rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    refine ⟨?_, ?_⟩
    · simp_rw [hanti]
      exact summable_norm_sum_mul_antidiagonal_of_summable_norm ih_sum hsum
    · rw [pow_succ, ih_tsum, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih_sum hsum]
      exact tsum_congr fun n ↦ (hanti n).symm

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b Δ : ι → ℝ)
    (hΔ : ∀ i ∈ s, |a i - b i| ≤ Δ i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∏ i ∈ s, (|a i| + Δ i) - ∏ i ∈ s, |a i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    have hΔx : |a x - b x| ≤ Δ x := hΔ x (Finset.mem_insert_self x s)
    have hΔx_nonneg : 0 ≤ Δ x := (abs_nonneg _).trans hΔx
    have hΔs : ∀ i ∈ s, |a i - b i| ≤ Δ i := fun i hi ↦ hΔ i (Finset.mem_insert_of_mem hi)
    have ih' := ih hΔs
    set A := ∏ i ∈ s, a i; set B := ∏ i ∈ s, b i
    set M := ∏ i ∈ s, (|a i| + Δ i); set N := ∏ i ∈ s, |a i|
    have hM_nonneg : 0 ≤ M := Finset.prod_nonneg fun i hi ↦ by
      linarith [abs_nonneg (a i), abs_nonneg (a i - b i), hΔs i hi]
    have hB_le : |B| ≤ M := by
      dsimp only [B, M]; rw [Finset.abs_prod]
      gcongr with i hi
      calc |b i| = |a i + (b i - a i)| := by ring_nf
        _ ≤ |a i| + |b i - a i| := abs_add_le _ _
        _ = |a i| + |a i - b i| := by rw [abs_sub_comm]
        _ ≤ |a i| + Δ i := add_le_add_right (hΔs i hi) _
    calc |a x * A - b x * B| = |(a x - b x) * B + a x * (A - B)| := by congr 1; ring
      _ ≤ |(a x - b x) * B| + |a x * (A - B)| := abs_add_le _ _
      _ = |a x - b x| * |B| + |a x| * |A - B| := by rw [abs_mul, abs_mul]
      _ ≤ Δ x * M + |a x| * (M - N) := by gcongr
      _ = (|a x| + Δ x) * M - |a x| * N := by ring

private lemma realIntOp_congr_Icc {mu : ℝ} {f₁ f₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, f₁ s = f₂ s) :
    realIntOp mu f₁ t = realIntOp mu f₂ t := by
  simp only [realIntOp_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [h s hs]

private lemma foldl_realIntOp_congr :
    ∀ (l : List ℝ) {f₁ f₂ : ℝ → ℝ} {T : ℝ},
      0 ≤ T → (∀ s ∈ Icc 0 T, f₁ s = f₂ s) →
      ∀ t ∈ Icc 0 T,
        l.foldl (fun acc mu ↦ realIntOp mu acc) f₁ t =
          l.foldl (fun acc mu ↦ realIntOp mu acc) f₂ t
  | [], _, _, _, _, h, t, ht => h t ht
  | mu :: tl, f₁, f₂, T, hT, h, t, ht => by
    refine foldl_realIntOp_congr tl hT (fun s hs ↦ ?_) t ht
    exact realIntOp_congr_Icc hs.1 fun tau htau ↦ h tau ⟨htau.1, htau.2.trans hs.2⟩

private lemma intervalIntegrable_rexp_mul_of_continuousOn {mu : ℝ} {phi : ℝ → ℝ} {T : ℝ}
    (hphi : ContinuousOn phi (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * phi tau) volume 0 t := by
  have hexp : ContinuousOn (fun tau : ℝ ↦ Real.exp (-mu * tau)) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact ((hexp.mul hphi).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

private lemma foldl_realIntOp_add :
    ∀ (l : List ℝ) {phi₁ phi₂ : ℝ → ℝ} {T : ℝ},
      0 ≤ T → ContinuousOn phi₁ (Icc 0 T) → ContinuousOn phi₂ (Icc 0 T) →
      ∀ t ∈ Icc 0 T,
        l.foldl (fun acc mu ↦ realIntOp mu acc) (fun s ↦ phi₁ s + phi₂ s) t =
          l.foldl (fun acc mu ↦ realIntOp mu acc) phi₁ t +
            l.foldl (fun acc mu ↦ realIntOp mu acc) phi₂ t
  | [], _, _, _, _, _, _, _, _ => rfl
  | mu :: tl, phi₁, phi₂, T, hT, h₁, h₂, t, ht => by
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
    have hcongr :
        tl.foldl (fun acc mu' ↦ realIntOp mu' acc) (realIntOp mu (fun s ↦ phi₁ s + phi₂ s)) t =
          tl.foldl (fun acc mu' ↦ realIntOp mu' acc)
            (fun s ↦ realIntOp mu phi₁ s + realIntOp mu phi₂ s) t := by
      refine foldl_realIntOp_congr tl hT (fun s hs ↦ ?_) t ht
      have hint₁ := intervalIntegrable_rexp_mul_of_continuousOn (mu := mu) h₁ hs
      have hint₂ := intervalIntegrable_rexp_mul_of_continuousOn (mu := mu) h₂ hs
      exact realIntOp_add mu hint₁ hint₂
    rw [hcongr]
    exact foldl_realIntOp_add tl hT (continuousOn_realIntOp mu hT h₁)
      (continuousOn_realIntOp mu hT h₂) t ht

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} :
    ∀ {N m : ℕ}, m ≤ N → ContDiffAt ℝ N f x →
      ContDiffAt ℝ (N - m : ℕ) (iteratedDeriv m f) x
  | _, 0, _, hf => by simpa [iteratedDeriv_zero] using hf
  | N, m + 1, hm, hf => by
    have hprev := contDiffAt_iteratedDeriv (Nat.le_of_succ_le hm) hf
    rw [iteratedDeriv_succ]
    refine hprev.derivWithin ?_
    have hle : (N - (m + 1) : ℕ) + 1 ≤ N - m := by omega
    exact_mod_cast hle

private lemma hasSum_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun j ↦ ∑ i ∈ s, f i j) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma iteratedDeriv_tsum_ball {N : ℕ} {v : ℕ → ℝ → ℝ} {eps t rRad : ℝ}
    (hrRad : 0 < rRad) {M : ℕ → ℕ → ℝ}
    (hv_cd : ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad, ContDiffAt ℝ N (v j) s)
    (hM : ∀ m ≤ N, ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad, ‖iteratedDeriv m (v j) s‖ ≤ M m j)
    (hsum : ∀ m ≤ N, Summable (fun j : ℕ ↦ |eps| ^ j * M m j)) :
    ∀ m ≤ N, ∀ s ∈ Metric.ball t rRad,
      iteratedDeriv m (fun y ↦ ∑' j : ℕ, eps ^ j * v j y) s =
        ∑' j : ℕ, eps ^ j * iteratedDeriv m (v j) s := by
  intro m
  induction m with
  | zero =>
    intro _ s _
    simp [iteratedDeriv_zero]
  | succ m ih =>
    intro hm s hs
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    have heq_ev :
        iteratedDeriv m (fun y ↦ ∑' j : ℕ, eps ^ j * v j y) =ᶠ[𝓝 s]
          fun y ↦ ∑' j : ℕ, eps ^ j * iteratedDeriv m (v j) y :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball t rRad, Metric.isOpen_ball.mem_nhds hs, fun y hy ↦ ih hm' y hy⟩
    have hderiv_eq :
        iteratedDeriv (m + 1) (fun y ↦ ∑' j : ℕ, eps ^ j * v j y) s =
          deriv (fun y ↦ ∑' j : ℕ, eps ^ j * iteratedDeriv m (v j) y) s := by
      rw [iteratedDeriv_succ]
      exact heq_ev.deriv_eq
    rw [hderiv_eq]
    have hg : ∀ j y, y ∈ Metric.ball t rRad →
        HasDerivAt (fun z ↦ eps ^ j * iteratedDeriv m (v j) z)
          (eps ^ j * iteratedDeriv (m + 1) (v j) y) y := by
      intro j y hy
      have hcd_m : ContDiffAt ℝ (N - m : ℕ) (iteratedDeriv m (v j)) y :=
        contDiffAt_iteratedDeriv hm' (hv_cd j y hy)
      have hne : ((N - m : ℕ) : WithTop ℕ∞) ≠ 0 := by
        have hpos : N - m ≠ 0 := by omega
        exact_mod_cast hpos
      have hd : HasDerivAt (iteratedDeriv m (v j)) (iteratedDeriv (m + 1) (v j) y) y := by
        rw [iteratedDeriv_succ]
        exact (hcd_m.differentiableAt hne).hasDerivAt
      exact hd.const_mul (eps ^ j)
    have hg' : ∀ j y, y ∈ Metric.ball t rRad →
        ‖eps ^ j * iteratedDeriv (m + 1) (v j) y‖ ≤ |eps| ^ j * M (m + 1) j := by
      intro j y hy
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM (m + 1) hm j y hy) (pow_nonneg (abs_nonneg eps) j)
    have hg0 : Summable (fun j : ℕ ↦ eps ^ j * iteratedDeriv m (v j) t) := by
      refine Summable.of_norm_bounded (hsum m hm') fun j ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (hM m hm' j t (Metric.mem_ball_self hrRad)) (pow_nonneg (abs_nonneg eps) j)
    exact (hasDerivAt_tsum_of_isPreconnected (hsum (m + 1) hm) Metric.isOpen_ball
      (convex_ball t rRad).isPreconnected hg hg' (Metric.mem_ball_self hrRad) hg0 hs).deriv

/-! ### 1. Multinomial Cauchy-Product Operator $\mathrm{NL}_j$ -/

/-- Multinomial Cauchy-product coefficient
$\sum_{j_1 + \dots + j_k = j} \phi_{j_1} \cdots \phi_{j_k}$ extracted from the $k$-th power
of the formal power series $\sum_{m=0}^\infty \phi_m X^m$
(`eq:nonlinear-equation-expansion`, `alg:nonlinear-iterative`). -/
@[nolint defsWithUnderscore]
noncomputable def nlCoeff {α : Type*} [CommSemiring α] (k j : ℕ) (phi : ℕ → α) : α :=
  (PowerSeries.mk phi ^ k).coeff j

/-- Function-level defining formula for `nlCoeff`. -/
theorem nlCoeff_def {α : Type*} [CommSemiring α] (k j : ℕ) (phi : ℕ → α) :
    nlCoeff k j phi = (PowerSeries.mk phi ^ k).coeff j := by
  rfl

/-- Pointwise evaluation of `nlCoeff`. -/
@[simp, grind =]
theorem nlCoeff_apply {α : Type*} [CommSemiring α] (k j : ℕ) (phi : ℕ → α) :
    nlCoeff k j phi = (PowerSeries.mk phi ^ k).coeff j := by
  rfl

/-- Explicit multinomial sum formula
$\mathrm{nlCoeff}\;k\;j\;\phi = \sum_{j_0 + \dots + j_{k-1} = j} \prod_{i=0}^{k-1} \phi_{j_i}$
(`eq:nonlinear-equation-expansion` line 422). -/
theorem nlCoeff_eq_sum {α : Type*} [CommSemiring α] (k j : ℕ) (phi : ℕ → α) :
    nlCoeff k j phi =
      ∑ c ∈ Finset.finsuppAntidiag (Finset.range k) j,
        ∏ i ∈ Finset.range k, phi (c i) := by
  rw [nlCoeff_apply, PowerSeries.coeff_pow]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_mk]

/-- For $k = 0$, $\mathrm{nlCoeff}\;0\;j\;\phi = \delta_{j, 0}$. -/
theorem nlCoeff_zero_pow {α : Type*} [CommSemiring α] (j : ℕ) (phi : ℕ → α) :
    nlCoeff 0 j phi = if j = 0 then 1 else 0 := by
  rw [nlCoeff_apply, pow_zero, PowerSeries.coeff_one]

/-- For $k = 1$, $\mathrm{nlCoeff}\;1\;j\;\phi = \phi_j$. -/
theorem nlCoeff_one_pow {α : Type*} [CommSemiring α] (j : ℕ) (phi : ℕ → α) :
    nlCoeff 1 j phi = phi j := by
  rw [nlCoeff_apply, pow_one, PowerSeries.coeff_mk]

/-- Order-$0$ multinomial coefficient $\mathrm{nlCoeff}\;k\;0\;\phi = \phi_0^k$ (`ms.tex:427`). -/
theorem nlCoeff_zero_deg {α : Type*} [CommSemiring α] (k : ℕ) (phi : ℕ → α) :
    nlCoeff k 0 phi = (phi 0) ^ k := by
  rw [nlCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]

/-- Order-$1$ multinomial coefficient $\mathrm{nlCoeff}\;k\;1\;\phi = k \phi_0^{k-1} \phi_1$
(`ms.tex:428`). -/
theorem nlCoeff_one_deg {α : Type*} [CommSemiring α] (k : ℕ) (phi : ℕ → α) :
    nlCoeff k 1 phi = (k : α) * (phi 0) ^ (k - 1) * phi 1 := by
  rw [nlCoeff_apply, PowerSeries.coeff_one_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  ring

/-- Order-$2$ multinomial coefficient
$\mathrm{nlCoeff}\;k\;2\;\phi = \binom{k}{2} \phi_0^{k-2} \phi_1^2 + k \phi_0^{k-1} \phi_2$
(`ms.tex:429`). -/
theorem nlCoeff_two_deg {α : Type*} [CommSemiring α] (k : ℕ) (phi : ℕ → α) :
    nlCoeff k 2 phi =
      (k.choose 2 : α) * (phi 0) ^ (k - 2) * (phi 1) ^ 2 +
        (k : α) * (phi 0) ^ (k - 1) * phi 2 := by
  rw [nlCoeff_apply, coeff_two_pow, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]

/-- Time-indexed nonlinear perturbation macro $\mathrm{NL}_j[u](t)$ from Algorithm 4
(`alg:nonlinear-iterative` line 480): $0$ at $j = 0$, and
$\sum_{j_1 + \dots + j_k = j - 1} u_{j_1}(t) \cdots u_{j_k}(t)$ at $j \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def nlTerm (k : ℕ) (u : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  match j with
  | 0 => 0
  | j' + 1 => nlCoeff k j' (fun m ↦ u m t)

/-- Defining formula for `nlTerm`. -/
theorem nlTerm_def (k : ℕ) (u : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    nlTerm k u j t = match j with
      | 0 => 0
      | j' + 1 => nlCoeff k j' (fun m ↦ u m t) := by
  rfl

/-- Evaluation of `nlTerm` at index $0$. -/
@[simp]
theorem nlTerm_zero (k : ℕ) (u : ℕ → ℝ → ℝ) (t : ℝ) : nlTerm k u 0 t = 0 := by
  rfl

/-- Evaluation of `nlTerm` at successor index $j + 1$ (`alg:nonlinear-iterative` line 480). -/
@[simp, grind =]
theorem nlTerm_succ (k : ℕ) (u : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    nlTerm k u (j + 1) t = nlCoeff k j (fun m ↦ u m t) := by
  rfl

/-! ### 2. Perturbation Expansion Hierarchy and Power-Series Identity -/

/-- Formal power series $V(t)(X) = \sum_{j=0}^\infty v_j(t) X^j$ of a perturbation hierarchy
$v : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ at time $t$
(`eq:nonlinear-solution-expansion`). -/
@[nolint defsWithUnderscore]
noncomputable def perturbationPowerSeries (v : ℕ → ℝ → ℝ) (t : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j ↦ v j t)

/-- Function-level defining formula for `perturbationPowerSeries`. -/
theorem perturbationPowerSeries_def (v : ℕ → ℝ → ℝ) (t : ℝ) :
    perturbationPowerSeries v t = PowerSeries.mk (fun j ↦ v j t) := by
  rfl

/-- Coefficient extraction from `perturbationPowerSeries`. -/
@[simp, grind =]
theorem coeff_perturbationPowerSeries (v : ℕ → ℝ → ℝ) (t : ℝ) (j : ℕ) :
    (perturbationPowerSeries v t).coeff j = v j t := by
  rw [perturbationPowerSeries_def, PowerSeries.coeff_mk]

/-- Algebraic Cauchy-product identity: the $j$-th coefficient of $V(t)^k$ equals
$\mathrm{nlCoeff}\;k\;j\;(m \mapsto v_m(t))$ (`eq:nonlinear-equation-expansion`). -/
theorem coeff_perturbationPowerSeries_pow (v : ℕ → ℝ → ℝ) (t : ℝ) (k j : ℕ) :
    (perturbationPowerSeries v t ^ k).coeff j = nlCoeff k j (fun m ↦ v m t) := by
  rw [nlCoeff_apply, perturbationPowerSeries_def]

/-- Absolute summability of $\varepsilon^j \phi_j$ implies absolute summability of the
Cauchy-product power series $\varepsilon^j \mathrm{nlCoeff}\;k\;j\;\phi$. -/
theorem summable_norm_nlCoeff_pow {phi : ℕ → ℝ} {eps : ℝ}
    (hsum : Summable (fun j ↦ ‖eps ^ j * phi j‖)) (k : ℕ) :
    Summable (fun j ↦ ‖eps ^ j * nlCoeff k j phi‖) := by
  have h1 : Summable (fun j ↦ ‖eps ^ j * (PowerSeries.mk phi).coeff j‖) := by
    simpa only [PowerSeries.coeff_mk] using hsum
  simpa only [nlCoeff_apply] using (summable_and_tsum_pow_coeff (PowerSeries.mk phi) eps h1 k).1

/-- Analytic Cauchy-product power identity: if $\sum_{j=0}^\infty \varepsilon^j \phi_j$ converges
absolutely, then $\sum_{j=0}^\infty \varepsilon^j \mathrm{nlCoeff}\;k\;j\;\phi$ has sum
$(\sum_{j=0}^\infty \varepsilon^j \phi_j)^k$. -/
theorem hasSum_nlCoeff_pow {phi : ℕ → ℝ} {eps : ℝ}
    (hsum : Summable (fun j ↦ ‖eps ^ j * phi j‖)) (k : ℕ) :
    HasSum (fun j ↦ eps ^ j * nlCoeff k j phi) ((∑' j, eps ^ j * phi j) ^ k) := by
  have h1 : Summable (fun j ↦ ‖eps ^ j * (PowerSeries.mk phi).coeff j‖) := by
    simpa only [PowerSeries.coeff_mk] using hsum
  obtain ⟨hs_norm, hts⟩ := summable_and_tsum_pow_coeff (PowerSeries.mk phi) eps h1 k
  have hs_norm' : Summable (fun j ↦ ‖eps ^ j * nlCoeff k j phi‖) := by
    simpa only [nlCoeff_apply] using hs_norm
  have hts' : (∑' j, eps ^ j * phi j) ^ k = ∑' j, eps ^ j * nlCoeff k j phi := by
    simpa only [PowerSeries.coeff_mk, nlCoeff_apply] using hts
  rw [hts']
  exact hs_norm'.of_norm.hasSum

/-- Analytic perturbation expansion theorem (`eq:nonlinear-ode-master`,
`eq:nonlinear-equation-expansion`): if $v(s;\varepsilon) = \sum_{j=0}^\infty \varepsilon^j v_j(s)$
is absolutely convergent at $t$, $\mathcal{L}$ commutes with the perturbation series at $t$,
$\mathcal{L}v_0(t) = f(t)$, and $\mathcal{L}v_{j+1}(t) + \mathrm{NL}_{j+1}[v](t) = 0$ for all
$j \in \mathbb{N}$, then $v(\cdot;\varepsilon)$ solves
$\mathcal{L}v(t;\varepsilon) + \varepsilon v(t;\varepsilon)^k = f(t)$. -/
theorem perturbation_series_solves_nonlinear_ode (P : ℝ[X]) (k : ℕ) (f : ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) (eps t : ℝ)
    (hL_sum : HasSum (fun j ↦ eps ^ j * PaperLib.ODE.realPolyDiffOp P (v j) t)
      (PaperLib.ODE.realPolyDiffOp P (fun s ↦ ∑' j, eps ^ j * v j s) t))
    (hv_abs : Summable (fun j ↦ ‖eps ^ j * v j t‖))
    (h0 : PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hsucc : ∀ j : ℕ,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0) :
    let vSol : ℝ → ℝ := fun s ↦ ∑' j, eps ^ j * v j s
    PaperLib.ODE.realPolyDiffOp P vSol t + eps * (vSol t) ^ k = f t := by
  dsimp only
  set vSol : ℝ → ℝ := fun s ↦ ∑' j, eps ^ j * v j s
  let a : ℕ → ℝ := fun j ↦ eps ^ j * PaperLib.ODE.realPolyDiffOp P (v j) t
  let b : ℕ → ℝ := fun j ↦ eps ^ (j + 1) * nlCoeff k j (fun m ↦ v m t)
  have ha_sum : Summable a := hL_sum.summable
  have ha_split : PaperLib.ODE.realPolyDiffOp P vSol t = a 0 + ∑' j, a (j + 1) := by
    rw [← hL_sum.tsum_eq, ha_sum.tsum_eq_zero_add]
  have hb_hasSum : HasSum b (eps * (vSol t) ^ k) := by
    have hpow := (hasSum_nlCoeff_pow hv_abs k).mul_left eps
    refine hpow.congr_fun fun j ↦ ?_
    dsimp only [b, vSol]
    rw [pow_succ']
    ring
  have ha_succ : Summable (fun j ↦ a (j + 1)) := (summable_nat_add_iff 1).mpr ha_sum
  rw [ha_split, ← hb_hasSum.tsum_eq, add_assoc, ← ha_succ.tsum_add hb_hasSum.summable]
  have hab_zero : ∀ j : ℕ, a (j + 1) + b j = 0 := by
    intro j
    dsimp only [a, b]
    rw [← mul_add, hsucc j, mul_zero]
  simp only [hab_zero, tsum_zero, add_zero]
  dsimp only [a]
  rw [pow_zero, one_mul, h0]

/-- Term-by-term differentiation of a perturbation series under a constant-coefficient linear
differential operator (`ms.tex:419`–`422`): if every $v_j$ is $C^{\deg P}$ on a ball around $t$
and $\|v_j^{(m)}(s)\| \le M_{m, j}$ with $\sum_j |\varepsilon|^j M_{m, j} < \infty$ for all
$m \le \deg P$, then $\mathcal{L}(\sum_{j=0}^\infty \varepsilon^j v_j)(t) =
\sum_{j=0}^\infty \varepsilon^j \mathcal{L}v_j(t)$. -/
theorem hasSum_realPolyDiffOp_of_bound (P : ℝ[X]) (v : ℕ → ℝ → ℝ) (eps t rRad : ℝ)
    (hrRad : 0 < rRad) (M : ℕ → ℕ → ℝ)
    (hv_cd : ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad, ContDiffAt ℝ P.natDegree (v j) s)
    (hM : ∀ m ≤ P.natDegree, ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad,
      ‖iteratedDeriv m (v j) s‖ ≤ M m j)
    (hsum : ∀ m ≤ P.natDegree, Summable (fun j : ℕ ↦ |eps| ^ j * M m j)) :
    HasSum (fun j : ℕ ↦ eps ^ j * PaperLib.ODE.realPolyDiffOp P (v j) t)
      (PaperLib.ODE.realPolyDiffOp P (fun s ↦ ∑' j : ℕ, eps ^ j * v j s) t) := by
  have hderiv : ∀ m ≤ P.natDegree,
      iteratedDeriv m (fun s ↦ ∑' j : ℕ, eps ^ j * v j s) t =
        ∑' j : ℕ, eps ^ j * iteratedDeriv m (v j) t :=
    fun m hm ↦ iteratedDeriv_tsum_ball hrRad hv_cd hM hsum m hm t (Metric.mem_ball_self hrRad)
  have hterm : ∀ m ∈ Finset.range (P.natDegree + 1),
      HasSum (fun j : ℕ ↦ P.coeff m * (eps ^ j * iteratedDeriv m (v j) t))
        (P.coeff m * iteratedDeriv m (fun s ↦ ∑' j : ℕ, eps ^ j * v j s) t) := by
    intro m hm
    have hm_le : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsm : Summable (fun j : ℕ ↦ eps ^ j * iteratedDeriv m (v j) t) := by
      refine Summable.of_norm_bounded (hsum m hm_le) fun j ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (hM m hm_le j t (Metric.mem_ball_self hrRad)) (pow_nonneg (abs_nonneg eps) j)
    rw [hderiv m hm_le]
    exact hsm.hasSum.mul_left (P.coeff m)
  rw [PaperLib.ODE.realPolyDiffOp_apply]
  refine (hasSum_finset_sum (Finset.range (P.natDegree + 1)) hterm).congr_fun fun j ↦ ?_
  rw [PaperLib.ODE.realPolyDiffOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Analytic perturbation expansion theorem with explicit uniform derivative bounds
(`ms.tex:419`–`422`, `eq:nonlinear-ode-master`, `eq:nonlinear-equation-expansion`): combines
`hasSum_realPolyDiffOp_of_bound` with `perturbation_series_solves_nonlinear_ode`. -/
theorem perturbation_series_solves_nonlinear_ode_of_bound (P : ℝ[X]) (k : ℕ) (f : ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) (eps t rRad : ℝ) (hrRad : 0 < rRad) (M : ℕ → ℕ → ℝ)
    (hv_cd : ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad, ContDiffAt ℝ P.natDegree (v j) s)
    (hM : ∀ m ≤ P.natDegree, ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad,
      ‖iteratedDeriv m (v j) s‖ ≤ M m j)
    (hsum : ∀ m ≤ P.natDegree, Summable (fun j : ℕ ↦ |eps| ^ j * M m j))
    (h0 : PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hsucc : ∀ j : ℕ, PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t +
      nlCoeff k j (fun m ↦ v m t) = 0) :
    let vSol : ℝ → ℝ := fun s ↦ ∑' j : ℕ, eps ^ j * v j s
    PaperLib.ODE.realPolyDiffOp P vSol t + eps * (vSol t) ^ k = f t := by
  have hv_abs : Summable (fun j ↦ ‖eps ^ j * v j t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hsum 0 (Nat.zero_le _))
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    have h0j := hM 0 (Nat.zero_le _) j t (Metric.mem_ball_self hrRad)
    rw [iteratedDeriv_zero] at h0j
    exact mul_le_mul_of_nonneg_left h0j (pow_nonneg (abs_nonneg eps) j)
  exact perturbation_series_solves_nonlinear_ode P k f v eps t
    (hasSum_realPolyDiffOp_of_bound P v eps t rRad hrRad M hv_cd hM hsum) hv_abs h0 hsucc

/-- Initial-condition preservation for the perturbation series (`ms.tex:416`): if every
higher-order component $v_{j+1}$ satisfies $v_{j+1}^{(m)}(0) = 0$ for all $m < \deg P$, then
the perturbation series $v(\cdot;\varepsilon) = \sum_{j=0}^\infty \varepsilon^j v_j$ inherits
the initial conditions $v_0^{(m)}(0)$ of $v_0$ for all $m < \deg P$. -/
theorem iteratedDeriv_perturbation_series_zero (P : ℝ[X]) (v : ℕ → ℝ → ℝ) (eps rRad : ℝ)
    (hrRad : 0 < rRad) (M : ℕ → ℕ → ℝ)
    (hv_cd : ∀ j : ℕ, ∀ s ∈ Metric.ball 0 rRad, ContDiffAt ℝ P.natDegree (v j) s)
    (hM : ∀ m ≤ P.natDegree, ∀ j : ℕ, ∀ s ∈ Metric.ball 0 rRad,
      ‖iteratedDeriv m (v j) s‖ ≤ M m j)
    (hsum : ∀ m ≤ P.natDegree, Summable (fun j : ℕ ↦ |eps| ^ j * M m j))
    (h0 : ∀ j : ℕ, ∀ m < P.natDegree, iteratedDeriv m (v (j + 1)) 0 = 0) :
    ∀ m < P.natDegree,
      iteratedDeriv m (fun s ↦ ∑' j : ℕ, eps ^ j * v j s) 0 = iteratedDeriv m (v 0) 0 := by
  intro m hm
  rw [iteratedDeriv_tsum_ball hrRad hv_cd hM hsum m hm.le 0 (Metric.mem_ball_self hrRad)]
  rw [tsum_eq_single 0]
  · rw [pow_zero, one_mul]
  · intro j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [h0 j' m hm, mul_zero]

/-- At $\varepsilon = 0$, the perturbation series $\sum_{j=0}^\infty 0^j v_j(t)$ reduces to
$v_0(t)$ (`ms.tex:433`). -/
theorem perturbation_series_eval_zero (v : ℕ → ℝ → ℝ) (t : ℝ) :
    (∑' j, (0 : ℝ) ^ j * v j t) = v 0 t := by
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [hj]

/-- Order-$0$ reduction (`ms.tex:408, 426, 433`, `eq:expansion-epsilon-0`): specializing the
perturbation ODE $\mathcal{L}v(t; \varepsilon) + \varepsilon v(t; \varepsilon)^k = f(t)$ at
$\varepsilon = 0$ yields $\mathcal{L}v_0(t) = f(t)$. -/
theorem perturbation_hierarchy_order_zero (P : ℝ[X]) (k : ℕ) (f : ℝ → ℝ) (v : ℕ → ℝ → ℝ)
    (t : ℝ) :
    (PaperLib.ODE.realPolyDiffOp P (fun s ↦ ∑' j, (0 : ℝ) ^ j * v j s) t +
        (0 : ℝ) * (∑' j, (0 : ℝ) ^ j * v j t) ^ k = f t) ↔
      PaperLib.ODE.realPolyDiffOp P (v 0) t = f t := by
  have hfun : (fun s ↦ ∑' j, (0 : ℝ) ^ j * v j s) = v 0 := by
    ext s
    exact perturbation_series_eval_zero v s
  rw [hfun, zero_mul, add_zero]

/-- Order-$1$ perturbation equation $\mathcal{L}v_1(t) + v_0(t)^k = 0$
(`eq:expansion-epsilon-1`). -/
theorem perturbation_hierarchy_order_one (P : ℝ[X]) (k : ℕ) (v : ℕ → ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp P (v 1) t + nlCoeff k 0 (fun m ↦ v m t) = 0 ↔
      PaperLib.ODE.realPolyDiffOp P (v 1) t + (v 0 t) ^ k = 0 := by
  rw [nlCoeff_zero_deg]

/-- Order-$2$ perturbation equation $\mathcal{L}v_2(t) + k v_0(t)^{k-1} v_1(t) = 0$
(`eq:expansion-epsilon-2`). -/
theorem perturbation_hierarchy_order_two (P : ℝ[X]) (k : ℕ) (v : ℕ → ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp P (v 2) t + nlCoeff k 1 (fun m ↦ v m t) = 0 ↔
      PaperLib.ODE.realPolyDiffOp P (v 2) t + (k : ℝ) * (v 0 t) ^ (k - 1) * v 1 t = 0 := by
  rw [nlCoeff_one_deg]

/-- Order-$3$ perturbation equation
$\mathcal{L}v_3(t) + \binom{k}{2} v_0(t)^{k-2} v_1(t)^2 + k v_0(t)^{k-1} v_2(t) = 0$
(`eq:expansion-epsilon-3`). -/
theorem perturbation_hierarchy_order_three (P : ℝ[X]) (k : ℕ) (v : ℕ → ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp P (v 3) t + nlCoeff k 2 (fun m ↦ v m t) = 0 ↔
      PaperLib.ODE.realPolyDiffOp P (v 3) t +
        ((k.choose 2 : ℝ) * (v 0 t) ^ (k - 2) * (v 1 t) ^ 2 +
          (k : ℝ) * (v 0 t) ^ (k - 1) * v 2 t) = 0 := by
  rw [nlCoeff_two_deg]

/-! ### 3. Interval-Arithmetic Upper Bound on $|\mathrm{NL}_j[u] - \mathrm{NL}_j[v]|$ -/

/-- Interval-arithmetic upper bound on $|\mathrm{NL}_{j+1}[u] - \mathrm{NL}_{j+1}[v]|$
given componentwise bounds $|u_m - v_m| \le B_m$ for $0 \le m \le j$
(`alg:nonlinear-iterative` line 482, Note 2). -/
@[nolint defsWithUnderscore]
noncomputable def nlDiffBound (k j : ℕ) (u B : ℕ → ℝ) : ℝ :=
  ∑ c ∈ Finset.finsuppAntidiag (Finset.range k) j,
    (∏ i ∈ Finset.range k, (|u (c i)| + B (c i)) - ∏ i ∈ Finset.range k, |u (c i)|)

/-- Function-level defining formula for `nlDiffBound`. -/
theorem nlDiffBound_def (k j : ℕ) (u B : ℕ → ℝ) :
    nlDiffBound k j u B =
      ∑ c ∈ Finset.finsuppAntidiag (Finset.range k) j,
        (∏ i ∈ Finset.range k, (|u (c i)| + B (c i)) - ∏ i ∈ Finset.range k, |u (c i)|) := by rfl

/-- Pointwise evaluation of `nlDiffBound`. -/
@[simp, grind =]
theorem nlDiffBound_apply (k j : ℕ) (u B : ℕ → ℝ) :
    nlDiffBound k j u B =
      ∑ c ∈ Finset.finsuppAntidiag (Finset.range k) j,
        (∏ i ∈ Finset.range k, (|u (c i)| + B (c i)) - ∏ i ∈ Finset.range k, |u (c i)|) := by rfl

/-- Nonnegativity of `nlDiffBound k j u B` when $B_m \ge 0$ for all $m \le j$. -/
theorem nlDiffBound_nonneg (k j : ℕ) (u B : ℕ → ℝ) (hB : ∀ m ≤ j, 0 ≤ B m) :
    0 ≤ nlDiffBound k j u B := by
  rw [nlDiffBound_apply]
  refine Finset.sum_nonneg fun c hc ↦ sub_nonneg.mpr ?_
  have hsum_c : (Finset.range k).sum c = j := (Finset.mem_finsuppAntidiag.mp hc).1
  gcongr with i hi
  exact le_add_of_nonneg_right
    (hB (c i) (hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi))

/-- Interval-arithmetic bound on multinomial coefficient differences (`alg:nonlinear-iterative`
line 482, Note 2): if $|u_m - v_m| \le B_m$ for all $m \le j$, then
$|\mathrm{nlCoeff}\;k\;j\;u - \mathrm{nlCoeff}\;k\;j\;v| \le \mathrm{nlDiffBound}\;k\;j\;u\;B$. -/
theorem abs_nlCoeff_sub_le_nlDiffBound (k j : ℕ) (u v B : ℕ → ℝ)
    (huv : ∀ m ≤ j, |u m - v m| ≤ B m) :
    |nlCoeff k j u - nlCoeff k j v| ≤ nlDiffBound k j u B := by
  rw [nlCoeff_eq_sum, nlCoeff_eq_sum, nlDiffBound_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc ↦ ?_)
  have hsum_c : (Finset.range k).sum c = j := (Finset.mem_finsuppAntidiag.mp hc).1
  exact abs_prod_sub_prod_le (Finset.range k) (fun i ↦ u (c i)) (fun i ↦ v (c i))
    (fun i ↦ B (c i)) fun i hi ↦
      huv (c i) (hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- Continuity of $t \mapsto \mathrm{nlCoeff}\;k\;j\;(m \mapsto u_m(t))$ on $[0, T]$ when each
$u_m$ ($m \le j$) is continuous on $[0, T]$. -/
theorem continuousOn_nlCoeff (k j : ℕ) {u : ℕ → ℝ → ℝ} {T : ℝ}
    (hu : ∀ m ≤ j, ContinuousOn (u m) (Icc 0 T)) :
    ContinuousOn (fun t ↦ nlCoeff k j (fun m ↦ u m t)) (Icc 0 T) := by
  simp_rw [nlCoeff_eq_sum]
  refine continuousOn_finsetSum _ fun c hc ↦ continuousOn_finsetProd _ fun i hi ↦ ?_
  exact hu (c i) ((Finset.mem_finsuppAntidiag.mp hc).1 ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- Continuity of $t \mapsto \mathrm{nlDiffBound}\;k\;j\;(u_\bullet(t))\;(B_\bullet(t))$ on
$[0, T]$ when each $u_m$ and $B_m$ ($m \le j$) is continuous on $[0, T]$. -/
theorem continuousOn_nlDiffBound (k j : ℕ) {u B : ℕ → ℝ → ℝ} {T : ℝ}
    (hu : ∀ m ≤ j, ContinuousOn (u m) (Icc 0 T))
    (hB : ∀ m ≤ j, ContinuousOn (B m) (Icc 0 T)) :
    ContinuousOn (fun t ↦ nlDiffBound k j (fun m ↦ u m t) (fun m ↦ B m t)) (Icc 0 T) := by
  simp_rw [nlDiffBound_apply]
  refine continuousOn_finsetSum _ fun c hc ↦ ContinuousOn.sub ?_ ?_
  · refine continuousOn_finsetProd _ fun i hi ↦ ?_
    have hci : c i ≤ j :=
      (Finset.mem_finsuppAntidiag.mp hc).1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    exact (continuous_abs.comp_continuousOn (hu (c i) hci)).add (hB (c i) hci)
  · refine continuousOn_finsetProd _ fun i hi ↦ continuous_abs.comp_continuousOn <|
      hu (c i) ((Finset.mem_finsuppAntidiag.mp hc).1 ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

private lemma nlDiffBound_mono (k j : ℕ) (u B₁ B₂ : ℕ → ℝ)
    (hB₁ : ∀ m ≤ j, 0 ≤ B₁ m) (hle : ∀ m ≤ j, B₁ m ≤ B₂ m) :
    nlDiffBound k j u B₁ ≤ nlDiffBound k j u B₂ := by
  rw [nlDiffBound_apply, nlDiffBound_apply]
  refine Finset.sum_le_sum fun c hc ↦ sub_le_sub_right ?_ _
  have hsum_c : (Finset.range k).sum c = j := (Finset.mem_finsuppAntidiag.mp hc).1
  gcongr with i hi
  · intro i hi
    exact add_nonneg (abs_nonneg _)
      (hB₁ (c i) (hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi))
  · exact hle (c i) (hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- Interval-inclusion phrasing of `abs_nlCoeff_sub_le_nlDiffBound` (Algorithm 4 Note 2,
`ms.tex:491`): if $v_m \in [u_m - B_m, u_m + B_m]$ for all $m \le j$, then
$|\mathrm{nlCoeff}\;k\;j\;u - \mathrm{nlCoeff}\;k\;j\;v| \le \mathrm{nlDiffBound}\;k\;j\;u\;B$. -/
theorem abs_nlCoeff_sub_le_nlDiffBound_of_mem_Icc (k j : ℕ) (u v B : ℕ → ℝ)
    (huv : ∀ m ≤ j, v m ∈ Icc (u m - B m) (u m + B m)) :
    |nlCoeff k j u - nlCoeff k j v| ≤ nlDiffBound k j u B := by
  refine abs_nlCoeff_sub_le_nlDiffBound k j u v B fun m hm ↦ ?_
  obtain ⟨hlo, hhi⟩ := huv m hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Time-indexed nonlinear macro difference bound (`alg:nonlinear-iterative` line 482): if
$|u_m(t) - v_m(t)| \le B_m(t)$ for all $m \le j$, then
$|\mathrm{NL}_{j+1}[u](t) - \mathrm{NL}_{j+1}[v](t)| \le
\mathrm{nlDiffBound}\;k\;j\;(u_\bullet(t))\;(B_\bullet(t))$. -/
theorem abs_nlTerm_sub_le_nlDiffBound (k j : ℕ) (u v B : ℕ → ℝ → ℝ) (t : ℝ)
    (huv : ∀ m ≤ j, |u m t - v m t| ≤ B m t) :
    |nlTerm k u (j + 1) t - nlTerm k v (j + 1) t| ≤
      nlDiffBound k j (fun m ↦ u m t) (fun m ↦ B m t) := by
  simp only [nlTerm_succ]
  exact abs_nlCoeff_sub_le_nlDiffBound k j (fun m ↦ u m t) (fun m ↦ v m t) (fun m ↦ B m t) huv

/-- Identification of the nonlinear ODE residual $\mathcal{L}u(t) + \varepsilon u(t)^k - f(t)$
with `NeuralNetwork.physicsResidual` (`eq:nonlinear-ode-master`). -/
theorem nonlinearOde_err_eq_physicsResidual (P : ℝ[X]) (k : ℕ) (eps : ℝ)
    (f u : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp P u t + eps * (u t) ^ k - f t =
      NeuralNetwork.physicsResidual
        (fun w s ↦ PaperLib.ODE.realPolyDiffOp P w s + eps * (w s) ^ k) f u t := by
  rw [NeuralNetwork.physicsResidual_apply]

/-! ### 4. Truncated Approximation, Iterative Component Bounds, and Total Error Bound -/

/-- Truncated perturbation approximation $u(t;\varepsilon) = \sum_{j=0}^J \varepsilon^j u_j(t)$
(`alg:nonlinear-iterative` line 485). -/
@[nolint defsWithUnderscore]
def pertApprox (u : ℕ → ℝ → ℝ) (J : ℕ) (t eps : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), eps ^ j * u j t

/-- Function-level defining formula for `pertApprox`. -/
theorem pertApprox_def (u : ℕ → ℝ → ℝ) (J : ℕ) :
    pertApprox u J = fun t eps ↦ ∑ j ∈ Finset.range (J + 1), eps ^ j * u j t := by rfl

/-- Pointwise evaluation of `pertApprox`. -/
@[simp, grind =]
theorem pertApprox_apply (u : ℕ → ℝ → ℝ) (J : ℕ) (t eps : ℝ) :
    pertApprox u J t eps = ∑ j ∈ Finset.range (J + 1), eps ^ j * u j t := by rfl

/-- Recursive component error bound $\mathcal{B}_j(t)$ from Algorithm 4
(`alg:nonlinear-iterative` lines 478 & 483):
$\mathcal{B}_0(t) = \mathcal{B}_{\mathrm{tight}}(r_0)(t)$ and
$\mathcal{B}_{j+1}(t) = \mathcal{B}_{\mathrm{tight}}(r_{j+1})(t) +
\mathcal{B}_{\mathrm{tight}}(\mathcal{B}_{\mathrm{NL}, j})(t)$ where
$\mathcal{B}_{\mathrm{NL}, j}(s) = \mathrm{nlDiffBound}\;k\;j\;(u_\bullet(s))\;
(\mathcal{B}_\bullet(s))$. -/
@[nolint defsWithUnderscore]
noncomputable def nonlinearCompBound {n : ℕ} (roots : Fin n → ℂ)
    (r : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) (k : ℕ) (j : ℕ) : ℝ → ℝ :=
  WellFounded.fix (C := fun _ : ℕ ↦ ℝ → ℝ) Nat.lt_wfRel.wf
    (fun (m : ℕ) (ih : ∀ l < m, ℝ → ℝ) ↦
      match m, ih with
      | 0, _ => realTightConstBound roots (r 0)
      | j' + 1, ih' => fun t ↦
          realTightConstBound roots (r (j' + 1)) t +
            realTightConstBound roots
              (fun s ↦ nlDiffBound k j' (fun l ↦ u l s)
                (fun l ↦ if hl : l ≤ j' then ih' l (Nat.lt_succ_of_le hl) s else 0)) t)
    j

/-- Function-level defining formula for `nonlinearCompBound` at $j = 0$. -/
theorem nonlinearCompBound_zero {n : ℕ} (roots : Fin n → ℂ)
    (r : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) (k : ℕ) :
    nonlinearCompBound roots r u k 0 = realTightConstBound roots (r 0) := by
  rw [nonlinearCompBound, WellFounded.fix_eq]

/-- Pointwise evaluation of `nonlinearCompBound` at $j = 0$ (`alg:nonlinear-iterative`
line 478). -/
@[simp, grind =]
theorem nonlinearCompBound_zero_apply {n : ℕ} (roots : Fin n → ℂ)
    (r : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    nonlinearCompBound roots r u k 0 t = realTightConstBound roots (r 0) t := by
  rw [nonlinearCompBound_zero]

/-- Function-level defining formula for `nonlinearCompBound` at $j + 1$. -/
theorem nonlinearCompBound_succ {n : ℕ} (roots : Fin n → ℂ)
    (r : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) (k j : ℕ) :
    nonlinearCompBound roots r u k (j + 1) = fun t ↦
      realTightConstBound roots (r (j + 1)) t +
        realTightConstBound roots
          (fun s ↦ nlDiffBound k j (fun m ↦ u m s)
            (fun m ↦ nonlinearCompBound roots r u k m s)) t := by
  have hfun :
      (fun s ↦ nlDiffBound k j (fun l ↦ u l s)
        (fun l ↦ if hl : l ≤ j then nonlinearCompBound roots r u k l s else 0)) =
      (fun s ↦ nlDiffBound k j (fun m ↦ u m s)
        (fun m ↦ nonlinearCompBound roots r u k m s)) := by
    ext s; simp only [nlDiffBound_apply]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum_c : (Finset.range k).sum c = j := (Finset.mem_finsuppAntidiag.mp hc).1
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hci : c i ≤ j := hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    simp only [hci, ↓reduceDIte]
  conv_lhs => rw [nonlinearCompBound, WellFounded.fix_eq]
  change (fun t ↦ realTightConstBound roots (r (j + 1)) t +
      realTightConstBound roots
        (fun s ↦ nlDiffBound k j (fun l ↦ u l s)
          (fun l ↦ if hl : l ≤ j then nonlinearCompBound roots r u k l s else 0)) t) = _
  rw [hfun]

/-- Pointwise evaluation of `nonlinearCompBound` at $j + 1$ (`alg:nonlinear-iterative`
line 483). -/
@[simp, grind =]
theorem nonlinearCompBound_succ_apply {n : ℕ} (roots : Fin n → ℂ)
    (r : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ) (k j : ℕ) (t : ℝ) :
    nonlinearCompBound roots r u k (j + 1) t =
      realTightConstBound roots (r (j + 1)) t +
        realTightConstBound roots
          (fun s ↦ nlDiffBound k j (fun m ↦ u m s)
            (fun m ↦ nonlinearCompBound roots r u k m s)) t := by
  rw [nonlinearCompBound_succ]

/-- Continuity and nonnegativity of `nonlinearCompBound roots r u k j` on $[0, T]$. -/
theorem continuousOn_and_nonneg_nonlinearCompBound {n : ℕ} (roots : Fin n → ℂ)
    {r u : ℕ → ℝ → ℝ} (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (j : ℕ)
    (hr : ∀ m ≤ j, ContinuousOn (r m) (Icc 0 T))
    (hu : ∀ m < j, ContinuousOn (u m) (Icc 0 T)) :
    ContinuousOn (nonlinearCompBound roots r u k j) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 ≤ nonlinearCompBound roots r u k j t := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | j'
    · refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [nonlinearCompBound_zero]
        exact continuousOn_realTightConstBound roots hT (hr 0 le_rfl)
      · rw [nonlinearCompBound_zero_apply]
        exact realTightConstBound_nonneg roots hT (hr 0 le_rfl) ht
    · have ih_all : ∀ m ≤ j',
          ContinuousOn (nonlinearCompBound roots r u k m) (Icc 0 T) ∧
            ∀ t ∈ Icc 0 T, 0 ≤ nonlinearCompBound roots r u k m t := fun m hm ↦
        ih m (Nat.lt_succ_of_le hm)
          (fun l hl ↦ hr l (hl.trans (Nat.le_succ_of_le hm)))
          (fun l hl ↦ hu l (Nat.lt_succ_of_lt (lt_of_lt_of_le hl hm)))
      let bNL : ℝ → ℝ := fun s ↦ nlDiffBound k j' (fun m ↦ u m s)
        (fun m ↦ nonlinearCompBound roots r u k m s)
      have hbNL_cont : ContinuousOn bNL (Icc 0 T) :=
        continuousOn_nlDiffBound k j' (fun m hm ↦ hu m (Nat.lt_succ_of_le hm))
          (fun m hm ↦ (ih_all m hm).1)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [nonlinearCompBound_succ]
        exact (continuousOn_realTightConstBound roots hT (hr (j' + 1) le_rfl)).add
          (continuousOn_realTightConstBound roots hT hbNL_cont)
      · rw [nonlinearCompBound_succ_apply]
        exact add_nonneg (realTightConstBound_nonneg roots hT (hr (j' + 1) le_rfl) ht)
          (realTightConstBound_nonneg roots hT hbNL_cont ht)

/-- Finite-horizon recursive component error bound (`alg:nonlinear-iterative` lines 478 & 483):
if $P(\mathrm{D}) v_0 = f$, $P(\mathrm{D}) u_0 = f + r_0$,
$P(\mathrm{D}) v_{j+1} + \mathrm{NL}_{j+1}[v] = 0$,
$P(\mathrm{D}) u_{j+1} + \mathrm{NL}_{j+1}[u] = r_{j+1}$ for $j < J$, $u_0$ and $v_0$ match initial
derivatives up to order $n - 1$ at $t = 0$, and $u_{j+1}, v_{j+1}$ ($j < J$) have homogeneous zero
initial conditions at $t = 0$, then $|u_j(t) - v_j(t)| \le \mathcal{B}_j(t)$ for all $j \le J$
and $t \in [0, T]$. -/
theorem abs_component_err_le_nonlinearCompBound_le {n : ℕ} (roots : Fin n → ℂ) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (X - C (roots i)))
    {f : ℝ → ℝ} {u v r : ℕ → ℝ → ℝ} (k J : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (u j) t)
    (hv_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (v j) t)
    (hic0 : ∀ m < n, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j ≤ J, ContinuousOn (r j) (Icc 0 T))
    (hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t)
    (hv_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff k j (fun m ↦ u m t) = r (j + 1) t) :
    ∀ j ≤ J, ∀ t ∈ Icc 0 T, |errFun (u j) (v j) t| ≤ nonlinearCompBound roots r u k j t := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _ | j'
    · intro t ht
      rw [nonlinearCompBound_zero_apply]
      exact abs_errFun_le_realTightConstBound roots hP hT (hu_cd 0 (Nat.zero_le J))
        (hv_cd 0 (Nat.zero_le J)) hic0 (hr_cont 0 (Nat.zero_le J)) hv0 hu0 t ht
    · have hj'_lt : j' < J := hj
      have ih_all : ∀ m ≤ j', ∀ s ∈ Icc 0 T,
          |u m s - v m s| ≤ nonlinearCompBound roots r u k m s := fun m hm s hs ↦ by
        simpa only [errFun_apply] using ih m (Nat.lt_succ_of_le hm) (hm.trans hj'_lt.le) s hs
      have hu_cont : ∀ m ≤ j', ContinuousOn (u m) (Icc 0 T) :=
        fun m hm s hs ↦ (hu_cd m (hm.trans hj'_lt.le) s hs).continuousAt.continuousWithinAt
      have hv_cont : ∀ m ≤ j', ContinuousOn (v m) (Icc 0 T) :=
        fun m hm s hs ↦ (hv_cd m (hm.trans hj'_lt.le) s hs).continuousAt.continuousWithinAt
      let rEff : ℝ → ℝ := fun s ↦
        r (j' + 1) s + (nlCoeff k j' (fun m ↦ v m s) - nlCoeff k j' (fun m ↦ u m s))
      have hrEff_cont : ContinuousOn rEff (Icc 0 T) :=
        (hr_cont (j' + 1) hj).add
          ((continuousOn_nlCoeff k j' hv_cont).sub (continuousOn_nlCoeff k j' hu_cont))
      have htight : ∀ t ∈ Icc 0 T,
          |errFun (u (j' + 1)) (v (j' + 1)) t| ≤ realTightConstBound roots rEff t :=
        abs_errFun_le_realTightConstBound (f := fun s ↦ -nlCoeff k j' (fun m ↦ v m s)) roots hP hT
          (hu_cd (j' + 1) hj) (hv_cd (j' + 1) hj)
          (fun m hm ↦ by rw [hicu_succ j' hj'_lt m hm, hicv_succ j' hj'_lt m hm]) hrEff_cont
          (fun s hs ↦ by linarith [hv_succ j' hj'_lt s hs])
          (fun s hs ↦ by dsimp only [rEff]; linarith [hu_succ j' hj'_lt s hs])
      let bNL : ℝ → ℝ := fun s ↦ nlDiffBound k j' (fun m ↦ u m s)
        (fun m ↦ nonlinearCompBound roots r u k m s)
      have hb_prop : ∀ m ≤ j',
          ContinuousOn (nonlinearCompBound roots r u k m) (Icc 0 T) ∧
            ∀ s ∈ Icc 0 T, 0 ≤ nonlinearCompBound roots r u k m s :=
        fun m hm ↦ continuousOn_and_nonneg_nonlinearCompBound roots k hT m
          (fun l hl ↦ hr_cont l (hl.trans (hm.trans hj'_lt.le)))
          (fun l hl ↦ hu_cont l (hl.le.trans hm))
      have hbNL_cont : ContinuousOn bNL (Icc 0 T) :=
        continuousOn_nlDiffBound k j' hu_cont (fun m hm ↦ (hb_prop m hm).1)
      have hbNL_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ bNL s := fun s hs ↦
        nlDiffBound_nonneg k j' _ _ fun m hm ↦ (hb_prop m hm).2 s hs
      let gMaj : ℝ → ℝ := fun s ↦ |r (j' + 1) s| + bNL s
      have hgMaj_cont : ContinuousOn gMaj (Icc 0 T) :=
        (continuous_abs.comp_continuousOn (hr_cont (j' + 1) hj)).add hbNL_cont
      have hpointwise : ∀ s ∈ Icc 0 T, |rEff s| ≤ |gMaj s| := fun s hs ↦ by
        have hnl_s : |nlCoeff k j' (fun m ↦ u m s) - nlCoeff k j' (fun m ↦ v m s)| ≤ bNL s :=
          abs_nlCoeff_sub_le_nlDiffBound k j' _ _ _ fun m hm ↦ ih_all m hm s hs
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (hbNL_nonneg s hs))]
        dsimp only [rEff, gMaj]
        calc |r (j' + 1) s + (nlCoeff k j' (fun m ↦ v m s) - nlCoeff k j' (fun m ↦ u m s))|
            ≤ |r (j' + 1) s| + |nlCoeff k j' (fun m ↦ v m s) - nlCoeff k j' (fun m ↦ u m s)| :=
              abs_add_le _ _
          _ = |r (j' + 1) s| + |nlCoeff k j' (fun m ↦ u m s) - nlCoeff k j' (fun m ↦ v m s)| := by
              rw [abs_sub_comm]
          _ ≤ |r (j' + 1) s| + bNL s := add_le_add_right hnl_s _
      intro t ht
      rw [nonlinearCompBound_succ_apply]
      calc |errFun (u (j' + 1)) (v (j' + 1)) t| ≤ realTightConstBound roots rEff t := htight t ht
        _ ≤ realTightConstBound roots gMaj t :=
            realTightConstBound_mono roots hT hrEff_cont hgMaj_cont hpointwise ht
        _ = realTightConstBound roots (r (j' + 1)) t + realTightConstBound roots bNL t := by
            simp only [realTightConstBound_apply]
            have hcongr := foldl_realIntOp_congr (List.ofFn (fun i ↦ (roots i).re))
              (f₁ := fun s ↦ |gMaj s|) (f₂ := fun s ↦ |r (j' + 1) s| + |bNL s|) hT
              (fun s hs ↦ by
                dsimp only [gMaj]
                rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (hbNL_nonneg s hs)),
                  abs_of_nonneg (hbNL_nonneg s hs)]) t ht
            rw [hcongr]
            exact foldl_realIntOp_add _ hT
              (continuous_abs.comp_continuousOn (hr_cont (j' + 1) hj))
              (continuous_abs.comp_continuousOn hbNL_cont) t ht

/-- Recursive component error bound (`alg:nonlinear-iterative` lines 478 & 483) for all
$j \in \mathbb{N}$ and $t \in [0, T]$. -/
theorem abs_component_err_le_nonlinearCompBound {n : ℕ} (roots : Fin n → ℂ) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (X - C (roots i)))
    {f : ℝ → ℝ} {u v r : ℕ → ℝ → ℝ} (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cd : ∀ j : ℕ, ContDiff ℝ n (u j))
    (hv_cd : ∀ j : ℕ, ContDiff ℝ n (v j))
    (hic0 : ∀ m < n, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j : ℕ, ∀ m < n, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j : ℕ, ∀ m < n, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j : ℕ, ContinuousOn (r j) (Icc 0 T))
    (hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t)
    (hv_succ : ∀ j : ℕ, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j : ℕ, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff k j (fun m ↦ u m t) = r (j + 1) t) :
    ∀ j : ℕ, ∀ t ∈ Icc 0 T, |errFun (u j) (v j) t| ≤ nonlinearCompBound roots r u k j t :=
  fun j t ht ↦
    abs_component_err_le_nonlinearCompBound_le roots hP k j hT
      (fun m _ _ _ ↦ (hu_cd m).contDiffAt) (fun m _ _ _ ↦ (hv_cd m).contDiffAt) hic0
      (fun m _ ↦ hicu_succ m) (fun m _ ↦ hicv_succ m)
      (fun m _ ↦ hr_cont m) hv0 hu0
      (fun m _ ↦ hv_succ m) (fun m _ ↦ hu_succ m) j le_rfl t ht

/-- Pointwise subtraction formulation of `abs_component_err_le_nonlinearCompBound_le`. -/
theorem abs_sub_le_nonlinearCompBound_le {n : ℕ} (roots : Fin n → ℂ) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (X - C (roots i)))
    {f : ℝ → ℝ} {u v r : ℕ → ℝ → ℝ} (k J : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (u j) t)
    (hv_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (v j) t)
    (hic0 : ∀ m < n, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j ≤ J, ContinuousOn (r j) (Icc 0 T))
    (hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t)
    (hv_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff k j (fun m ↦ u m t) = r (j + 1) t) :
    ∀ j ≤ J, ∀ t ∈ Icc 0 T, |u j t - v j t| ≤ nonlinearCompBound roots r u k j t :=
  fun j hj t ht ↦ by
    simpa only [errFun_apply] using abs_component_err_le_nonlinearCompBound_le roots hP k J hT
      hu_cd hv_cd hic0 hicu_succ hicv_succ hr_cont hv0 hu0 hv_succ hu_succ j hj t ht

/-- Pointwise subtraction formulation of `abs_component_err_le_nonlinearCompBound`. -/
theorem abs_sub_le_nonlinearCompBound {n : ℕ} (roots : Fin n → ℂ) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (X - C (roots i)))
    {f : ℝ → ℝ} {u v r : ℕ → ℝ → ℝ} (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cd : ∀ j : ℕ, ContDiff ℝ n (u j))
    (hv_cd : ∀ j : ℕ, ContDiff ℝ n (v j))
    (hic0 : ∀ m < n, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j : ℕ, ∀ m < n, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j : ℕ, ∀ m < n, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j : ℕ, ContinuousOn (r j) (Icc 0 T))
    (hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t)
    (hv_succ : ∀ j : ℕ, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j : ℕ, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff k j (fun m ↦ u m t) = r (j + 1) t) :
    ∀ j : ℕ, ∀ t ∈ Icc 0 T, |u j t - v j t| ≤ nonlinearCompBound roots r u k j t :=
  fun j t ht ↦ by
    simpa only [errFun_apply] using abs_component_err_le_nonlinearCompBound roots hP k hT
      hu_cd hv_cd hic0 hicu_succ hicv_succ hr_cont hv0 hu0 hv_succ hu_succ j t ht

/-- Repaired total perturbation approximation error bound (`ms.tex:458`,
`eq:nonlinear-bound-components`, repairing `alg:nonlinear-iterative` lines 475 & 486):
$|u(t;\varepsilon) - v(t;\varepsilon)| \le \sum_{j=0}^J B_j(t)|\varepsilon|^j +
\left|\sum_{m=0}^\infty \varepsilon^{J+1+m} v_{J+1+m}(t)\right|$. -/
theorem abs_pertApprox_sub_le (u v B : ℕ → ℝ → ℝ) (J : ℕ) (t eps : ℝ)
    (hv_sum : Summable (fun j ↦ eps ^ j * v j t))
    (hcomp : ∀ j ≤ J, |u j t - v j t| ≤ B j t) :
    |pertApprox u J t eps - ∑' j, eps ^ j * v j t| ≤
      (∑ j ∈ Finset.range (J + 1), B j t * |eps| ^ j) +
        |∑' m, eps ^ (J + 1 + m) * v (J + 1 + m) t| := by
  have hsplit : ∑' j, eps ^ j * v j t =
      (∑ j ∈ Finset.range (J + 1), eps ^ j * v j t) +
        ∑' m, eps ^ (J + 1 + m) * v (J + 1 + m) t := by
    rw [← hv_sum.sum_add_tsum_nat_add (J + 1)]
    congr 1; exact tsum_congr fun m ↦ by rw [Nat.add_comm m (J + 1)]
  rw [pertApprox_apply, hsplit]
  have hdiff : (∑ j ∈ Finset.range (J + 1), eps ^ j * u j t) -
      ((∑ j ∈ Finset.range (J + 1), eps ^ j * v j t) +
        ∑' m, eps ^ (J + 1 + m) * v (J + 1 + m) t) =
      (∑ j ∈ Finset.range (J + 1), eps ^ j * (u j t - v j t)) -
        ∑' m, eps ^ (J + 1 + m) * v (J + 1 + m) t := by
    rw [← sub_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  refine (abs_sub _ _).trans (add_le_add_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj ↦ ?_)) _)
  rw [abs_mul, abs_pow, mul_comm (B j t)]
  exact mul_le_mul_of_nonneg_left (hcomp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    (pow_nonneg (abs_nonneg eps) j)

/-- Tail-bounded corollary of `abs_pertApprox_sub_le` when
$\left|\sum_{m=0}^\infty \varepsilon^{J+1+m} v_{J+1+m}(t)\right| \le \text{tailBound}$. -/
theorem abs_pertApprox_sub_le_of_tail_le (u v B : ℕ → ℝ → ℝ) (J : ℕ) (t eps tailBound : ℝ)
    (hv_sum : Summable (fun j ↦ eps ^ j * v j t))
    (hcomp : ∀ j ≤ J, |u j t - v j t| ≤ B j t)
    (htail : |∑' m, eps ^ (J + 1 + m) * v (J + 1 + m) t| ≤ tailBound) :
    |pertApprox u J t eps - ∑' j, eps ^ j * v j t| ≤
      (∑ j ∈ Finset.range (J + 1), B j t * |eps| ^ j) + tailBound :=
  (abs_pertApprox_sub_le u v B J t eps hv_sum hcomp).trans (add_le_add_right htail _)

/-- Tail-free corollary (`eq:nonlinear-bound-components`) when higher-order perturbation modes
vanish ($v_{J+1+m}(t) = 0$ for all $m \in \mathbb{N}$). -/
theorem abs_pertApprox_sub_le_of_tail_eq_zero (u v B : ℕ → ℝ → ℝ) (J : ℕ) (t eps : ℝ)
    (hcomp : ∀ j ≤ J, |u j t - v j t| ≤ B j t)
    (htail : ∀ m : ℕ, v (J + 1 + m) t = 0) :
    |pertApprox u J t eps - ∑' j, eps ^ j * v j t| ≤
      ∑ j ∈ Finset.range (J + 1), B j t * |eps| ^ j := by
  have hv_sum : Summable (fun j ↦ eps ^ j * v j t) :=
    summable_of_ne_finset_zero (s := Finset.range (J + 1)) fun j hj ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp (Finset.mem_range.not.mp hj))
      rw [htail m, mul_zero]
  have h := abs_pertApprox_sub_le u v B J t eps hv_sum hcomp
  simpa [htail] using h

/-- End-to-end repaired nonlinear ODE error bound instantiating `abs_pertApprox_sub_le` with
$B_j = \mathrm{nonlinearCompBound}\;\text{roots}\;r\;u\;k\;j$ ($0 \le j \le J$). -/
theorem abs_pertApprox_sub_le_nonlinearCompBound {n : ℕ} (roots : Fin n → ℂ) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (X - C (roots i)))
    {f : ℝ → ℝ} {u v r : ℕ → ℝ → ℝ} (k J : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (u j) t)
    (hv_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (v j) t)
    (hic0 : ∀ m < n, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j ≤ J, ContinuousOn (r j) (Icc 0 T))
    (hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t)
    (hv_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff k j (fun m ↦ u m t) = r (j + 1) t)
    {t eps : ℝ} (ht : t ∈ Icc 0 T)
    (hv_sum : Summable (fun j ↦ eps ^ j * v j t)) :
    |pertApprox u J t eps - ∑' j, eps ^ j * v j t| ≤
      (∑ j ∈ Finset.range (J + 1), nonlinearCompBound roots r u k j t * |eps| ^ j) +
        |∑' m, eps ^ (J + 1 + m) * v (J + 1 + m) t| :=
  abs_pertApprox_sub_le u v (nonlinearCompBound roots r u k) J t eps hv_sum fun j hj ↦
    abs_sub_le_nonlinearCompBound_le roots hP k J hT hu_cd hv_cd hic0 hicu_succ hicv_succ
      hr_cont hv0 hu0 hv_succ hu_succ j hj t ht

/-- End-to-end tail-free nonlinear ODE error bound instantiating
`abs_pertApprox_sub_le_of_tail_eq_zero` with
$B_j = \mathrm{nonlinearCompBound}\;\text{roots}\;r\;u\;k\;j$ ($0 \le j \le J$). -/
theorem abs_pertApprox_sub_le_nonlinearCompBound_of_tail_eq_zero {n : ℕ} (roots : Fin n → ℂ)
    {P : ℝ[X]} (hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (X - C (roots i)))
    {f : ℝ → ℝ} {u v r : ℕ → ℝ → ℝ} (k J : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (u j) t)
    (hv_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (v j) t)
    (hic0 : ∀ m < n, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j ≤ J, ContinuousOn (r j) (Icc 0 T))
    (hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t)
    (hv_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff k j (fun m ↦ u m t) = r (j + 1) t)
    {t eps : ℝ} (ht : t ∈ Icc 0 T)
    (htail : ∀ m : ℕ, v (J + 1 + m) t = 0) :
    |pertApprox u J t eps - ∑' j, eps ^ j * v j t| ≤
      ∑ j ∈ Finset.range (J + 1), nonlinearCompBound roots r u k j t * |eps| ^ j :=
  abs_pertApprox_sub_le_of_tail_eq_zero u v (nonlinearCompBound roots r u k) J t eps
    (fun j hj ↦ abs_sub_le_nonlinearCompBound_le roots hP k J hT hu_cd hv_cd hic0 hicu_succ
      hicv_succ hr_cont hv0 hu0 hv_succ hu_succ j hj t ht)
    htail

/-! ### 5. Semi-Stable Loose Component Bound (Algorithm 4 Note 1) -/

/-- Recursive semi-stable loose component error bound from Algorithm 4 Note 1 (`ms.tex:490`):
replaces `realTightConstBound` in `nonlinearCompBound` by `looseConstBound` evaluated on the
supremum over $[0, T]$. -/
@[nolint defsWithUnderscore]
noncomputable def nonlinearLooseCompBound {n : ℕ} (roots : Fin n → ℂ)
    (r u : ℕ → ℝ → ℝ) (k : ℕ) (T : ℝ) (j : ℕ) : ℝ → ℝ :=
  WellFounded.fix (C := fun _ : ℕ ↦ ℝ → ℝ) Nat.lt_wfRel.wf
    (fun (m : ℕ) (ih : ∀ l < m, ℝ → ℝ) ↦
      match m, ih with
      | 0, _ => looseConstBound roots (sSup ((fun s ↦ |r 0 s|) '' Icc 0 T))
      | j' + 1, ih' => fun x ↦
          looseConstBound roots (sSup ((fun s ↦ |r (j' + 1) s|) '' Icc 0 T)) x +
            looseConstBound roots
              (sSup ((fun s ↦ nlDiffBound k j' (fun l ↦ u l s)
                (fun l ↦ if hl : l ≤ j' then ih' l (Nat.lt_succ_of_le hl) s else 0)) ''
                  Icc 0 T)) x)
    j

/-- Function-level defining formula for `nonlinearLooseCompBound` at $j = 0$. -/
theorem nonlinearLooseCompBound_zero {n : ℕ} (roots : Fin n → ℂ)
    (r u : ℕ → ℝ → ℝ) (k : ℕ) (T : ℝ) :
    nonlinearLooseCompBound roots r u k T 0 =
      looseConstBound roots (sSup ((fun s ↦ |r 0 s|) '' Icc 0 T)) := by
  rw [nonlinearLooseCompBound, WellFounded.fix_eq]

/-- Pointwise evaluation of `nonlinearLooseCompBound` at $j = 0$. -/
@[simp, grind =]
theorem nonlinearLooseCompBound_zero_apply {n : ℕ} (roots : Fin n → ℂ)
    (r u : ℕ → ℝ → ℝ) (k : ℕ) (T t : ℝ) :
    nonlinearLooseCompBound roots r u k T 0 t =
      looseConstBound roots (sSup ((fun s ↦ |r 0 s|) '' Icc 0 T)) t := by
  rw [nonlinearLooseCompBound_zero]

/-- Function-level defining formula for `nonlinearLooseCompBound` at $j + 1$. -/
theorem nonlinearLooseCompBound_succ {n : ℕ} (roots : Fin n → ℂ)
    (r u : ℕ → ℝ → ℝ) (k : ℕ) (T : ℝ) (j : ℕ) :
    nonlinearLooseCompBound roots r u k T (j + 1) = fun t ↦
      looseConstBound roots (sSup ((fun s ↦ |r (j + 1) s|) '' Icc 0 T)) t +
        looseConstBound roots
          (sSup ((fun s ↦ nlDiffBound k j (fun m ↦ u m s)
            (fun m ↦ nonlinearLooseCompBound roots r u k T m s)) '' Icc 0 T)) t := by
  have hfun :
      (fun s ↦ nlDiffBound k j (fun l ↦ u l s)
        (fun l ↦ if hl : l ≤ j then nonlinearLooseCompBound roots r u k T l s else 0)) =
      (fun s ↦ nlDiffBound k j (fun m ↦ u m s)
        (fun m ↦ nonlinearLooseCompBound roots r u k T m s)) := by
    ext s; simp only [nlDiffBound_apply]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum_c : (Finset.range k).sum c = j := (Finset.mem_finsuppAntidiag.mp hc).1
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hci : c i ≤ j := hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    simp only [hci, ↓reduceDIte]
  conv_lhs => rw [nonlinearLooseCompBound, WellFounded.fix_eq]
  change (fun t ↦ looseConstBound roots (sSup ((fun s ↦ |r (j + 1) s|) '' Icc 0 T)) t +
      looseConstBound roots
        (sSup ((fun s ↦ nlDiffBound k j (fun l ↦ u l s)
          (fun l ↦ if hl : l ≤ j then nonlinearLooseCompBound roots r u k T l s else 0)) ''
            Icc 0 T)) t) = _
  rw [hfun]

/-- Pointwise evaluation of `nonlinearLooseCompBound` at $j + 1$. -/
@[simp, grind =]
theorem nonlinearLooseCompBound_succ_apply {n : ℕ} (roots : Fin n → ℂ)
    (r u : ℕ → ℝ → ℝ) (k : ℕ) (T : ℝ) (j : ℕ) (t : ℝ) :
    nonlinearLooseCompBound roots r u k T (j + 1) t =
      looseConstBound roots (sSup ((fun s ↦ |r (j + 1) s|) '' Icc 0 T)) t +
        looseConstBound roots
          (sSup ((fun s ↦ nlDiffBound k j (fun m ↦ u m s)
            (fun m ↦ nonlinearLooseCompBound roots r u k T m s)) '' Icc 0 T)) t := by
  rw [nonlinearLooseCompBound_succ]

private lemma continuous_nonlinearLooseCompBound {n : ℕ} (roots : Fin n → ℂ)
    (r u : ℕ → ℝ → ℝ) (k : ℕ) (T : ℝ) (j : ℕ) :
    Continuous (nonlinearLooseCompBound roots r u k T j) := by
  rcases j with _ | j'
  · rw [nonlinearLooseCompBound_zero, looseConstBound_def]
    exact continuous_const.mul (continuous_pow _)
  · rw [nonlinearLooseCompBound_succ]; simp only [looseConstBound_apply]
    exact (continuous_const.mul (continuous_pow _)).add (continuous_const.mul (continuous_pow _))

private lemma realTightConstBound_le_looseConstBound_sSup {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ i : Fin n, (roots i).re ≤ 0) {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, realTightConstBound roots g t ≤
      looseConstBound roots (sSup ((fun s ↦ |g s|) '' Icc 0 T)) t := by
  have hbdd : BddAbove ((fun s ↦ |g s|) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hg)).bddAbove
  have hle : ∀ s ∈ Icc 0 T, |g s| ≤ sSup ((fun s ↦ |g s|) '' Icc 0 T) :=
    fun s hs ↦ le_csSup hbdd (mem_image_of_mem _ hs)
  exact realTightConstBound_le_looseConstBound hsemi
    ((abs_nonneg (g 0)).trans (hle 0 (left_mem_Icc.mpr hT))) hT hg hle

/-- Tight-vs.-loose component bound comparison for semi-stable systems (Algorithm 4 Note 1,
`ms.tex:490`): $\mathcal{B}_j^{\mathrm{tight}}(t) \le \mathcal{B}_j^{\mathrm{loose}}(t)$ for all
$t \in [0, T]$. -/
theorem nonlinearCompBound_le_nonlinearLooseCompBound {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ i : Fin n, (roots i).re ≤ 0)
    {r u : ℕ → ℝ → ℝ} (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (j : ℕ)
    (hr : ∀ m ≤ j, ContinuousOn (r m) (Icc 0 T))
    (hu : ∀ m < j, ContinuousOn (u m) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      nonlinearCompBound roots r u k j t ≤ nonlinearLooseCompBound roots r u k T j t := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | j'
    · intro t ht
      rw [nonlinearCompBound_zero_apply, nonlinearLooseCompBound_zero_apply]
      exact realTightConstBound_le_looseConstBound_sSup hsemi hT (hr 0 le_rfl) t ht
    · have ih_all : ∀ m ≤ j', ∀ s ∈ Icc 0 T,
          nonlinearCompBound roots r u k m s ≤ nonlinearLooseCompBound roots r u k T m s :=
        fun m hm ↦ ih m (Nat.lt_succ_of_le hm)
          (fun l hl ↦ hr l (hl.trans (Nat.le_succ_of_le hm)))
          (fun l hl ↦ hu l (Nat.lt_succ_of_lt (lt_of_lt_of_le hl hm)))
      have hb_prop : ∀ m ≤ j',
          ContinuousOn (nonlinearCompBound roots r u k m) (Icc 0 T) ∧
            ∀ s ∈ Icc 0 T, 0 ≤ nonlinearCompBound roots r u k m s :=
        fun m hm ↦ continuousOn_and_nonneg_nonlinearCompBound roots k hT m
          (fun l hl ↦ hr l (hl.trans (Nat.le_succ_of_le hm)))
          (fun l hl ↦ hu l (Nat.lt_succ_of_lt (lt_of_lt_of_le hl hm)))
      let bTight : ℝ → ℝ := fun s ↦ nlDiffBound k j' (fun m ↦ u m s)
        (fun m ↦ nonlinearCompBound roots r u k m s)
      let bLoose : ℝ → ℝ := fun s ↦ nlDiffBound k j' (fun m ↦ u m s)
        (fun m ↦ nonlinearLooseCompBound roots r u k T m s)
      have hbT_cont : ContinuousOn bTight (Icc 0 T) :=
        continuousOn_nlDiffBound k j' (fun m hm ↦ hu m (Nat.lt_succ_of_le hm))
          (fun m hm ↦ (hb_prop m hm).1)
      have hbL_bdd : BddAbove (bLoose '' Icc 0 T) :=
        (isCompact_Icc.image_of_continuousOn
          (continuousOn_nlDiffBound k j' (fun m hm ↦ hu m (Nat.lt_succ_of_le hm))
            (fun m _ ↦ (continuous_nonlinearLooseCompBound roots r u k T m).continuousOn))).bddAbove
      have hbT_le : ∀ s ∈ Icc 0 T, |bTight s| ≤ sSup (bLoose '' Icc 0 T) := fun s hs ↦ by
        rw [abs_of_nonneg (nlDiffBound_nonneg k j' _ _ fun m hm ↦ (hb_prop m hm).2 s hs)]
        exact (nlDiffBound_mono k j' _ _ _ (fun m hm ↦ (hb_prop m hm).2 s hs)
          (fun m hm ↦ ih_all m hm s hs)).trans (le_csSup hbL_bdd (mem_image_of_mem _ hs))
      intro t ht
      rw [nonlinearCompBound_succ_apply, nonlinearLooseCompBound_succ_apply]
      exact add_le_add
        (realTightConstBound_le_looseConstBound_sSup hsemi hT (hr (j' + 1) le_rfl) t ht)
        (realTightConstBound_le_looseConstBound hsemi
          ((abs_nonneg (bTight 0)).trans (hbT_le 0 (left_mem_Icc.mpr hT))) hT hbT_cont hbT_le t ht)

/-- End-to-end repaired nonlinear ODE error bound using the semi-stable loose component bound
`nonlinearLooseCompBound` (Algorithm 4 Note 1, `ms.tex:490`). -/
theorem abs_pertApprox_sub_le_nonlinearLooseCompBound {n : ℕ} {roots : Fin n → ℂ}
    (hsemi : ∀ i : Fin n, (roots i).re ≤ 0) {P : ℝ[X]}
    (hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (X - C (roots i)))
    {f : ℝ → ℝ} {u v r : ℕ → ℝ → ℝ} (k J : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (u j) t)
    (hv_cd : ∀ j ≤ J, ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (v j) t)
    (hic0 : ∀ m < n, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j < J, ∀ m < n, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j ≤ J, ContinuousOn (r j) (Icc 0 T))
    (hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t)
    (hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t)
    (hv_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff k j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j < J, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff k j (fun m ↦ u m t) = r (j + 1) t)
    {t eps : ℝ} (ht : t ∈ Icc 0 T)
    (hv_sum : Summable (fun j ↦ eps ^ j * v j t)) :
    |pertApprox u J t eps - ∑' j, eps ^ j * v j t| ≤
      (∑ j ∈ Finset.range (J + 1), nonlinearLooseCompBound roots r u k T j t * |eps| ^ j) +
        |∑' m, eps ^ (J + 1 + m) * v (J + 1 + m) t| :=
  abs_pertApprox_sub_le u v (nonlinearLooseCompBound roots r u k T) J t eps hv_sum fun j hj ↦
    (abs_sub_le_nonlinearCompBound_le roots hP k J hT hu_cd hv_cd hic0 hicu_succ hicv_succ
      hr_cont hv0 hu0 hv_succ hu_succ j hj t ht).trans
      (nonlinearCompBound_le_nonlinearLooseCompBound hsemi k hT j
        (fun m hm ↦ hr_cont m (hm.trans hj))
        (fun m hm s hs ↦ (hu_cd m (hm.le.trans hj) s hs).continuousAt.continuousWithinAt) t ht)

/-! ### 6. Non-Vacuity Witness -/

/-- Explicit non-vacuity witness for `perturbation_series_solves_nonlinear_ode_of_bound` and
`abs_pertApprox_sub_le_nonlinearCompBound` instantiated with $P = X$, $k = 2$, $f = 0$,
$v_j(t) = (-t)^j$, $\varepsilon = 1/4$, $T = 1$, $J = 2$, $u_0(t) = 1 + t$, $u_1(t) = -t$,
and $u_2(t) = t^2$, exhibiting both nonzero residual and nonzero truncation remainder. -/
theorem exists_nonlinear_perturbation_solution_witness :
    ∃ (P : ℝ[X]) (roots : Fin 1 → ℂ) (f : ℝ → ℝ) (u v r : ℕ → ℝ → ℝ)
      (M : ℕ → ℕ → ℝ) (eps T rRad : ℝ),
      0 < T ∧ 0 < rRad ∧
      P.map (algebraMap ℝ ℂ) = ∏ i : Fin 1, (X - C (roots i)) ∧
      (∀ t ∈ Icc 0 T,
        (∀ j : ℕ, ∀ s ∈ Metric.ball t rRad, ContDiffAt ℝ P.natDegree (v j) s) ∧
        (∀ m ≤ P.natDegree, ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad,
          ‖iteratedDeriv m (v j) s‖ ≤ M m j) ∧
        (∀ m ≤ P.natDegree, Summable (fun j : ℕ ↦ |eps| ^ j * M m j))) ∧
      (∀ j ≤ 2, ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (u j) t) ∧
      (∀ j ≤ 2, ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (v j) t) ∧
      (∀ m < 1, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0) ∧
      (∀ j < 2, ∀ m < 1, iteratedDeriv m (u (j + 1)) 0 = 0) ∧
      (∀ j < 2, ∀ m < 1, iteratedDeriv m (v (j + 1)) 0 = 0) ∧
      (∀ j ≤ 2, ContinuousOn (r j) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t) ∧
      (∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t) ∧
      (∀ j : ℕ, ∀ t ∈ Icc 0 T,
        PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff 2 j (fun m ↦ v m t) = 0) ∧
      (∀ j < 2, ∀ t ∈ Icc 0 T,
        PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff 2 j (fun m ↦ u m t) = r (j + 1) t) ∧
      (∀ t ∈ Icc 0 T,
        PaperLib.ODE.realPolyDiffOp P (fun s ↦ ∑' j : ℕ, eps ^ j * v j s) t +
          eps * (∑' j : ℕ, eps ^ j * v j t) ^ 2 = f t) ∧
      (∀ t ∈ Icc 0 T,
        |pertApprox u 2 t eps - ∑' j : ℕ, eps ^ j * v j t| ≤
          (∑ j ∈ Finset.range 3, nonlinearCompBound roots r u 2 j t * |eps| ^ j) +
            |∑' m : ℕ, eps ^ (2 + 1 + m) * v (2 + 1 + m) t|) ∧
      r 0 T ≠ 0 ∧
      (∑' m : ℕ, eps ^ (2 + 1 + m) * v (2 + 1 + m) T) ≠ 0 := by
  let P : ℝ[X] := X
  let roots : Fin 1 → ℂ := fun _ ↦ 0
  let f : ℝ → ℝ := fun _ ↦ 0
  let v : ℕ → ℝ → ℝ := fun j s ↦ (-s) ^ j
  let u : ℕ → ℝ → ℝ := fun j s ↦ match j with | 0 => 1 + s | 1 => -s | 2 => s ^ 2 | _ => 0
  let r : ℕ → ℝ → ℝ := fun j s ↦
    match j with | 0 => 1 | 1 => s ^ 2 + 2 * s | 2 => -2 * s ^ 2 | _ => 0
  let M : ℕ → ℕ → ℝ := fun _ j ↦ (3 : ℝ) ^ j
  let eps : ℝ := 1 / 4; let T : ℝ := 1; let rRad : ℝ := 1 / 2
  have hP : P.map (algebraMap ℝ ℂ) = ∏ i : Fin 1, (X - C (roots i)) := by simp [P, roots]
  have hP_deg : P.natDegree = 1 := Polynomial.natDegree_X
  have hv_cd_all : ∀ j : ℕ, ContDiff ℝ 1 (v j) := fun j ↦ (contDiff_id.neg.pow j).of_le le_top
  have hu_cd_all : ∀ j ≤ 2, ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (u j) t := fun j hj _ _ ↦ by
    rcases j with _ | _ | _ | j
    · exact ((contDiff_const.add contDiff_id).of_le le_top).contDiffAt
    · exact (contDiff_id.neg.of_le le_top).contDiffAt
    · exact ((contDiff_id.pow 2).of_le le_top).contDiffAt
    · omega
  have hv_deriv : ∀ j : ℕ, ∀ s : ℝ, deriv (v j) s = -(j : ℝ) * (-s) ^ (j - 1) := fun j s ↦ by
    rcases j with _ | j
    · simp [v]
    · have h := ((hasDerivAt_id s).neg.pow (j + 1)).deriv
      change deriv (fun x : ℝ ↦ (-x) ^ (j + 1)) s = _
      rw [show (fun x : ℝ ↦ (-x) ^ (j + 1)) = (-id) ^ (j + 1) from rfl, h]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.neg_apply, id_eq]
      ring
  have hM_bound : ∀ t ∈ Icc 0 T, ∀ m ≤ P.natDegree, ∀ j : ℕ, ∀ s ∈ Metric.ball t rRad,
      ‖iteratedDeriv m (v j) s‖ ≤ M m j := fun t ht m hm j s hs ↦ by
    have hs_abs : |s| ≤ 3 / 2 := by
      have hdist : |s - t| < 1 / 2 := by simpa [rRad, Real.dist_eq] using Metric.mem_ball.mp hs
      have hst : |s| ≤ |s - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (s - t) t
      have ht_abs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      linarith
    have hm1 : m ≤ 1 := hP_deg ▸ hm
    rcases m with _ | m
    · rw [iteratedDeriv_zero, Real.norm_eq_abs]; simp only [v, M, abs_pow, abs_neg]
      exact pow_le_pow_left₀ (abs_nonneg s) (by linarith) j
    · obtain rfl : m = 0 := by omega
      rw [iteratedDeriv_one, hv_deriv j s, Real.norm_eq_abs]
      rcases j with _ | j
      · simp [M]
      · simp only [M, abs_mul, abs_neg, abs_pow, Nat.add_sub_cancel, Nat.abs_cast]
        have hnat : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.lt_two_pow_self.le
        have hpow : |s| ^ j ≤ (3 / 2 : ℝ) ^ (j + 1) :=
          (pow_le_pow_left₀ (abs_nonneg s) hs_abs j).trans
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
        calc ((j + 1 : ℕ) : ℝ) * |s| ^ j ≤ (2 : ℝ) ^ (j + 1) * (3 / 2 : ℝ) ^ (j + 1) :=
              mul_le_mul hnat hpow (pow_nonneg (abs_nonneg s) j) (by positivity)
          _ = (3 : ℝ) ^ (j + 1) := by rw [← mul_pow]; norm_num
  have hsum_M : ∀ m ≤ P.natDegree, Summable (fun j : ℕ ↦ |eps| ^ j * M m j) := fun _ _ ↦ by
    have heq : (fun j : ℕ ↦ |eps| ^ j * (3 : ℝ) ^ j) = fun j : ℕ ↦ (3 / 4 : ℝ) ^ j := by
      ext j; rw [← mul_pow]; simp only [eps, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
    simpa [M, heq] using summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)
  have hnl_v : ∀ j : ℕ, ∀ t : ℝ, nlCoeff 2 j (fun m ↦ v m t) = ((j : ℝ) + 1) * (-t) ^ j := by
    intro j t; rw [nlCoeff_apply, sq, PowerSeries.coeff_mul]
    have hcongr : ∑ kl ∈ Finset.antidiagonal j,
        (PowerSeries.mk (fun m ↦ v m t)).coeff kl.1 * (PowerSeries.mk (fun m ↦ v m t)).coeff kl.2 =
        ∑ _kl ∈ Finset.antidiagonal j, (-t) ^ j :=
      Finset.sum_congr rfl fun kl hkl ↦ by
        simp only [PowerSeries.coeff_mk, v, ← pow_add, Finset.mem_antidiagonal.mp hkl]
    rw [hcongr, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; rfl
  have hv0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (v 0) t = f t := fun t _ ↦ by
    rw [PaperLib.ODE.realPolyDiffOp_X]; simp [v, f]
  have hu0 : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (u 0) t = f t + r 0 t := fun t _ ↦ by
    rw [PaperLib.ODE.realPolyDiffOp_X]; simp [u, f, r]
  have hv_succ : ∀ j : ℕ, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff 2 j (fun m ↦ v m t) = 0 :=
    fun j t _ ↦ by
    rw [PaperLib.ODE.realPolyDiffOp_X, hv_deriv (j + 1) t, hnl_v j t]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have hu_succ : ∀ j < 2, ∀ t ∈ Icc 0 T,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff 2 j (fun m ↦ u m t) = r (j + 1) t :=
    fun j hj t _ ↦ by
      rcases j with _ | _ | j
      · rw [PaperLib.ODE.realPolyDiffOp_X, nlCoeff_zero_deg, (by simp [u] : deriv (u 1) t = -1)]
        change -1 + (1 + t) ^ 2 = t ^ 2 + 2 * t; ring
      · rw [PaperLib.ODE.realPolyDiffOp_X, nlCoeff_one_deg, (by simp [u] : deriv (u 2) t = 2 * t)]
        change 2 * t + (2 : ℝ) * (1 + t) ^ (2 - 1) * (-t) = -2 * t ^ 2; ring
      · omega
  have hr_cont : ∀ j ≤ 2, ContinuousOn (r j) (Icc 0 T) := fun j hj ↦ by
    rcases j with _ | _ | _ | j
    · exact continuousOn_const
    · exact ((continuous_pow 2).add (continuous_const.mul continuous_id)).continuousOn
    · exact (continuous_const.mul (continuous_pow 2)).continuousOn
    · omega
  have hic0 : ∀ m < 1, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0 := fun m hm ↦ by
    rw [(by omega : m = 0)]; simp [iteratedDeriv_zero, u, v]
  have hicu_succ : ∀ j < 2, ∀ m < 1, iteratedDeriv m (u (j + 1)) 0 = 0 := fun j _ m hm ↦ by
    rw [(by omega : m = 0)]; rcases j with _ | _ | j <;> simp [iteratedDeriv_zero, u]
  have hicv_succ : ∀ j < 2, ∀ m < 1, iteratedDeriv m (v (j + 1)) 0 = 0 := fun j _ m hm ↦ by
    rw [(by omega : m = 0)]; simp [iteratedDeriv_zero, v]
  have hsol : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P (fun s ↦ ∑' j : ℕ, eps ^ j * v j s) t +
      eps * (∑' j : ℕ, eps ^ j * v j t) ^ 2 = f t := fun t ht ↦
    perturbation_series_solves_nonlinear_ode_of_bound P 2 f v eps t rRad (by norm_num) M
      (fun j _ _ ↦ hP_deg ▸ (hv_cd_all j).contDiffAt) (hM_bound t ht) hsum_M (hv0 t ht)
      (fun j ↦ hv_succ j t ht)
  have hbound : ∀ t ∈ Icc 0 T, |pertApprox u 2 t eps - ∑' j : ℕ, eps ^ j * v j t| ≤
      (∑ j ∈ Finset.range 3, nonlinearCompBound roots r u 2 j t * |eps| ^ j) +
        |∑' m : ℕ, eps ^ (2 + 1 + m) * v (2 + 1 + m) t| := fun t ht ↦ by
    have hv_sum : Summable (fun j : ℕ ↦ eps ^ j * v j t) := by
      refine Summable.of_norm_bounded (hsum_M 0 (Nat.zero_le _)) fun j ↦ ?_
      have h0j := hM_bound t ht 0 (Nat.zero_le _) j t (Metric.mem_ball_self (by norm_num))
      rw [iteratedDeriv_zero] at h0j; rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h0j (pow_nonneg (abs_nonneg eps) j)
    exact abs_pertApprox_sub_le_nonlinearCompBound roots hP 2 2 (by norm_num) hu_cd_all
      (fun j _ _ _ ↦ (hv_cd_all j).contDiffAt) hic0 hicu_succ hicv_succ hr_cont hv0 hu0
      (fun j _ ↦ hv_succ j) hu_succ ht hv_sum
  have hrem_ne : (∑' m : ℕ, eps ^ (2 + 1 + m) * v (2 + 1 + m) T) ≠ 0 := by
    have heq : (fun m : ℕ ↦ eps ^ (2 + 1 + m) * v (2 + 1 + m) T) =
        fun m : ℕ ↦ (-1 / 4 : ℝ) ^ 3 * (-1 / 4 : ℝ) ^ m := by
      ext m; dsimp only [eps, v, T]; rw [← mul_pow, pow_add]; norm_num
    rw [heq, tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num : |(-1 / 4 : ℝ)| < 1)]
    norm_num
  exact ⟨P, roots, f, u, v, r, M, eps, T, rRad, by norm_num, by norm_num, hP,
    fun t ht ↦ ⟨fun j _ _ ↦ hP_deg ▸ (hv_cd_all j).contDiffAt, hM_bound t ht, hsum_M⟩,
    hu_cd_all, fun j _ _ _ ↦ (hv_cd_all j).contDiffAt, hic0, hicu_succ, hicv_succ, hr_cont,
    hv0, hu0, hv_succ, hu_succ, hsol, hbound, by simp [r], hrem_ne⟩

end Papers.arxiv_2306_03786
