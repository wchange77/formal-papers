module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.Defs
public import PaperLib.Analysis.Fourier.LocalAverageSampling

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Lagrange

/-!
# Nonuniform Finite Differences and Fold-Response Kernels (`arXiv:2208.10234v1`)

This module develops the analytical and combinatorial theory of the nonuniform finite difference
operator `nonuniformDiff` (`𝒟^N`) and the fold-response kernels `muKernel` (`μ_l^N`) and
`betaKernel` (`β_l^N`) for Dorian Florescu and Ayush Bhandari, *Time Encoding via Unlimited
Sampling: Theory, Algorithms and Hardware Validation* (`arXiv:2208.10234v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Uniform-grid limit, Leibniz rule, and polynomial annihilation**:
  `Papers.arxiv_2208_10234.nonuniformDiff_uniform_eq`,
  `Papers.arxiv_2208_10234.nonuniformDiff_mul_left`,
  `Papers.arxiv_2208_10234.nonuniformDiff_pow_sub_eq_zero`,
  `Papers.arxiv_2208_10234.nonuniformDiff_sum_pow_sub_eq_zero`,
  `Papers.arxiv_2208_10234.nonuniformDiff_pow_sub_self`.
- **Bandlimited primitive bounds and divided-difference mean-value theorem**:
  `Papers.arxiv_2208_10234.exp_pow_mul_factorial_ge_pow`,
  `Papers.arxiv_2208_10234.nonuniformDiff_abs_le_max`,
  `Papers.arxiv_2208_10234.nonuniformDiff_abs_le_of_bound`,
  `Papers.arxiv_2208_10234.contDiff_primG`,
  `Papers.arxiv_2208_10234.iteratedDeriv_succ_primG`,
  `Papers.arxiv_2208_10234.prop_boundDG`,
  `Papers.arxiv_2208_10234.fwdDiff_primG_uniform_abs_le`,
  `Papers.arxiv_2208_10234.exists_iteratedDeriv_nonuniformDiff_primG`,
  `Papers.arxiv_2208_10234.nonuniformDiff_primG_abs_le_sharp`.
- **Integrated fold-residual response under `𝒟^N`**:
  `Papers.arxiv_2208_10234.foldWeight_mem_Icc`,
  `Papers.arxiv_2208_10234.nonuniformDiff_one_primFoldResidual_singleton`,
  `Papers.arxiv_2208_10234.nonuniformDiff_primFoldResidual_singleton`,
  `Papers.arxiv_2208_10234.prop2_Eg_mu_beta`,
  `Papers.arxiv_2208_10234.nonuniformDiff_primFoldResidual_eq_sum`.
- **Support, alternating signs, edge/interior bounds, and threshold lower bounds**:
  `Papers.arxiv_2208_10234.muKernel_sign_char`,
  `Papers.arxiv_2208_10234.betaKernel_sign_char`,
  `Papers.arxiv_2208_10234.support_muKernel`,
  `Papers.arxiv_2208_10234.support_betaKernel`,
  `Papers.arxiv_2208_10234.nonuniformDiff_primFoldResidual_singleton_eq_zero_of_notMem`,
  `Papers.arxiv_2208_10234.supp_nonuniformDiff_primFoldResidual_singleton`,
  `Papers.arxiv_2208_10234.muKernel_left_pos`,
  `Papers.arxiv_2208_10234.betaKernel_left_pos`,
  `Papers.arxiv_2208_10234.muKernel_second_nonpos`,
  `Papers.arxiv_2208_10234.muKernel_right_sign`,
  `Papers.arxiv_2208_10234.betaKernel_right_sign`,
  `Papers.arxiv_2208_10234.realSign_muKernel_mul_succ_nonpos`,
  `Papers.arxiv_2208_10234.realSign_betaKernel_mul_succ_nonpos`,
  `Papers.arxiv_2208_10234.muKernel_mul_betaKernel_nonpos`,
  `Papers.arxiv_2208_10234.realSign_muKernel_mul_betaKernel_nonpos`,
  `Papers.arxiv_2208_10234.abs_muKernel_mul_add_betaKernel_mul`,
  `Papers.arxiv_2208_10234.abs_muKernel_edge_bounds`,
  `Papers.arxiv_2208_10234.abs_betaKernel_edge_bounds`,
  `Papers.arxiv_2208_10234.abs_muKernel_second_le`,
  `Papers.arxiv_2208_10234.abs_betaKernel_penult_le`,
  `Papers.arxiv_2208_10234.phi0_pos`, `Papers.arxiv_2208_10234.phi1_pos`,
  `Papers.arxiv_2208_10234.phi0_eq_phi1_two`,
  `Papers.arxiv_2208_10234.phi0_ge_uniform`, `Papers.arxiv_2208_10234.phi1_ge_uniform`,
  `Papers.arxiv_2208_10234.psiThreshold_pos`, `Papers.arxiv_2208_10234.psiThresholdPaper_pos`,
  `Papers.arxiv_2208_10234.psiThreshold_ge_uniform`,
  `Papers.arxiv_2208_10234.psiThresholdPaper_ge_uniform`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section IV-A (`subsect:NonDiff`, `prop:boundDG`, `eq:boundG`, uniform-grid limit at line 443)
  and Section VI (`sect:Proofs`, lines 806–837): polynomial cancellation, Taylor expansion about
  the stencil midpoint `τ = (t_{k+N} + t_k) / 2`, Stirling-type factorial estimate, Bernstein
  bound, Proposition 1 (`prop_boundDG`), uniform-grid corollary (`fwdDiff_primG_uniform_abs_le`),
  and exact divided-difference mean-value refinement (`nonuniformDiff_primG_abs_le_sharp`).
- Section IV-B (`subsect:OneFold`, `prop2:Eg_mu_beta`, `eq:mu_k_beta_k`, `eq:supp_Eg`,
  lines 452–488): Proposition 2 (`nonuniformDiff_primFoldResidual_singleton`, `prop2_Eg_mu_beta`),
  multi-fold additivity (`nonuniformDiff_primFoldResidual_eq_sum`), and stencil support inclusion
  (`supp_nonuniformDiff_primFoldResidual_singleton`).
- Section VI (`sect:Proofs`, Proposition 4, `eq:supp_mu_beta`, `eq:signs_mu_beta`,
  `eq:edge_bound_mu_beta`, `eq:mid_bound_mu`, `eq:mid_bound_beta`, lines 842–887): exact supports,
  sign alternation, opposite-sign combination identity, separated-grid edge and interior bounds
  for `μ_l^N` and `β_l^N`, and resulting positivity and uniform lower bounds for `ϕ_{0,l}`,
  `ϕ_{1,l}`, and `Ψ^N[k]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Uniform-Grid Limit, Leibniz Rule, and Polynomial Annihilation -/

/-- On a uniform sampling grid `t m = m * T` with `T ≠ 0`, the `N`-th nonuniform finite difference
equals the `N`-th forward difference divided by `T ^ N * N!`. -/
theorem nonuniformDiff_uniform_eq {T : ℝ} (hT : T ≠ 0) (N : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff (fun m : ℤ ↦ (m : ℝ) * T) N f k =
      fwdDiff N f k / (T ^ N * (N.factorial : ℝ)) := by
  induction N generalizing k with
  | zero => simp
  | succ n ih =>
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hden : ((k + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * T - (k : ℝ) * T = ((n : ℝ) + 1) * T := by
      push_cast; ring
    rw [nonuniformDiff_succ, ih (k + 1), ih k, fwdDiff_succ, hden, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hT, hfac, hn1]

/-- Discrete Leibniz step for `nonuniformDiff` when multiplying on the left by `t m - a`. -/
theorem nonuniformDiff_mul_left {t : ℤ → ℝ} (ht : StrictMono t) (N : ℕ) (a : ℝ)
    (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t (N + 1) (fun m ↦ (t m - a) * f m) k =
      (t (k + (N + 1 : ℕ)) - a) * nonuniformDiff t (N + 1) f k + nonuniformDiff t N f k := by
  induction N generalizing k with
  | zero =>
    have hsub : t (k + 1) - t k ≠ 0 := sub_ne_zero.mpr (ht (by omega)).ne'
    simp only [Nat.zero_add, Nat.cast_one, nonuniformDiff_one, nonuniformDiff_zero]
    field_simp [hsub]
    ring
  | succ n ih =>
    have hsub1 : t (k + ((n + 1 : ℕ) : ℤ)) - t k ≠ 0 := sub_ne_zero.mpr (ht (by omega)).ne'
    have hsub2 : t (k + ((n + 2 : ℕ) : ℤ)) - t k ≠ 0 := sub_ne_zero.mpr (ht (by omega)).ne'
    have hstep1 : nonuniformDiff t n f (k + 1) - nonuniformDiff t n f k =
        (t (k + ((n + 1 : ℕ) : ℤ)) - t k) * nonuniformDiff t (n + 1) f k := by
      rw [nonuniformDiff_succ, mul_div_cancel₀ _ hsub1]
    have hidx : k + 1 + ((n + 1 : ℕ) : ℤ) = k + ((n + 2 : ℕ) : ℤ) := by omega
    rw [show (n + 1) + 1 = n + 2 from rfl, nonuniformDiff_succ, ih (k + 1), ih k, hidx]
    have hnum :
        ((t (k + ((n + 2 : ℕ) : ℤ)) - a) * nonuniformDiff t (n + 1) f (k + 1) +
            nonuniformDiff t n f (k + 1)) -
          ((t (k + ((n + 1 : ℕ) : ℤ)) - a) * nonuniformDiff t (n + 1) f k +
            nonuniformDiff t n f k) =
        (t (k + ((n + 2 : ℕ) : ℤ)) - a) *
            (nonuniformDiff t (n + 1) f (k + 1) - nonuniformDiff t (n + 1) f k) +
          (t (k + ((n + 2 : ℕ) : ℤ)) - t k) * nonuniformDiff t (n + 1) f k := by
      linear_combination hstep1
    rw [hnum, add_div, mul_div_assoc, ← nonuniformDiff_succ t (n + 1) f k,
      mul_div_cancel_left₀ _ hsub2]

/-- Any shifted monomial `m ↦ (t m - τ) ^ d` of degree `d < N` is annihilated by `nonuniformDiff`
of order `N` on a strictly increasing grid `t`. -/
theorem nonuniformDiff_pow_sub_eq_zero {t : ℤ → ℝ} (ht : StrictMono t) {d N : ℕ} (hd : d < N)
    (τ : ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ (t m - τ) ^ d) k = 0 := by
  induction d generalizing N k with
  | zero =>
    simpa only [pow_zero] using nonuniformDiff_const_eq_zero t (by omega) 1 k
  | succ d ih =>
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
    have hpow : (fun m : ℤ ↦ (t m - τ) ^ (d + 1)) =
        fun m : ℤ ↦ (t m - τ) * (t m - τ) ^ d := by
      ext m; rw [pow_succ']
    rw [hpow, nonuniformDiff_mul_left ht M τ, ih (by omega) (k := k),
      ih (by omega) (k := k), mul_zero, add_zero]

/-- Any polynomial combination `m ↦ ∑ d ∈ Finset.range N, c d * (t m - τ) ^ d` of degree strictly
less than `N` is annihilated by `nonuniformDiff` of order `N` on a strictly increasing grid. -/
theorem nonuniformDiff_sum_pow_sub_eq_zero {t : ℤ → ℝ} (ht : StrictMono t) (N : ℕ)
    (c : ℕ → ℝ) (τ : ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ ∑ d ∈ Finset.range N, c d * (t m - τ) ^ d) k = 0 := by
  rw [nonuniformDiff_finset_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [nonuniformDiff_smul, nonuniformDiff_pow_sub_eq_zero ht (Finset.mem_range.mp hd) τ k,
    mul_zero]

/-! ### Section 2: Bandlimited Primitive Bounds and Divided-Difference Mean-Value Theorem -/

/-- Elementary Stirling-type lower bound `N ^ N ≤ e ^ N * N!` obtained from the `N`-th term of
the exponential power series of `e ^ N`. -/
theorem exp_pow_mul_factorial_ge_pow (N : ℕ) :
    (N : ℝ) ^ N ≤ Real.exp 1 ^ N * (N.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hexp_nat : ∀ m : ℕ, Real.exp (m : ℝ) = Real.exp 1 ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => push_cast; rw [Real.exp_add, ih, pow_succ]
  have hterm : (N : ℝ) ^ N / (N.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (N + 1), (N : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (N : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
  have hle : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp 1 ^ N :=
    (hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) (N + 1))).trans_eq (hexp_nat N)
  exact (div_le_iff₀ hfac_pos).mp hle

private lemma grid_sub_nat_bounds {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (j : ℤ) (m : ℕ) :
    (m : ℝ) * Tmin ≤ t (j + (m : ℤ)) - t j ∧ t (j + (m : ℤ)) - t j ≤ (m : ℝ) * Tmax := by
  obtain ⟨_, _, hstep⟩ := isSeparatedSamplingGrid_iff.mp ht
  induction m with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl, hu⟩ := hstep (j + (n : ℤ))
    have hidx : j + ((n + 1 : ℕ) : ℤ) = j + (n : ℤ) + 1 := by omega
    rw [hidx, Nat.cast_succ]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Recursive sup-norm bound on `nonuniformDiff t N r k` over a `(Tmin, Tmax)`-separated grid:
there exists an index offset `l ≤ N` witnessing
`|nonuniformDiff t N r k| ≤ 2 ^ N / (Tmin ^ N * N!) * |r (k + l)|`. -/
theorem nonuniformDiff_abs_le_max {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (N : ℕ) (r : ℤ → ℝ) (k : ℤ) :
    ∃ l ≤ N, |nonuniformDiff t N r k| ≤
      2 ^ N / (Tmin ^ N * (N.factorial : ℝ)) * |r (k + (l : ℤ))| := by
  have hTmin : 0 < Tmin := (isSeparatedSamplingGrid_iff.mp ht).1
  induction N generalizing k with
  | zero =>
    exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨l₁, hl₁, hbd₁⟩ := ih (k + 1)
    obtain ⟨l₀, hl₀, hbd₀⟩ := ih k
    have hgap : ((n + 1 : ℕ) : ℝ) * Tmin ≤ t (k + ((n + 1 : ℕ) : ℤ)) - t k :=
      (grid_sub_nat_bounds ht k (n + 1)).1
    have hgap_pos : 0 < ((n + 1 : ℕ) : ℝ) * Tmin := by positivity
    have hden_pos : 0 < t (k + ((n + 1 : ℕ) : ℤ)) - t k := hgap_pos.trans_le hgap
    let C : ℝ := 2 ^ n / (Tmin ^ n * (n.factorial : ℝ))
    have hC_nn : 0 ≤ C := by positivity
    have htri : |nonuniformDiff t (n + 1) r k| ≤
        (|nonuniformDiff t n r (k + 1)| + |nonuniformDiff t n r k|) /
          (((n + 1 : ℕ) : ℝ) * Tmin) := by
      rw [nonuniformDiff_succ, abs_div, abs_of_pos hden_pos]
      exact (div_le_div_of_nonneg_right (abs_sub _ _) hden_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hgap_pos hgap)
    have halg : 2 * C / (((n + 1 : ℕ) : ℝ) * Tmin) =
        2 ^ (n + 1) / (Tmin ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
      dsimp only [C]
      rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hTmin.ne', hfac, hn1]
    have hidx : k + 1 + (l₁ : ℤ) = k + ((l₁ + 1 : ℕ) : ℤ) := by omega
    rw [hidx] at hbd₁
    rcases le_total |r (k + (l₀ : ℤ))| |r (k + ((l₁ + 1 : ℕ) : ℤ))| with hle | hle
    · refine ⟨l₁ + 1, Nat.succ_le_succ hl₁, htri.trans ?_⟩
      have hsum : |nonuniformDiff t n r (k + 1)| + |nonuniformDiff t n r k| ≤
          2 * C * |r (k + ((l₁ + 1 : ℕ) : ℤ))| := by
        nlinarith [hbd₁, hbd₀, hC_nn, hle]
      exact (div_le_div_of_nonneg_right hsum hgap_pos.le).trans_eq
        (by rw [mul_div_right_comm, halg])
    · refine ⟨l₀, hl₀.trans (Nat.le_succ n), htri.trans ?_⟩
      have hsum : |nonuniformDiff t n r (k + 1)| + |nonuniformDiff t n r k| ≤
          2 * C * |r (k + (l₀ : ℤ))| := by
        nlinarith [hbd₁, hbd₀, hC_nn, hle]
      exact (div_le_div_of_nonneg_right hsum hgap_pos.le).trans_eq
        (by rw [mul_div_right_comm, halg])

/-- Uniform-stencil bound on `nonuniformDiff t N r k` from a pointwise bound `B` over `{0, …, N}`.
-/
theorem nonuniformDiff_abs_le_of_bound {Tmin Tmax B : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} {r : ℤ → ℝ} {k : ℤ}
    (hr : ∀ l ≤ N, |r (k + (l : ℤ))| ≤ B) :
    |nonuniformDiff t N r k| ≤ 2 ^ N / (Tmin ^ N * (N.factorial : ℝ)) * B := by
  have hTmin : 0 < Tmin := (isSeparatedSamplingGrid_iff.mp ht).1
  obtain ⟨l, hl, hbd⟩ := nonuniformDiff_abs_le_max ht N r k
  exact hbd.trans (mul_le_mul_of_nonneg_left (hr l hl) (by positivity))

/-- For any continuous real `Ω`-band-limited signal `g`, its primitive `primG g` is `C^n` on `ℝ`
for every `n : ℕ`. -/
theorem contDiff_primG {Ω : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg : IsRealBandLimited Ω g) (n : ℕ) : ContDiff ℝ n (primG g) := by
  rcases n with _ | m
  · exact contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primG hg_cont t).continuousAt)
  · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_primG hg_cont t).differentiableAt, by simp, ?_⟩
    rw [funext (deriv_primG hg_cont)]
    exact hg.contDiff_of_continuous hg_cont m

/-- Higher derivatives of `primG g` shift the order of `g` by one:
`iteratedDeriv (m + 1) (primG g) = iteratedDeriv m g` for any continuous `g : ℝ → ℝ`. -/
theorem iteratedDeriv_succ_primG {g : ℝ → ℝ} (hg_cont : Continuous g) (m : ℕ) :
    iteratedDeriv (m + 1) (primG g) = iteratedDeriv m g := by
  rw [iteratedDeriv_succ', funext (deriv_primG hg_cont)]

private lemma exists_primG_taylor_remainder {Ω : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) {N : ℕ} (hN : 1 ≤ N) (τ x : ℝ) :
    ∃ ζ ∈ uIcc τ x,
      primG g x -
          ∑ m ∈ Finset.range N,
            (iteratedDeriv m (primG g) τ / (m.factorial : ℝ)) * (x - τ) ^ m =
        iteratedDeriv (N - 1) g ζ * (x - τ) ^ N / (N.factorial : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  by_cases hτx : τ = x
  · subst hτx
    refine ⟨τ, left_mem_uIcc, ?_⟩
    rw [Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range M,
        (iteratedDeriv (k + 1) (primG g) τ / ((k + 1).factorial : ℝ)) * (τ - τ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [htail]
    simp
  · have hcM1 : ContDiffOn ℝ (M + 1) (primG g) (uIcc τ x) :=
      (contDiff_primG hg_cont hg (M + 1)).contDiffOn
    obtain ⟨ζ, hζ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hτx hcM1
    refine ⟨ζ, Set.Ioo_subset_Icc_self hζ, ?_⟩
    have huniq : UniqueDiffOn ℝ (uIcc τ x) := by
      rw [uIcc]
      exact uniqueDiffOn_Icc (min_lt_max.mpr hτx)
    have htaylor : taylorWithinEval (primG g) M (uIcc τ x) τ x =
        ∑ m ∈ Finset.range (M + 1),
          (iteratedDeriv m (primG g) τ / (m.factorial : ℝ)) * (x - τ) ^ m := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcd : ContDiffAt ℝ m (primG g) τ := (contDiff_primG hg_cont hg m).contDiffAt
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv huniq hcd left_mem_uIcc]
      ring
    rw [← htaylor, hrem, congrFun (iteratedDeriv_succ_primG hg_cont M) ζ, Nat.add_sub_cancel]

/-- Bound on the `N`-th nonuniform finite difference of the primitive `primG g` of a continuous
real `Ω`-band-limited signal `g` on a `(Tmin, Tmax)`-separated sampling grid `t`, proved via
midpoint Taylor expansion, polynomial cancellation, Stirling's estimate, and Bernstein's
inequality. -/
theorem prop_boundDG {Ω Tmin Tmax : ℝ} (hΩ : 0 < Ω) {N : ℕ} (hN : 1 ≤ N)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (k : ℤ) :
    |nonuniformDiff t N (fun m ↦ primG g (t m)) k| ≤
      1 / (Ω * (N.factorial : ℝ)) * (Tmax / Tmin * Ω * Real.exp 1) ^ N * supNorm g := by
  obtain ⟨hTmin, hTmin_le, _⟩ := isSeparatedSamplingGrid_iff.mp ht
  have hTmax : 0 < Tmax := hTmin.trans_le hTmin_le
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  let τ : ℝ := (t (k + (N : ℤ)) + t k) / 2
  let P : ℝ → ℝ := fun x ↦
    ∑ m ∈ Finset.range N, (iteratedDeriv m (primG g) τ / (m.factorial : ℝ)) * (x - τ) ^ m
  let R : ℝ → ℝ := fun x ↦ primG g x - P x
  have hsplit : (fun m : ℤ ↦ primG g (t m)) = fun m : ℤ ↦ P (t m) + R (t m) := by
    ext m; dsimp only [R]; ring
  have hP0 : nonuniformDiff t N (fun m ↦ P (t m)) k = 0 :=
    nonuniformDiff_sum_pow_sub_eq_zero ht.strictMono N
      (fun m ↦ iteratedDeriv m (primG g) τ / (m.factorial : ℝ)) τ k
  have hDR : nonuniformDiff t N (fun m ↦ primG g (t m)) k =
      nonuniformDiff t N (fun m ↦ R (t m)) k := by
    rw [hsplit, nonuniformDiff_add, hP0, zero_add]
  rw [hDR]
  let B : ℝ := ((N : ℝ) * Tmax / 2) ^ N / (N.factorial : ℝ) * (Ω ^ (N - 1) * supNorm g)
  have hr_bd : ∀ l ≤ N, |R (t (k + (l : ℤ)))| ≤ B := fun l hl ↦ by
    obtain ⟨ζ, _, hrem⟩ := exists_primG_taylor_remainder hg_cont hg hN τ (t (k + (l : ℤ)))
    change R (t (k + (l : ℤ))) = _ at hrem
    have htk_le : t k ≤ t (k + (l : ℤ)) := ht.strictMono.monotone (by omega)
    have hle_tkN : t (k + (l : ℤ)) ≤ t (k + (N : ℤ)) := ht.strictMono.monotone (by omega)
    have hspan : t (k + (N : ℤ)) - t k ≤ (N : ℝ) * Tmax := (grid_sub_nat_bounds ht k N).2
    have hdist : |t (k + (l : ℤ)) - τ| ≤ (N : ℝ) * Tmax / 2 := by
      dsimp only [τ]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hpow : |t (k + (l : ℤ)) - τ| ^ N ≤ ((N : ℝ) * Tmax / 2) ^ N :=
      pow_le_pow_left₀ (abs_nonneg _) hdist N
    have hbern : |iteratedDeriv (N - 1) g ζ| ≤ Ω ^ (N - 1) * supNorm g :=
      abs_iteratedDeriv_le_pow_mul_supNorm hΩ.le hg_cont hg (N - 1) ζ
    rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos]
    calc |iteratedDeriv (N - 1) g ζ| * |t (k + (l : ℤ)) - τ| ^ N / (N.factorial : ℝ)
        ≤ (Ω ^ (N - 1) * supNorm g) * ((N : ℝ) * Tmax / 2) ^ N / (N.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hfac_pos.le
          exact mul_le_mul hbern hpow (pow_nonneg (abs_nonneg _) N)
            (mul_nonneg (pow_nonneg hΩ.le _) (supNorm_nonneg g))
      _ = B := by dsimp only [B]; ring
  have hstep1 := nonuniformDiff_abs_le_of_bound (r := fun m ↦ R (t m)) ht hr_bd
  have hsimp1 : 2 ^ N / (Tmin ^ N * (N.factorial : ℝ)) * B =
      (Tmax / Tmin) ^ N * (N : ℝ) ^ N / ((N.factorial : ℝ) * (N.factorial : ℝ)) *
        (Ω ^ (N - 1) * supNorm g) := by
    dsimp only [B]
    have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    rw [div_pow, div_pow, mul_pow]
    field_simp [hTmin.ne', hfac_pos.ne', h2]
  rw [hsimp1] at hstep1
  have hstirling := exp_pow_mul_factorial_ge_pow N
  have hΩ_pow : Ω ^ (N - 1) = Ω ^ N / Ω := by
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hΩ.ne']
  calc |nonuniformDiff t N (fun m ↦ R (t m)) k|
      ≤ (Tmax / Tmin) ^ N * (Real.exp 1 ^ N * (N.factorial : ℝ)) /
          ((N.factorial : ℝ) * (N.factorial : ℝ)) * (Ω ^ (N - 1) * supNorm g) := by
        refine hstep1.trans (mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (by positivity) (supNorm_nonneg g)))
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hstirling (by positivity)
    _ = 1 / (Ω * (N.factorial : ℝ)) * (Tmax / Tmin * Ω * Real.exp 1) ^ N * supNorm g := by
        rw [hΩ_pow, mul_pow, mul_pow, div_pow]
        field_simp [hΩ.ne', hfac_pos.ne', hTmin.ne']

/-- Uniform-grid forward-difference bound deduced from `prop_boundDG` and
`nonuniformDiff_uniform_eq` at `t_k = k * T`. -/
theorem fwdDiff_primG_uniform_abs_le {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (k : ℤ) :
    |fwdDiff N (fun m ↦ primG g ((m : ℝ) * T)) k| ≤
      T ^ N * Ω ^ (N - 1) * Real.exp 1 ^ N * supNorm g := by
  have ht : IsSeparatedSamplingGrid T T (fun m : ℤ ↦ (m : ℝ) * T) := by
    rw [isSeparatedSamplingGrid_iff]
    exact ⟨hT, le_rfl, fun m ↦ by push_cast; constructor <;> linarith⟩
  have hprop := prop_boundDG hΩ hN ht hg_cont hg k
  rw [nonuniformDiff_uniform_eq hT.ne', abs_div] at hprop
  have hden_pos : 0 < T ^ N * (N.factorial : ℝ) :=
    mul_pos (pow_pos hT N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos] at hprop
  have hΩ_pow : Ω ^ N / Ω = Ω ^ (N - 1) := by
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hΩ.ne']
  have hrhs_eq : 1 / (Ω * (N.factorial : ℝ)) * (T / T * Ω * Real.exp 1) ^ N * supNorm g *
      (T ^ N * (N.factorial : ℝ)) =
      T ^ N * Ω ^ (N - 1) * Real.exp 1 ^ N * supNorm g := by
    have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [div_self hT.ne', one_mul, mul_pow, ← hΩ_pow]
    field_simp [hΩ.ne', hfac_ne]
  exact hprop.trans_eq hrhs_eq

/-- On any strictly increasing grid `t`, the `N`-th nonuniform difference of `m ↦ (t m - τ) ^ N`
is identically `1`. -/
theorem nonuniformDiff_pow_sub_self {t : ℤ → ℝ} (ht : StrictMono t) (N : ℕ) (τ : ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ (t m - τ) ^ N) k = 1 := by
  induction N generalizing k with
  | zero => simp
  | succ n ih =>
    have hpow : (fun m : ℤ ↦ (t m - τ) ^ (n + 1)) =
        fun m : ℤ ↦ (t m - τ) * (t m - τ) ^ n := by
      ext m; rw [pow_succ']
    rw [hpow, nonuniformDiff_mul_left ht n τ,
      nonuniformDiff_pow_sub_eq_zero ht (Nat.lt_succ_self n) τ k, ih k, mul_zero, zero_add]

private lemma nonuniformDiff_polynomial_eval {t : ℤ → ℝ} (ht : StrictMono t) (N : ℕ)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ N) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ P.eval (t m)) k = P.coeff N := by
  have heval : (fun m : ℤ ↦ P.eval (t m)) =
      fun m : ℤ ↦ (∑ d ∈ Finset.range N, P.coeff d * (t m - 0) ^ d) +
        P.coeff N * (t m - 0) ^ N := by
    ext m
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range_succ]
    simp only [sub_zero]
  rw [heval, nonuniformDiff_add, nonuniformDiff_sum_pow_sub_eq_zero ht N (fun d ↦ P.coeff d) 0 k,
    zero_add, nonuniformDiff_smul, nonuniformDiff_pow_sub_self ht N 0 k, mul_one]

private lemma iteratedDeriv_polynomial_eval_eq (P : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ ↦ P.eval s) =
      fun s : ℝ ↦ (Polynomial.derivative^[m] P).eval s := by
  induction m with
  | zero => ext s; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext s
    rw [Function.iterate_succ_apply']
    exact (Polynomial.hasDerivAt (Polynomial.derivative^[n] P) s).deriv

private lemma contDiff_polynomial_eval_aux (P : Polynomial ℝ) (n : ℕ) :
    ContDiff ℝ n (fun s : ℝ ↦ P.eval s) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun s : ℝ ↦ (p + q).eval s) = fun s : ℝ ↦ p.eval s + q.eval s :=
      funext fun s ↦ Polynomial.eval_add
    rw [heq]
    exact hp.add hq
  | monomial d a =>
    have heq : (fun s : ℝ ↦ (Polynomial.monomial d a).eval s) = fun s : ℝ ↦ a * s ^ d :=
      funext fun s ↦ Polynomial.eval_monomial
    rw [heq]
    exact contDiff_const.mul (contDiff_id.pow d)

private lemma exists_iteratedDeriv_eq_zero_rolle {m : ℕ} {h : ℝ → ℝ}
    {y : Fin (m + 2) → ℝ} (hy : StrictMono y)
    (hh : ∀ j ≤ m, Differentiable ℝ (iteratedDeriv j h))
    (hroots : ∀ i : Fin (m + 2), h (y i) = 0) :
    ∃ ξ ∈ Set.Ioo (y 0) (y (Fin.last (m + 1))), iteratedDeriv (m + 1) h ξ = 0 := by
  induction m generalizing h with
  | zero =>
    have hdiff : Differentiable ℝ h := by simpa using hh 0 le_rfl
    have h01 : (0 : Fin 2) < Fin.last 1 := by decide
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h (hy h01)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [hroots (Fin.last 1), hroots 0, sub_self, zero_div] at hslope
    exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hslope⟩
  | succ n ih =>
    have hdiff0 : Differentiable ℝ h := by simpa using hh 0 (Nat.zero_le _)
    have hstep : ∀ i : Fin (n + 2),
        ∃ c ∈ Set.Ioo (y i.castSucc) (y i.succ), deriv h c = 0 := fun i ↦ by
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h (hy Fin.castSucc_lt_succ)
        hdiff0.continuous.continuousOn hdiff0.differentiableOn
      rw [hroots i.succ, hroots i.castSucc, sub_self, zero_div] at hslope
      exact ⟨c, hc, hslope⟩
    choose y' hy' using hstep
    have hy'_mono : StrictMono y' := fun i j hij ↦
      ((hy' i).1.2.trans_le (hy.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hy' j).1.1
    have hh' : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j (deriv h)) := fun j hj ↦ by
      rw [← iteratedDeriv_succ']
      exact hh (j + 1) (Nat.add_le_add_right hj 1)
    obtain ⟨ξ, hξ, hξ_zero⟩ := ih hy'_mono hh' fun i ↦ (hy' i).2
    refine ⟨ξ, ⟨(hy' 0).1.1.trans hξ.1, ?_⟩, by rwa [iteratedDeriv_succ']⟩
    exact hξ.2.trans (by simpa only [Fin.succ_last] using (hy' (Fin.last (n + 1))).1.2)

/-- Exact divided-difference mean-value theorem for `primG g`: on any strictly increasing grid `t`
and for any `1 ≤ N`, `nonuniformDiff t N (fun m ↦ primG g (t m)) k` equals
`iteratedDeriv (N - 1) g ξ / N!` at some intermediate point `ξ ∈ [t k, t (k + N)]`. -/
theorem exists_iteratedDeriv_nonuniformDiff_primG {Ω : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {t : ℤ → ℝ} (ht : StrictMono t) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg : IsRealBandLimited Ω g) (k : ℤ) :
    ∃ ξ ∈ Set.Icc (t k) (t (k + (N : ℤ))),
      nonuniformDiff t N (fun m ↦ primG g (t m)) k =
        iteratedDeriv (N - 1) g ξ / (N.factorial : ℝ) := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, N = K + 1 := ⟨N - 1, by omega⟩
  let x : Fin (K + 2) → ℝ := fun i ↦ t (k + (i.val : ℤ))
  have hx_mono : StrictMono x := fun i j hij ↦
    ht (add_lt_add_right (Int.ofNat_lt.mpr hij) k)
  have hvs : Set.InjOn x (Finset.univ : Finset (Fin (K + 2))) := hx_mono.injective.injOn
  let L : Polynomial ℝ := Lagrange.interpolate Finset.univ x (primG g ∘ x)
  have hL_deg_lt : L.degree < ↑(Finset.univ : Finset (Fin (K + 2))).card :=
    Lagrange.degree_interpolate_lt _ hvs
  have hL_natDeg : L.natDegree ≤ K + 1 := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0]; simp
    · rw [Polynomial.degree_eq_natDegree hL0, Finset.card_univ, Fintype.card_fin,
        Nat.cast_lt] at hL_deg_lt
      exact Nat.le_of_lt_succ hL_deg_lt
  have hcongr : nonuniformDiff t (K + 1) (fun m ↦ primG g (t m)) k =
      nonuniformDiff t (K + 1) (fun m ↦ L.eval (t m)) k := by
    refine nonuniformDiff_congr_Icc t (K + 1) fun j hj ↦ ?_
    obtain ⟨d, hd⟩ := Int.le.dest hj.1
    have hd_lt : d < K + 2 := by have := hj.2; omega
    let idx : Fin (K + 2) := ⟨d, hd_lt⟩
    have hev := Lagrange.eval_interpolate_at_node (primG g ∘ x) hvs (Finset.mem_univ idx)
    simpa only [Function.comp_apply, x, idx, hd] using hev.symm
  have hcoeff : nonuniformDiff t (K + 1) (fun m ↦ primG g (t m)) k = L.coeff (K + 1) :=
    hcongr.trans (nonuniformDiff_polynomial_eval ht (K + 1) hL_natDeg k)
  have h_iter_C : Polynomial.derivative^[K + 1] L =
      Polynomial.C (((K + 1).factorial : ℝ) * L.coeff (K + 1)) := by
    have hsub : L.natDegree - (K + 1) = 0 := Nat.sub_eq_zero_of_le hL_natDeg
    have hdeg : (Polynomial.derivative^[K + 1] L).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative L (K + 1)).trans hsub.le)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  let h : ℝ → ℝ := fun s ↦ primG g s - L.eval s
  have hG_cd : ContDiff ℝ (K + 1) (primG g) := contDiff_primG hg_cont hg (K + 1)
  have hL_cd : ContDiff ℝ (K + 1) (fun s : ℝ ↦ L.eval s) :=
    contDiff_polynomial_eval_aux L (K + 1)
  have hh_diff : ∀ j ≤ K, Differentiable ℝ (iteratedDeriv j h) := fun j hj ↦
    (hG_cd.sub hL_cd).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_of_le hj)
  have hh_roots : ∀ i : Fin (K + 2), h (x i) = 0 := fun i ↦ by
    dsimp only [h, L]
    rw [Lagrange.eval_interpolate_at_node (primG g ∘ x) hvs (Finset.mem_univ i),
      Function.comp_apply, sub_self]
  obtain ⟨ξ, hξ, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_rolle hx_mono hh_diff hh_roots
  have hx0 : x 0 = t k := by simp [x]
  have hxL : x (Fin.last (K + 1)) = t (k + ((K + 1 : ℕ) : ℤ)) := by simp [x]
  rw [hx0, hxL] at hξ
  refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
  have hsub_deriv : iteratedDeriv (K + 1) h ξ =
      iteratedDeriv (K + 1) (primG g) ξ - iteratedDeriv (K + 1) (fun s : ℝ ↦ L.eval s) ξ :=
    iteratedDeriv_fun_sub hG_cd.contDiffAt hL_cd.contDiffAt
  rw [hsub_deriv, congrFun (iteratedDeriv_succ_primG hg_cont K) ξ,
    congrFun (iteratedDeriv_polynomial_eval_eq L (K + 1)) ξ, h_iter_C, Polynomial.eval_C,
    sub_eq_zero] at hξ_zero
  have hfac_ne : ((K + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (K + 1))
  rw [hcoeff, Nat.add_sub_cancel]
  exact (eq_div_iff hfac_ne).mpr (by linarith)

/-- Grid-ratio-free divided-difference bound `|𝒟^N G(t_k)| ≤ Ω ^ (N - 1) * supNorm g / N!` valid
for any strictly increasing grid `t` without bounded aspect ratio. -/
theorem nonuniformDiff_primG_abs_le_sharp {Ω : ℝ} (hΩ : 0 ≤ Ω) {N : ℕ} (hN : 1 ≤ N)
    {t : ℤ → ℝ} (ht : StrictMono t) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg : IsRealBandLimited Ω g) (k : ℤ) :
    |nonuniformDiff t N (fun m ↦ primG g (t m)) k| ≤
      Ω ^ (N - 1) * supNorm g / (N.factorial : ℝ) := by
  obtain ⟨ξ, _, hξ⟩ := exists_iteratedDeriv_nonuniformDiff_primG hN ht hg_cont hg k
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rw [hξ, abs_div, abs_of_pos hfac_pos]
  exact div_le_div_of_nonneg_right
    (abs_iteratedDeriv_le_pow_mul_supNorm hΩ hg_cont hg (N - 1) ξ) hfac_pos.le

/-! ### Section 3: Fold-Residual Response under Nonuniform Finite Differences -/

/-- When `t` is strictly increasing and `τ₁ ∈ [t K₁, t (K₁ + 1)]`, the normalized relative fold
position `p = (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)` lies in `[0, 1]`. -/
theorem foldWeight_mem_Icc {t : ℤ → ℝ} (ht : StrictMono t) {K₁ : ℤ} {τ₁ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) :
    (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁) ∈ Set.Icc 0 1 := by
  have hpos : 0 < t (K₁ + 1) - t K₁ := sub_pos.mpr (ht (by omega))
  exact ⟨div_nonneg (sub_nonneg.mpr hτ₁.2) hpos.le,
    (div_le_one hpos).mpr (by linarith [hτ₁.1])⟩

/-- First-order nonuniform difference of a single-fold integrated residual `primFoldResidual`
when `τ₁ ∈ [t K₁, t (K₁ + 1)]`. -/
theorem nonuniformDiff_one_primFoldResidual_singleton {t : ℤ → ℝ} (ht : StrictMono t)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) (s₁ lam h : ℝ) (k : ℤ) :
    nonuniformDiff t 1 (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k =
      s₁ * (2 * lam - h) *
        (if k = K₁ then (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)
         else if K₁ + 1 ≤ k then 1 else 0) := by
  have hfun : (fun m : ℤ ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) =
      fun m : ℤ ↦ (s₁ * (2 * lam - h)) * max (t m - τ₁) 0 := by
    ext m
    rw [primFoldResidual_cons, primFoldResidual_nil, add_zero, two_mul_lambdaH,
      indicator_Ici_sub_eq_max]
    ring
  rw [hfun, nonuniformDiff_smul, nonuniformDiff_one]
  congr 1
  have hden_ne : t (k + 1) - t k ≠ 0 := sub_ne_zero.mpr (ht (by omega)).ne'
  rcases eq_or_ne k K₁ with rfl | hk_eq
  · have h1 : max (t (k + 1) - τ₁) 0 = t (k + 1) - τ₁ :=
      max_eq_left (sub_nonneg.mpr hτ₁.2)
    have h0 : max (t k - τ₁) 0 = 0 := max_eq_right (sub_nonpos.mpr hτ₁.1)
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, h1, h0, sub_zero]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk_eq]
    by_cases hk_ge : K₁ + 1 ≤ k
    · have h1 : max (t (k + 1) - τ₁) 0 = t (k + 1) - τ₁ := by
        have hle : t (K₁ + 1) ≤ t (k + 1) := ht.monotone (by omega)
        exact max_eq_left (by linarith [hτ₁.2])
      have h0 : max (t k - τ₁) 0 = t k - τ₁ := by
        have hle : t (K₁ + 1) ≤ t k := ht.monotone hk_ge
        exact max_eq_left (by linarith [hτ₁.2])
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hk_ge hc, h1, h0]
      field_simp [hden_ne]
      ring
    · have hk_lt : k + 1 ≤ K₁ := by omega
      have h1 : max (t (k + 1) - τ₁) 0 = 0 := by
        have hle : t (k + 1) ≤ t K₁ := ht.monotone hk_lt
        exact max_eq_right (by linarith [hτ₁.1])
      have h0 : max (t k - τ₁) 0 = 0 := by
        have hle : t k ≤ t K₁ := ht.monotone (by omega)
        exact max_eq_right (by linarith [hτ₁.1])
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk_ge, h1, h0, sub_self, zero_div]

/-- Exact convex-combination decomposition of `𝒟^N E_g(t_k)` for a single fold
`τ₁ ∈ [t K₁, t (K₁ + 1)]` and any difference order `2 ≤ N` via `muKernel` and `betaKernel`. -/
theorem nonuniformDiff_primFoldResidual_singleton {t : ℤ → ℝ} (ht : StrictMono t)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) (s₁ lam h : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k =
      s₁ * (2 * lam - h) *
        (muKernel t K₁ N k * ((t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)) +
          betaKernel t K₁ N k * (1 - (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m generalizing k with
  | zero =>
    change nonuniformDiff t (1 + 1) _ k = _
    rw [nonuniformDiff_succ,
      nonuniformDiff_one_primFoldResidual_singleton ht hτ₁ s₁ lam h (k + 1),
      nonuniformDiff_one_primFoldResidual_singleton ht hτ₁ s₁ lam h k,
      muKernel_two, betaKernel_two]
    set p : ℝ := (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)
    have hidx : (k + ((1 + 1 : ℕ) : ℤ)) = k + 2 := by omega
    rw [hidx]
    by_cases hk1 : k = K₁ - 1
    · have hkp1 : k + 1 = K₁ := by omega
      have hkne : k ≠ K₁ := by omega
      have hnot_ge : ¬ K₁ + 1 ≤ k := by omega
      rw [hkp1, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hkne,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot_ge,
        ite_eq_left_iff.mpr fun hc ↦ absurd hk1 hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hkne]
      ring
    · by_cases hk0 : k = K₁
      · have hne1 : k + 1 ≠ K₁ := by omega
        have hge : K₁ + 1 ≤ k + 1 := by omega
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne1,
          ite_eq_left_iff.mpr fun hc ↦ absurd hge hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hk0 hc,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hk1,
          ite_eq_left_iff.mpr fun hc ↦ absurd hk0 hc]
        ring
      · have hne_kp1 : k + 1 ≠ K₁ := by omega
        simp only [hk1, hk0, hne_kp1, ↓reduceIte, zero_mul, add_zero, mul_zero]
        by_cases hge : K₁ + 1 ≤ k
        · have hge1 : K₁ + 1 ≤ k + 1 := by omega
          simp [hge, hge1]
        · have hnot_ge1 : ¬ K₁ + 1 ≤ k + 1 := by omega
          simp [hge, hnot_ge1]
  | succ n ih =>
    have hn2 : 2 ≤ n + 2 := by omega
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, nonuniformDiff_succ, ih (k + 1), ih k,
      muKernel_succ t K₁ hn2 k, betaKernel_succ t K₁ hn2 k]
    ring

/-- Normalized single-fold response identity dividing `𝒟^N E_g(t_k)` by `s₁ * (2 * lam - h)` for
`s₁ ≠ 0`, `2 * lam - h ≠ 0`, and `2 ≤ N`. -/
theorem prop2_Eg_mu_beta {t : ℤ → ℝ} (ht : StrictMono t) {K₁ : ℤ} {τ₁ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) {s₁ lam h : ℝ} (hs₁ : s₁ ≠ 0)
    (hlam : 2 * lam - h ≠ 0) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k /
        (s₁ * (2 * lam - h)) =
      muKernel t K₁ N k * ((t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)) +
        betaKernel t K₁ N k * (1 - (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)) := by
  rw [nonuniformDiff_primFoldResidual_singleton ht hτ₁ s₁ lam h hN k,
    mul_div_cancel_left₀ _ (mul_ne_zero hs₁ hlam)]

/-- Multi-fold superposition identity: `nonuniformDiff` of `primFoldResidual lam h folds` equals
the sum of single-fold responses over `q ∈ folds`. -/
theorem nonuniformDiff_primFoldResidual_eq_sum (t : ℤ → ℝ) (N : ℕ) (lam h : ℝ)
    (folds : List (ℝ × ℝ)) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k =
      (folds.map fun q ↦
        nonuniformDiff t N (fun m ↦ primFoldResidual lam h [q] (t m)) k).sum := by
  induction folds with
  | nil =>
    have h0 : (fun m : ℤ ↦ primFoldResidual lam h [] (t m)) = fun _ ↦ 0 :=
      funext fun m ↦ primFoldResidual_nil lam h (t m)
    rw [h0, nonuniformDiff_zero_fun, List.map_nil, List.sum_nil]
  | cons q fs ih =>
    have hsplit : (fun m : ℤ ↦ primFoldResidual lam h (q :: fs) (t m)) =
        fun m : ℤ ↦ primFoldResidual lam h [q] (t m) + primFoldResidual lam h fs (t m) :=
      funext fun m ↦ primFoldResidual_append lam h [q] fs (t m)
    rw [hsplit, nonuniformDiff_add, ih, List.map_cons, List.sum_cons]

/-! ### Section 4: Kernel Supports, Alternating Signs, Edge Bounds, and Threshold Bounds -/

private lemma neg_one_zpow_sub_one (m : ℤ) : (-1 : ℝ) ^ (m - 1) = -((-1 : ℝ) ^ m) := by
  rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, div_neg, div_one]

/-- Complete support and sign-alternation characterization of `muKernel t l N` for `StrictMono t`
and `2 ≤ N`: inside `[l - N + 1, l - 1]`, `(-1) ^ (k - (l - N + 1)) * muKernel t l N k` is
strictly positive; outside `[l - N + 1, l - 1]`, `muKernel t l N k = 0`. -/
theorem muKernel_sign_char {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N)
    (k : ℤ) :
    (k ∈ Set.Icc (l - (N : ℤ) + 1) (l - 1) →
        0 < (-1 : ℝ) ^ (k - (l - (N : ℤ) + 1)) * muKernel t l N k) ∧
      (k ∉ Set.Icc (l - (N : ℤ) + 1) (l - 1) → muKernel t l N k = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m generalizing k with
  | zero =>
    rw [muKernel_two]
    constructor
    · intro hk
      have hkeq : k = l - 1 := by simp only [Set.mem_Icc] at hk; omega
      subst hkeq
      have hpos : 0 < t (l - 1 + 2) - t (l - 1) := sub_pos.mpr (ht (by omega))
      have hexp : l - 1 - (l - ((0 + 2 : ℕ) : ℤ) + 1) = 0 := by omega
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, hexp, zpow_zero, one_mul]
      exact one_div_pos.mpr hpos
    · intro hk
      have hkne : k ≠ l - 1 := by simp only [Set.mem_Icc] at hk; omega
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hkne
  | succ n ih =>
    have hn2 : 2 ≤ n + 2 := by omega
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, muKernel_succ t l hn2 k]
    have hden_pos : 0 < t (k + (((n + 2) + 1 : ℕ) : ℤ)) - t k := sub_pos.mpr (ht (by omega))
    constructor
    · intro hk
      simp only [Set.mem_Icc] at hk
      set e : ℤ := k - (l - (((n + 2) + 1 : ℕ) : ℤ) + 1)
      have he_kp1 : k + 1 - (l - ((n + 2 : ℕ) : ℤ) + 1) = e := by omega
      have he_k : k - (l - ((n + 2 : ℕ) : ℤ) + 1) = e - 1 := by omega
      have hrewrite :
          (-1 : ℝ) ^ e *
              ((muKernel t l (n + 2) (k + 1) - muKernel t l (n + 2) k) /
                (t (k + (((n + 2) + 1 : ℕ) : ℤ)) - t k)) =
            ((-1 : ℝ) ^ (k + 1 - (l - ((n + 2 : ℕ) : ℤ) + 1)) * muKernel t l (n + 2) (k + 1) +
              (-1 : ℝ) ^ (k - (l - ((n + 2 : ℕ) : ℤ) + 1)) * muKernel t l (n + 2) k) /
                (t (k + (((n + 2) + 1 : ℕ) : ℤ)) - t k) := by
        rw [he_kp1, he_k, neg_one_zpow_sub_one]
        ring
      rw [hrewrite]
      refine div_pos ?_ hden_pos
      by_cases hright : k = l - 1
      · have hnot1 : k + 1 ∉ Set.Icc (l - ((n + 2 : ℕ) : ℤ) + 1) (l - 1) := by
          simp only [Set.mem_Icc]; omega
        have hmem0 : k ∈ Set.Icc (l - ((n + 2 : ℕ) : ℤ) + 1) (l - 1) := by
          simp only [Set.mem_Icc]; omega
        rw [(ih (k + 1)).2 hnot1, mul_zero, zero_add]
        exact (ih k).1 hmem0
      · have hmem1 : k + 1 ∈ Set.Icc (l - ((n + 2 : ℕ) : ℤ) + 1) (l - 1) := by
          simp only [Set.mem_Icc]; omega
        have hp1 := (ih (k + 1)).1 hmem1
        by_cases hleft : k = l - (((n + 2) + 1 : ℕ) : ℤ) + 1
        · have hnot0 : k ∉ Set.Icc (l - ((n + 2 : ℕ) : ℤ) + 1) (l - 1) := by
            simp only [Set.mem_Icc]; omega
          rw [(ih k).2 hnot0, mul_zero, add_zero]
          exact hp1
        · have hmem0 : k ∈ Set.Icc (l - ((n + 2 : ℕ) : ℤ) + 1) (l - 1) := by
            simp only [Set.mem_Icc]; omega
          exact add_pos hp1 ((ih k).1 hmem0)
    · intro hk
      simp only [Set.mem_Icc] at hk
      have hnot1 : k + 1 ∉ Set.Icc (l - ((n + 2 : ℕ) : ℤ) + 1) (l - 1) := by
        simp only [Set.mem_Icc]; omega
      have hnot0 : k ∉ Set.Icc (l - ((n + 2 : ℕ) : ℤ) + 1) (l - 1) := by
        simp only [Set.mem_Icc]; omega
      rw [(ih (k + 1)).2 hnot1, (ih k).2 hnot0, sub_self, zero_div]

/-- Complete support and sign-alternation characterization of `betaKernel t l N` for
`StrictMono t` and `2 ≤ N`. -/
theorem betaKernel_sign_char {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N)
    (k : ℤ) :
    (k ∈ Set.Icc (l - (N : ℤ) + 2) l →
        0 < (-1 : ℝ) ^ (k - (l - (N : ℤ) + 2)) * betaKernel t l N k) ∧
      (k ∉ Set.Icc (l - (N : ℤ) + 2) l → betaKernel t l N k = 0) := by
  rw [betaKernel_eq_muKernel_add_one]
  obtain ⟨hpos, hzero⟩ := muKernel_sign_char ht (l + 1) hN k
  have hIcc : Set.Icc (l + 1 - (N : ℤ) + 1) (l + 1 - 1) = Set.Icc (l - (N : ℤ) + 2) l := by
    ext j; simp only [Set.mem_Icc]; omega
  have hexp : k - (l + 1 - (N : ℤ) + 1) = k - (l - (N : ℤ) + 2) := by omega
  rw [hIcc, hexp] at hpos
  rw [hIcc] at hzero
  exact ⟨hpos, hzero⟩

/-- Exact support `Function.support (muKernel t l N) = Set.Icc (l - N + 1) (l - 1)` for
`StrictMono t` and `2 ≤ N`. -/
theorem support_muKernel {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    Function.support (muKernel t l N) = Set.Icc (l - (N : ℤ) + 1) (l - 1) := by
  ext k
  obtain ⟨hpos, hzero⟩ := muKernel_sign_char ht l hN k
  simp only [Function.mem_support]
  exact ⟨fun hne ↦ by by_contra hnot; exact hne (hzero hnot),
    fun hmem h0 ↦ by have hp := hpos hmem; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp⟩

/-- Exact support `Function.support (betaKernel t l N) = Set.Icc (l - N + 2) l` for
`StrictMono t` and `2 ≤ N`. -/
theorem support_betaKernel {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    Function.support (betaKernel t l N) = Set.Icc (l - (N : ℤ) + 2) l := by
  ext k
  obtain ⟨hpos, hzero⟩ := betaKernel_sign_char ht l hN k
  simp only [Function.mem_support]
  exact ⟨fun hne ↦ by by_contra hnot; exact hne (hzero hnot),
    fun hmem h0 ↦ by have hp := hpos hmem; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp⟩

/-- Outside `[K₁ - N + 1, K₁]`, the `N`-th nonuniform finite difference (`2 ≤ N`) of a single-fold
integrated residual with `τ₁ ∈ [t K₁, t (K₁ + 1)]` vanishes identically. -/
theorem nonuniformDiff_primFoldResidual_singleton_eq_zero_of_notMem {t : ℤ → ℝ}
    (ht : StrictMono t) {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    (s₁ lam h : ℝ) {N : ℕ} (hN : 2 ≤ N) {k : ℤ} (hk : k ∉ Set.Icc (K₁ - (N : ℤ) + 1) K₁) :
    nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k = 0 := by
  rw [nonuniformDiff_primFoldResidual_singleton ht hτ₁ s₁ lam h hN k]
  have hnot_mu : k ∉ Set.Icc (K₁ - (N : ℤ) + 1) (K₁ - 1) := by
    rintro ⟨hm1, hm2⟩; exact hk ⟨hm1, by omega⟩
  have hnot_beta : k ∉ Set.Icc (K₁ - (N : ℤ) + 2) K₁ := by
    rintro ⟨hm1, hm2⟩; exact hk ⟨by omega, hm2⟩
  rw [(muKernel_sign_char ht K₁ hN k).2 hnot_mu, (betaKernel_sign_char ht K₁ hN k).2 hnot_beta]
  ring

/-- Stencil support inclusion `Function.support (𝒟^N E_g) ⊆ [K₁ - N + 1, K₁]` for a single fold
`τ₁ ∈ [t K₁, t (K₁ + 1)]` and `2 ≤ N`. -/
theorem supp_nonuniformDiff_primFoldResidual_singleton {t : ℤ → ℝ} (ht : StrictMono t)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) (s₁ lam h : ℝ)
    {N : ℕ} (hN : 2 ≤ N) :
    Function.support (nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m))) ⊆
      Set.Icc (K₁ - (N : ℤ) + 1) K₁ := by
  intro k hk
  by_contra hnot
  exact hk (nonuniformDiff_primFoldResidual_singleton_eq_zero_of_notMem ht hτ₁ s₁ lam h hN hnot)

/-- At its left support endpoint `l - N + 1`, `muKernel t l N` is strictly positive (`2 ≤ N`). -/
theorem muKernel_left_pos {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    0 < muKernel t l N (l - (N : ℤ) + 1) := by
  have hm : l - (N : ℤ) + 1 ∈ Set.Icc (l - (N : ℤ) + 1) (l - 1) := ⟨le_rfl, by omega⟩
  have hp := (muKernel_sign_char ht l hN (l - (N : ℤ) + 1)).1 hm
  rwa [sub_self, zpow_zero, one_mul] at hp

/-- At its left support endpoint `l - N + 2`, `betaKernel t l N` is strictly positive
(`2 ≤ N`). -/
theorem betaKernel_left_pos {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    0 < betaKernel t l N (l - (N : ℤ) + 2) := by
  have hm : l - (N : ℤ) + 2 ∈ Set.Icc (l - (N : ℤ) + 2) l := ⟨le_rfl, by omega⟩
  have hp := (betaKernel_sign_char ht l hN (l - (N : ℤ) + 2)).1 hm
  rwa [sub_self, zpow_zero, one_mul] at hp

/-- At the second stencil index `l - N + 2`, `muKernel t l N` is nonpositive (`2 ≤ N`). -/
theorem muKernel_second_nonpos {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    muKernel t l N (l - (N : ℤ) + 2) ≤ 0 := by
  by_cases hN2 : N = 2
  · subst hN2
    have hnot : l - ((2 : ℕ) : ℤ) + 2 ∉ Set.Icc (l - ((2 : ℕ) : ℤ) + 1) (l - 1) := by
      simp only [Set.mem_Icc]; omega
    rw [(muKernel_sign_char ht l le_rfl _).2 hnot]
  · have hm : l - (N : ℤ) + 2 ∈ Set.Icc (l - (N : ℤ) + 1) (l - 1) := ⟨by omega, by omega⟩
    have hp := (muKernel_sign_char ht l hN (l - (N : ℤ) + 2)).1 hm
    have hexp : l - (N : ℤ) + 2 - (l - (N : ℤ) + 1) = 1 := by omega
    rw [hexp, zpow_one] at hp
    linarith

private lemma realSign_eq_neg_one_zpow_of_pos {x : ℝ} (m : ℤ) (h : 0 < (-1 : ℝ) ^ m * x) :
    realSign x = (-1 : ℝ) ^ m := by
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
  have hsign_pow : realSign ((-1 : ℝ) ^ m) = (-1 : ℝ) ^ m := by
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hev : (-1 : ℝ) ^ (r + r) = 1 := by
        rw [← two_mul, zpow_mul]; norm_num
      rw [hev, realSign_of_pos zero_lt_one]
    · have hod : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
      rw [hod, realSign_of_neg (by norm_num)]
  have hmul := realSign_mul ((-1 : ℝ) ^ m) x
  rw [realSign_of_pos h, hsign_pow] at hmul
  calc realSign x
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * realSign x := by rw [hsq, one_mul]
    _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * realSign x) := by ring
    _ = (-1 : ℝ) ^ m := by rw [← hmul, mul_one]

/-- At its right support endpoint `l - 1`, `realSign (muKernel t l N (l - 1)) = (-1) ^ N`
(`StrictMono t`, `2 ≤ N`). -/
theorem muKernel_right_sign {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    realSign (muKernel t l N (l - 1)) = (-1 : ℝ) ^ N := by
  have hm : l - 1 ∈ Set.Icc (l - (N : ℤ) + 1) (l - 1) := ⟨by omega, le_rfl⟩
  have hp := (muKernel_sign_char ht l hN (l - 1)).1 hm
  rw [realSign_eq_neg_one_zpow_of_pos _ hp]
  have hexp : l - 1 - (l - (N : ℤ) + 1) = (N : ℤ) - 2 := by omega
  rw [hexp, zpow_sub₀ (by norm_num), zpow_natCast]
  norm_num

/-- At its right support endpoint `l`, `realSign (betaKernel t l N l) = (-1) ^ N`
(`StrictMono t`, `2 ≤ N`). -/
theorem betaKernel_right_sign {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    realSign (betaKernel t l N l) = (-1 : ℝ) ^ N := by
  rw [betaKernel_eq_muKernel_add_one]
  simpa only [add_sub_cancel_right] using muKernel_right_sign ht (l + 1) hN

/-- Adjacent samples of `muKernel t l N` never share the same strict sign (`2 ≤ N`). -/
theorem realSign_muKernel_mul_succ_nonpos {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    realSign (muKernel t l N k) * realSign (muKernel t l N (k + 1)) ≤ 0 := by
  rw [← realSign_mul]
  by_cases hk0 : k ∈ Set.Icc (l - (N : ℤ) + 1) (l - 1)
  · by_cases hk1 : k + 1 ∈ Set.Icc (l - (N : ℤ) + 1) (l - 1)
    · have hp0 := (muKernel_sign_char ht l hN k).1 hk0
      have hp1 := (muKernel_sign_char ht l hN (k + 1)).1 hk1
      have hprod := mul_pos hp0 hp1
      set m : ℤ := k - (l - (N : ℤ) + 1)
      have hm1 : k + 1 - (l - (N : ℤ) + 1) = m + 1 := by omega
      have hneg1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
          show m + (m + 1) = 2 * m + 1 by omega, zpow_add₀ (by norm_num), zpow_mul]
        norm_num
      have heq : ((-1 : ℝ) ^ m * muKernel t l N k) *
          ((-1 : ℝ) ^ (k + 1 - (l - (N : ℤ) + 1)) * muKernel t l N (k + 1)) =
          -(muKernel t l N k * muKernel t l N (k + 1)) := by
        rw [hm1]
        calc ((-1 : ℝ) ^ m * muKernel t l N k) * ((-1 : ℝ) ^ (m + 1) * muKernel t l N (k + 1))
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) *
                (muKernel t l N k * muKernel t l N (k + 1)) := by ring
          _ = -(muKernel t l N k * muKernel t l N (k + 1)) := by rw [hneg1]; ring
      rw [heq] at hprod
      rw [realSign_of_neg (neg_pos.mp hprod)]
      norm_num
    · rw [(muKernel_sign_char ht l hN (k + 1)).2 hk1, mul_zero, realSign_zero]
  · rw [(muKernel_sign_char ht l hN k).2 hk0, zero_mul, realSign_zero]

/-- Adjacent samples of `betaKernel t l N` never share the same strict sign (`2 ≤ N`). -/
theorem realSign_betaKernel_mul_succ_nonpos {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    realSign (betaKernel t l N k) * realSign (betaKernel t l N (k + 1)) ≤ 0 := by
  rw [betaKernel_eq_muKernel_add_one, betaKernel_eq_muKernel_add_one]
  exact realSign_muKernel_mul_succ_nonpos ht (l + 1) hN k

/-- Pointwise opposite-sign product `muKernel t l N k * betaKernel t l N k ≤ 0` (`2 ≤ N`). -/
theorem muKernel_mul_betaKernel_nonpos {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    muKernel t l N k * betaKernel t l N k ≤ 0 := by
  by_cases hmu : k ∈ Set.Icc (l - (N : ℤ) + 1) (l - 1)
  · by_cases hbeta : k ∈ Set.Icc (l - (N : ℤ) + 2) l
    · have hp_mu := (muKernel_sign_char ht l hN k).1 hmu
      have hp_beta := (betaKernel_sign_char ht l hN k).1 hbeta
      have hprod := mul_pos hp_mu hp_beta
      set m : ℤ := k - (l - (N : ℤ) + 1)
      have hm_b : k - (l - (N : ℤ) + 2) = m - 1 := by omega
      have hneg1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - 1) = -1 := by
        rw [neg_one_zpow_sub_one, mul_neg]
        have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
        rw [hsq]
      have heq : ((-1 : ℝ) ^ m * muKernel t l N k) *
          ((-1 : ℝ) ^ (k - (l - (N : ℤ) + 2)) * betaKernel t l N k) =
          -(muKernel t l N k * betaKernel t l N k) := by
        rw [hm_b]
        calc ((-1 : ℝ) ^ m * muKernel t l N k) * ((-1 : ℝ) ^ (m - 1) * betaKernel t l N k)
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - 1)) * (muKernel t l N k * betaKernel t l N k) := by
                ring
          _ = -(muKernel t l N k * betaKernel t l N k) := by rw [hneg1]; ring
      rw [heq] at hprod
      linarith
    · rw [(betaKernel_sign_char ht l hN k).2 hbeta, mul_zero]
  · rw [(muKernel_sign_char ht l hN k).2 hmu, zero_mul]

/-- At every index `k : ℤ`, `muKernel t l N k` and `betaKernel t l N k` never share the same
strict sign (`2 ≤ N`). -/
theorem realSign_muKernel_mul_betaKernel_nonpos {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    realSign (muKernel t l N k) * realSign (betaKernel t l N k) ≤ 0 := by
  rw [← realSign_mul]
  rcases lt_or_eq_of_le (muKernel_mul_betaKernel_nonpos ht l hN k) with hlt | heq
  · rw [realSign_of_neg hlt]; norm_num
  · rw [heq, realSign_zero]

/-- Because `muKernel t l N k` and `betaKernel t l N k` have opposite signs, the magnitude of
`muKernel t l N k * p + betaKernel t l N k * (1 - p)` equals
`|(|muKernel t l N k| * p - |betaKernel t l N k| * (1 - p))|` for every `p : ℝ`. -/
theorem abs_muKernel_mul_add_betaKernel_mul {t : ℤ → ℝ} (ht : StrictMono t) (l : ℤ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (p : ℝ) :
    |muKernel t l N k * p + betaKernel t l N k * (1 - p)| =
      |(|muKernel t l N k| * p - |betaKernel t l N k| * (1 - p))| := by
  rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  have hprod_np := muKernel_mul_betaKernel_nonpos ht l hN k
  have habs : |muKernel t l N k| * |betaKernel t l N k| =
      -(muKernel t l N k * betaKernel t l N k) := by
    rw [← abs_mul, abs_of_nonpos hprod_np]
  calc (muKernel t l N k * p + betaKernel t l N k * (1 - p)) ^ 2
      = (muKernel t l N k) ^ 2 * p ^ 2 + (betaKernel t l N k) ^ 2 * (1 - p) ^ 2 +
          2 * (muKernel t l N k * betaKernel t l N k) * (p * (1 - p)) := by ring
    _ = |muKernel t l N k| ^ 2 * p ^ 2 + |betaKernel t l N k| ^ 2 * (1 - p) ^ 2 -
          2 * (|muKernel t l N k| * |betaKernel t l N k|) * (p * (1 - p)) := by
        rw [sq_abs, sq_abs, habs]; ring
    _ = (|muKernel t l N k| * p - |betaKernel t l N k| * (1 - p)) ^ 2 := by ring

private lemma inv_factorial_pow_step {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) :
    (1 / ((N.factorial : ℝ) * T ^ (N - 1))) / (((N + 1 : ℕ) : ℝ) * T) =
      1 / (((N + 1).factorial : ℝ) * T ^ ((N + 1) - 1)) := by
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hexp : (N + 1) - 1 = (N - 1) + 1 := by omega
  rw [hexp, Nat.factorial_succ N, Nat.cast_mul, pow_succ]
  field_simp [hfac, hT.ne']

private lemma abs_muKernel_left_bounds {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    1 / ((N.factorial : ℝ) * Tmax ^ (N - 1)) ≤ |muKernel t l N (l - (N : ℤ) + 1)| ∧
      |muKernel t l N (l - (N : ℤ) + 1)| ≤ 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
  obtain ⟨hTmin, hTmin_le, _⟩ := isSeparatedSamplingGrid_iff.mp ht
  have hTmax : 0 < Tmax := hTmin.trans_le hTmin_le
  induction N, hN using Nat.le_induction with
  | base =>
    have hidx1 : l - ((2 : ℕ) : ℤ) + 1 = l - 1 := by omega
    obtain ⟨hl_gap, hu_gap⟩ := grid_sub_nat_bounds ht (l - 1) 2
    simp only [Nat.cast_ofNat] at hl_gap hu_gap
    have hgap_pos : 0 < t (l - 1 + 2) - t (l - 1) := lt_of_lt_of_le (by positivity) hl_gap
    rw [hidx1, muKernel_two, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      abs_of_pos (one_div_pos.mpr hgap_pos)]
    norm_num only [Nat.reduceSub, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    exact ⟨one_div_le_one_div_of_le hgap_pos hu_gap,
      one_div_le_one_div_of_le (by positivity) hl_gap⟩
  | succ N hN ih =>
    set k : ℤ := l - ((N + 1 : ℕ) : ℤ) + 1
    have hk_p1 : k + 1 = l - (N : ℤ) + 1 := by omega
    have hnot : k ∉ Set.Icc (l - (N : ℤ) + 1) (l - 1) := by simp only [Set.mem_Icc]; omega
    obtain ⟨hl_gap, hu_gap⟩ := grid_sub_nat_bounds ht k (N + 1)
    have hgap_pos : 0 < t (k + ((N + 1 : ℕ) : ℤ)) - t k :=
      lt_of_lt_of_le (by positivity) hl_gap
    rw [muKernel_succ t l hN k, (muKernel_sign_char ht.strictMono l hN k).2 hnot, sub_zero,
      hk_p1, abs_div, abs_of_pos hgap_pos]
    constructor
    · rw [← inv_factorial_pow_step hTmax hN]
      exact (div_le_div_of_nonneg_left (by positivity) hgap_pos hu_gap).trans
        (div_le_div_of_nonneg_right ih.1 (by positivity))
    · rw [← inv_factorial_pow_step hTmin hN]
      exact (div_le_div_of_nonneg_right ih.2 hgap_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hl_gap)

private lemma abs_muKernel_right_bounds {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    1 / ((N.factorial : ℝ) * Tmax ^ (N - 1)) ≤ |muKernel t l N (l - 1)| ∧
      |muKernel t l N (l - 1)| ≤ 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
  obtain ⟨hTmin, hTmin_le, _⟩ := isSeparatedSamplingGrid_iff.mp ht
  have hTmax : 0 < Tmax := hTmin.trans_le hTmin_le
  induction N, hN using Nat.le_induction with
  | base =>
    have h := abs_muKernel_left_bounds ht l (N := 2) le_rfl
    have hidx : l - ((2 : ℕ) : ℤ) + 1 = l - 1 := by omega
    rwa [hidx] at h
  | succ N hN ih =>
    have hnot : l - 1 + 1 ∉ Set.Icc (l - (N : ℤ) + 1) (l - 1) := by
      simp only [Set.mem_Icc]; omega
    obtain ⟨hl_gap, hu_gap⟩ := grid_sub_nat_bounds ht (l - 1) (N + 1)
    have hgap_pos : 0 < t (l - 1 + ((N + 1 : ℕ) : ℤ)) - t (l - 1) :=
      lt_of_lt_of_le (by positivity) hl_gap
    rw [muKernel_succ t l hN (l - 1), (muKernel_sign_char ht.strictMono l hN (l - 1 + 1)).2 hnot,
      zero_sub, abs_div, abs_neg, abs_of_pos hgap_pos]
    constructor
    · rw [← inv_factorial_pow_step hTmax hN]
      exact (div_le_div_of_nonneg_left (by positivity) hgap_pos hu_gap).trans
        (div_le_div_of_nonneg_right ih.1 (by positivity))
    · rw [← inv_factorial_pow_step hTmin hN]
      exact (div_le_div_of_nonneg_right ih.2 hgap_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hl_gap)

/-- Two-sided edge magnitude bounds for `muKernel t l N` at `k = l - N + 1` and `k = l - 1`
on a `(Tmin, Tmax)`-separated sampling grid (`2 ≤ N`). -/
theorem abs_muKernel_edge_bounds {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) {k : ℤ}
    (hk : k = l - (N : ℤ) + 1 ∨ k = l - 1) :
    1 / ((N.factorial : ℝ) * Tmax ^ (N - 1)) ≤ |muKernel t l N k| ∧
      |muKernel t l N k| ≤ 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
  rcases hk with rfl | rfl
  · exact abs_muKernel_left_bounds ht l hN
  · exact abs_muKernel_right_bounds ht l hN

/-- Two-sided edge magnitude bounds for `betaKernel t l N` at `k = l - N + 2` and `k = l`
on a `(Tmin, Tmax)`-separated sampling grid (`2 ≤ N`). -/
theorem abs_betaKernel_edge_bounds {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) {k : ℤ}
    (hk : k = l - (N : ℤ) + 2 ∨ k = l) :
    1 / ((N.factorial : ℝ) * Tmax ^ (N - 1)) ≤ |betaKernel t l N k| ∧
      |betaKernel t l N k| ≤ 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
  rw [betaKernel_eq_muKernel_add_one]
  refine abs_muKernel_edge_bounds ht (l + 1) hN ?_
  rcases hk with rfl | rfl
  · left; omega
  · right; omega

private lemma mid_factorial_pow_step {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) :
    (((N : ℝ) - 1) / ((N.factorial : ℝ) * T ^ (N - 1))) / (((N + 1 : ℕ) : ℝ) * T) =
      (((N + 1 : ℕ) : ℝ) - 2) / (((N + 1).factorial : ℝ) * T ^ ((N + 1) - 1)) := by
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hexp : (N + 1) - 1 = (N - 1) + 1 := by omega
  rw [hexp, Nat.factorial_succ N, Nat.cast_mul, pow_succ]
  push_cast
  field_simp [hfac, hT.ne']
  ring

/-- Upper bound `|muKernel t l N (l - N + 2)| ≤ (N - 2) / (N! * Tmin ^ (N - 1))` at the second
stencil index on a `(Tmin, Tmax)`-separated sampling grid (`2 ≤ N`). -/
theorem abs_muKernel_second_le {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    |muKernel t l N (l - (N : ℤ) + 2)| ≤
      ((N : ℝ) - 2) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
  have hTmin : 0 < Tmin := (isSeparatedSamplingGrid_iff.mp ht).1
  induction N, hN using Nat.le_induction with
  | base =>
    have hnot : l - ((2 : ℕ) : ℤ) + 2 ∉ Set.Icc (l - ((2 : ℕ) : ℤ) + 1) (l - 1) := by
      simp only [Set.mem_Icc]; omega
    rw [(muKernel_sign_char ht.strictMono l le_rfl _).2 hnot]
    norm_num
  | succ N hN ih =>
    set k : ℤ := l - ((N + 1 : ℕ) : ℤ) + 2
    have hk_eq : k = l - (N : ℤ) + 1 := by omega
    have hk_p1 : k + 1 = l - (N : ℤ) + 2 := by omega
    obtain ⟨hl_gap, _⟩ := grid_sub_nat_bounds ht k (N + 1)
    have hgap_pos : 0 < t (k + ((N + 1 : ℕ) : ℤ)) - t k :=
      lt_of_lt_of_le (by positivity) hl_gap
    have hedge := (abs_muKernel_edge_bounds ht l hN (Or.inl rfl)).2
    rw [muKernel_succ t l hN k, abs_div, abs_of_pos hgap_pos]
    have hnum_le : |muKernel t l N (k + 1) - muKernel t l N k| ≤
        ((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
      have htri := abs_sub (muKernel t l N (k + 1)) (muKernel t l N k)
      rw [hk_p1, hk_eq] at htri ⊢
      calc |muKernel t l N (l - (N : ℤ) + 2) - muKernel t l N (l - (N : ℤ) + 1)|
          ≤ ((N : ℝ) - 2) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) +
              1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by linarith [htri, ih, hedge]
        _ = ((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by ring
    have hnum_nn : 0 ≤ ((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
      refine div_nonneg ?_ (by positivity)
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    calc |muKernel t l N (k + 1) - muKernel t l N k| / (t (k + ((N + 1 : ℕ) : ℤ)) - t k)
        ≤ (((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1))) / (((N + 1 : ℕ) : ℝ) * Tmin) :=
          (div_le_div_of_nonneg_right hnum_le hgap_pos.le).trans
            (div_le_div_of_nonneg_left hnum_nn (by positivity) hl_gap)
      _ = (((N + 1 : ℕ) : ℝ) - 2) / (((N + 1).factorial : ℝ) * Tmin ^ ((N + 1) - 1)) :=
          mid_factorial_pow_step hTmin hN

/-- Upper bound `|betaKernel t l N (l - 1)| ≤ (N - 2) / (N! * Tmin ^ (N - 1))` at the penultimate
stencil index on a `(Tmin, Tmax)`-separated sampling grid (`2 ≤ N`). -/
theorem abs_betaKernel_penult_le {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    |betaKernel t l N (l - 1)| ≤ ((N : ℝ) - 2) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
  have hTmin : 0 < Tmin := (isSeparatedSamplingGrid_iff.mp ht).1
  induction N, hN using Nat.le_induction with
  | base =>
    have hnot : l - 1 ∉ Set.Icc (l - ((2 : ℕ) : ℤ) + 2) l := by
      simp only [Set.mem_Icc]; omega
    rw [(betaKernel_sign_char ht.strictMono l le_rfl _).2 hnot]
    norm_num
  | succ N hN ih =>
    obtain ⟨hl_gap, _⟩ := grid_sub_nat_bounds ht (l - 1) (N + 1)
    have hgap_pos : 0 < t (l - 1 + ((N + 1 : ℕ) : ℤ)) - t (l - 1) :=
      lt_of_lt_of_le (by positivity) hl_gap
    have hedge := (abs_betaKernel_edge_bounds ht l hN (Or.inr rfl)).2
    rw [betaKernel_succ t l hN (l - 1), abs_div, abs_of_pos hgap_pos]
    have hkp1 : l - 1 + 1 = l := by omega
    have hnum_le : |betaKernel t l N (l - 1 + 1) - betaKernel t l N (l - 1)| ≤
        ((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
      have htri := abs_sub (betaKernel t l N (l - 1 + 1)) (betaKernel t l N (l - 1))
      rw [hkp1] at htri ⊢
      calc |betaKernel t l N l - betaKernel t l N (l - 1)|
          ≤ 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)) +
              ((N : ℝ) - 2) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
                linarith [htri, ih, hedge]
        _ = ((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by ring
    have hnum_nn : 0 ≤ ((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) := by
      refine div_nonneg ?_ (by positivity)
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    calc |betaKernel t l N (l - 1 + 1) - betaKernel t l N (l - 1)| /
            (t (l - 1 + ((N + 1 : ℕ) : ℤ)) - t (l - 1))
        ≤ (((N : ℝ) - 1) / ((N.factorial : ℝ) * Tmin ^ (N - 1))) / (((N + 1 : ℕ) : ℝ) * Tmin) :=
          (div_le_div_of_nonneg_right hnum_le hgap_pos.le).trans
            (div_le_div_of_nonneg_left hnum_nn (by positivity) hl_gap)
      _ = (((N + 1 : ℕ) : ℝ) - 2) / (((N + 1).factorial : ℝ) * Tmin ^ ((N + 1) - 1)) :=
          mid_factorial_pow_step hTmin hN

/-- Left envelope coefficient `phi0 t N l` is strictly positive for `StrictMono t` and `2 ≤ N`. -/
theorem phi0_pos {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    0 < phi0 t N l := by
  rw [phi0_def]
  have h1 : 0 < |muKernel t l N (l - (N : ℤ) + 1)| := abs_pos.mpr (muKernel_left_pos ht l hN).ne'
  have h2 : 0 < |betaKernel t l N (l - (N : ℤ) + 2)| :=
    abs_pos.mpr (betaKernel_left_pos ht l hN).ne'
  have h3 : 0 ≤ |muKernel t l N (l - (N : ℤ) + 2)| := abs_nonneg _
  exact div_pos (mul_pos h1 h2) (by linarith)

/-- Right envelope coefficient `phi1 t N l` is strictly positive for `StrictMono t` and
`2 ≤ N`. -/
theorem phi1_pos {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    0 < phi1 t N l := by
  rw [phi1_def]
  have hm_mem : l - 1 ∈ Function.support (muKernel t l N) := by
    rw [support_muKernel ht l hN]; exact ⟨by omega, le_rfl⟩
  have hb_mem : l ∈ Function.support (betaKernel t l N) := by
    rw [support_betaKernel ht l hN]; exact ⟨by omega, le_rfl⟩
  have h1 : 0 < |muKernel t l N (l - 1)| := abs_pos.mpr hm_mem
  have h2 : 0 < |betaKernel t l N l| := abs_pos.mpr hb_mem
  have h3 : 0 ≤ |betaKernel t l N (l - 1)| := abs_nonneg _
  exact div_pos (mul_pos h1 h2) (by linarith)

/-- At second order `N = 2`, the left and right envelope coefficients `phi0 t 2 l` and
`phi1 t 2 l` coincide for every grid `t : ℤ → ℝ` and index `l : ℤ`. -/
theorem phi0_eq_phi1_two (t : ℤ → ℝ) (l : ℤ) : phi0 t 2 l = phi1 t 2 l := by
  rw [phi0_def, phi1_def]
  have hidx1 : l - ((2 : ℕ) : ℤ) + 1 = l - 1 := by omega
  have hidx2 : l - ((2 : ℕ) : ℤ) + 2 = l := by omega
  have hmu0 : muKernel t l 2 l = 0 := by
    rw [muKernel_two]; exact ite_eq_right_iff.mpr fun hc ↦ by omega
  have hbeta0 : betaKernel t l 2 (l - 1) = 0 := by
    rw [betaKernel_two]; exact ite_eq_right_iff.mpr fun hc ↦ by omega
  rw [hidx1, hidx2, hmu0, hbeta0]

private lemma envelope_ge_uniform_aux {Tmin Tmax a b c : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hTmin : 0 < Tmin) (hTmax : 0 < Tmax)
    (ha_lo : 1 / ((N.factorial : ℝ) * Tmax ^ (N - 1)) ≤ a)
    (ha_hi : a ≤ 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)))
    (hb_lo : 1 / ((N.factorial : ℝ) * Tmax ^ (N - 1)) ≤ b)
    (hb_hi : b ≤ 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1)))
    (hc_nn : 0 ≤ c)
    (hc_hi : c ≤ ((N : ℝ) - 2) / ((N.factorial : ℝ) * Tmin ^ (N - 1))) :
    Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2)) ≤
      a * b / (a + b + c) := by
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  let L : ℝ := 1 / ((N.factorial : ℝ) * Tmax ^ (N - 1))
  let U : ℝ := 1 / ((N.factorial : ℝ) * Tmin ^ (N - 1))
  have hL_pos : 0 < L := by positivity
  have ha_pos : 0 < a := hL_pos.trans_le ha_lo
  have hb_pos : 0 < b := hL_pos.trans_le hb_lo
  have hden_pos : 0 < a + b + c := by linarith
  have hnum_ge : L * L ≤ a * b := mul_le_mul ha_lo hb_lo hL_pos.le ha_pos.le
  have hden_le : a + b + c ≤ (N : ℝ) * U := by
    have hc_U : ((N : ℝ) - 2) / ((N.factorial : ℝ) * Tmin ^ (N - 1)) = ((N : ℝ) - 2) * U :=
      div_eq_mul_one_div _ _
    rw [hc_U] at hc_hi
    linarith
  have hexp : 2 * N - 2 = (N - 1) + (N - 1) := by omega
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  calc Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2))
      = (L * L) / ((N : ℝ) * U) := by
        dsimp only [L, U]
        rw [hexp, pow_add]
        field_simp [hfac_pos.ne', hTmin.ne', hTmax.ne', hN_ne]
    _ ≤ (L * L) / (a + b + c) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ ≤ a * b / (a + b + c) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le

/-- Uniform separated-grid lower bound on `phi0 t N l` (`2 ≤ N`). -/
theorem phi0_ge_uniform {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2)) ≤ phi0 t N l := by
  obtain ⟨hTmin, hTmin_le, _⟩ := isSeparatedSamplingGrid_iff.mp ht
  obtain ⟨ha_lo, ha_hi⟩ := abs_muKernel_edge_bounds ht l hN (Or.inl rfl)
  obtain ⟨hb_lo, hb_hi⟩ := abs_betaKernel_edge_bounds ht l hN (Or.inl rfl)
  rw [phi0_def]
  exact envelope_ge_uniform_aux hN hTmin (hTmin.trans_le hTmin_le) ha_lo ha_hi hb_lo hb_hi
    (abs_nonneg _) (abs_muKernel_second_le ht l hN)

/-- Uniform separated-grid lower bound on `phi1 t N l` (`2 ≤ N`). -/
theorem phi1_ge_uniform {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2)) ≤ phi1 t N l := by
  obtain ⟨hTmin, hTmin_le, _⟩ := isSeparatedSamplingGrid_iff.mp ht
  obtain ⟨ha_lo, ha_hi⟩ := abs_muKernel_edge_bounds ht l hN (Or.inr rfl)
  obtain ⟨hb_lo, hb_hi⟩ := abs_betaKernel_edge_bounds ht l hN (Or.inr rfl)
  rw [phi1_def]
  exact envelope_ge_uniform_aux hN hTmin (hTmin.trans_le hTmin_le) ha_lo ha_hi hb_lo hb_hi
    (abs_nonneg _) (abs_betaKernel_penult_le ht l hN)

/-- Strict positivity of the repaired adaptive threshold `psiThreshold` when `StrictMono t`,
`2 ≤ N`, and `0 < lambdaH lam h`. -/
theorem psiThreshold_pos {lam h : ℝ} (hlam : 0 < lambdaH lam h) {t : ℤ → ℝ} (ht : StrictMono t)
    {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    0 < psiThreshold lam h t N k := by
  rw [psiThreshold_def]
  refine mul_pos hlam (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
  · exact phi0_pos ht hN _
  · exact phi0_pos ht hN _
  · exact phi1_pos ht hN _
  · exact phi1_pos ht hN _

/-- Strict positivity of the literal threshold `psiThresholdPaper` when `StrictMono t`, `2 ≤ N`,
and `0 < lambdaH lam h`. -/
theorem psiThresholdPaper_pos {lam h : ℝ} (hlam : 0 < lambdaH lam h) {t : ℤ → ℝ}
    (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    0 < psiThresholdPaper lam h t N k := by
  rw [psiThresholdPaper_def]
  refine mul_pos hlam (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
  · exact phi0_pos ht hN _
  · exact phi0_pos ht hN _
  · exact phi1_pos ht hN _
  · exact phi1_pos ht hN _

/-- Uniform separated-grid lower bound on `psiThreshold lam h t N k` (`2 ≤ N`, `0 ≤ lambdaH`). -/
theorem psiThreshold_ge_uniform {lam h Tmin Tmax : ℝ} (hlam : 0 ≤ lambdaH lam h)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    lambdaH lam h * (Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2))) ≤
      psiThreshold lam h t N k := by
  rw [psiThreshold_def]
  refine mul_le_mul_of_nonneg_left (le_min (le_min ?_ ?_) (le_min ?_ ?_)) hlam
  · exact phi0_ge_uniform ht hN _
  · exact phi0_ge_uniform ht hN _
  · exact phi1_ge_uniform ht hN _
  · exact phi1_ge_uniform ht hN _

/-- Uniform separated-grid lower bound on `psiThresholdPaper lam h t N k`
(`2 ≤ N`, `0 ≤ lambdaH`). -/
theorem psiThresholdPaper_ge_uniform {lam h Tmin Tmax : ℝ} (hlam : 0 ≤ lambdaH lam h)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    lambdaH lam h * (Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2))) ≤
      psiThresholdPaper lam h t N k := by
  rw [psiThresholdPaper_def]
  refine mul_le_mul_of_nonneg_left (le_min (le_min ?_ ?_) (le_min ?_ ?_)) hlam
  · exact phi0_ge_uniform ht hN _
  · exact phi0_ge_uniform ht hN _
  · exact phi1_ge_uniform ht hN _
  · exact phi1_ge_uniform ht hN _

end Papers.arxiv_2208_10234
