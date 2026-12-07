module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Jalilian, A. Abdi, G. Hojjati, "Variable
   stepsize SDIMSIMs for ordinary differential equations", arXiv:2105.05668,
   https://arxiv.org/abs/2105.05668. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05668.OrderErrorVecs
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor Remainder Expansions for Local Discretization Defects

Taylor polynomial identities and remainder bounds (`\eqref{C.Ch}`, `main.tex:385-396`) for the
stage and output local discretization defects $h_n d_1(x_{n+1})$ and $h_n d_2(x_{n+1})$ of a
variable-stepsize SDIMSIM from Section 2 of Jalilian, Abdi, and Hojjati (`arXiv:2105.05668`).

## Main declarations

- `stageDerivTaylor`, `stageSecondDerivTaylor`: truncated Taylor polynomials for $y'$ and $y''$.
- `stageDefect_taylor_decomp`, `outputDefect_taylor_decomp`: exact decomposition of
  $h_n d_1(x_{n+1})$ and $h_n d_2(x_{n+1})$ into order-error polynomials plus Taylor remainders.
- `stageDefect_taylor_bound_uniform`, `outputDefect_taylor_bound_uniform`: uniform-constant Taylor
  remainder bounds (`\eqref{C.Ch}`, `main.tex:391-395`) at a fixed grid base point $x_n = x_0$
  and stepsize ratio $\sigma_n = \sigma$ over all grids with $h_n \le 1$.

## Source correspondence

- `main.tex` (``, `arXiv:2105.05668`):
  - `\eqref{C.Ch}` (`main.tex:385-396`): `stageDefect_taylor_decomp`,
    `outputDefect_taylor_decomp`, `stageDefect_taylor_bound_uniform`,
    `outputDefect_taylor_bound_uniform`.
-/

public section

namespace Papers.arxiv_2105_05668

/-! ### Taylor Polynomial Expansions and Coefficient Identities -/

/-- Explicit sum representation of `taylorWithinEval f m Set.univ x₀ x`. -/
lemma taylorWithinEval_univ_eq_sum (f : ℝ → ℝ) (m : ℕ) (x₀ x : ℝ) :
    taylorWithinEval f m Set.univ x₀ x =
      ∑ k ∈ Finset.range (m + 1),
        (x - x₀) ^ k / (k.factorial : ℝ) * iteratedDeriv k f x₀ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul, div_eq_inv_mul, mul_comm]

private lemma abs_sub_taylorWithinEval_of_contDiff {f : ℝ → ℝ} {m : ℕ} {a b M x₀ x : ℝ}
    (hf : ContDiff ℝ (m + 1) f) (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (m + 1) f t| ≤ M) :
    |f x - taylorWithinEval f m Set.univ x₀ x| ≤
      M * |x - x₀| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hsub : Set.uIcc x₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ hx
  exact TauCeti.abs_sub_taylorWithinEval_le
    (fun t _ ↦ hf.contDiffAt)
    (fun t ht ↦ hM t (hsub (Set.Ioo_subset_Icc_self ht)))

private lemma stage_eval_taylor_coeff (y : ℝ → ℝ) (p : ℕ) (x₀ c h : ℝ) :
    taylorWithinEval y p Set.univ x₀ (x₀ + c * h) =
      ∑ μ ∈ Finset.range (p + 1),
        h ^ μ * (c ^ μ / (μ.factorial : ℝ)) * iteratedDeriv μ y x₀ := by
  rw [taylorWithinEval_univ_eq_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hsub : (x₀ + c * h) - x₀ = c * h := by ring
  rw [hsub, mul_pow]; ring

/-- Truncated Taylor polynomial of degree $p - 1$ for $y'$ around $x_0$ (vanishing when $p = 0$).
-/
noncomputable def stageDerivTaylor (y : ℝ → ℝ) (p : ℕ) (x₀ t : ℝ) : ℝ :=
  if p = 0 then 0 else taylorWithinEval (deriv y) (p - 1) Set.univ x₀ t

/-- Definitional unfolding of `stageDerivTaylor`. -/
lemma stageDerivTaylor_def (y : ℝ → ℝ) (p : ℕ) (x₀ t : ℝ) :
    stageDerivTaylor y p x₀ t =
      if p = 0 then 0 else taylorWithinEval (deriv y) (p - 1) Set.univ x₀ t := by rfl

/-- Evaluation formula for `stageDerivTaylor`. -/
@[simp, grind =] lemma stageDerivTaylor_apply (y : ℝ → ℝ) (p : ℕ) (x₀ t : ℝ) :
    stageDerivTaylor y p x₀ t =
      if p = 0 then 0 else taylorWithinEval (deriv y) (p - 1) Set.univ x₀ t := by rfl

/-- Truncated Taylor polynomial of degree $p - 2$ for $y''$ around $x_0$ (vanishing when $p < 2$).
-/
noncomputable def stageSecondDerivTaylor (y : ℝ → ℝ) (p : ℕ) (x₀ t : ℝ) : ℝ :=
  if p < 2 then 0 else taylorWithinEval (iteratedDeriv 2 y) (p - 2) Set.univ x₀ t

/-- Definitional unfolding of `stageSecondDerivTaylor`. -/
lemma stageSecondDerivTaylor_def (y : ℝ → ℝ) (p : ℕ) (x₀ t : ℝ) :
    stageSecondDerivTaylor y p x₀ t =
      if p < 2 then 0 else taylorWithinEval (iteratedDeriv 2 y) (p - 2) Set.univ x₀ t := by rfl

/-- Evaluation formula for `stageSecondDerivTaylor`. -/
@[simp, grind =] lemma stageSecondDerivTaylor_apply (y : ℝ → ℝ) (p : ℕ) (x₀ t : ℝ) :
    stageSecondDerivTaylor y p x₀ t =
      if p < 2 then 0 else taylorWithinEval (iteratedDeriv 2 y) (p - 2) Set.univ x₀ t := by rfl

private lemma stage_deriv_taylor_coeff (y : ℝ → ℝ) (p : ℕ) (x₀ c h : ℝ) :
    h * stageDerivTaylor y p x₀ (x₀ + c * h) =
      ∑ μ ∈ Finset.range (p + 1),
        if μ = 0 then 0
        else h ^ μ * (c ^ (μ - 1) / ((μ - 1).factorial : ℝ)) * iteratedDeriv μ y x₀ := by
  rw [stageDerivTaylor_def]
  cases p with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      taylorWithinEval_univ_eq_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : (x₀ + c * h) - x₀ = c * h := by ring
    rw [hsub, mul_pow, ← iteratedDeriv_succ', pow_succ]; ring

private lemma stage_secondDeriv_taylor_coeff (y : ℝ → ℝ) (p : ℕ) (x₀ c h : ℝ) :
    h ^ 2 * stageSecondDerivTaylor y p x₀ (x₀ + c * h) =
      ∑ μ ∈ Finset.range (p + 1),
        if μ < 2 then 0
        else h ^ μ * (c ^ (μ - 2) / ((μ - 2).factorial : ℝ)) * iteratedDeriv μ y x₀ := by
  rw [stageSecondDerivTaylor_def]
  cases p with
  | zero => simp
  | succ p' =>
    cases p' with
    | zero =>
      rw [ite_eq_left (by omega), mul_zero, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    | succ m =>
      rw [ite_eq_right (by omega), show m + 1 + 1 - 2 = m from rfl, taylorWithinEval_univ_eq_sum,
        Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hnotlt : ∀ k : ℕ, ¬ (k + 1 + 1 < 2) := fun k ↦ by omega
      have heq2 : iteratedDeriv 2 y = deriv (deriv y) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hsub_add : ∀ k : ℕ, k + 1 + 1 - 2 = k := fun k ↦ by omega
      simp only [hnotlt, ↓reduceIte, hsub_add]
      have hzero0 : (if (0 : ℕ) < 2 then (0 : ℝ) else
          h ^ 0 * (c ^ (0 - 2) / (((0 - 2).factorial : ℝ))) * iteratedDeriv 0 y x₀) = 0 :=
        ite_eq_left (by omega)
      have hzero1 : (if (1 : ℕ) < 2 then (0 : ℝ) else
          h ^ 1 * (c ^ (1 - 2) / (((1 - 2).factorial : ℝ))) * iteratedDeriv 1 y x₀) = 0 :=
        ite_eq_left (by omega)
      rw [hzero0, hzero1, add_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : (x₀ + c * h) - x₀ = c * h := by ring
      have hder : iteratedDeriv k (iteratedDeriv 2 y) x₀ = iteratedDeriv (k + 1 + 1) y x₀ := by
        rw [heq2, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
      rw [hsub, mul_pow, hder, pow_add]; ring

private lemma past_node_taylor_coeff {ρ : ℕ} (G : NonuniformGrid) (y : ℝ → ℝ) (p : ℕ)
    (n : ℤ) (l : Fin (ρ + 1)) :
    taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ))) =
      ∑ μ ∈ Finset.range (p + 1),
        (G.stepSize n) ^ μ *
          (((-1 : ℝ) ^ μ / (μ.factorial : ℝ)) *
            (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ,
              G.stepRatioVec ρ n ν) ^ μ) *
          iteratedDeriv μ y (G.point n) := by
  rw [taylorWithinEval_univ_eq_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hdisp := G.point_sub_eq_neg_stepSize_mul_sum_stepRatio n (l : ℕ)
  have hsum := sum_filter_lt_eq_Icc G ρ n (Nat.lt_succ_iff.mp l.isLt)
  rw [hdisp, ← hsum]
  have hneg : -G.stepSize n *
      ∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ,
        G.stepRatioVec ρ n ν =
      (-1 : ℝ) * (G.stepSize n *
        ∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ,
          G.stepRatioVec ρ n ν) := by ring
  rw [hneg, mul_pow, mul_pow]; ring

private lemma future_node_taylor_coeff {ρ : ℕ} (G : NonuniformGrid) (y : ℝ → ℝ) (p : ℕ)
    (n : ℤ) (l : Fin (ρ + 1)) :
    taylorWithinEval y p Set.univ (G.point n) (G.point (n + 1 - (l : ℕ))) =
      ∑ μ ∈ Finset.range (p + 1),
        (G.stepSize n) ^ μ *
          (if (l : ℕ) = 0 then (1 : ℝ) / (μ.factorial : ℝ)
           else ((-1 : ℝ) ^ μ / (μ.factorial : ℝ)) *
             (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
               G.stepRatioVec ρ n ν) ^ μ) *
          iteratedDeriv μ y (G.point n) := by
  rw [taylorWithinEval_univ_eq_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases hl0 : (l : ℕ) = 0
  · rw [ite_eq_left hl0]
    have hpt : G.point (n + 1 - ((l : ℕ) : ℤ)) - G.point n = G.stepSize n := by
      rw [hl0]; simp [NonuniformGrid.stepSize_def]
    rw [hpt]; ring
  · rw [ite_eq_right hl0]
    have hl1 : 1 ≤ (l : ℕ) := Nat.one_le_iff_ne_zero.mpr hl0
    have hdisp := G.point_add_one_sub_eq_neg_stepSize_mul_sum_stepRatio n hl1
    have hsum := sum_filter_lt_eq_Icc G ρ n (l := (l : ℕ) - 1) (by have := l.isLt; omega)
    rw [hdisp, ← hsum]
    have hneg : -G.stepSize n *
        ∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
          G.stepRatioVec ρ n ν =
        (-1 : ℝ) * (G.stepSize n *
          ∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
            G.stepRatioVec ρ n ν) := by ring
    rw [hneg, mul_pow, mul_pow]; ring

private lemma stage_poly_part_eq_sum {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (p : ℕ) (n : ℤ) (i : Fin s) :
    let h := G.stepSize n
    let σ := G.stepRatioVec ρ n
    (taylorWithinEval y p Set.univ (G.point n) (G.point n + M.c σ i * h) -
      (∑ j : Fin s, M.A σ i j * (h * stageDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      (∑ j : Fin s, M.Abar σ i j *
        (h ^ 2 * stageSecondDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      ∑ j : Fin r, M.U σ i j *
        ∑ l : Fin (ρ + 1), β j l *
          taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ)))) =
    ∑ μ ∈ Finset.range (p + 1),
      (G.stepSize n) ^ μ * stageOrderErrorVec M β (G.stepRatioVec ρ n) μ i *
        iteratedDeriv μ y (G.point n) := by
  dsimp only
  simp_rw [stage_eval_taylor_coeff, stage_deriv_taylor_coeff, stage_secondDeriv_taylor_coeff,
    past_node_taylor_coeff G y p n, Finset.mul_sum (s := Finset.range (p + 1))]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (p + 1))]
  simp_rw [Finset.mul_sum (s := Finset.range (p + 1)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.range (p + 1)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  set h := G.stepSize n
  set σ := G.stepRatioVec ρ n
  cases μ with
  | zero =>
    simp only [stageOrderErrorVec_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, ↓reduceIte, Nat.ofNat_pos, one_mul, mul_one, mul_zero, Finset.sum_const_zero,
      sub_zero]
    have hU0 :
        (∑ x : Fin r, M.U σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 * iteratedDeriv 0 y (G.point n)) =
        iteratedDeriv 0 y (G.point n) * ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1), β j l := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hU0]; ring
  | succ μ' =>
    cases μ' with
    | zero =>
      simp only [stageOrderErrorVec_one_apply, zero_add, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one, one_ne_zero, ↓reduceIte, (by omega : 1 < 2), mul_zero,
        Finset.sum_const_zero, sub_zero]
      have hA1 :
          (∑ x : Fin s, M.A σ i x * (h * (M.c σ x ^ (1 - 1) / ((1 - 1).factorial : ℝ)) *
            iteratedDeriv 1 y (G.point n))) =
          h * iteratedDeriv 1 y (G.point n) * ∑ j : Fin s, M.A σ i j := by
        simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hU1 :
          (∑ x : Fin r, M.U σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 *
            (h * ((-1 : ℝ) * ∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (x_1 : ℕ)) Finset.univ,
              σ ν) * iteratedDeriv 1 y (G.point n))) =
          -(h * iteratedDeriv 1 y (G.point n) *
            ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1),
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
                β j l) := by
        calc (∑ x : Fin r, M.U σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 *
                (h * ((-1 : ℝ) *
                  ∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (x_1 : ℕ)) Finset.univ, σ ν) *
                  iteratedDeriv 1 y (G.point n)))
            = ∑ j : Fin r, ∑ l : Fin (ρ + 1),
                -(h * iteratedDeriv 1 y (G.point n) * (M.U σ i j *
                  ((∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
                    β j l))) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = _ := by simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hA1, hU1]; ring
    | succ m =>
      have hm2 : m + 1 + 1 = m + 2 := rfl
      have hsub1 : m + 2 - 1 = m + 1 := rfl
      have hsub2 : m + 2 - 2 = m := rfl
      rw [hm2, stageOrderErrorVec_add_two_apply]
      simp_rw [ite_eq_right (by omega : ¬ m + 2 = 0), ite_eq_right (by omega : ¬ m + 2 < 2)]
      rw [hsub1, hsub2]
      have hA2 :
          (∑ x : Fin s, M.A σ i x * (h ^ (m + 2) * (M.c σ x ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            iteratedDeriv (m + 2) y (G.point n))) =
          h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n) *
            ∑ j : Fin s, M.A σ i j * (M.c σ j ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hAbar2 :
          (∑ x : Fin s, M.Abar σ i x * (h ^ (m + 2) * (M.c σ x ^ m / (m.factorial : ℝ)) *
            iteratedDeriv (m + 2) y (G.point n))) =
          h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n) *
            ∑ j : Fin s, M.Abar σ i j * (M.c σ j ^ m / (m.factorial : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hU2 :
          (∑ x : Fin r, M.U σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 *
            (h ^ (m + 2) * (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (x_1 : ℕ)) Finset.univ, σ ν) ^
                (m + 2)) * iteratedDeriv (m + 2) y (G.point n))) =
          h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n) *
            (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
              ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1),
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                  (m + 2) * β j l) := by
        calc (∑ x : Fin r, M.U σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 *
                (h ^ (m + 2) * (((-1 : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
                  (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (x_1 : ℕ)) Finset.univ, σ ν) ^
                    (m + 2)) * iteratedDeriv (m + 2) y (G.point n)))
            = ∑ j : Fin r, ∑ l : Fin (ρ + 1),
                h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n) *
                  (((-1 : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) * (M.U σ i j *
                    ((∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                      (m + 2) * β j l))) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = _ := by simp only [← Finset.mul_sum]
      rw [hA2, hAbar2, hU2]; ring

private lemma output_poly_part_eq_sum {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (p : ℕ) (n : ℤ) (i : Fin r) :
    let h := G.stepSize n
    let σ := G.stepRatioVec ρ n
    ((∑ l : Fin (ρ + 1), β i l *
        taylorWithinEval y p Set.univ (G.point n) (G.point (n + 1 - (l : ℕ)))) -
      (∑ j : Fin s, M.B σ i j * (h * stageDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      (∑ j : Fin s, M.Bbar σ i j *
        (h ^ 2 * stageSecondDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      ∑ j : Fin r, M.V σ i j *
        ∑ l : Fin (ρ + 1), β j l *
          taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ)))) =
    ∑ μ ∈ Finset.range (p + 1),
      (G.stepSize n) ^ μ * outputOrderErrorVec M β (G.stepRatioVec ρ n) μ i *
        iteratedDeriv μ y (G.point n) := by
  dsimp only
  simp_rw [future_node_taylor_coeff G y p n, stage_deriv_taylor_coeff,
    stage_secondDeriv_taylor_coeff, past_node_taylor_coeff G y p n,
    Finset.mul_sum (s := Finset.range (p + 1))]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (p + 1))]
  simp_rw [Finset.mul_sum (s := Finset.range (p + 1)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.range (p + 1)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  set h := G.stepSize n
  set σ := G.stepRatioVec ρ n
  cases μ with
  | zero =>
    simp only [outputOrderErrorVec_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, ↓reduceIte, Nat.ofNat_pos, one_mul, mul_one, mul_zero, Finset.sum_const_zero,
      sub_zero, ite_self]
    have hF0 :
        (∑ x : Fin (ρ + 1), β i x * iteratedDeriv 0 y (G.point n)) =
        iteratedDeriv 0 y (G.point n) * ∑ l : Fin (ρ + 1), β i l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hV0 :
        (∑ x : Fin r, M.V σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 * iteratedDeriv 0 y (G.point n)) =
        iteratedDeriv 0 y (G.point n) * ∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hF0, hV0]; ring
  | succ μ' =>
    cases μ' with
    | zero =>
      simp only [outputOrderErrorVec_one_apply, zero_add, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one, one_ne_zero, ↓reduceIte, (by omega : 1 < 2), mul_zero,
        Finset.sum_const_zero, sub_zero, neg_one_mul]
      have hfut :
          (∑ l : Fin (ρ + 1), β i l * ((h *
            (if (l : ℕ) = 0 then (1 : ℝ)
             else -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
               σ ν))) * iteratedDeriv 1 y (G.point n))) =
          (h * iteratedDeriv 1 y (G.point n)) *
            ∑ l : Fin (ρ + 1), β i l *
              if (l : ℕ) = 0 then (1 : ℝ)
              else -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
                σ ν) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
      have hB1 :
          (∑ x : Fin s, M.B σ i x * (h * (M.c σ x ^ (1 - 1) / ((1 - 1).factorial : ℝ)) *
            iteratedDeriv 1 y (G.point n))) =
          h * iteratedDeriv 1 y (G.point n) * ∑ j : Fin s, M.B σ i j := by
        simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hpast :
          (∑ x : Fin r, M.V σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 *
            (h * -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (x_1 : ℕ)) Finset.univ, σ ν) *
              iteratedDeriv 1 y (G.point n))) =
          -(h * iteratedDeriv 1 y (G.point n) *
            ∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1),
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
                β j l) := by
        calc (∑ x : Fin r, M.V σ i x * ∑ x_1 : Fin (ρ + 1), β x x_1 *
                (h * -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (x_1 : ℕ)) Finset.univ,
                  σ ν) * iteratedDeriv 1 y (G.point n)))
            = ∑ j : Fin r, ∑ l : Fin (ρ + 1),
                -(h * iteratedDeriv 1 y (G.point n) * (M.V σ i j *
                  ((∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
                    β j l))) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = _ := by simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hfut, futureHistory_sum_one, hB1, hpast]; ring
    | succ m =>
      have hm2 : m + 1 + 1 = m + 2 := rfl
      have hsub1 : m + 2 - 1 = m + 1 := rfl
      have hsub2 : m + 2 - 2 = m := rfl
      rw [hm2, outputOrderErrorVec_add_two_apply]
      simp_rw [ite_eq_right (by omega : ¬ m + 2 = 0), ite_eq_right (by omega : ¬ m + 2 < 2)]
      rw [hsub1, hsub2]
      have hfut :
          (∑ l : Fin (ρ + 1), β i l *
            ((h ^ (m + 2) *
              (if (l : ℕ) = 0 then (1 : ℝ) / (((m + 2).factorial : ℝ))
               else ((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
                 (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
                   σ ν) ^ (m + 2))) *
              iteratedDeriv (m + 2) y (G.point n))) =
          (h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n)) *
            ∑ l : Fin (ρ + 1), β i l *
              if (l : ℕ) = 0 then (1 : ℝ) / (((m + 2).factorial : ℝ))
              else (-(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
                σ ν)) ^ (m + 2) / (((m + 2).factorial : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs
        · ring
        · rw [neg_pow]; ring
      have hB2 :
          (∑ x : Fin s, M.B σ i x * (h ^ (m + 2) * (M.c σ x ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            iteratedDeriv (m + 2) y (G.point n))) =
          h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n) *
            ∑ j : Fin s, M.B σ i j * (M.c σ j ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hBbar2 :
          (∑ x : Fin s, M.Bbar σ i x * (h ^ (m + 2) * (M.c σ x ^ m / (m.factorial : ℝ)) *
            iteratedDeriv (m + 2) y (G.point n))) =
          h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n) *
            ∑ j : Fin s, M.Bbar σ i j * (M.c σ j ^ m / (m.factorial : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hpast :
          (∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l *
            ((h ^ (m + 2) * (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ,
                σ ν) ^ (m + 2))) *
              iteratedDeriv (m + 2) y (G.point n))) =
          (h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n)) *
            ∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l *
              ((-(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ,
                σ ν)) ^ (m + 2) / (((m + 2).factorial : ℝ))) := by
        calc (∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l *
                ((h ^ (m + 2) * (((-1 : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
                  (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                    (m + 2))) * iteratedDeriv (m + 2) y (G.point n)))
            = ∑ j : Fin r, ∑ l : Fin (ρ + 1),
                (h ^ (m + 2) * iteratedDeriv (m + 2) y (G.point n)) * (M.V σ i j * (β j l *
                  ((-(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^
                    (m + 2) / ((m + 2).factorial : ℝ)))) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by rw [neg_pow]; ring
          _ = _ := by simp only [← Finset.mul_sum]
      rw [hfut, hpast, futureHistory_sum_ge2, hB2, hBbar2]
      simp_rw [pastHistory_sum_ge2]
      have hV :
          (∑ j : Fin r, M.V σ i j *
            (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
              ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                  (m + 2) * β j l)) =
          (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
            ∑ j : Fin r, M.V σ i j *
              ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                  (m + 2) * β j l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hV]; ring

private lemma sum_scale_sub_eq {ι : Type*} (S : Finset ι) (a : ℝ) (w f g : ι → ℝ) :
    a * ∑ j ∈ S, w j * (f j - g j) =
      (a * ∑ j ∈ S, w j * f j) - ∑ j ∈ S, w j * (a * g j) := by
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma double_sum_sub_eq {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℝ) (v : ι → κ → ℝ) (f g : κ → ℝ) :
    (∑ j ∈ S, u j * ∑ l ∈ T, v j l * (f l - g l)) =
      (∑ j ∈ S, u j * ∑ l ∈ T, v j l * f l) - ∑ j ∈ S, u j * ∑ l ∈ T, v j l * g l := by
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Exact Taylor-polynomial decomposition of the stage defect residual
$h_n d_1(x_{n+1}) - \sum_{\mu=0}^p h_n^\mu C_\mu(\sigma_n) y^{(\mu)}(x_n)$. -/
lemma stageDefect_taylor_decomp {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (p : ℕ) (n : ℤ) (i : Fin s) :
    let h := G.stepSize n
    let σ := G.stepRatioVec ρ n
    (G.stepSize n • stageDefect M G β y n) i -
      ∑ μ ∈ Finset.range (p + 1),
        (G.stepSize n) ^ μ * stageOrderErrorVec M β (G.stepRatioVec ρ n) μ i *
          iteratedDeriv μ y (G.point n) =
    (y (G.point n + M.c σ i * h) -
        taylorWithinEval y p Set.univ (G.point n) (G.point n + M.c σ i * h)) -
      (h * ∑ j : Fin s, M.A σ i j *
        (deriv y (G.point n + M.c σ j * h) -
          stageDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      (h ^ 2 * ∑ j : Fin s, M.Abar σ i j *
        (iteratedDeriv 2 y (G.point n + M.c σ j * h) -
          stageSecondDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      ∑ j : Fin r, M.U σ i j *
        ∑ l : Fin (ρ + 1), β j l *
          (y (G.point (n - (l : ℕ))) -
            taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ)))) := by
  dsimp only
  rw [← stage_poly_part_eq_sum, sum_scale_sub_eq, sum_scale_sub_eq]
  simp only [Pi.smul_apply, smul_eq_mul, stageDefect_apply,
    mul_div_cancel₀ _ (G.stepSize_ne_zero n), mul_sub, Finset.sum_sub_distrib]
  ring

/-- Exact Taylor-polynomial decomposition of the output defect residual
$h_n d_2(x_{n+1}) - \sum_{\mu=0}^p h_n^\mu \widehat{C}_\mu(\sigma_n) y^{(\mu)}(x_n)$. -/
lemma outputDefect_taylor_decomp {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (p : ℕ) (n : ℤ) (i : Fin r) :
    let h := G.stepSize n
    let σ := G.stepRatioVec ρ n
    (G.stepSize n • outputDefect M G β y n) i -
      ∑ μ ∈ Finset.range (p + 1),
        (G.stepSize n) ^ μ * outputOrderErrorVec M β (G.stepRatioVec ρ n) μ i *
          iteratedDeriv μ y (G.point n) =
    (∑ l : Fin (ρ + 1), β i l *
        (y (G.point (n + 1 - (l : ℕ))) -
          taylorWithinEval y p Set.univ (G.point n) (G.point (n + 1 - (l : ℕ))))) -
      (h * ∑ j : Fin s, M.B σ i j *
        (deriv y (G.point n + M.c σ j * h) -
          stageDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      (h ^ 2 * ∑ j : Fin s, M.Bbar σ i j *
        (iteratedDeriv 2 y (G.point n + M.c σ j * h) -
          stageSecondDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
      ∑ j : Fin r, M.V σ i j *
        ∑ l : Fin (ρ + 1), β j l *
          (y (G.point (n - (l : ℕ))) -
            taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ)))) := by
  dsimp only
  rw [← output_poly_part_eq_sum, sum_scale_sub_eq, sum_scale_sub_eq]
  simp only [Pi.smul_apply, smul_eq_mul, outputDefect_apply,
    mul_div_cancel₀ _ (G.stepSize_ne_zero n), mul_sub, Finset.sum_sub_distrib]
  ring

/-! ### Remainder Estimates (`\eqref{C.Ch}`) -/

private lemma firstDeriv_stage_rem_bound {s : ℕ} (w : Fin s → ℝ) (c : Fin s → ℝ)
    {y : ℝ → ℝ} {p : ℕ} (hy : ContDiff ℝ (p + 1) y) {a b Mderiv x₀ h : ℝ}
    (hh : 0 < h) (hx₀ : x₀ ∈ Set.Icc a b)
    (hstage : ∀ j : Fin s, x₀ + c j * h ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) y t| ≤ Mderiv) :
    |h * ∑ j : Fin s, w j *
      (deriv y (x₀ + c j * h) - stageDerivTaylor y p x₀ (x₀ + c j * h))| ≤
      (if p = 0 then ∑ j : Fin s, |w j| * Mderiv
       else ∑ j : Fin s, |w j| * (Mderiv * |c j| ^ p / (p.factorial : ℝ))) * h ^ (p + 1) := by
  simp_rw [stageDerivTaylor_def]
  cases p with
  | zero =>
    simp only [↓reduceIte, sub_zero, zero_add, pow_one, abs_mul, abs_of_pos hh]
    rw [mul_comm h]; gcongr
    calc |∑ j : Fin s, w j * deriv y (x₀ + c j * h)|
        ≤ ∑ j : Fin s, |w j * deriv y (x₀ + c j * h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin s, |w j| * Mderiv := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, ← iteratedDeriv_one]
          exact mul_le_mul_of_nonneg_left (hM _ (hstage j)) (abs_nonneg _)
  | succ m =>
    simp_rw [ite_eq_right (Nat.succ_ne_zero m)]
    rw [Nat.add_sub_cancel, abs_mul, abs_of_pos hh]
    have hy' : ContDiff ℝ (m + 1) (deriv y) := (contDiff_succ_iff_deriv.mp hy).2.2
    have hM' : ∀ t ∈ Set.Icc a b, |iteratedDeriv (m + 1) (deriv y) t| ≤ Mderiv := fun t ht ↦ by
      rw [← iteratedDeriv_succ']; exact hM t ht
    calc h * |∑ j : Fin s, w j *
            (deriv y (x₀ + c j * h) - taylorWithinEval (deriv y) m Set.univ x₀ (x₀ + c j * h))|
        ≤ h * ∑ j : Fin s, |w j| *
            ((Mderiv * |c j| ^ (m + 1) / ((m + 1).factorial : ℝ)) * h ^ (m + 1)) := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) hh.le
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hb := abs_sub_taylorWithinEval_of_contDiff hy' hx₀ (hstage j) hM'
          have hsub : |(x₀ + c j * h) - x₀| = |c j| * h := by
            have : (x₀ + c j * h) - x₀ = c j * h := by ring
            rw [this, abs_mul, abs_of_pos hh]
          rw [hsub, mul_pow] at hb
          calc _ ≤ Mderiv * (|c j| ^ (m + 1) * h ^ (m + 1)) / ((m + 1).factorial : ℝ) := hb
            _ = _ := by ring
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']; ring

private lemma secondDeriv_stage_rem_bound {s : ℕ} (w : Fin s → ℝ) (c : Fin s → ℝ)
    {y : ℝ → ℝ} {p : ℕ} (hy : ContDiff ℝ (p + 1) y) {a b Mderiv M2 x₀ h : ℝ}
    (hh : 0 < h) (hba : h ≤ b - a) (hx₀ : x₀ ∈ Set.Icc a b)
    (hstage : ∀ j : Fin s, x₀ + c j * h ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) y t| ≤ Mderiv)
    (hM2 : ∀ j : Fin s, |iteratedDeriv 2 y (x₀ + c j * h)| ≤ M2) :
    |h ^ 2 * ∑ j : Fin s, w j *
      (iteratedDeriv 2 y (x₀ + c j * h) - stageSecondDerivTaylor y p x₀ (x₀ + c j * h))| ≤
      (if p = 0 then (b - a) * ∑ j : Fin s, |w j| * M2
       else if p = 1 then ∑ j : Fin s, |w j| * Mderiv
       else ∑ j : Fin s, |w j| * (Mderiv * |c j| ^ (p - 1) / ((p - 1).factorial : ℝ))) *
        h ^ (p + 1) := by
  simp_rw [stageSecondDerivTaylor_def]
  cases p with
  | zero =>
    simp only [Nat.ofNat_pos, ↓reduceIte, sub_zero, zero_add, pow_one, abs_mul,
      abs_of_pos (sq_pos_of_pos hh)]
    rw [sq, mul_assoc]
    calc h * (h * |∑ j : Fin s, w j * iteratedDeriv 2 y (x₀ + c j * h)|)
        ≤ h * ((b - a) * ∑ j : Fin s, |w j| * M2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hba
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
            (abs_nonneg _) (by linarith)) hh.le
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hM2 j) (abs_nonneg _)
      _ = _ := by ring
  | succ p' =>
    cases p' with
    | zero =>
      simp only [show (0 + 1 : ℕ) < 2 by omega, ↓reduceIte,
        show ¬ ((0 + 1 : ℕ) = 0) by omega, show (0 + 1 : ℕ) = 1 from rfl,
        sub_zero, abs_mul, abs_of_pos (sq_pos_of_pos hh), mul_comm (h ^ 2)]
      gcongr
      calc |∑ j : Fin s, w j * iteratedDeriv 2 y (x₀ + c j * h)|
          ≤ ∑ j : Fin s, |w j * iteratedDeriv 2 y (x₀ + c j * h)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin s, |w j| * Mderiv := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM _ (hstage j)) (abs_nonneg _)
    | succ m =>
      simp_rw [ite_eq_right (by omega : ¬ m + 1 + 1 < 2),
        ite_eq_right (by omega : ¬ m + 1 + 1 = 0),
        ite_eq_right (by omega : ¬ m + 1 + 1 = 1)]
      rw [show m + 1 + 1 - 2 = m from rfl, show m + 1 + 1 - 1 = m + 1 from rfl,
        abs_mul, abs_of_pos (sq_pos_of_pos hh)]
      have heq2 : iteratedDeriv 2 y = deriv (deriv y) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hy'' : ContDiff ℝ (m + 1) (iteratedDeriv 2 y) := by
        rw [heq2]; exact (contDiff_succ_iff_deriv.mp (contDiff_succ_iff_deriv.mp hy).2.2).2.2
      have hM'' : ∀ t ∈ Set.Icc a b, |iteratedDeriv (m + 1) (iteratedDeriv 2 y) t| ≤ Mderiv := by
        intro t ht
        have heq : iteratedDeriv (m + 1) (iteratedDeriv 2 y) t = iteratedDeriv (m + 2 + 1) y t := by
          rw [heq2, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
        rw [heq]; exact hM t ht
      calc h ^ 2 * |∑ j : Fin s, w j *
              (iteratedDeriv 2 y (x₀ + c j * h) -
                taylorWithinEval (iteratedDeriv 2 y) m Set.univ x₀ (x₀ + c j * h))|
          ≤ h ^ 2 * ∑ j : Fin s, |w j| *
              ((Mderiv * |c j| ^ (m + 1) / ((m + 1).factorial : ℝ)) * h ^ (m + 1)) := by
            refine mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
              (sq_nonneg _)
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb := abs_sub_taylorWithinEval_of_contDiff hy'' hx₀ (hstage j) hM''
            have hsub : |(x₀ + c j * h) - x₀| = |c j| * h := by
              have : (x₀ + c j * h) - x₀ = c j * h := by ring
              rw [this, abs_mul, abs_of_pos hh]
            rw [hsub, mul_pow] at hb
            calc _ ≤ Mderiv * (|c j| ^ (m + 1) * h ^ (m + 1)) / ((m + 1).factorial : ℝ) := hb
              _ = _ := by ring
        _ = _ := by
            have hp : h ^ (m + 2 + 1) = h ^ 2 * h ^ (m + 1) := by
              rw [← pow_add]; congr 1; omega
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hp]; ring

private lemma past_matrix_rem_bound {r ρ : ℕ} (W : Fin r → ℝ) (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ)
    (G : NonuniformGrid) {y : ℝ → ℝ} {p : ℕ} (hy : ContDiff ℝ (p + 1) y)
    {a b Mderiv : ℝ} (n : ℤ)
    (hxn : G.point n ∈ Set.Icc a b)
    (hpast : ∀ l : Fin (ρ + 1), G.point (n - (l : ℕ)) ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) y t| ≤ Mderiv) :
    let h := G.stepSize n
    let σ := G.stepRatioVec ρ n
    |∑ j : Fin r, W j * ∑ l : Fin (ρ + 1), β j l *
      (y (G.point (n - (l : ℕ))) -
        taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ))))| ≤
    (∑ j : Fin r, |W j| * ∑ l : Fin (ρ + 1), |β j l| *
      (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
        (p + 1) / ((p + 1).factorial : ℝ))) * h ^ (p + 1) := by
  dsimp only
  set h := G.stepSize n
  have hh : 0 < h := G.stepSize_pos n
  set σ := G.stepRatioVec ρ n
  have hpast_rem : ∀ l : Fin (ρ + 1),
      |y (G.point (n - (l : ℕ))) -
        taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ)))| ≤
      (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
        (p + 1) / ((p + 1).factorial : ℝ)) * h ^ (p + 1) := by
    intro l
    have hb := abs_sub_taylorWithinEval_of_contDiff hy hxn (hpast l) hM
    have hdisp := G.point_sub_eq_neg_stepSize_mul_sum_stepRatio n (l : ℕ)
    have hsum := sum_filter_lt_eq_Icc G ρ n (Nat.lt_succ_iff.mp l.isLt)
    have hsub : |G.point (n - (l : ℕ)) - G.point n| =
        |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| * h := by
      rw [hdisp, ← hsum, abs_mul, abs_neg, abs_of_pos hh, mul_comm]
    rw [hsub, mul_pow] at hb
    calc _ ≤ Mderiv * (|∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
            (p + 1) * h ^ (p + 1)) / ((p + 1).factorial : ℝ) := hb
      _ = _ := by ring
  calc _ ≤ ∑ j : Fin r, |W j| * ∑ l : Fin (ρ + 1), |β j l| *
          ((Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
            (p + 1) / ((p + 1).factorial : ℝ)) * h ^ (p + 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
          (abs_nonneg _)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpast_rem l) (abs_nonneg _)
    _ = _ := by simp only [← Finset.sum_mul, ← mul_assoc]

private lemma abs_sub4_le {x₁ x₂ x₃ x₄ : ℝ} :
    |x₁ - x₂ - x₃ - x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := by
  calc |x₁ - x₂ - x₃ - x₄| ≤ |x₁ - x₂ - x₃| + |x₄| := abs_sub _ _
    _ ≤ |x₁ - x₂| + |x₃| + |x₄| := by linarith [abs_sub (x₁ - x₂) x₃]
    _ ≤ |x₁| + |x₂| + |x₃| + |x₄| := by linarith [abs_sub x₁ x₂]

private lemma stageDefect_taylor_bound_on_Icc {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (G : NonuniformGrid) (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) {y : ℝ → ℝ} {p : ℕ}
    (hy : ContDiff ℝ (p + 1) y) (n : ℤ) {a b Mderiv M2 : ℝ}
    (hMderiv0 : 0 ≤ Mderiv) (hM20 : 0 ≤ M2) (hba : G.stepSize n ≤ b - a)
    (hxn : G.point n ∈ Set.Icc a b)
    (hpast : ∀ l : Fin (ρ + 1), G.point (n - (l : ℕ)) ∈ Set.Icc a b)
    (hstage : ∀ j : Fin s, G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n ∈ Set.Icc a b)
    (hMderiv : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) y t| ≤ Mderiv)
    (hM2 : ∀ j : Fin s,
      |iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)| ≤ M2) :
    let σ := G.stepRatioVec ρ n
    let CA : Fin s → ℝ := fun i ↦
      if p = 0 then ∑ j : Fin s, |M.A σ i j| * Mderiv
      else ∑ j : Fin s, |M.A σ i j| * (Mderiv * |M.c σ j| ^ p / (p.factorial : ℝ))
    let CAbar : Fin s → ℝ := fun i ↦
      if p = 0 then (b - a) * ∑ j : Fin s, |M.Abar σ i j| * M2
      else if p = 1 then ∑ j : Fin s, |M.Abar σ i j| * Mderiv
      else ∑ j : Fin s, |M.Abar σ i j| * (Mderiv * |M.c σ j| ^ (p - 1) / ((p - 1).factorial : ℝ))
    let K : ℝ := ∑ i : Fin s,
      ((Mderiv * |M.c σ i| ^ (p + 1) / ((p + 1).factorial : ℝ)) + CA i + CAbar i +
        ∑ j : Fin r, |M.U σ i j| * ∑ l : Fin (ρ + 1), |β j l| *
          (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
            (p + 1) / ((p + 1).factorial : ℝ)))
    0 ≤ K ∧
      ‖G.stepSize n • stageDefect M G β y n -
        ∑ μ ∈ Finset.range (p + 1),
          (G.stepSize n) ^ μ •
            (iteratedDeriv μ y (G.point n) • stageOrderErrorVec M β σ μ)‖ ≤
        K * G.stepSize n ^ (p + 1) := by
  dsimp only
  set h := G.stepSize n; have hh : 0 < h := G.stepSize_pos n; set σ := G.stepRatioVec ρ n
  let CA : Fin s → ℝ := fun i ↦
    if p = 0 then ∑ j : Fin s, |M.A σ i j| * Mderiv
    else ∑ j : Fin s, |M.A σ i j| * (Mderiv * |M.c σ j| ^ p / (p.factorial : ℝ))
  let CAbar : Fin s → ℝ := fun i ↦
    if p = 0 then (b - a) * ∑ j : Fin s, |M.Abar σ i j| * M2
    else if p = 1 then ∑ j : Fin s, |M.Abar σ i j| * Mderiv
    else ∑ j : Fin s, |M.Abar σ i j| * (Mderiv * |M.c σ j| ^ (p - 1) / ((p - 1).factorial : ℝ))
  let Ki : Fin s → ℝ := fun i ↦
    (Mderiv * |M.c σ i| ^ (p + 1) / ((p + 1).factorial : ℝ)) + CA i + CAbar i +
      ∑ j : Fin r, |M.U σ i j| * ∑ l : Fin (ρ + 1), |β j l| *
        (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
          (p + 1) / ((p + 1).factorial : ℝ))
  have hCA0 : ∀ i : Fin s, 0 ≤ CA i := fun i ↦ by
    dsimp only [CA]; split_ifs <;> positivity [hMderiv0]
  have hCAbar0 : ∀ i : Fin s, 0 ≤ CAbar i := fun i ↦ by
    dsimp only [CAbar]
    have hba0 : 0 ≤ b - a := le_trans hh.le hba
    split_ifs <;> positivity [hMderiv0, hM20, hba0]
  have hKi0 : ∀ i : Fin s, 0 ≤ Ki i := fun i ↦ by positivity [hCA0 i, hCAbar0 i, hMderiv0]
  refine ⟨Finset.sum_nonneg fun i _ ↦ hKi0 i, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hKi0 i)
    (pow_nonneg hh.le _))]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, Finset.sum_apply]
  have hrew : ∀ μ : ℕ,
      (h ^ μ • (iteratedDeriv μ y (G.point n) • stageOrderErrorVec M β σ μ)) i =
      h ^ μ * stageOrderErrorVec M β σ μ i * iteratedDeriv μ y (G.point n) :=
    fun μ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hrew]
  have hdecomp :
      (h • stageDefect M G β y n) i -
        ∑ μ ∈ Finset.range (p + 1),
          h ^ μ * stageOrderErrorVec M β σ μ i * iteratedDeriv μ y (G.point n) =
      (y (G.point n + M.c σ i * h) -
          taylorWithinEval y p Set.univ (G.point n) (G.point n + M.c σ i * h)) -
        (h * ∑ j : Fin s, M.A σ i j *
          (deriv y (G.point n + M.c σ j * h) -
            stageDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
        (h ^ 2 * ∑ j : Fin s, M.Abar σ i j *
          (iteratedDeriv 2 y (G.point n + M.c σ j * h) -
            stageSecondDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
        ∑ j : Fin r, M.U σ i j *
          ∑ l : Fin (ρ + 1), β j l *
            (y (G.point (n - (l : ℕ))) -
              taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ)))) :=
    stageDefect_taylor_decomp M G β y p n i
  rw [hdecomp]
  have hstage_rem :
      |y (G.point n + M.c σ i * h) -
        taylorWithinEval y p Set.univ (G.point n) (G.point n + M.c σ i * h)| ≤
      (Mderiv * |M.c σ i| ^ (p + 1) / ((p + 1).factorial : ℝ)) * h ^ (p + 1) := by
    have hb := abs_sub_taylorWithinEval_of_contDiff hy hxn (hstage i) hMderiv
    have hsub : |(G.point n + M.c σ i * h) - G.point n| = |M.c σ i| * h := by
      have : (G.point n + M.c σ i * h) - G.point n = M.c σ i * h := by ring
      rw [this, abs_mul, abs_of_pos hh]
    rw [hsub, mul_pow] at hb
    calc _ ≤ Mderiv * (|M.c σ i| ^ (p + 1) * h ^ (p + 1)) / ((p + 1).factorial : ℝ) := hb
      _ = _ := by ring
  have hCA := firstDeriv_stage_rem_bound (M.A σ i) (M.c σ) hy hh hxn hstage hMderiv
  have hCAbar := secondDeriv_stage_rem_bound (M.Abar σ i) (M.c σ) hy hh hba hxn hstage
    hMderiv hM2
  have hU_bound := past_matrix_rem_bound (M.U σ i) β G hy n hxn hpast hMderiv
  have hle_Ki : Ki i ≤ ∑ k : Fin s, Ki k :=
    Finset.single_le_sum (fun k _ ↦ hKi0 k) (Finset.mem_univ i)
  calc _ ≤ Ki i * h ^ (p + 1) := by
        have hadd := add_le_add (add_le_add (add_le_add hstage_rem hCA) hCAbar) hU_bound
        refine abs_sub4_le.trans ?_
        calc _ ≤ _ := hadd
          _ = Ki i * h ^ (p + 1) := by dsimp only [Ki, CA, CAbar]; ring
    _ ≤ (∑ k : Fin s, Ki k) * h ^ (p + 1) := mul_le_mul_of_nonneg_right hle_Ki (pow_nonneg hh.le _)

private lemma outputDefect_taylor_bound_on_Icc {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (G : NonuniformGrid) (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) {y : ℝ → ℝ} {p : ℕ}
    (hy : ContDiff ℝ (p + 1) y) (n : ℤ) {a b Mderiv M2 : ℝ}
    (hMderiv0 : 0 ≤ Mderiv) (hM20 : 0 ≤ M2) (hba : G.stepSize n ≤ b - a)
    (hxn : G.point n ∈ Set.Icc a b)
    (hpast : ∀ l : Fin (ρ + 1), G.point (n - (l : ℕ)) ∈ Set.Icc a b)
    (hfut : ∀ l : Fin (ρ + 1), G.point (n + 1 - (l : ℕ)) ∈ Set.Icc a b)
    (hstage : ∀ j : Fin s, G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n ∈ Set.Icc a b)
    (hMderiv : ∀ t ∈ Set.Icc a b, |iteratedDeriv (p + 1) y t| ≤ Mderiv)
    (hM2 : ∀ j : Fin s,
      |iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)| ≤ M2) :
    let σ := G.stepRatioVec ρ n
    let CB : Fin r → ℝ := fun i ↦
      if p = 0 then ∑ j : Fin s, |M.B σ i j| * Mderiv
      else ∑ j : Fin s, |M.B σ i j| * (Mderiv * |M.c σ j| ^ p / (p.factorial : ℝ))
    let CBbar : Fin r → ℝ := fun i ↦
      if p = 0 then (b - a) * ∑ j : Fin s, |M.Bbar σ i j| * M2
      else if p = 1 then ∑ j : Fin s, |M.Bbar σ i j| * Mderiv
      else ∑ j : Fin s, |M.Bbar σ i j| * (Mderiv * |M.c σ j| ^ (p - 1) / ((p - 1).factorial : ℝ))
    let K : ℝ := ∑ i : Fin r,
      ((∑ l : Fin (ρ + 1), |β i l| *
        (Mderiv *
          (if (l : ℕ) = 0 then 1
           else |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν|) ^
          (p + 1) / ((p + 1).factorial : ℝ))) + CB i + CBbar i +
        ∑ j : Fin r, |M.V σ i j| * ∑ l : Fin (ρ + 1), |β j l| *
          (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
            (p + 1) / ((p + 1).factorial : ℝ)))
    0 ≤ K ∧
      ‖G.stepSize n • outputDefect M G β y n -
        ∑ μ ∈ Finset.range (p + 1),
          (G.stepSize n) ^ μ •
            (iteratedDeriv μ y (G.point n) • outputOrderErrorVec M β σ μ)‖ ≤
        K * G.stepSize n ^ (p + 1) := by
  dsimp only
  set h := G.stepSize n; have hh : 0 < h := G.stepSize_pos n; set σ := G.stepRatioVec ρ n
  let CB : Fin r → ℝ := fun i ↦
    if p = 0 then ∑ j : Fin s, |M.B σ i j| * Mderiv
    else ∑ j : Fin s, |M.B σ i j| * (Mderiv * |M.c σ j| ^ p / (p.factorial : ℝ))
  let CBbar : Fin r → ℝ := fun i ↦
    if p = 0 then (b - a) * ∑ j : Fin s, |M.Bbar σ i j| * M2
    else if p = 1 then ∑ j : Fin s, |M.Bbar σ i j| * Mderiv
    else ∑ j : Fin s, |M.Bbar σ i j| * (Mderiv * |M.c σ j| ^ (p - 1) / ((p - 1).factorial : ℝ))
  let Ki : Fin r → ℝ := fun i ↦
    (∑ l : Fin (ρ + 1), |β i l| *
      (Mderiv *
        (if (l : ℕ) = 0 then 1
         else |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν|) ^
        (p + 1) / ((p + 1).factorial : ℝ))) + CB i + CBbar i +
      ∑ j : Fin r, |M.V σ i j| * ∑ l : Fin (ρ + 1), |β j l| *
        (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
          (p + 1) / ((p + 1).factorial : ℝ))
  have hCB0 : ∀ i : Fin r, 0 ≤ CB i := fun i ↦ by
    dsimp only [CB]; split_ifs <;> positivity [hMderiv0]
  have hCBbar0 : ∀ i : Fin r, 0 ≤ CBbar i := fun i ↦ by
    dsimp only [CBbar]
    have hba0 : 0 ≤ b - a := le_trans hh.le hba
    split_ifs <;> positivity [hMderiv0, hM20, hba0]
  have hKi0 : ∀ i : Fin r, 0 ≤ Ki i := fun i ↦ by positivity [hCB0 i, hCBbar0 i, hMderiv0]
  refine ⟨Finset.sum_nonneg fun i _ ↦ hKi0 i, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hKi0 i)
    (pow_nonneg hh.le _))]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, Finset.sum_apply]
  have hrew : ∀ μ : ℕ,
      (h ^ μ • (iteratedDeriv μ y (G.point n) • outputOrderErrorVec M β σ μ)) i =
      h ^ μ * outputOrderErrorVec M β σ μ i * iteratedDeriv μ y (G.point n) :=
    fun μ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hrew]
  have hdecomp :
      (h • outputDefect M G β y n) i -
        ∑ μ ∈ Finset.range (p + 1),
          h ^ μ * outputOrderErrorVec M β σ μ i * iteratedDeriv μ y (G.point n) =
      (∑ l : Fin (ρ + 1), β i l *
          (y (G.point (n + 1 - (l : ℕ))) -
            taylorWithinEval y p Set.univ (G.point n) (G.point (n + 1 - (l : ℕ))))) -
        (h * ∑ j : Fin s, M.B σ i j *
          (deriv y (G.point n + M.c σ j * h) -
            stageDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
        (h ^ 2 * ∑ j : Fin s, M.Bbar σ i j *
          (iteratedDeriv 2 y (G.point n + M.c σ j * h) -
            stageSecondDerivTaylor y p (G.point n) (G.point n + M.c σ j * h))) -
        ∑ j : Fin r, M.V σ i j *
          ∑ l : Fin (ρ + 1), β j l *
            (y (G.point (n - (l : ℕ))) -
              taylorWithinEval y p Set.univ (G.point n) (G.point (n - (l : ℕ)))) :=
    outputDefect_taylor_decomp M G β y p n i
  rw [hdecomp]
  have hfut_rem : ∀ l : Fin (ρ + 1),
      |y (G.point (n + 1 - (l : ℕ))) -
        taylorWithinEval y p Set.univ (G.point n) (G.point (n + 1 - (l : ℕ)))| ≤
      (Mderiv *
        (if (l : ℕ) = 0 then 1
         else |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν|) ^
        (p + 1) / ((p + 1).factorial : ℝ)) * h ^ (p + 1) := by
    intro l
    have hb := abs_sub_taylorWithinEval_of_contDiff hy hxn (hfut l) hMderiv
    by_cases hl0 : (l : ℕ) = 0
    · rw [ite_eq_left hl0]
      have hsub : |G.point (n + 1 - ((l : ℕ) : ℤ)) - G.point n| = 1 * h := by
        have hpt : G.point (n + 1 - ((l : ℕ) : ℤ)) - G.point n = h := by
          rw [hl0]; simp [h, NonuniformGrid.stepSize_def]
        rw [hpt, abs_of_pos hh, one_mul]
      rw [hsub, mul_pow] at hb
      calc _ ≤ Mderiv * (1 ^ (p + 1) * h ^ (p + 1)) / ((p + 1).factorial : ℝ) := hb
        _ = _ := by ring
    · rw [ite_eq_right hl0]
      have hl1 : 1 ≤ (l : ℕ) := Nat.one_le_iff_ne_zero.mpr hl0
      have hdisp := G.point_add_one_sub_eq_neg_stepSize_mul_sum_stepRatio n hl1
      have hsum := sum_filter_lt_eq_Icc G ρ n (l := (l : ℕ) - 1) (by have := l.isLt; omega)
      have hsub : |G.point (n + 1 - (l : ℕ)) - G.point n| =
          |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν| * h := by
        rw [hdisp, ← hsum, abs_mul, abs_neg, abs_of_pos hh, mul_comm]
      rw [hsub, mul_pow] at hb
      calc _ ≤ Mderiv * (|∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
              σ ν| ^ (p + 1) * h ^ (p + 1)) / ((p + 1).factorial : ℝ) := hb
        _ = _ := by ring
  have hfut_bound :
      |∑ l : Fin (ρ + 1), β i l *
        (y (G.point (n + 1 - (l : ℕ))) -
          taylorWithinEval y p Set.univ (G.point n) (G.point (n + 1 - (l : ℕ))))| ≤
      (∑ l : Fin (ρ + 1), |β i l| *
        (Mderiv *
          (if (l : ℕ) = 0 then 1
           else |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν|) ^
          (p + 1) / ((p + 1).factorial : ℝ))) * h ^ (p + 1) := by
    calc _ ≤ ∑ l : Fin (ρ + 1), |β i l| *
            ((Mderiv *
              (if (l : ℕ) = 0 then 1
               else |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
                 σ ν|) ^ (p + 1) / ((p + 1).factorial : ℝ)) * h ^ (p + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfut_rem l) (abs_nonneg _)
      _ = _ := by simp only [← Finset.sum_mul, ← mul_assoc]
  have hCB := firstDeriv_stage_rem_bound (M.B σ i) (M.c σ) hy hh hxn hstage hMderiv
  have hCBbar := secondDeriv_stage_rem_bound (M.Bbar σ i) (M.c σ) hy hh hba hxn hstage
    hMderiv hM2
  have hV_bound := past_matrix_rem_bound (M.V σ i) β G hy n hxn hpast hMderiv
  have hle_Ki : Ki i ≤ ∑ k : Fin r, Ki k :=
    Finset.single_le_sum (fun k _ ↦ hKi0 k) (Finset.mem_univ i)
  calc _ ≤ Ki i * h ^ (p + 1) := by
        have hadd := add_le_add (add_le_add (add_le_add hfut_bound hCB) hCBbar) hV_bound
        refine abs_sub4_le.trans ?_
        calc _ ≤ _ := hadd
          _ = Ki i * h ^ (p + 1) := by dsimp only [Ki, CB, CBbar]; ring
    _ ≤ (∑ k : Fin r, Ki k) * h ^ (p + 1) := mul_le_mul_of_nonneg_right hle_Ki (pow_nonneg hh.le _)

private lemma stencil_in_uniform_Icc {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (n : ℤ) (x₀ : ℝ) (σ : Fin ρ → ℝ) (hx : G.point n = x₀)
    (hσ : G.stepRatioVec ρ n = σ) (hh1 : G.stepSize n ≤ 1) :
    let R : ℝ := 1 + (∑ ν : Fin ρ, |σ ν|) + (∑ j : Fin s, |M.c σ j|)
    G.stepSize n ≤ (x₀ + R) - (x₀ - R) ∧
    G.point n ∈ Set.Icc (x₀ - R) (x₀ + R) ∧
    (∀ l : Fin (ρ + 1), G.point (n - (l : ℕ)) ∈ Set.Icc (x₀ - R) (x₀ + R)) ∧
    (∀ l : Fin (ρ + 1), G.point (n + 1 - (l : ℕ)) ∈ Set.Icc (x₀ - R) (x₀ + R)) ∧
    (∀ j : Fin s, G.point n + M.c σ j * G.stepSize n ∈ Set.Icc (x₀ - R) (x₀ + R)) := by
  dsimp only
  set R : ℝ := 1 + (∑ ν : Fin ρ, |σ ν|) + (∑ j : Fin s, |M.c σ j|)
  have hR1 : 1 ≤ R := by
    have h1 : 0 ≤ ∑ ν : Fin ρ, |σ ν| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∑ j : Fin s, |M.c σ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hh0 : 0 ≤ G.stepSize n := (G.stepSize_pos n).le
  have hsum_past : ∀ m ≤ ρ, |∑ ν ∈ Finset.Icc 1 m, G.stepRatio n ν| ≤ R := fun m hm ↦ by
    have hconv := sum_filter_lt_eq_Icc G ρ n hm
    rw [← hconv, hσ]
    calc |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < m) Finset.univ, σ ν|
        ≤ ∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < m) Finset.univ, |σ ν| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ν : Fin ρ, |σ ν| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ abs_nonneg _)
      _ ≤ R := by
          have h2 : 0 ≤ ∑ j : Fin s, |M.c σ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · intro l
    have hdisp := G.point_sub_eq_neg_stepSize_mul_sum_stepRatio n (l : ℕ)
    have hle : |G.point (n - (l : ℕ)) - x₀| ≤ R := by
      rw [← hx, hdisp, abs_mul, abs_neg, abs_of_nonneg hh0]
      calc G.stepSize n * |∑ ν ∈ Finset.Icc 1 (l : ℕ), G.stepRatio n ν|
          ≤ 1 * R := mul_le_mul hh1 (hsum_past (l : ℕ) (Nat.lt_succ_iff.mp l.isLt))
            (abs_nonneg _) (by positivity)
        _ = R := one_mul R
    exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  · intro l
    by_cases hl0 : (l : ℕ) = 0
    · have hpt : G.point (n + 1 - ((l : ℕ) : ℤ)) = x₀ + G.stepSize n := by
        rw [hl0, ← hx, NonuniformGrid.stepSize_def]; simp
      rw [hpt]; exact ⟨by linarith, by linarith⟩
    · have hl1 : 1 ≤ (l : ℕ) := Nat.one_le_iff_ne_zero.mpr hl0
      have hdisp := G.point_add_one_sub_eq_neg_stepSize_mul_sum_stepRatio n hl1
      have hle : |G.point (n + 1 - (l : ℕ)) - x₀| ≤ R := by
        rw [← hx, hdisp, abs_mul, abs_neg, abs_of_nonneg hh0]
        calc G.stepSize n * |∑ ν ∈ Finset.Icc 1 ((l : ℕ) - 1), G.stepRatio n ν|
            ≤ 1 * R := mul_le_mul hh1 (hsum_past ((l : ℕ) - 1) (by have := l.isLt; omega))
              (abs_nonneg _) (by positivity)
          _ = R := one_mul R
      exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  · intro j
    have hle : |M.c σ j| ≤ R := by
      have h1 : 0 ≤ ∑ ν : Fin ρ, |σ ν| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hj : |M.c σ j| ≤ ∑ k : Fin s, |M.c σ k| :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (M.c σ k)) (Finset.mem_univ j)
      linarith
    have hmul : |M.c σ j * G.stepSize n| ≤ R := by
      rw [abs_mul, abs_of_nonneg hh0]
      calc |M.c σ j| * G.stepSize n ≤ R * 1 := mul_le_mul hle hh1 hh0 (by linarith)
        _ = R := mul_one R
    rw [hx]
    exact ⟨by linarith [(abs_le.mp hmul).1], by linarith [(abs_le.mp hmul).2]⟩

/-- Uniform-constant Taylor remainder bound for `stageDefect` across all nonuniform grids $G$ and
indices $n$ with $G.\mathrm{point}\,n = x_0$, $G.\mathrm{stepRatioVec}\,\rho\,n = \sigma$, and
$G.\mathrm{stepSize}\,n \le 1$. -/
theorem stageDefect_taylor_bound_uniform {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) (σ : Fin ρ → ℝ) {y : ℝ → ℝ} {p : ℕ}
    (hy : ContDiff ℝ (max 2 (p + 1)) y) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (G : NonuniformGrid) (n : ℤ),
        G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
          ‖G.stepSize n • stageDefect M G β y n -
            ∑ μ ∈ Finset.range (p + 1),
              (G.stepSize n) ^ μ •
                (iteratedDeriv μ y x₀ • stageOrderErrorVec M β σ μ)‖ ≤
            K * G.stepSize n ^ (p + 1) := by
  let R : ℝ := 1 + (∑ ν : Fin ρ, |σ ν|) + (∑ j : Fin s, |M.c σ j|)
  have hy_p : ContDiff ℝ (p + 1) y := hy.of_le (le_max_right _ _)
  have hy_2 : ContDiff ℝ 2 y := hy.of_le (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hy_p.continuous_iteratedDeriv (p + 1) le_rfl).continuousOn (s := Set.Icc (x₀ - R) (x₀ + R)))
  obtain ⟨M₂₀, hM₂₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hy_2.continuous_iteratedDeriv 2 le_rfl).continuousOn (s := Set.Icc (x₀ - R) (x₀ + R)))
  let Mderiv : ℝ := max M₀ 0
  let M2 : ℝ := max M₂₀ 0
  let CA : Fin s → ℝ := fun i ↦
    if p = 0 then ∑ j : Fin s, |M.A σ i j| * Mderiv
    else ∑ j : Fin s, |M.A σ i j| * (Mderiv * |M.c σ j| ^ p / (p.factorial : ℝ))
  let CAbar : Fin s → ℝ := fun i ↦
    if p = 0 then ((x₀ + R) - (x₀ - R)) * ∑ j : Fin s, |M.Abar σ i j| * M2
    else if p = 1 then ∑ j : Fin s, |M.Abar σ i j| * Mderiv
    else ∑ j : Fin s, |M.Abar σ i j| * (Mderiv * |M.c σ j| ^ (p - 1) / ((p - 1).factorial : ℝ))
  let K : ℝ := ∑ i : Fin s,
    ((Mderiv * |M.c σ i| ^ (p + 1) / ((p + 1).factorial : ℝ)) + CA i + CAbar i +
      ∑ j : Fin r, |M.U σ i j| * ∑ l : Fin (ρ + 1), |β j l| *
        (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
          (p + 1) / ((p + 1).factorial : ℝ)))
  have hK0 : 0 ≤ K := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hCA0 : 0 ≤ CA i := by dsimp only [CA]; split_ifs <;> positivity
    have hCAbar0 : 0 ≤ CAbar i := by
      dsimp only [CAbar]
      have hR : 0 ≤ (x₀ + R) - (x₀ - R) := by
        have : 0 ≤ R := by positivity
        linarith
      split_ifs <;> positivity
    positivity
  refine ⟨K, hK0, fun G n hx hσ hh1 ↦ ?_⟩
  obtain ⟨hba, hxn, hpast, _, hstage⟩ := stencil_in_uniform_Icc M G n x₀ σ hx hσ hh1
  have hstage' : ∀ j : Fin s,
      G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n ∈ Set.Icc (x₀ - R) (x₀ + R) := by
    rw [hσ]; exact hstage
  obtain ⟨_, hbd⟩ := stageDefect_taylor_bound_on_Icc M G β hy_p n (le_max_right _ _)
    (le_max_right _ _) hba hxn hpast hstage'
    (fun t ht ↦ (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_left _ _))
    (fun j ↦ (Real.norm_eq_abs _ ▸ hM₂₀ _ (hstage' j)).trans (le_max_left _ _))
  rw [hσ, hx] at hbd
  exact hbd

/-- Uniform-constant Taylor remainder bound for `outputDefect` across all nonuniform grids $G$ and
indices $n$ with $G.\mathrm{point}\,n = x_0$, $G.\mathrm{stepRatioVec}\,\rho\,n = \sigma$, and
$G.\mathrm{stepSize}\,n \le 1$. -/
theorem outputDefect_taylor_bound_uniform {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (x₀ : ℝ) (σ : Fin ρ → ℝ) {y : ℝ → ℝ} {p : ℕ}
    (hy : ContDiff ℝ (max 2 (p + 1)) y) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (G : NonuniformGrid) (n : ℤ),
        G.point n = x₀ → G.stepRatioVec ρ n = σ → G.stepSize n ≤ 1 →
          ‖G.stepSize n • outputDefect M G β y n -
            ∑ μ ∈ Finset.range (p + 1),
              (G.stepSize n) ^ μ •
                (iteratedDeriv μ y x₀ • outputOrderErrorVec M β σ μ)‖ ≤
            K * G.stepSize n ^ (p + 1) := by
  let R : ℝ := 1 + (∑ ν : Fin ρ, |σ ν|) + (∑ j : Fin s, |M.c σ j|)
  have hy_p : ContDiff ℝ (p + 1) y := hy.of_le (le_max_right _ _)
  have hy_2 : ContDiff ℝ 2 y := hy.of_le (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hy_p.continuous_iteratedDeriv (p + 1) le_rfl).continuousOn (s := Set.Icc (x₀ - R) (x₀ + R)))
  obtain ⟨M₂₀, hM₂₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hy_2.continuous_iteratedDeriv 2 le_rfl).continuousOn (s := Set.Icc (x₀ - R) (x₀ + R)))
  let Mderiv : ℝ := max M₀ 0
  let M2 : ℝ := max M₂₀ 0
  let CB : Fin r → ℝ := fun i ↦
    if p = 0 then ∑ j : Fin s, |M.B σ i j| * Mderiv
    else ∑ j : Fin s, |M.B σ i j| * (Mderiv * |M.c σ j| ^ p / (p.factorial : ℝ))
  let CBbar : Fin r → ℝ := fun i ↦
    if p = 0 then ((x₀ + R) - (x₀ - R)) * ∑ j : Fin s, |M.Bbar σ i j| * M2
    else if p = 1 then ∑ j : Fin s, |M.Bbar σ i j| * Mderiv
    else ∑ j : Fin s, |M.Bbar σ i j| * (Mderiv * |M.c σ j| ^ (p - 1) / ((p - 1).factorial : ℝ))
  let K : ℝ := ∑ i : Fin r,
    ((∑ l : Fin (ρ + 1), |β i l| *
      (Mderiv *
        (if (l : ℕ) = 0 then 1
         else |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν|) ^
        (p + 1) / ((p + 1).factorial : ℝ))) + CB i + CBbar i +
      ∑ j : Fin r, |M.V σ i j| * ∑ l : Fin (ρ + 1), |β j l| *
        (Mderiv * |∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν| ^
          (p + 1) / ((p + 1).factorial : ℝ)))
  have hK0 : 0 ≤ K := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hCB0 : 0 ≤ CB i := by dsimp only [CB]; split_ifs <;> positivity
    have hCBbar0 : 0 ≤ CBbar i := by
      dsimp only [CBbar]
      have hR : 0 ≤ (x₀ + R) - (x₀ - R) := by
        have : 0 ≤ R := by positivity
        linarith
      split_ifs <;> positivity
    positivity
  refine ⟨K, hK0, fun G n hx hσ hh1 ↦ ?_⟩
  obtain ⟨hba, hxn, hpast, hfut, hstage⟩ := stencil_in_uniform_Icc M G n x₀ σ hx hσ hh1
  have hstage' : ∀ j : Fin s,
      G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n ∈ Set.Icc (x₀ - R) (x₀ + R) := by
    rw [hσ]; exact hstage
  obtain ⟨_, hbd⟩ := outputDefect_taylor_bound_on_Icc M G β hy_p n (le_max_right _ _)
    (le_max_right _ _) hba hxn hpast hfut hstage'
    (fun t ht ↦ (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_left _ _))
    (fun j ↦ (Real.norm_eq_abs _ ▸ hM₂₀ _ (hstage' j)).trans (le_max_left _ _))
  rw [hσ, hx] at hbd
  exact hbd

end Papers.arxiv_2105_05668
