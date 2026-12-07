module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2101_04589.ReversibilityError

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Linear and Nonlinear Hyperbolic Symplectic Maps

Lyapunov and reversibility error asymptotics for linear hyperbolic maps (`M(x, p) = (e^{-λ} x,
e^λ p)`) and nonlinear hyperbolic normal forms (`eq27`, repairing `λ(XY)` to `λ(XP)` and the
omitted `(n P² λ')²` prefactor term) from Section 4.3 of Gradoni–Panichi–Turchetti
(`arXiv:2101.04589v1`), proved under standard Lean axioms.

## Source Correspondence

`paper.tex`, Section 4.3 (`eq27`, lines 784–803).

## Formalization Notes

* Line 787 prints `P_{n+1} = e^{λ(XY)} P_n` (`λ(XY)`) for `λ(XP)`.
* `eq27` (line 792) prints `(1 + n X P λ'(X P))^2` as the prefactor of `e^{2 n λ}`, omitting the
  positive `(n P^2 λ'(X P))^2` term (`isBigO_eq27`, `eq27_paper_counterexample_zero_x`,
  `eq27_paper_counterexample_diag`).
-/

namespace Papers.arxiv_2101_04589

public section

open Matrix Filter
open scoped Topology

section HyperbolicMaps

/-- Linear hyperbolic map `M(x, p) = (e^{-λ} x, e^{λ} p)` near a hyperbolic fixed point. -/
noncomputable def linearHypMap (lam : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-lam) * z.1, Real.exp lam * z.2)

@[simp] theorem linearHypMap_apply (lam x p : ℝ) :
    linearHypMap lam (x, p) = (Real.exp (-lam) * x, Real.exp lam * p) := by rw [linearHypMap]

/-- Exact `n`-step iterate of the linear hyperbolic map. -/
theorem linearHypMap_iterate (lam : ℝ) (n : ℕ) (x p : ℝ) :
    (linearHypMap lam)^[n] (x, p) =
      (Real.exp (-((n : ℝ) * lam)) * x, Real.exp ((n : ℝ) * lam) * p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, linearHypMap_apply]
    ext <;> dsimp only <;> [rw [← mul_assoc, ← Real.exp_add]; rw [← mul_assoc, ← Real.exp_add]] <;>
      congr 2 <;> push_cast <;> ring

/-- Diagonal `2 × 2` Jacobian `diag(e^{-nλ}, e^{nλ})` of `linearHypMap^[n]`. -/
noncomputable def linearHypJacobian (lam : ℝ) (n : ℕ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ Real.exp (-((n : ℝ) * lam))) 0 0
    (Matrix.of fun _ _ ↦ Real.exp ((n : ℝ) * lam))

theorem linearHypJacobian_def (lam : ℝ) (n : ℕ) : linearHypJacobian lam n =
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ Real.exp (-((n : ℝ) * lam))) 0 0
      (Matrix.of fun _ _ ↦ Real.exp ((n : ℝ) * lam)) := by rw [linearHypJacobian]

/-- Symplecticity `linearHypJacobian lam n ∈ Sp(1, ℝ)`. -/
theorem linearHypJacobian_mem_symplecticGroup (lam : ℝ) (n : ℕ) :
    linearHypJacobian lam n ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [linearHypJacobian_def]; refine SymplecticGroup.fromBlocks_diagonal_mem ?_
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ← Real.exp_add]

/-- Fréchet derivative of `linearHypMap^[n]` identified with `linearHypJacobian`. -/
theorem hasFDerivAt_linearHypMap_iterate (lam : ℝ) (n : ℕ) (x p : ℝ) :
    let df := (Real.exp (-((n : ℝ) * lam)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (Real.exp ((n : ℝ) * lam) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt (fun z ↦ (linearHypMap lam)^[n] z) df (x, p) ∧
      linearHypJacobian lam n =
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (df (1, 0)).1) (Matrix.of fun _ _ ↦ (df (0, 1)).1)
          (Matrix.of fun _ _ ↦ (df (1, 0)).2) (Matrix.of fun _ _ ↦ (df (0, 1)).2) := by
  dsimp only
  have hfun : (fun z : ℝ × ℝ ↦ (linearHypMap lam)^[n] z) =
      fun z ↦ (Real.exp (-((n : ℝ) * lam)) * z.1, Real.exp ((n : ℝ) * lam) * z.2) := by
    ext1 z; exact linearHypMap_iterate lam n z.1 z.2
  refine ⟨hfun ▸ (hasFDerivAt_fst.const_mul _).prodMk (hasFDerivAt_snd.const_mul _), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [linearHypJacobian_def]

/-- Exact squared Lyapunov error `E_{L,n}^2 = 2 cosh(2 n λ)` for the linear hyperbolic map. -/
theorem lyapunovErrorSq_linearHypJacobian (lam : ℝ) (n : ℕ) :
    lyapunovErrorSq (linearHypJacobian lam n) = 2 * Real.cosh (2 * (n : ℝ) * lam) := by
  rw [lyapunovErrorSq_eq_sum_sq, linearHypJacobian_def, Real.cosh_eq]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf

/-- Lower bound `2 cosh(2 n λ) ≤ E_{R,n}^2` for `n ≥ 1`. -/
theorem reversibilityErrorSq_linearHypJacobian_lower (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.cosh (2 * (n : ℝ) * lam) ≤ reversibilityErrorSq (linearHypJacobian lam) n := by
  have h0 : linearHypJacobian lam 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [linearHypJacobian_def]
  rw [reversibilityErrorSq_eq_sum (linearHypJacobian lam) h0 hn, lyapunovErrorSq_linearHypJacobian]
  linarith [lyapunovErrorSq_nonneg (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
    Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico 1 n) ↦
      lyapunovErrorSq_nonneg (linearHypJacobian lam k)]

/-- Exact exponential asymptotic `E_{R,n}^2 / exp(2 n |λ|) → (exp(2|λ|) + 1) / (exp(2|λ|) - 1)`
for `λ ≠ 0`. -/
theorem tendsto_reversibilityErrorSq_linearHypJacobian_div {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ reversibilityErrorSq (linearHypJacobian lam) n / Real.exp (2 * (n : ℝ) * |lam|))
      atTop (𝓝 ((Real.exp (2 * |lam|) + 1) / (Real.exp (2 * |lam|) - 1))) := by
  set r := Real.exp (2 * |lam|)
  have hr_gt : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  have hr_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
  have hr1 : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hr_gt).ne
  have hEL : ∀ k : ℕ, lyapunovErrorSq (linearHypJacobian lam k) = r ^ k + r⁻¹ ^ k := fun k ↦ by
    rw [lyapunovErrorSq_linearHypJacobian, Real.cosh_eq]
    have hp : ∀ t : ℝ, Real.exp (2 * (k : ℝ) * t) = (Real.exp (2 * t)) ^ k := fun t ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hn : ∀ t : ℝ, Real.exp (-(2 * (k : ℝ) * t)) = (Real.exp (2 * t))⁻¹ ^ k := fun t ↦ by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
    rcases le_or_gt 0 lam with h | h
    · rw [hp, hn, show Real.exp (2 * lam) = r by rw [← abs_of_nonneg h]]; ring
    · rw [show Real.exp (2 * (k : ℝ) * lam) = Real.exp (-(2 * (k : ℝ) * (-lam))) by congr 1; ring,
        show Real.exp (-(2 * (k : ℝ) * lam)) = Real.exp (2 * (k : ℝ) * (-lam)) by congr 1; ring,
        hn, hp, show Real.exp (2 * (-lam)) = r by rw [← abs_of_neg h]]; ring
  have hsum : ∀ n : ℕ, reversibilityErrorSq (linearHypJacobian lam) n =
      (r + 1) / (r - 1) * (r ^ n - 1) + (r⁻¹ + 1) / (r⁻¹ - 1) * (r⁻¹ ^ n - 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [reversibilityErrorSq_succ, ih, hEL (n + 1), hEL n]
      have h1 : (r + 1) / (r - 1) * (r ^ (n + 1) - 1) - (r + 1) / (r - 1) * (r ^ n - 1) =
          r ^ (n + 1) + r ^ n := by
        rw [← mul_sub, show r ^ (n + 1) - 1 - (r ^ n - 1) = (r - 1) * r ^ n by ring,
          ← mul_assoc, div_mul_cancel₀ _ hr_ne]; ring
      have h2 : (r⁻¹ + 1) / (r⁻¹ - 1) * (r⁻¹ ^ (n + 1) - 1) -
            (r⁻¹ + 1) / (r⁻¹ - 1) * (r⁻¹ ^ n - 1) = r⁻¹ ^ (n + 1) + r⁻¹ ^ n := by
        rw [← mul_sub, show r⁻¹ ^ (n + 1) - 1 - (r⁻¹ ^ n - 1) = (r⁻¹ - 1) * r⁻¹ ^ n by ring,
          ← mul_assoc, div_mul_cancel₀ _ hr1]; ring
      linarith only [h1, h2]
  have hdiv : ∀ n : ℕ,
      reversibilityErrorSq (linearHypJacobian lam) n / Real.exp (2 * (n : ℝ) * |lam|) =
        (r + 1) / (r - 1) * (1 - r⁻¹ ^ n) +
          ((r⁻¹ + 1) / (r⁻¹ - 1) * (r⁻¹ ^ n - 1)) * r⁻¹ ^ n := fun n ↦ by
    rw [hsum, show 2 * (n : ℝ) * |lam| = (n : ℝ) * (2 * |lam|) by ring, Real.exp_nat_mul]
    change _ / r ^ n = _; rw [inv_pow]; field_simp [pow_ne_zero n (by positivity : r ≠ 0)]
  simp_rw [hdiv]
  have hr_inv : Tendsto (fun n : ℕ ↦ r⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr_gt)
  simpa using ((tendsto_const_nhds (x := (r + 1) / (r - 1))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_inv)).add
    (((tendsto_const_nhds (x := (r⁻¹ + 1) / (r⁻¹ - 1))).mul
      (hr_inv.sub (tendsto_const_nhds (x := (1 : ℝ))))).mul hr_inv)

/-- Ratio limit `E_{R,n}^2 / E_{L,n}^2 → (exp(2|λ|) + 1) / (exp(2|λ|) - 1)` for `λ ≠ 0`, showing
that `LE` and `RE` share the same exponential growth rate `|λ|` near a hyperbolic point (L802). -/
theorem tendsto_reversibilityErrorSq_div_lyapunovErrorSq_linearHyp {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        reversibilityErrorSq (linearHypJacobian lam) n /
          lyapunovErrorSq (linearHypJacobian lam n))
      atTop (𝓝 ((Real.exp (2 * |lam|) + 1) / (Real.exp (2 * |lam|) - 1))) := by
  have hEL_div : Tendsto (fun n : ℕ ↦
      Real.exp (2 * (n : ℝ) * |lam|) / lyapunovErrorSq (linearHypJacobian lam n)) atTop (𝓝 1) := by
    have hEL (n : ℕ) :
        Real.exp (2 * (n : ℝ) * |lam|) / lyapunovErrorSq (linearHypJacobian lam n) =
          (1 + ((Real.exp (2 * |lam|))⁻¹) ^ (2 * n))⁻¹ := by
      rw [lyapunovErrorSq_linearHypJacobian, Real.cosh_eq]
      have hcosh : 2 * ((Real.exp (2 * (n : ℝ) * lam) + Real.exp (-(2 * (n : ℝ) * lam))) / 2) =
          Real.exp (2 * (n : ℝ) * |lam|) + Real.exp (-(2 * (n : ℝ) * |lam|)) := by
        rcases le_or_gt 0 lam with h | h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg h, show -(2 * (n : ℝ) * -lam) = 2 * (n : ℝ) * lam by ring,
            show 2 * (n : ℝ) * -lam = -(2 * (n : ℝ) * lam) by ring]; ring
      rw [hcosh]
      have he1 : Real.exp (-(2 * (n : ℝ) * |lam|)) =
          Real.exp (2 * (n : ℝ) * |lam|) * ((Real.exp (2 * |lam|))⁻¹) ^ (2 * n) := by
        rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
      rw [he1]
      have hpos : (Real.exp (2 * (n : ℝ) * |lam|)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hpos]
    simp_rw [hEL]
    have hr : (Real.exp (2 * |lam|))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (by positivity))
    have hmul : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hpow : Tendsto (fun n : ℕ ↦ ((Real.exp (2 * |lam|))⁻¹) ^ (2 * n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp hmul
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hpow).inv₀ (by norm_num)
  have hprod := (tendsto_reversibilityErrorSq_linearHypJacobian_div hlam).mul hEL_div
  rw [mul_one] at hprod
  refine hprod.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [div_mul_div_cancel₀ (Real.exp_pos _).ne']

/-- Nonlinear hyperbolic map `N(x, p) = (e^{-λ(x p)} x, e^{λ(x p)} p)` (repairing `λ(XY)`). -/
noncomputable def nonlinearHypMap (lam : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-lam (z.1 * z.2)) * z.1, Real.exp (lam (z.1 * z.2)) * z.2)

@[simp] theorem nonlinearHypMap_apply (lam : ℝ → ℝ) (x p : ℝ) :
    nonlinearHypMap lam (x, p) = (Real.exp (-lam (x * p)) * x, Real.exp (lam (x * p)) * p) := by
  rw [nonlinearHypMap]

@[simp] theorem nonlinearHypMap_prod_invariant (lam : ℝ → ℝ) (z : ℝ × ℝ) :
    (nonlinearHypMap lam z).1 * (nonlinearHypMap lam z).2 = z.1 * z.2 := by
  rw [nonlinearHypMap]
  calc Real.exp (-lam (z.1 * z.2)) * z.1 * (Real.exp (lam (z.1 * z.2)) * z.2)
      = (Real.exp (-lam (z.1 * z.2)) * Real.exp (lam (z.1 * z.2))) * (z.1 * z.2) := by ring
    _ = z.1 * z.2 := by rw [← Real.exp_add]; simp

/-- Exact `n`-step iterate of the nonlinear hyperbolic normal form `N`. -/
theorem nonlinearHypMap_iterate (lam : ℝ → ℝ) (n : ℕ) (x p : ℝ) :
    (nonlinearHypMap lam)^[n] (x, p) =
      (Real.exp (-((n : ℝ) * lam (x * p))) * x, Real.exp ((n : ℝ) * lam (x * p)) * p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, nonlinearHypMap_apply]
    have hinv : Real.exp (-((n : ℝ) * lam (x * p))) * x *
        (Real.exp ((n : ℝ) * lam (x * p)) * p) = x * p := by
      calc Real.exp (-((n : ℝ) * lam (x * p))) * x * (Real.exp ((n : ℝ) * lam (x * p)) * p)
          = (Real.exp (-((n : ℝ) * lam (x * p))) * Real.exp ((n : ℝ) * lam (x * p))) *
              (x * p) := by ring
        _ = x * p := by rw [← Real.exp_add]; simp
    rw [hinv]
    ext <;> dsimp only <;> [rw [← mul_assoc, ← Real.exp_add]; rw [← mul_assoc, ← Real.exp_add]] <;>
      congr 2 <;> push_cast <;> ring

/-- Exact `2 × 2` Jacobian `DN^n(X, P)` of the nonlinear hyperbolic normal form. -/
noncomputable def nonlinearHypJacobian (lam lam' : ℝ → ℝ) (n : ℕ) (X P : ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  let s := (n : ℝ) * lam' (X * P)
  let eNeg := Real.exp (-((n : ℝ) * lam (X * P)))
  let ePos := Real.exp ((n : ℝ) * lam (X * P))
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ eNeg * (1 - s * X * P))
    (Matrix.of fun _ _ ↦ eNeg * (-(s * X ^ 2))) (Matrix.of fun _ _ ↦ ePos * (s * P ^ 2))
    (Matrix.of fun _ _ ↦ ePos * (1 + s * X * P))

theorem nonlinearHypJacobian_def (lam lam' : ℝ → ℝ) (n : ℕ) (X P : ℝ) :
    nonlinearHypJacobian lam lam' n X P =
      let s := (n : ℝ) * lam' (X * P)
      let eNeg := Real.exp (-((n : ℝ) * lam (X * P)))
      let ePos := Real.exp ((n : ℝ) * lam (X * P))
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ eNeg * (1 - s * X * P))
        (Matrix.of fun _ _ ↦ eNeg * (-(s * X ^ 2))) (Matrix.of fun _ _ ↦ ePos * (s * P ^ 2))
        (Matrix.of fun _ _ ↦ ePos * (1 + s * X * P)) := by rw [nonlinearHypJacobian]

/-- Symplecticity `nonlinearHypJacobian lam lam' n X P ∈ Sp(1, ℝ)`. -/
theorem nonlinearHypJacobian_mem_symplecticGroup (lam lam' : ℝ → ℝ) (n : ℕ) (X P : ℝ) :
    nonlinearHypJacobian lam lam' n X P ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [SymplecticGroup.mem_iff']; ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonlinearHypJacobian_def, Matrix.J, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.one_apply, Real.exp_neg] <;>
    field_simp [(Real.exp_pos ((n : ℝ) * lam (X * P))).ne'] <;> ring

/-- Fréchet derivative of `(nonlinearHypMap lam)^[n]` identified with `nonlinearHypJacobian`. -/
theorem hasFDerivAt_nonlinearHypMap_iterate {lam lam' : ℝ → ℝ} {X P : ℝ}
    (hlam : HasDerivAt lam (lam' (X * P)) (X * P)) (n : ℕ) :
    let s := (n : ℝ) * lam' (X * P)
    let eNeg := Real.exp (-((n : ℝ) * lam (X * P)))
    let ePos := Real.exp ((n : ℝ) * lam (X * P))
    let df : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((eNeg * (1 - s * X * P)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (eNeg * (-(s * X ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ePos * (s * P ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ePos * (1 + s * X * P)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt (fun z ↦ (nonlinearHypMap lam)^[n] z) df (X, P) ∧
      nonlinearHypJacobian lam lam' n X P =
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (df (1, 0)).1) (Matrix.of fun _ _ ↦ (df (0, 1)).1)
          (Matrix.of fun _ _ ↦ (df (1, 0)).2) (Matrix.of fun _ _ ↦ (df (0, 1)).2) := by
  dsimp only
  let s := (n : ℝ) * lam' (X * P)
  let eNeg := Real.exp (-((n : ℝ) * lam (X * P))); let ePos := Real.exp ((n : ℝ) * lam (X * P))
  let df1 : (ℝ × ℝ) →L[ℝ] ℝ := (eNeg * (1 - s * X * P)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (eNeg * (-(s * X ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let df2 : (ℝ × ℝ) →L[ℝ] ℝ := (ePos * (s * P ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (ePos * (1 + s * X * P)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfun : (fun z : ℝ × ℝ ↦ (nonlinearHypMap lam)^[n] z) = fun z ↦
      (Real.exp (-((n : ℝ) * lam (z.1 * z.2))) * z.1,
        Real.exp ((n : ℝ) * lam (z.1 * z.2)) * z.2) := by
    ext1 z; exact nonlinearHypMap_iterate lam n z.1 z.2
  have hprod : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * z.2)
      (P • ContinuousLinearMap.fst ℝ ℝ ℝ + X • ContinuousLinearMap.snd ℝ ℝ ℝ) (X, P) :=
    (hasFDerivAt_fst.fun_mul hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
  have hl : HasFDerivAt (fun z : ℝ × ℝ ↦ (n : ℝ) * lam (z.1 * z.2))
      (((n : ℝ) * lam' (X * P)) •
        (P • ContinuousLinearMap.fst ℝ ℝ ℝ + X • ContinuousLinearMap.snd ℝ ℝ ℝ)) (X, P) :=
    ((hlam.comp_hasFDerivAt (X, P) hprod).const_mul (n : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.exp (-((n : ℝ) * lam (z.1 * z.2))) * z.1)
      df1 (X, P) :=
    (hl.neg.exp.fun_mul hasFDerivAt_fst).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [df1, s, eNeg, add_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; ring)
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.exp ((n : ℝ) * lam (z.1 * z.2)) * z.2)
      df2 (X, P) :=
    (hl.exp.fun_mul hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [df2, s, ePos, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']; ring)
  refine ⟨hfun ▸ hfst.prodMk hsnd, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [nonlinearHypJacobian_def]

/-- Exact squared Lyapunov error for `nonlinearHypJacobian`. -/
theorem lyapunovErrorSq_nonlinearHypJacobian (lam lam' : ℝ → ℝ) (n : ℕ) (X P : ℝ) :
    lyapunovErrorSq (nonlinearHypJacobian lam lam' n X P) =
      Real.exp (2 * (n : ℝ) * lam (X * P)) *
          ((1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2) +
        Real.exp (-2 * (n : ℝ) * lam (X * P)) *
          ((1 - (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * X ^ 2 * lam' (X * P)) ^ 2) := by
  rw [lyapunovErrorSq_eq_sum_sq, nonlinearHypJacobian_def]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  simp_rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf

/-- Positivity of the repaired leading prefactor `(1 + n X P λ')² + (n P² λ')²`. -/
theorem nonlinearHypLeadFactor_pos (lam' : ℝ → ℝ) (n : ℕ) (X P : ℝ) :
    0 < (1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2 := by
  refine lt_of_le_of_ne (by positivity) (fun h ↦ ?_)
  have h1 : 1 + (n : ℝ) * X * P * lam' (X * P) = 0 := by nlinarith
  have h2 : (n : ℝ) * P ^ 2 * lam' (X * P) = 0 := by nlinarith
  rcases eq_or_ne P 0 with rfl | hP
  · simp at h1
  · have hn0 : (n : ℝ) * lam' (X * P) = 0 := (mul_eq_zero.mp
      (show ((n : ℝ) * lam' (X * P)) * P ^ 2 = 0 by linarith)).resolve_right (pow_ne_zero 2 hP)
    rw [show (n : ℝ) * X * P * lam' (X * P) = ((n : ℝ) * lam' (X * P)) * (X * P) by ring,
      hn0, zero_mul] at h1; norm_num at h1

private lemma nonlinearHypRatio_eq (lam lam' : ℝ → ℝ) (n : ℕ) (X P : ℝ) :
    lyapunovErrorSq (nonlinearHypJacobian lam lam' n X P) /
        (Real.exp (2 * (n : ℝ) * lam (X * P)) *
          ((1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2)) - 1 =
      Real.exp (-4 * lam (X * P) * (n : ℝ)) *
        (((1 - (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * X ^ 2 * lam' (X * P)) ^ 2) /
          ((1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 +
            ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2)) := by
  rw [lyapunovErrorSq_nonlinearHypJacobian, show Real.exp (-2 * (n : ℝ) * lam (X * P)) =
      Real.exp (2 * (n : ℝ) * lam (X * P)) * Real.exp (-4 * lam (X * P) * (n : ℝ)) by
    rw [← Real.exp_add]; congr 1; ring]
  set E := Real.exp (2 * (n : ℝ) * lam (X * P))
  set L := (1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2
  have hL : L ≠ 0 := (nonlinearHypLeadFactor_pos lam' n X P).ne'
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  rw [div_sub_one (mul_ne_zero hE hL), mul_div_assoc', div_eq_div_iff (mul_ne_zero hE hL) hL]; ring

/-- Sharp remainder `O((1 + n²) exp(-4 λ(XP) n))` for the repaired `eq27` formula. -/
theorem isBigO_eq27_sharp (lam lam' : ℝ → ℝ) (X P : ℝ) :
    (fun n : ℕ ↦
      lyapunovErrorSq (nonlinearHypJacobian lam lam' n X P) /
        (Real.exp (2 * (n : ℝ) * lam (X * P)) *
          ((1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 +
            ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2)) - 1)
      =O[atTop] (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) * Real.exp (-4 * lam (X * P) * (n : ℝ))) := by
  set u := lam (X * P); set d := lam' (X * P); set C := 2 + 2 * (X * P * d) ^ 2 + (X ^ 2 * d) ^ 2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 ≤ (1 + (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * P ^ 2 * d) ^ 2 := by
    by_cases hXP : X * P * d = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [show (n : ℝ) * X * P * d = (n : ℝ) * (X * P * d) by ring, hXP, mul_zero, add_zero,
        one_pow]
      linarith [sq_nonneg ((n : ℝ) * P ^ 2 * d)]
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 / |X * P * d|)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hgt : 2 < (n : ℝ) * |X * P * d| := ((div_lt_iff₀ (abs_pos.mpr hXP)).mp hN).trans_le
        (mul_le_mul_of_nonneg_right hnN (abs_nonneg _))
      have habs : 1 ≤ |1 + (n : ℝ) * X * P * d| := by
        have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * (X * P * d)) (-1)
        rw [abs_neg, abs_one, sub_neg_eq_add, add_comm, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
          show 1 + (n : ℝ) * (X * P * d) = 1 + (n : ℝ) * X * P * d by ring] at htri
        linarith only [hgt, htri]
      linarith only [show 1 ≤ (1 + (n : ℝ) * X * P * d) ^ 2 by
        simpa [sq_abs] using sq_le_sq' (by linarith) habs, sq_nonneg ((n : ℝ) * P ^ 2 * d)]
  rw [Asymptotics.isBigO_iff]; refine ⟨C, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  rw [nonlinearHypRatio_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity), abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (1 - (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * X ^ 2 * d) ^ 2),
    abs_of_nonneg (nonlinearHypLeadFactor_pos lam' n X P).le]
  have hdiv_le : ((1 - (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * X ^ 2 * d) ^ 2) /
        ((1 + (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * P ^ 2 * d) ^ 2) ≤ C * (1 + (n : ℝ) ^ 2) := by
    refine (div_le_self (by positivity) (hN n hn)).trans ?_
    nlinarith [sq_nonneg (1 + (n : ℝ) * X * P * d), sq_nonneg (X * P * d),
      sq_nonneg (X ^ 2 * d), sq_nonneg (n : ℝ),
      show ((n : ℝ) * X ^ 2 * d) ^ 2 = (X ^ 2 * d) ^ 2 * (n : ℝ) ^ 2 by ring]
  calc Real.exp (-4 * u * (n : ℝ)) * _ ≤ Real.exp (-4 * u * (n : ℝ)) * (C * (1 + (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
    _ = C * ((1 + (n : ℝ) ^ 2) * Real.exp (-4 * u * (n : ℝ))) := by ring

/-- Repaired `eq27` asymptotic with `O(exp(-2 λ(XP) n))` remainder when `0 < λ(XP)`. -/
theorem isBigO_eq27 {lam lam' : ℝ → ℝ} {X P : ℝ} (hlam : 0 < lam (X * P)) :
    (fun n : ℕ ↦
      lyapunovErrorSq (nonlinearHypJacobian lam lam' n X P) /
        (Real.exp (2 * (n : ℝ) * lam (X * P)) *
          ((1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2)) - 1)
      =O[atTop] (fun n : ℕ ↦ Real.exp (-2 * lam (X * P) * (n : ℝ))) := by
  have hc : 0 < 2 * lam (X * P) := by positivity
  have hnat := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hcomp : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) * Real.exp (-2 * lam (X * P) * (n : ℝ)))
      atTop (𝓝 0) := by
    have hadd := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hnat).add
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hnat).const_mul
        ((2 * lam (X * P)) ^ 2)⁻¹)
    rw [mul_zero, add_zero] at hadd
    refine hadd.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [show -(2 * lam (X * P) * (n : ℝ)) = -2 * lam (X * P) * (n : ℝ) by ring]; field_simp [hc.ne']
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomp.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine (isBigO_eq27_sharp lam lam' X P).trans (Asymptotics.isBigO_iff.mpr ⟨1,
    eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    show -4 * lam (X * P) * (n : ℝ) = -2 * lam (X * P) * (n : ℝ) + -2 * lam (X * P) * (n : ℝ)
      by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hN n hn).le

/-- Sharp `O(exp(-4 λ(XP) n))` remainder for `eq27` whenever `P ≠ 0` or `λ'(X P) = 0`. -/
theorem isBigO_eq27_of_ne_zero {lam lam' : ℝ → ℝ} {X P : ℝ} (hP : P ≠ 0 ∨ lam' (X * P) = 0) :
    (fun n : ℕ ↦
      lyapunovErrorSq (nonlinearHypJacobian lam lam' n X P) /
        (Real.exp (2 * (n : ℝ) * lam (X * P)) *
          ((1 + (n : ℝ) * X * P * lam' (X * P)) ^ 2 + ((n : ℝ) * P ^ 2 * lam' (X * P)) ^ 2)) - 1)
      =O[atTop] (fun n : ℕ ↦ Real.exp (-4 * lam (X * P) * (n : ℝ))) := by
  set u := lam (X * P); set d := lam' (X * P); rw [Asymptotics.isBigO_iff]
  rcases eq_or_ne d 0 with hd | hd
  · refine ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    rw [nonlinearHypRatio_eq]; dsimp only [d] at hd; rw [hd]
    simp [Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
  · have hPn : P ≠ 0 := hP.resolve_right hd
    set c₀ := (P ^ 2 * d) ^ 2
    have hc₀ : 0 < c₀ := sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero 2 hPn) hd)
    set C := (2 + 2 * (X * P * d) ^ 2 + (X ^ 2 * d) ^ 2) / min 1 c₀
    refine ⟨C, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden_ge : min 1 c₀ * (n : ℝ) ^ 2 ≤
        (1 + (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * P ^ 2 * d) ^ 2 := by
      have h1 : c₀ * (n : ℝ) ^ 2 = ((n : ℝ) * P ^ 2 * d) ^ 2 := by simp [c₀]; ring
      linarith [sq_nonneg (1 + (n : ℝ) * X * P * d),
        mul_le_mul_of_nonneg_right (min_le_right 1 c₀) (sq_nonneg (n : ℝ))]
    have hnum_le : (1 - (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * X ^ 2 * d) ^ 2 ≤
        (2 + 2 * (X * P * d) ^ 2 + (X ^ 2 * d) ^ 2) * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (1 + (n : ℝ) * X * P * d), sq_nonneg (X * P * d),
        show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith,
        show ((n : ℝ) * X ^ 2 * d) ^ 2 = (X ^ 2 * d) ^ 2 * (n : ℝ) ^ 2 by ring]
    have hq_le : ((1 - (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * X ^ 2 * d) ^ 2) /
        ((1 + (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * P ^ 2 * d) ^ 2) ≤ C := by
      rw [div_le_iff₀ (nonlinearHypLeadFactor_pos lam' n X P)]
      have hCeq : C * min 1 c₀ = 2 + 2 * (X * P * d) ^ 2 + (X ^ 2 * d) ^ 2 := by
        dsimp only [C]; field_simp [(lt_min zero_lt_one hc₀).ne']
      calc (1 - (n : ℝ) * X * P * d) ^ 2 + ((n : ℝ) * X ^ 2 * d) ^ 2
          ≤ C * (min 1 c₀ * (n : ℝ) ^ 2) := by rw [← mul_assoc, hCeq]; exact hnum_le
        _ ≤ C * _ := mul_le_mul_of_nonneg_left hden_ge (by positivity)
    rw [nonlinearHypRatio_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (div_nonneg (by positivity) (nonlinearHypLeadFactor_pos lam' n X P).le)]
    calc Real.exp (-4 * u * (n : ℝ)) * _ ≤ Real.exp (-4 * u * (n : ℝ)) * C :=
          mul_le_mul_of_nonneg_left hq_le (Real.exp_pos _).le
      _ = C * Real.exp (-4 * u * (n : ℝ)) := mul_comm _ _

/-- Counterexample along `X = 0, P = 1` showing the printed `eq27` formula diverges to `+∞`
relative to `E_{L,n}^2` when `(n P^2 λ')^2` is omitted. -/
theorem eq27_paper_counterexample_zero_x :
    let lam : ℝ → ℝ := fun u ↦ 1 + u
    let lam' : ℝ → ℝ := fun _ ↦ 1
    (Tendsto (fun n : ℕ ↦ lyapunovErrorSq (nonlinearHypJacobian lam lam' n 0 1) /
        (Real.exp (2 * (n : ℝ) * lam (0 * 1)) * (1 + (n : ℝ) * 0 * 1 * lam' (0 * 1)) ^ 2))
      atTop atTop) ∧
    ¬ Tendsto (fun n : ℕ ↦ lyapunovErrorSq (nonlinearHypJacobian lam lam' n 0 1) /
        (Real.exp (2 * (n : ℝ) * lam (0 * 1)) * (1 + (n : ℝ) * 0 * 1 * lam' (0 * 1)) ^ 2))
      atTop (𝓝 1) := by
  dsimp only
  have heq : (fun n : ℕ ↦
      lyapunovErrorSq (nonlinearHypJacobian (fun u ↦ 1 + u) (fun _ ↦ 1) n 0 1) /
        (Real.exp (2 * (n : ℝ) * (1 + 0 * 1)) * (1 + (n : ℝ) * 0 * 1 * 1) ^ 2)) =
      fun n : ℕ ↦ 1 + (n : ℝ) ^ 2 + Real.exp (-4 * (n : ℝ)) := by
    ext n; rw [lyapunovErrorSq_nonlinearHypJacobian]
    simp only [mul_zero, add_zero, one_pow, mul_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [show Real.exp (-2 * (n : ℝ)) = Real.exp (2 * (n : ℝ)) * Real.exp (-4 * (n : ℝ)) by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.exp_pos (2 * (n : ℝ))).ne']
  rw [heq]
  have hlim : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) ^ 2 + Real.exp (-4 * (n : ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      dsimp only [Function.comp_apply]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le zero_le_one le_rfl) (Real.exp_pos _).le)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  exact ⟨hlim, not_tendsto_nhds_of_tendsto_atTop hlim 1⟩

/-- Counterexample at `X = 1, P = 1` showing the printed `eq27` ratio converges to `2 ≠ 1` when
`(n P^2 λ')^2` is omitted. -/
theorem eq27_paper_counterexample_diag :
    let lam : ℝ → ℝ := fun u ↦ 1 + u
    let lam' : ℝ → ℝ := fun _ ↦ 1
    (Tendsto (fun n : ℕ ↦ lyapunovErrorSq (nonlinearHypJacobian lam lam' n 1 1) /
        (Real.exp (2 * (n : ℝ) * lam (1 * 1)) * (1 + (n : ℝ) * 1 * 1 * lam' (1 * 1)) ^ 2))
      atTop (𝓝 2)) ∧
    ¬ Tendsto (fun n : ℕ ↦ lyapunovErrorSq (nonlinearHypJacobian lam lam' n 1 1) /
        (Real.exp (2 * (n : ℝ) * lam (1 * 1)) * (1 + (n : ℝ) * 1 * 1 * lam' (1 * 1)) ^ 2))
      atTop (𝓝 1) := by
  dsimp only
  have heq : (fun n : ℕ ↦
      lyapunovErrorSq (nonlinearHypJacobian (fun u ↦ 1 + u) (fun _ ↦ 1) n 1 1) /
        (Real.exp (2 * (n : ℝ) * (1 + 1 * 1)) * (1 + (n : ℝ) * 1 * 1 * 1) ^ 2)) =
      fun n : ℕ ↦ 1 + ((n : ℝ) / (1 + (n : ℝ))) ^ 2 +
        Real.exp (-8 * (n : ℝ)) *
          (((1 - (n : ℝ)) / (1 + (n : ℝ))) ^ 2 + ((n : ℝ) / (1 + (n : ℝ))) ^ 2) := by
    ext n; rw [lyapunovErrorSq_nonlinearHypJacobian]
    have hp : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    rw [show Real.exp (-2 * (n : ℝ) * (1 + 1 * 1)) =
        Real.exp (2 * (n : ℝ) * (1 + 1 * 1)) * Real.exp (-8 * (n : ℝ)) by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [hp.ne', (Real.exp_pos (2 * (n : ℝ) * (1 + 1 * 1))).ne']
  rw [heq]
  have h1n : Tendsto (fun n : ℕ ↦ (n : ℝ) / (1 + (n : ℝ))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ)⁻¹ + 1)) atTop (𝓝 ((1 : ℝ) / (0 + 1))) :=
      tendsto_const_nhds.div
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add tendsto_const_nhds)
        (by norm_num)
    rw [zero_add, div_one] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0, (by positivity : (1 : ℝ) + (n : ℝ) ≠ 0)]⟩)
  have h2n : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)) / (1 + (n : ℝ))) atTop (𝓝 (-1)) := by
    have hsub : (fun n : ℕ ↦ (1 - (n : ℝ)) / (1 + (n : ℝ))) =
        fun n : ℕ ↦ 1 - 2 * ((n : ℝ) / (1 + (n : ℝ))) := by
      ext n; field_simp [(by positivity : (1 : ℝ) + (n : ℝ) ≠ 0)]; ring
    rw [hsub]
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1n.const_mul 2)
    rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num] at h0; exact h0
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-8 * (n : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8))
  have hlim2 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) / (1 + (n : ℝ))) ^ 2 +
      Real.exp (-8 * (n : ℝ)) *
        (((1 - (n : ℝ)) / (1 + (n : ℝ))) ^ 2 + ((n : ℝ) / (1 + (n : ℝ))) ^ 2)) atTop (𝓝 2) := by
    have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).add (h1n.pow 2)).add
      (hexp.mul ((h2n.pow 2).add (h1n.pow 2)))
    rw [show (1 : ℝ) + 1 ^ 2 + 0 * ((-1) ^ 2 + 1 ^ 2) = 2 by norm_num] at h0; exact h0
  exact ⟨hlim2, fun h1 ↦ by have : (2 : ℝ) = 1 := tendsto_nhds_unique hlim2 h1; norm_num at this⟩

end HyperbolicMaps

end

end Papers.arxiv_2101_04589
