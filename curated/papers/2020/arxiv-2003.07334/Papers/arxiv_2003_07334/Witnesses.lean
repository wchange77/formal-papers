module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Brüggemann and Robert R. Bitmead, "Exponential convergence of recursive least squares with
forgetting factor for multiple-output systems", arXiv:2003.07334,
https://arxiv.org/abs/2003.07334v1. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2003_07334.Convergence

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2003.07334`)

Non-degenerate multiple-output (`Fin 2` parameters, `Fin 2` outputs) instantiation of the RLSFF
cost-minimization, exponential convergence, and bounded-noise theorems with non-diagonal
positive-definite matrices $T$ and $P_{-1}$ and alternating rank-1 regressors $\psi_k$ that are
singular at every individual step yet uniformly persistently exciting over windows of length
$S = 1$.

## Main declarations

* `witnessOutputWeight`: non-diagonal symmetric positive-definite $2 \times 2$ output weight $T$.
* `witnessInitCov`: non-diagonal symmetric positive-definite $2 \times 2$ initial covariance
  $P_{-1}$.
* `witnessRegressor`: alternating rank-1 $2 \times 2$ regressor sequence $\psi_k$.
* `witnessRegressor_isPEWith`, `witnessRegressor_isPE`: joint satisfiability of uniform
  persistence of excitation (`S = 1`, `α = 1`, `β = 1`) on `witnessRegressor`.
* `witness_mimo_rls_joint_satisfiability`: joint instantiation of `posDef_rlsGram`,
  `isMinOn_rlsRegWeightedCost_iff_eq_rlsEstimate`,
  `isMinOn_rlsWeightedCost_iff_eq_theta_of_posDef`, `rlsError_exp_convergence`, and
  `rlsError_bounded_noise_ball` on the non-diagonal $2 \times 2$ MIMO system.

## Source correspondence

From `autosam.tex` (`arXiv:2003.07334v1`):

* , , , and
  Remark (lines 136–166, 230–235, 332–333): `witness_mimo_rls_joint_satisfiability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2003_07334

open Matrix

open scoped MatrixOrder

section MultiOutputWitness

/-- Non-diagonal $2 \times 2$ output weighting matrix $T = \begin{pmatrix} 2 & 1 \\ 1 & 2
\end{pmatrix}$. -/
def witnessOutputWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Non-diagonal $2 \times 2$ initial covariance matrix $P_{-1} = \begin{pmatrix} 3 & 1 \\ 1 & 3
\end{pmatrix}$. -/
def witnessInitCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 else 1

/-- Alternating rank-1 $2 \times 2$ regressor sequence $\psi_k$: $\mathrm{diag}(1, 0)$ for even
$k$ and $\mathrm{diag}(0, 1)$ for odd $k$. -/
def witnessRegressor (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j ∧ i.val = k % 2 then 1 else 0

private lemma posDef_two_by_two_diag_off {a b : ℝ} (ha : |b| < a) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  · simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    have h1 : 0 ≤ (x 0) ^ 2 + (x 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    have hpos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      rcases hne with h0 | h1'
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
    have hab : |2 * (x 0 * x 1)| ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
    have hb_lt : |b| < a := ha
    have hcross : -b * (2 * (x 0 * x 1)) ≤ |b| * ((x 0) ^ 2 + (x 1) ^ 2) := by
      calc
        -b * (2 * (x 0 * x 1)) ≤ |-b * (2 * (x 0 * x 1))| := le_abs_self _
        _ = |b| * |2 * (x 0 * x 1)| := by rw [abs_mul, abs_neg]
        _ ≤ |b| * ((x 0) ^ 2 + (x 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hab (abs_nonneg b)
    nlinarith

/-- `witnessOutputWeight` is symmetric positive definite. -/
theorem witnessOutputWeight_posDef : witnessOutputWeight.PosDef :=
  posDef_two_by_two_diag_off (by norm_num)

/-- `witnessInitCov` is symmetric positive definite. -/
theorem witnessInitCov_posDef : witnessInitCov.PosDef :=
  posDef_two_by_two_diag_off (by norm_num)

private lemma witnessRegressor_mul_transpose_even {k : ℕ} (hk : k % 2 = 0) :
    witnessRegressor k * (witnessRegressor k)ᵀ =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessRegressor, Matrix.mul_apply, hk]

private lemma witnessRegressor_mul_transpose_odd {k : ℕ} (hk : k % 2 = 1) :
    witnessRegressor k * (witnessRegressor k)ᵀ =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessRegressor, Matrix.mul_apply, hk]

/-- Over every window of length `S = 1`, `witnessRegressor` sums to the identity matrix, so
`IsPersistentlyExcitingWith witnessRegressor 1 1 1` holds. -/
theorem witnessRegressor_isPEWith :
    IsPersistentlyExcitingWith witnessRegressor 1 1 1 := by
  rw [isPersistentlyExcitingWith_iff]
  intro j
  have hIcc : Finset.Icc j (j + 1) = {j, j + 1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum :
      ∑ i ∈ Finset.Icc j (j + 1), witnessRegressor i * (witnessRegressor i)ᵀ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hIcc, Finset.sum_pair (by omega)]
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
    rcases hmod with h0 | h1
    · have h1' : (j + 1) % 2 = 1 := by omega
      rw [witnessRegressor_mul_transpose_even h0, witnessRegressor_mul_transpose_odd h1']
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.of_apply]
    · have h0' : (j + 1) % 2 = 0 := by omega
      rw [witnessRegressor_mul_transpose_odd h1, witnessRegressor_mul_transpose_even h0']
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.of_apply]
  rw [hsum, one_smul]
  exact ⟨le_rfl, le_rfl⟩

/-- `witnessRegressor` is uniformly persistently exciting. -/
theorem witnessRegressor_isPE : IsPersistentlyExciting witnessRegressor :=
  witnessRegressor_isPEWith.isPersistentlyExciting zero_lt_one zero_lt_one

/-- **Intended-domain non-vacuity witness**: on the non-diagonal $2 \times 2$ MIMO system
`(witnessRegressor, witnessOutputWeight, witnessInitCov, lam = 1 / 2)` with true parameter
`θ = ![1, 2]` and initial estimate `θ₀ = 0`, all standing hypotheses hold jointly and yield
Gram positive definiteness for $k \ge 2$, unique regularized and unregularized cost minimization,
noiseless exponential convergence, and bounded-noise asymptotic ball convergence. -/
theorem witness_mimo_rls_joint_satisfiability :
    let ψ := witnessRegressor
    let T := witnessOutputWeight
    let P_init := witnessInitCov
    let lam : ℝ := 1 / 2
    let θ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let θ₀ : Fin 2 → ℝ := 0
    let y : ℕ → (Fin 2 → ℝ) := fun k ↦
      match k with
      | 0 => 0
      | k + 1 => rlsOutput ψ θ k
    0 < lam ∧ lam < 1 ∧ T.PosDef ∧ P_init.PosDef ∧ IsPersistentlyExciting ψ ∧
      (∀ k ≥ 2, (rlsGram ψ T lam k).PosDef) ∧
      (∀ k ϑ, IsMinOn (rlsRegWeightedCost ψ y T lam P_init θ₀ k) Set.univ ϑ ↔
        ϑ = rlsEstimate ψ y T lam P_init θ₀ k) ∧
      (∀ k ≥ 2, ∀ ϑ, IsMinOn (rlsWeightedCost ψ y T lam k) Set.univ ϑ ↔ ϑ = θ) ∧
      (∃ _S : ℕ, ∃ γ > (0 : ℝ), ∀ k : ℕ,
        rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k ≤
          γ * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀))) ∧
      (∃ C_noise > (0 : ℝ), ∀ {y_noisy v : ℕ → (Fin 2 → ℝ)} {δ : ℝ},
        0 ≤ δ →
        (∀ k, y_noisy (k + 1) = rlsOutput ψ θ k + v (k + 1)) →
        (∀ k, ‖v (k + 1)‖ ≤ δ) →
        ∀ {ε : ℝ}, 0 < ε →
          ∀ᶠ k in Filter.atTop,
            ‖rlsError ψ y_noisy T lam P_init θ θ₀ k‖ ≤ C_noise * δ + ε) := by
  dsimp only
  let ψ := witnessRegressor
  let T := witnessOutputWeight
  let P_init := witnessInitCov
  let lam : ℝ := 1 / 2
  let θ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let θ₀ : Fin 2 → ℝ := 0
  let y : ℕ → (Fin 2 → ℝ) := fun k ↦
    match k with
    | 0 => 0
    | k + 1 => rlsOutput ψ θ k
  have hy : ∀ k, y (k + 1) = rlsOutput ψ θ k := fun _ ↦ rfl
  refine ⟨by norm_num, by norm_num, witnessOutputWeight_posDef, witnessInitCov_posDef,
    witnessRegressor_isPE, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact posDef_rlsGram witnessOutputWeight_posDef (by norm_num) zero_lt_one
      witnessRegressor_isPEWith hk
  · intro k ϑ
    exact isMinOn_rlsRegWeightedCost_iff_eq_rlsEstimate witnessOutputWeight_posDef
      witnessInitCov_posDef (by norm_num) k ϑ
  · intro k hk ϑ
    exact isMinOn_rlsWeightedCost_iff_eq_theta_of_posDef hy witnessOutputWeight_posDef
      (by norm_num) zero_lt_one witnessRegressor_isPEWith hk ϑ
  · exact rlsError_exp_convergence hy witnessOutputWeight_posDef witnessInitCov_posDef
      (by norm_num) (by norm_num) witnessRegressor_isPE θ₀
  · obtain ⟨C_noise, hC, hball⟩ := rlsError_bounded_noise_ball (ψ := ψ) (lam := lam)
      witnessOutputWeight_posDef witnessInitCov_posDef (by norm_num) (by norm_num)
      witnessRegressor_isPE
    exact ⟨C_noise, hC, fun {y_noisy v δ} hδ hy_n hv {ε} hε ↦ hball hδ hy_n hv θ₀ hε⟩

end MultiOutputWitness

end Papers.arxiv_2003_07334
