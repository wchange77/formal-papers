module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01729.Duality

/-!
# Regularized Residual Solver Core: Algorithm 4, Small-`p` Regime, and Large-`p` Invariant

This module defines Algorithm 4 (`\ressolver`) and its parameters (`smallPRegime`,
`residualKappa`, `residualThresh`, `residualInitSmall`, `residualInitLarge`, `residualGamma`,
`residualAlpha`, `residualNextR`, `ResidualOutcome`, `residualLoop`, `runResidualSolver`,
`residualMaxSteps`) and proves the core correctness results: `residual_l2_part`,
`residual_small_p`, `residual_invariant`, the Case 1 counterexample
`lem_high_case1_counterexample`, the repaired Case 1 bound `residual_high_case1`, and the
Case-3 dual certificate `residual_high_dual_solution`. Convergence bounds and the full guarantee
live in `Papers.arxiv_2510_01729.ResidualSolver`.

## Main declarations

- **Regime and Algorithm 4**: `smallPRegime`, `residualKappa`, `residualThresh`,
  `residualInitSmall`, `residualInitLarge`, `residualGamma`, `residualAlpha`, `residualNextR`,
  `ResidualOutcome`, `residualLoop`, `runResidualSolver`, `residualMaxSteps`.
- **Core correctness lemmas**: `residual_l2_part`, `residual_small_p`, `residual_invariant`,
  `lem_high_case1_counterexample`, `residual_high_case1`, `residual_high_dual_solution`.

## Source correspondence

- `high-precision.tex:60-116` (Algorithm 4) and `omitted-proofs.tex:467-594` (`arXiv:2510.01729v1`):
  - `omitted-proofs.tex:467-473` (Lemma E.3): `residual_small_p`.
  - `omitted-proofs.tex:485-497` (Lemma E.5): `residual_l2_part`.
  - `omitted-proofs.tex:527-550` (Lemma E.6): `residual_invariant`.
  - `omitted-proofs.tex:552-556` (Lemma E.7): `lem_high_case1_counterexample`,
    `residual_high_case1`.
  - `omitted-proofs.tex:577-594` (Lemma E.8): `residual_high_dual_solution`.

## Source notes

- `omitted-proofs.tex:554` states Lemma E.7 with `≤ 2M` while Algorithm 4 line 90
  and the proof at line 560 use `≤ 2M^2`; `lem_high_case1_counterexample` refutes the `≤ 2M`
  statement and `residual_high_case1` proves the repaired `≤ 2M^2` rule.
- Algorithm 4 line 114 returns `r^{(T)}` unnormalized, whereas the output specification at line 70
  requires `‖r‖_q = 1`; `runResidualSolver` normalizes Case 3 outputs to `(‖r‖_q)⁻¹ • r`.
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set Topology
open scoped BigOperators Matrix

/-! ### 1. Regime, Parameters, and Algorithm 4 Definitions -/

section AlgorithmDefs

/-- Small-`p` regime `n ≤ 2 ∨ p ≤ log₂ n / (log₂ n - 1)` guarding `n ≤ 2` (`log₂ 2 - 1 = 0`). -/
def smallPRegime (n : ℕ) (p : ℝ) : Prop :=
  n ≤ 2 ∨ p ≤ log₂ (n : ℝ) / (log₂ (n : ℝ) - 1)

/-- Noncomputable decidability instance for `smallPRegime`. -/
noncomputable instance instDecidableSmallPRegime (n : ℕ) (p : ℝ) :
    Decidable (smallPRegime n p) :=
  inferInstanceAs (Decidable (n ≤ 2 ∨ p ≤ log₂ (n : ℝ) / (log₂ (n : ℝ) - 1)))

/-- Definitional characterization of `smallPRegime`. -/
theorem smallPRegime_def (n : ℕ) (p : ℝ) :
    smallPRegime n p ↔ n ≤ 2 ∨ p ≤ log₂ (n : ℝ) / (log₂ (n : ℝ) - 1) := by rfl

/-- `p = 1` always lies in `smallPRegime`. -/
theorem smallPRegime_one (n : ℕ) : smallPRegime n 1 := by
  by_cases hn : n ≤ 2
  · exact Or.inl hn
  · right
    have hlog : 1 < log₂ (n : ℝ) := by
      rw [log₂_def, one_lt_div (Real.log_pos (by norm_num))]
      exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < n))
    rw [le_div_iff₀ (sub_pos.mpr hlog)]
    linarith

/-- Condition number `κ` in `ResidualSolver` (`high-precision.tex:27-30`,
`omitted-proofs.tex:416-418`): `1` in `smallPRegime` and `p / (p - 1)` otherwise. -/
noncomputable def residualKappa (n : ℕ) (p : ℝ) : ℝ :=
  if smallPRegime n p then 1 else p / (p - 1)

/-- Definitional formula for `residualKappa`. -/
theorem residualKappa_def (n : ℕ) (p : ℝ) :
    residualKappa n p = if smallPRegime n p then 1 else p / (p - 1) := by rfl

/-- In `smallPRegime n p` with `1 < p` and `3 ≤ n`, `log₂ n ≤ p / (p - 1)`. -/
theorem log₂_le_div_of_smallPRegime {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 1 < p)
    (hsm : smallPRegime n p) : log₂ (n : ℝ) ≤ p / (p - 1) := by
  have hle : p ≤ log₂ (n : ℝ) / (log₂ (n : ℝ) - 1) := hsm.resolve_left (by omega)
  have hlog : 1 < log₂ (n : ℝ) := by
    rw [log₂_def, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < n))
  have h1 : p * (log₂ (n : ℝ) - 1) ≤ log₂ (n : ℝ) := (le_div_iff₀ (sub_pos.mpr hlog)).mp hle
  rw [le_div_iff₀ (sub_pos.mpr hp)]
  nlinarith

/-- Outside `smallPRegime n p` with `1 ≤ p`, we have `3 ≤ n`, `1 < p`, `1 < q`, and
`q < log₂ n` where `q = p / (p - 1)`. -/
theorem not_smallPRegime_props {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hbig : ¬ smallPRegime n p) :
    3 ≤ n ∧ 1 < p ∧ 1 < p / (p - 1) ∧ p / (p - 1) < log₂ (n : ℝ) := by
  rw [smallPRegime_def, not_or, not_le, not_le] at hbig
  have hn3 : 3 ≤ n := by omega
  have hlog : 1 < log₂ (n : ℝ) := by
    rw [log₂_def, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < n))
  have hp1 : 1 < p := lt_of_le_of_ne hp fun h ↦ by
    subst h
    have := smallPRegime_one n
    rw [smallPRegime_def] at this
    rcases this with h | h <;> linarith
  have hq1 : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hmul : log₂ (n : ℝ) < p * (log₂ (n : ℝ) - 1) := (div_lt_iff₀ (sub_pos.mpr hlog)).mp hbig.2
  have hqlog : p / (p - 1) < log₂ (n : ℝ) := by
    rw [div_lt_iff₀ (sub_pos.mpr hp1)]
    nlinarith
  exact ⟨hn3, hp1, hq1, hqlog⟩

/-- `1 ≤ residualKappa n p` for `1 ≤ p`. -/
theorem one_le_residualKappa (n : ℕ) {p : ℝ} (hp : 1 ≤ p) : 1 ≤ residualKappa n p := by
  rw [residualKappa_def]
  split_ifs with h
  · exact le_rfl
  · exact (not_smallPRegime_props hp h).2.2.1.le

/-- Threshold `S = n ^ (2 / (2 * q + 1))` separating small and large weight updates. -/
noncomputable def residualThresh (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) ^ (2 / (2 * q + 1))

/-- Definitional formula for `residualThresh`. -/
theorem residualThresh_def (n : ℕ) (q : ℝ) :
    residualThresh n q = (n : ℝ) ^ (2 / (2 * q + 1)) := by rfl

/-- Initial dual vector in `smallPRegime` (`high-precision.tex:74`). -/
noncomputable def residualInitSmall (n : ℕ) (p : ℝ) : Fin n → ℝ :=
  if p = 1 then fun _ ↦ 1 else fun _ ↦ (n : ℝ) ^ (-(1 / (p / (p - 1))))

/-- Definitional formula for `residualInitSmall`. -/
theorem residualInitSmall_def (n : ℕ) (p : ℝ) :
    residualInitSmall n p =
      if p = 1 then fun _ ↦ 1 else fun _ ↦ (n : ℝ) ^ (-(1 / (p / (p - 1)))) := by rfl

/-- Initial dual vector outside `smallPRegime` (`high-precision.tex:82`). -/
noncomputable def residualInitLarge (n : ℕ) (q : ℝ) : Fin n → ℝ :=
  fun _ ↦ (2 * q - 1) / (2 * q * (n : ℝ) ^ (1 / q))

/-- Definitional formula for `residualInitLarge`. -/
theorem residualInitLarge_def (n : ℕ) (q : ℝ) :
    residualInitLarge n q = fun _ ↦ (2 * q - 1) / (2 * q * (n : ℝ) ^ (1 / q)) := by rfl

/-- Repaired coordinate scaling factor `γ_i` with `2 * M ^ 2` threshold (`high-precision.tex:89-92`,
`omitted-proofs.tex:560`). -/
noncomputable def residualGamma {n : ℕ} (r x : Fin n → ℝ) (q M : ℝ) (i : Fin n) : ℝ :=
  if 2 * M ^ 2 ≤ lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1) then
    (lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1)) / M ^ 2
  else 1

/-- Definitional formula for `residualGamma`. -/
theorem residualGamma_def {n : ℕ} (r x : Fin n → ℝ) (q M : ℝ) (i : Fin n) :
    residualGamma r x q M i =
      if 2 * M ^ 2 ≤ lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1) then
        (lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1)) / M ^ 2
      else 1 := by rfl

/-- Coordinate multiplier `α_i = γ_i ^ (1 / q)` (`high-precision.tex:94`). -/
noncomputable def residualAlpha {n : ℕ} (r x : Fin n → ℝ) (q M : ℝ) (i : Fin n) : ℝ :=
  residualGamma r x q M i ^ (1 / q)

/-- Definitional formula for `residualAlpha`. -/
theorem residualAlpha_def {n : ℕ} (r x : Fin n → ℝ) (q M : ℝ) (i : Fin n) :
    residualAlpha r x q M i = residualGamma r x q M i ^ (1 / q) := by rfl

/-- Updated dual weight vector `r' = α * r` (`high-precision.tex:99`). -/
noncomputable def residualNextR {n : ℕ} (r x : Fin n → ℝ) (q M : ℝ) : Fin n → ℝ :=
  fun i ↦ residualAlpha r x q M i * r i

/-- Definitional formula for `residualNextR`. -/
theorem residualNextR_def {n : ℕ} (r x : Fin n → ℝ) (q M : ℝ) :
    residualNextR r x q M = fun i ↦ residualAlpha r x q M i * r i := by rfl

/-- Outcome of `runResidualSolver`: primal iterate, dual infeasibility certificate, or
incomplete (if step budget is exhausted before termination). -/
inductive ResidualOutcome (n : ℕ) where
  | primal (x : Fin n → ℝ)
  | dual (r : Fin n → ℝ)
  | incomplete

/-- Bounded-fuel loop implementing the `while` loop of Algorithm 4 (`high-precision.tex:85-115`),
normalizing Case 3 outputs to `(lpNormVec q r)⁻¹ • r` so `‖r‖_q = 1`. -/
noncomputable def residualLoop {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) (θ : Fin n → ℝ) (M : ℝ) :
    ℕ → (Fin n → ℝ) → (Fin n → ℝ) → ℕ → ResidualOutcome n
  | 0, r, _, _ =>
      let q := p / (p - 1)
      if lpNormVec q r ≤ 1 then .incomplete else .dual ((lpNormVec q r)⁻¹ • r)
  | k + 1, r, s, t' =>
      let q := p / (p - 1)
      if lpNormVec q r ≤ 1 then
        let x := energyMinimizer A b (r + θ)
        let α := residualAlpha r x q M
        if ∀ i, α i = 1 then .primal x
        else
          let rNext := residualNextR r x q M
          let smallStep := ∀ i, α i ≤ residualThresh n q
          let sNext := if smallStep then s + x else s
          let t'Next := if smallStep then t' + 1 else t'
          if 0 < t'Next ∧ lpNormVec (2 * p) ((t'Next : ℝ)⁻¹ • sNext) ≤ 2 * M then
            .primal ((t'Next : ℝ)⁻¹ • sNext)
          else
            residualLoop A b p θ M k rNext sNext t'Next
      else .dual ((lpNormVec q r)⁻¹ • r)

/-- Zero-fuel clause of `residualLoop`. -/
theorem residualLoop_zero {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) (θ : Fin n → ℝ) (M : ℝ) (r s : Fin n → ℝ) (t' : ℕ) :
    residualLoop A b p θ M 0 r s t' =
      if lpNormVec (p / (p - 1)) r ≤ 1 then .incomplete
      else .dual ((lpNormVec (p / (p - 1)) r)⁻¹ • r) := by rfl

/-- Recursive step clause of `residualLoop`. -/
theorem residualLoop_succ {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) (θ : Fin n → ℝ) (M : ℝ) (k : ℕ) (r s : Fin n → ℝ) (t' : ℕ) :
    residualLoop A b p θ M (k + 1) r s t' =
      let q := p / (p - 1)
      if lpNormVec q r ≤ 1 then
        let x := energyMinimizer A b (r + θ)
        let α := residualAlpha r x q M
        if ∀ i, α i = 1 then .primal x
        else
          let rNext := residualNextR r x q M
          let smallStep := ∀ i, α i ≤ residualThresh n q
          let sNext := if smallStep then s + x else s
          let t'Next := if smallStep then t' + 1 else t'
          if 0 < t'Next ∧ lpNormVec (2 * p) ((t'Next : ℝ)⁻¹ • sNext) ≤ 2 * M then
            .primal ((t'Next : ℝ)⁻¹ • sNext)
          else
            residualLoop A b p θ M k rNext sNext t'Next
      else .dual ((lpNormVec q r)⁻¹ • r) := by rfl

/-- Algorithm 4 (`\ressolver(p, A, b, θ, M)`) with linear-system call budget `maxSteps`
(`high-precision.tex:60-116`). -/
noncomputable def runResidualSolver {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) (θ : Fin n → ℝ) (M : ℝ) (maxSteps : ℕ) : ResidualOutcome n :=
  if smallPRegime n p then
    if maxSteps = 0 then .incomplete
    else
      let r := residualInitSmall n p
      let xHat := energyMinimizer A b (r + θ)
      if lpNormVec (2 * p) xHat ≤ 2 * M then .primal xHat else .dual r
  else
    residualLoop A b p θ M maxSteps (residualInitLarge n (p / (p - 1))) 0 0

/-- Definitional formula for `runResidualSolver`. -/
theorem runResidualSolver_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p : ℝ) (θ : Fin n → ℝ) (M : ℝ) (maxSteps : ℕ) :
    runResidualSolver A b p θ M maxSteps =
      if smallPRegime n p then
        if maxSteps = 0 then .incomplete
        else
          let r := residualInitSmall n p
          let xHat := energyMinimizer A b (r + θ)
          if lpNormVec (2 * p) xHat ≤ 2 * M then .primal xHat else .dual r
      else
        residualLoop A b p θ M maxSteps (residualInitLarge n (p / (p - 1))) 0 0 := by rfl

/-- Explicit termination step budget for `runResidualSolver`. -/
noncomputable def residualMaxSteps (n : ℕ) (p : ℝ) : ℕ :=
  if smallPRegime n p then 1
  else Nat.floor (8 * (n : ℝ) ^ (1 / (2 * (p / (p - 1)) + 1)) + 8 * log₂ (2 * (n : ℝ))) + 1

/-- Definitional formula for `residualMaxSteps`. -/
theorem residualMaxSteps_def (n : ℕ) (p : ℝ) :
    residualMaxSteps n p =
      if smallPRegime n p then 1
      else Nat.floor
        (8 * (n : ℝ) ^ (1 / (2 * (p / (p - 1)) + 1)) + 8 * log₂ (2 * (n : ℝ))) + 1 := by rfl

end AlgorithmDefs

/-! ### 2. Small-`p` Regime and `ℓ₂` Objective Control -/

section SmallPRegime

variable {d n : ℕ}

/-- Control of the `ℓ₂` term (Lemma E.5, `omitted-proofs.tex:485-497`):
if `‖r‖_q ≤ 1` (`r > 0`, `θ ≥ 0`), then `⟨θ, x^2⟩ ≤ regLpMinVal A b p θ` for
`x = energyMinimizer A b (r + θ)`. -/
theorem residual_l2_part {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) {r θ : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hθ : ∀ i, 0 ≤ θ i)
    (hr_norm : if p = 1 then lpInfNormVec r ≤ 1 else lpNormVec (p / (p - 1)) r ≤ 1)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    θ ⬝ᵥ vecSq (energyMinimizer A b (r + θ)) ≤ regLpMinVal A b p θ := by
  let x := energyMinimizer A b (r + θ)
  have hrt : ∀ i, 0 < (r + θ) i := fun i ↦ add_pos_of_pos_of_nonneg (hr i) (hθ i)
  have hθ_le : θ ⬝ᵥ vecSq x ≤ ∑ i : Fin n, (r + θ) i * x i ^ 2 := by
    simp only [dotProduct, vecSq_apply, Pi.add_apply, add_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [mul_nonneg (hr i).le (sq_nonneg (x i))]
  have heq : ∑ i : Fin n, (r + θ) i * x i ^ 2 = energy A b (r + θ) :=
    (energy_eq_energyMinimizer hrt hb).symm
  exact hθ_le.trans (heq ▸ weak_duality_reg_lp hp (fun i ↦ (hr i).le) hθ hr_norm hb)

private lemma residualInitSmall_props (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (hsm : smallPRegime n p) :
    (∀ i : Fin n, (1 / 2 : ℝ) ≤ residualInitSmall n p i) ∧
      (∀ i : Fin n, 0 < residualInitSmall n p i) ∧
      (if p = 1 then lpInfNormVec (residualInitSmall n p) = 1
       else lpNormVec (p / (p - 1)) (residualInitSmall n p) = 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  by_cases hp1 : p = 1
  · subst hp1
    simp only [residualInitSmall_def, ↓reduceIte]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ zero_lt_one, ?_⟩
    rw [lpInfNormVec_eq_iSup]
    simp [abs_one]
  · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    let q : ℝ := p / (p - 1)
    have hq_gt : 1 < q := (one_lt_div (sub_pos.mpr hp_gt)).mpr (by linarith)
    have hq_pos : 0 < q := by linarith
    have hpow_le : (n : ℝ) ^ (1 / q) ≤ 2 := by
      rcases le_or_gt n 2 with hn2 | hn3
      · interval_cases n
        · simp
        · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_one_of_le₀ hq_gt.le hq_pos.le)).trans_eq (Real.rpow_one 2)
      · exact rpow_inv_le_two_of_log₂_le hn hq_pos (log₂_le_div_of_smallPRegime hn3 hp_gt hsm)
    have hpow_pos : 0 < (n : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hn_pos _
    have hval : (n : ℝ) ^ (-(1 / q)) = ((n : ℝ) ^ (1 / q))⁻¹ := Real.rpow_neg hn_pos.le _
    simp only [residualInitSmall_def, hp1, ↓reduceIte]
    refine ⟨fun _ ↦ ?_, fun _ ↦ Real.rpow_pos_of_pos hn_pos _, ?_⟩
    · rw [hval, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hpow_pos hpow_le
    · rw [lpNormVec_eq_sum hq_pos]
      have hsum : ∑ _i : Fin n, |(n : ℝ) ^ (-(1 / q))| ^ q = 1 := by
        simp only [abs_of_pos (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_mul hn_pos.le,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show -(1 / q) * q = -1 by field_simp [hq_pos.ne'], Real.rpow_neg hn_pos.le,
          Real.rpow_one, mul_inv_cancel₀ hn_pos.ne']
      rw [hsum, Real.one_rpow]

/-- Correctness and 1-solve termination in `smallPRegime` (Lemma E.3,
`omitted-proofs.tex:467-473`). -/
theorem residual_small_p (hn : 0 < n) {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hsm : smallPRegime n p) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {M : ℝ} (hM : 0 < M) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b)
    {maxSteps : ℕ} (hsteps : 1 ≤ maxSteps) :
    match runResidualSolver A b p θ M maxSteps with
    | .primal x => A *ᵥ x = b ∧ lpNormVec (2 * p) x ≤ 2 * M ∧
        θ ⬝ᵥ vecSq x ≤ regLpMinVal A b p θ
    | .dual r => (∀ i, 0 < r i) ∧
        (if p = 1 then lpInfNormVec r = 1 else lpNormVec (p / (p - 1)) r = 1) ∧
        M ^ 2 / 2 ≤ energy A b (r + θ) ∧ M ^ 2 / 2 ≤ regLpMinVal A b p θ
    | .incomplete => False := by
  have hsne : maxSteps ≠ 0 := by omega
  rw [runResidualSolver_def, ite_eq_left_of_eq_true _ _ (eq_true hsm),
    ite_eq_right_of_eq_false _ _ (eq_false hsne)]
  dsimp only
  obtain ⟨hr_half, hr_pos, hr_norm⟩ := residualInitSmall_props hn hp hsm
  set r := residualInitSmall n p
  set xHat := energyMinimizer A b (r + θ)
  have hr_norm_le : if p = 1 then lpInfNormVec r ≤ 1 else lpNormVec (p / (p - 1)) r ≤ 1 := by
    split_ifs at hr_norm ⊢ with hp1 <;> exact hr_norm.le
  by_cases hpr : lpNormVec (2 * p) xHat ≤ 2 * M
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpr)]
    refine ⟨mulVec_energyMinimizer (fun i ↦ add_pos_of_pos_of_nonneg (hr_pos i) (hθ i)) hb, hpr,
      residual_l2_part hp hr_pos hθ hr_norm_le hb⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpr)]
    have hx_gt : 2 * M < lpNormVec (2 * p) xHat := lt_of_not_ge hpr
    have hrt : ∀ i, 0 < (r + θ) i := fun i ↦ add_pos_of_pos_of_nonneg (hr_pos i) (hθ i)
    have hE_eq : energy A b (r + θ) = ∑ i : Fin n, (r i + θ i) * xHat i ^ 2 :=
      energy_eq_energyMinimizer hrt hb
    have hE_ge1 : (1 / 2 : ℝ) * ∑ i : Fin n, xHat i ^ 2 ≤ energy A b (r + θ) := by
      rw [hE_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [hr_half i, hθ i, sq_nonneg (xHat i)]
    have hE_ge2 : (1 / 2 : ℝ) * lpNormVec (2 * p) xHat ^ 2 ≤ energy A b (r + θ) := by
      have hp0 : 0 < p := by linarith
      have hl1 : ∑ i : Fin n, xHat i ^ 2 = lpNormVec 1 (vecSq xHat) := by
        rw [lpNormVec_one_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [vecSq_apply, abs_of_nonneg (sq_nonneg _)]
      have hcomp : lpNormVec (2 * p) xHat ^ 2 ≤ ∑ i : Fin n, xHat i ^ 2 := by
        rw [hl1, lpNormVec_sq_eq hp0]
        exact lpNormVec_le_of_le le_rfl hp _
      nlinarith
    have hE_M : M ^ 2 / 2 ≤ energy A b (r + θ) := by
      have hsq : (2 * M) ^ 2 ≤ lpNormVec (2 * p) xHat ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx_gt.le 2
      nlinarith
    exact ⟨hr_pos, hr_norm, hE_M,
      hE_M.trans (weak_duality_reg_lp hp (fun i ↦ (hr_pos i).le) hθ hr_norm_le hb)⟩

end SmallPRegime

/-! ### 3. Large-`p` Invariant, Primal Stopping Rule Repair, and Case 3 Certificate -/

section LargePCore

variable {d n : ℕ}

private lemma bernoulli_rpow_lower {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (hab : a ≤ b) :
    q * a ^ (q - 1) * (b - a) ≤ b ^ q - a ^ q := by
  have hx : -1 ≤ b / a - 1 := by linarith [(one_le_div ha).mpr hab]
  have hb := one_add_mul_self_le_rpow_one_add hx hq
  rw [add_sub_cancel] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos ha q).le
  rw [← Real.mul_rpow ha.le (div_nonneg (ha.trans_le hab).le ha.le),
    mul_div_cancel₀ _ ha.ne'] at hmul
  have hpow : a ^ q = a ^ (q - 1) * a := by
    rw [← Real.rpow_add_one ha.ne' (q - 1), sub_add_cancel]
  have hident : a ^ q * (1 + q * (b / a - 1)) = a ^ q + q * a ^ (q - 1) * (b - a) := by
    calc a ^ q * (1 + q * (b / a - 1))
        = a ^ q + q * (a ^ (q - 1) * a) * (b / a - 1) := by rw [hpow]; ring
      _ = a ^ q + q * a ^ (q - 1) * (b - a) := by field_simp [ha.ne']
  linarith [hmul, hident]

private lemma bernoulli_rpow_upper {q α : ℝ} (hq : 1 ≤ q) (hα : 0 < α) :
    α ^ q - 1 ≤ q * α ^ (q - 1) * (α - 1) := by
  have hx : -1 ≤ α⁻¹ - 1 := by linarith [inv_pos.mpr hα]
  have hb := one_add_mul_self_le_rpow_one_add hx hq
  rw [add_sub_cancel] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hα q).le
  rw [← Real.mul_rpow hα.le (inv_nonneg.mpr hα.le), mul_inv_cancel₀ hα.ne',
    Real.one_rpow] at hmul
  have hpow : α ^ q = α ^ (q - 1) * α := by
    rw [← Real.rpow_add_one hα.ne' (q - 1), sub_add_cancel]
  have hident : α ^ q * (1 + q * (α⁻¹ - 1)) = α ^ q - q * α ^ (q - 1) * (α - 1) := by
    rw [hpow]; field_simp [hα.ne']; ring
  linarith [hmul, hident]

/-- Each coordinate multiplier satisfies `1 ≤ residualAlpha r x q M i` for `0 < q` and `0 < M`. -/
theorem one_le_residualAlpha {r x : Fin n → ℝ} {q M : ℝ} (hq : 0 < q) (hM : 0 < M) (i : Fin n) :
    1 ≤ residualAlpha r x q M i := by
  rw [residualAlpha_def, residualGamma_def]
  split_ifs with h
  · have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    exact Real.one_le_rpow ((le_div_iff₀ hM2).mpr (by linarith)) (one_div_pos.mpr hq).le
  · simp

/-- If `1 < residualAlpha r x q M i`, then `2 ≤ residualAlpha r x q M i ^ q` and the exact
gamma update identity holds. -/
theorem two_le_residualAlpha_rpow {r x : Fin n → ℝ} {q M : ℝ} (hq : 0 < q) (hM : 0 < M)
    {i : Fin n} (hri : 0 < r i) (hi : 1 < residualAlpha r x q M i) :
    2 ≤ residualAlpha r x q M i ^ q ∧
      residualAlpha r x q M i ^ q =
        lpNormVec q r ^ (q - 1) * x i ^ 2 / (M ^ 2 * r i ^ (q - 1)) := by
  have hge : 2 * M ^ 2 ≤ lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1) := by
    by_contra hnot
    have h1 : residualGamma r x q M i = 1 := by
      rw [residualGamma_def, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hα : residualAlpha r x q M i = 1 := by rw [residualAlpha_def, h1, Real.one_rpow]
    linarith
  have hγ : residualGamma r x q M i =
      (lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1)) / M ^ 2 := by
    rw [residualGamma_def, ite_eq_left_of_eq_true _ _ (eq_true hge)]
  have hγ_nn : 0 ≤ residualGamma r x q M i := by
    rw [hγ]; exact div_nonneg (by linarith [sq_pos_of_pos hM]) (sq_pos_of_pos hM).le
  have hαq : residualAlpha r x q M i ^ q =
      lpNormVec q r ^ (q - 1) * x i ^ 2 / (M ^ 2 * r i ^ (q - 1)) := by
    rw [residualAlpha_def, ← Real.rpow_mul hγ_nn, one_div_mul_cancel hq.ne', Real.rpow_one,
      hγ, div_div, mul_comm (r i ^ (q - 1)) (M ^ 2)]
  have hriq1 : 0 < r i ^ (q - 1) := Real.rpow_pos_of_pos hri _
  refine ⟨?_, hαq⟩
  rw [hαq, le_div_iff₀ (mul_pos (sq_pos_of_pos hM) hriq1)]
  rw [le_div_iff₀ hriq1] at hge
  linarith

/-- Dual-energy invariant (Lemma E.6, `omitted-proofs.tex:527-550`):
if some coordinate increases (`∃ i, 1 < residualAlpha r x q M i`), then
`M ^ 2 * (‖r'‖_q - ‖r‖_q) ≤ E(r' + θ) - E(r + θ)`. -/
theorem residual_invariant {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) {r θ : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hθ : ∀ i, 0 ≤ θ i)
    {M : ℝ} (hb : ∃ v : Fin n → ℝ, A *ᵥ v = b)
    (hstep : ∃ i : Fin n, 1 < residualAlpha r (energyMinimizer A b (r + θ)) (p / (p - 1)) M i) :
    let q := p / (p - 1)
    let x := energyMinimizer A b (r + θ)
    let r' := residualNextR r x q M
    M ^ 2 * (lpNormVec q r' - lpNormVec q r) ≤ energy A b (r' + θ) - energy A b (r + θ) := by
  intro q x r'
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  obtain ⟨i₀, hi₀⟩ := hstep
  have hM_ne : M ≠ 0 := by
    rintro rfl
    rw [residualAlpha_def, residualGamma_def] at hi₀
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero] at hi₀
    split_ifs at hi₀
    · rw [Real.zero_rpow (one_div_ne_zero hq0.ne')] at hi₀; linarith
    · rw [Real.one_rpow] at hi₀; linarith
  have hM_pos : 0 < |M| := abs_pos.mpr hM_ne
  have hα_ge : ∀ i, 1 ≤ residualAlpha r x q M i := fun i ↦ by
    have := one_le_residualAlpha (r := r) (x := x) hq0 hM_pos i
    simpa [residualAlpha_def, residualGamma_def, sq_abs] using this
  have hr'_pos : ∀ i, 0 < r' i := fun i ↦ mul_pos (by linarith [hα_ge i]) (hr i)
  have hr_le : ∀ i, r i ≤ r' i := fun i ↦ le_mul_of_one_le_left (hr i).le (hα_ge i)
  have hrt : ∀ i, 0 < (r + θ) i := fun i ↦ add_pos_of_pos_of_nonneg (hr i) (hθ i)
  have hrt' : ∀ i, 0 < (r' + θ) i := fun i ↦ add_pos_of_pos_of_nonneg (hr'_pos i) (hθ i)
  have hnorm_pos : 0 < lpNormVec q r :=
    (lpNormVec_pos_iff q r).mpr fun h ↦ (hr i₀).ne' (congrFun h i₀)
  have hnorm_le : lpNormVec q r ≤ lpNormVec q r' :=
    lpNormVec_le_lpNormVec_of_abs_le hq0 fun i ↦ by
      rw [abs_of_pos (hr i), abs_of_pos (hr'_pos i)]; exact hr_le i
  have he_drop : ∑ i : Fin n, r i * x i ^ 2 * (1 - r i / r' i) ≤
      energy A b (r' + θ) - energy A b (r + θ) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (energy_sub_ge hrt hrt' hb)
    dsimp only [Pi.add_apply]
    have hfrac : r i / r' i ≤ (r i + θ i) / (r' i + θ i) := by
      rw [div_le_div_iff₀ (hr'_pos i) (add_pos_of_pos_of_nonneg (hr'_pos i) (hθ i))]
      nlinarith [hr_le i, hθ i]
    have hrew : ∀ a b : ℝ, 0 < b → a * x i ^ 2 * (1 - a / b) = x i ^ 2 * (a / b) * (b - a) :=
      fun a b hb0 ↦ by field_simp [hb0.ne']
    rw [hrew (r i) (r' i) (hr'_pos i), hrew (r i + θ i) (r' i + θ i) (hrt' i)]
    have h1 : x i ^ 2 * (r i / r' i) * (r' i - r i) ≤
        x i ^ 2 * ((r i + θ i) / (r' i + θ i)) * (r' i - r i) := by
      gcongr; exact sub_nonneg.mpr (hr_le i)
    exact h1.trans_eq (by ring)
  have hcoord : ∀ i : Fin n, M ^ 2 * (r' i ^ q - r i ^ q) ≤
      q * lpNormVec q r ^ (q - 1) * (r i * x i ^ 2 * (1 - r i / r' i)) := by
    intro i
    rcases eq_or_lt_of_le (hα_ge i) with h1 | hlt
    · have hreq : r' i = r i := by dsimp [r', residualNextR]; rw [← h1, one_mul]
      rw [hreq, sub_self, mul_zero, div_self (hr i).ne', sub_self, mul_zero, mul_zero]
    · set α := residualAlpha r x q M i
      have hα_pos : 0 < α := zero_lt_one.trans hlt
      have hγ_ge : 2 * M ^ 2 ≤ lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1) := by
        by_contra hc
        have h1' : residualGamma r x q M i = 1 := by
          rw [residualGamma_def, ite_eq_right_of_eq_false _ _ (eq_false hc)]
        have h2' : α = 1 := by rw [show α = residualAlpha r x q M i from rfl,
          residualAlpha_def, h1', Real.one_rpow]
        linarith
      have hαq : α ^ q = lpNormVec q r ^ (q - 1) * x i ^ 2 / (M ^ 2 * r i ^ (q - 1)) := by
        have hγ : residualGamma r x q M i =
            (lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1)) / M ^ 2 := by
          rw [residualGamma_def, ite_eq_left_of_eq_true _ _ (eq_true hγ_ge)]
        have hγ_nn : 0 ≤ residualGamma r x q M i := by
          rw [hγ]; exact div_nonneg (by linarith [sq_pos_of_ne_zero hM_ne]) (sq_nonneg M)
        dsimp [α]; rw [residualAlpha_def, ← Real.rpow_mul hγ_nn, one_div_mul_cancel hq0.ne',
          Real.rpow_one, hγ, div_div, mul_comm (r i ^ (q - 1)) (M ^ 2)]
      have hriq : 0 ≤ r i ^ q := Real.rpow_nonneg (hr i).le _
      have hr'i : r' i = α * r i := rfl
      have hLHS : r' i ^ q - r i ^ q = r i ^ q * (α ^ q - 1) := by
        rw [hr'i, Real.mul_rpow hα_pos.le (hr i).le]; ring
      have hrpow_q : r i ^ q = r i ^ (q - 1) * r i := by
        rw [← Real.rpow_add_one (hr i).ne' (q - 1), sub_add_cancel]
      have hα_q1 : α ^ (q - 1) * α = α ^ q := by
        rw [← Real.rpow_add_one hα_pos.ne' (q - 1), sub_add_cancel]
      have hrhs_eq : q * α ^ (q - 1) * (α - 1) = q * α ^ q * (1 - r i / r' i) := by
        rw [hr'i]
        calc q * α ^ (q - 1) * (α - 1)
            = q * (α ^ (q - 1) * α) * (1 - 1 / α) := by field_simp [hα_pos.ne']
          _ = q * α ^ q * (1 - r i / (α * r i)) := by
              rw [hα_q1]; field_simp [hα_pos.ne', (hr i).ne']
      calc M ^ 2 * (r' i ^ q - r i ^ q)
          = M ^ 2 * (r i ^ q * (α ^ q - 1)) := by rw [hLHS]
        _ ≤ M ^ 2 * (r i ^ q * (q * α ^ (q - 1) * (α - 1))) := by
            have := bernoulli_rpow_upper hq.le hα_pos
            gcongr
        _ = M ^ 2 * (r i ^ (q - 1) * r i * (q * α ^ q * (1 - r i / r' i))) := by
            rw [hrhs_eq, hrpow_q]
        _ = q * lpNormVec q r ^ (q - 1) * (r i * x i ^ 2 * (1 - r i / r' i)) := by
            rw [hαq]
            have h1 : M ^ 2 ≠ 0 := (sq_pos_of_ne_zero hM_ne).ne'
            have h2 : r i ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos (hr i) _).ne'
            field_simp [h1, h2]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hr'q : ∑ i : Fin n, r' i ^ q = lpNormVec q r' ^ q := by
    rw [lpNormVec_rpow_eq_sum hq0]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (hr'_pos i)]
  have hrq : ∑ i : Fin n, r i ^ q = lpNormVec q r ^ q := by
    rw [lpNormVec_rpow_eq_sum hq0]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (hr i)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hr'q, hrq, ← Finset.mul_sum] at hsum
  have hchain : M ^ 2 * (q * lpNormVec q r ^ (q - 1) * (lpNormVec q r' - lpNormVec q r)) ≤
      q * lpNormVec q r ^ (q - 1) * (energy A b (r' + θ) - energy A b (r + θ)) := by
    calc M ^ 2 * (q * lpNormVec q r ^ (q - 1) * (lpNormVec q r' - lpNormVec q r))
        ≤ M ^ 2 * (lpNormVec q r' ^ q - lpNormVec q r ^ q) := by
            gcongr; exact bernoulli_rpow_lower hq.le hnorm_pos hnorm_le
      _ ≤ q * lpNormVec q r ^ (q - 1) * ∑ i : Fin n, r i * x i ^ 2 * (1 - r i / r' i) := hsum
      _ ≤ q * lpNormVec q r ^ (q - 1) * (energy A b (r' + θ) - energy A b (r + θ)) := by gcongr
  have hcoeff : 0 < q * lpNormVec q r ^ (q - 1) :=
    mul_pos hq0 (Real.rpow_pos_of_pos hnorm_pos _)
  nlinarith

/-- Concrete Case 1 counterexample refuting the unscaled `≤ 2 * M` rule stated in
Lemma E.7 (`omitted-proofs.tex:554`) under all standing hypotheses. -/
theorem lem_high_case1_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let b : Fin 1 → ℝ := ![Real.sqrt (1 / 5)]
    let p : ℝ := 2
    let q : ℝ := p / (p - 1)
    let r : Fin 1 → ℝ := ![1]
    let θ : Fin 1 → ℝ := ![1]
    let M : ℝ := 1 / 10
    let x := energyMinimizer A b (r + θ)
    1 < p ∧ 0 < M ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 < θ i) ∧ lpNormVec q r ≤ 1 ∧
      (∃ v : Fin 1 → ℝ, A *ᵥ v = b) ∧
      lpInfNormVec (fun i ↦ lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1)) ≤ 2 * M ∧
      2 * M < lpNormVec (2 * p) x := by
  intro A b p q r θ M x
  have hp : 1 < p := by norm_num [p]
  have hM : 0 < M := by norm_num [M]
  have hr : ∀ i, 0 < r i := fun i ↦ by fin_cases i; norm_num [r]
  have hθ : ∀ i, 0 < θ i := fun i ↦ by fin_cases i; norm_num [θ]
  have hb : ∃ v : Fin 1 → ℝ, A *ᵥ v = b := ⟨![Real.sqrt (1 / 5)], by
    ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct]⟩
  have hq2 : q = 2 := by norm_num [q, p]
  have hrq : lpNormVec q r = 1 := by
    rw [hq2, lpNormVec_eq_sum (by norm_num)]; simp [r]
  have hx_eq : x = ![Real.sqrt (1 / 5)] := by
    have hAx := congrFun (mulVec_energyMinimizer (fun i ↦ add_pos (hr i) (hθ i)) hb) 0
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul] at hAx
    ext i; fin_cases i; exact hAx
  have hinf : lpInfNormVec (fun i ↦ lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1)) ≤
      2 * M := by
    rw [hrq, hq2]
    refine lpInfNormVec_le_of_forall (by norm_num [M]) fun i ↦ ?_
    fin_cases i
    simp only [r, hx_eq, Fin.zero_eta, Matrix.cons_val_zero, Real.one_rpow, one_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    norm_num [M, abs_of_nonneg]
  have hgt : 2 * M < lpNormVec (2 * p) x := by
    have hx4 : lpNormVec (2 * p) x = Real.sqrt (1 / 5) := by
      rw [show 2 * p = 4 by norm_num [p], lpNormVec_eq_sum (by norm_num)]
      simp only [Fin.sum_univ_one, hx_eq, Matrix.cons_val_zero,
        abs_of_nonneg (Real.sqrt_nonneg _), ← Real.rpow_mul (Real.sqrt_nonneg _)]
      norm_num [Real.sqrt_nonneg]
    rw [hx4]
    have hlt : (2 * M) ^ 2 < Real.sqrt (1 / 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num [M]
    nlinarith [Real.sqrt_nonneg (1 / 5)]
  exact ⟨hp, hM, hr, hθ, hrq.le, hb, hinf, hgt⟩

/-- Repaired Case 1 correctness (Lemma E.7, Algorithm 4 line 90,
`omitted-proofs.tex:560`): under the `≤ 2 * M ^ 2` condition, `‖x‖_{2p} ≤ √2 * M ≤ 2 * M`
and `⟨θ, x^2⟩ ≤ regLpMinVal A b p θ`. -/
theorem residual_high_case1 {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) {r θ : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hθ : ∀ i, 0 ≤ θ i)
    {M : ℝ} (hM : 0 < M)
    (hr_norm : lpNormVec (p / (p - 1)) r ≤ 1) (hb : ∃ v : Fin n → ℝ, A *ᵥ v = b)
    (hinf : lpInfNormVec (fun i ↦ lpNormVec (p / (p - 1)) r ^ (p / (p - 1) - 1) *
      energyMinimizer A b (r + θ) i ^ 2 / r i ^ (p / (p - 1) - 1)) ≤ 2 * M ^ 2) :
    let x := energyMinimizer A b (r + θ)
    lpNormVec (2 * p) x ≤ Real.sqrt 2 * M ∧ lpNormVec (2 * p) x ≤ 2 * M ∧
      θ ⬝ᵥ vecSq x ≤ regLpMinVal A b p θ := by
  intro x
  let q := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 * p := by positivity
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  have hqp : (q - 1) * p = q := by dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
  have hl2 : θ ⬝ᵥ vecSq x ≤ regLpMinVal A b p θ := by
    refine residual_l2_part hp.le hr hθ ?_ hb
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp.ne')]
    exact hr_norm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : x = 0 := funext fun i ↦ Fin.elim0 i
    rw [hx0, lpNormVec_zero]
    exact ⟨by positivity, by positivity, hl2⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hnorm_pos : 0 < lpNormVec q r :=
      (lpNormVec_pos_iff q r).mpr fun h ↦ (hr ⟨0, hn⟩).ne' (congrFun h ⟨0, hn⟩)
    have hnorm_q1 : 0 < lpNormVec q r ^ (q - 1) := Real.rpow_pos_of_pos hnorm_pos _
    have hcoord : ∀ i : Fin n, |x i| ^ (2 * p) ≤
        (2 * M ^ 2) ^ p * (r i ^ q / lpNormVec q r ^ q) := fun i ↦ by
      have hi := (abs_apply_le_lpInfNormVec
        (fun j ↦ lpNormVec q r ^ (q - 1) * x j ^ 2 / r j ^ (q - 1)) i).trans hinf
      have hri_q1 : 0 < r i ^ (q - 1) := Real.rpow_pos_of_pos (hr i) _
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hnorm_q1.le (sq_nonneg _)) hri_q1.le),
        div_le_iff₀ hri_q1] at hi
      have hsq_le : x i ^ 2 ≤ 2 * M ^ 2 * (r i ^ (q - 1) / lpNormVec q r ^ (q - 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hnorm_q1]
        linarith
      have hpow := Real.rpow_le_rpow (sq_nonneg (x i)) hsq_le hp0.le
      rw [Real.mul_rpow (by positivity) (div_nonneg hri_q1.le hnorm_q1.le),
        Real.div_rpow hri_q1.le hnorm_q1.le, ← Real.rpow_mul (hr i).le,
        ← Real.rpow_mul hnorm_pos.le, hqp, ← sq_abs, ← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * p = 2 * p from rfl] at hpow
      exact hpow
    have hsum : lpNormVec (2 * p) x ^ (2 * p) ≤ (2 * M ^ 2) ^ p := by
      rw [lpNormVec_rpow_eq_sum h2p]
      calc ∑ i : Fin n, |x i| ^ (2 * p)
          ≤ ∑ i : Fin n, (2 * M ^ 2) ^ p * (r i ^ q / lpNormVec q r ^ q) :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (2 * M ^ 2) ^ p * ((∑ i : Fin n, r i ^ q) / lpNormVec q r ^ q) := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = (2 * M ^ 2) ^ p := by
            have hsum_r : ∑ i : Fin n, r i ^ q = lpNormVec q r ^ q := by
              rw [lpNormVec_rpow_eq_sum hq0]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (hr i)]
            rw [hsum_r, div_self (Real.rpow_pos_of_pos hnorm_pos _).ne', mul_one]
    have hsqrt : lpNormVec (2 * p) x ≤ Real.sqrt 2 * M := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lpNormVec_nonneg _ _) _) hsum
        (one_div_pos.mpr h2p).le
      rw [← Real.rpow_mul (lpNormVec_nonneg _ _), mul_one_div_cancel h2p.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity),
        show p * (1 / (2 * p)) = 1 / 2 by field_simp [hp0.ne'],
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM.le] at hpow
      exact hpow
    have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact ⟨hsqrt, hsqrt.trans (by nlinarith), hl2⟩

/-- Case-3 dual certificate (Lemma E.8, `omitted-proofs.tex:577-594`):
when `1 ≤ ‖r_T‖_q` and the invariant telescopes from `r₀` (`‖r₀‖_q = (2q-1)/(2q)`),
`M^2 / (2q) ≤ E(r_T / ‖r_T‖_q + θ) ≤ regLpMinVal A b p θ`. -/
theorem residual_high_dual_solution {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) {r₀ rT θ : Fin n → ℝ} (hr₀ : ∀ i, 0 ≤ r₀ i) (hrT : ∀ i, 0 ≤ rT i)
    (hθ : ∀ i, 0 ≤ θ i) (M : ℝ) (hb : ∃ v : Fin n → ℝ, A *ᵥ v = b)
    (hr₀_norm : lpNormVec (p / (p - 1)) r₀ = (2 * (p / (p - 1)) - 1) / (2 * (p / (p - 1))))
    (hrT_norm : 1 ≤ lpNormVec (p / (p - 1)) rT)
    (hinv : M ^ 2 * (lpNormVec (p / (p - 1)) rT - lpNormVec (p / (p - 1)) r₀) ≤
      energy A b (rT + θ) - energy A b (r₀ + θ)) :
    let q := p / (p - 1)
    M ^ 2 / (2 * q) ≤ energy A b ((lpNormVec q rT)⁻¹ • rT + θ) ∧
      M ^ 2 / (2 * q) ≤ regLpMinVal A b p θ := by
  intro q
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hc : 0 < lpNormVec q rT := by linarith
  have he0 : 0 ≤ energy A b (r₀ + θ) :=
    energy_nonneg A b fun i ↦ add_nonneg (hr₀ i) (hθ i)
  have hE : M ^ 2 * (lpNormVec q rT - (2 * q - 1) / (2 * q)) ≤ energy A b (rT + θ) := by
    rw [← hr₀_norm]; linarith
  have h1 : M ^ 2 / (2 * q) ≤ (lpNormVec q rT)⁻¹ * energy A b (rT + θ) := by
    have hdiv := mul_le_mul_of_nonneg_left hE (inv_pos.mpr hc).le
    have hinv_le : ((2 * q - 1) / (2 * q)) * (lpNormVec q rT)⁻¹ ≤ (2 * q - 1) / (2 * q) :=
      mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith))
        (inv_le_one_of_one_le₀ hrT_norm)
    have hdiff : 1 / (2 * q) ≤ 1 - ((2 * q - 1) / (2 * q)) * (lpNormVec q rT)⁻¹ := by
      have : 1 - (2 * q - 1) / (2 * q) = 1 / (2 * q) := by field_simp [(by linarith : q ≠ 0)]; ring
      linarith
    have hleft : M ^ 2 / (2 * q) ≤
        (lpNormVec q rT)⁻¹ * (M ^ 2 * (lpNormVec q rT - (2 * q - 1) / (2 * q))) := by
      calc M ^ 2 / (2 * q) = M ^ 2 * (1 / (2 * q)) := by ring
        _ ≤ M ^ 2 * (1 - ((2 * q - 1) / (2 * q)) * (lpNormVec q rT)⁻¹) :=
            mul_le_mul_of_nonneg_left hdiff (sq_nonneg M)
        _ = (lpNormVec q rT)⁻¹ * (M ^ 2 * (lpNormVec q rT - (2 * q - 1) / (2 * q))) := by
            field_simp [hc.ne']
    exact hleft.trans hdiv
  have hscale := h1.trans (energy_add_smul_ge A b hrT_norm hrT hθ)
  have hnorm_unit : lpNormVec q ((lpNormVec q rT)⁻¹ • rT) ≤ 1 := by
    rw [lpNormVec_smul hq.le, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  have hweak := weak_duality_reg_lp hp.le (fun i ↦ mul_nonneg (inv_pos.mpr hc).le (hrT i)) hθ
    (by rw [ite_eq_right_of_eq_false _ _ (eq_false hp.ne')]; exact hnorm_unit) hb
  exact ⟨hscale, hscale.trans hweak⟩

end LargePCore

end Papers.arxiv_2510_01729
