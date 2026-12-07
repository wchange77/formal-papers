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

public import Papers.arxiv_2510_01729.LowPrecisionSubsolver

/-!
# Algorithm 1 and Theorem 1.1: Low-Precision $\ell_p$ Regression

This module formalizes Algorithm 1 (`low-precision.tex:27-61`) and
Theorem 1.1 (`intro.tex:104-112`, `omitted-proofs.tex:228-236`) of
Ene–Nguyen–Vladu (`arXiv:2510.01729v1`) for $\ell_p$ regression ($p \ge 2$).

## Main declarations

- **Algorithm 1 binary search**: `lowPrecLower`, `lowPrecUpper`, `lowPrecBinaryLoop`,
  `runLowPrecAlg`, `lowPrecSubproblemCount`, `lowPrecMaxLinearSolves`.
- **Guarantees and Theorem 1.1**: `alg_main_low_guarantee`, `thm_low_precision`,
  `lowPrec_fin3_witness`.

## Source correspondence

- `low-precision.tex:21, 27-61, 122-127`, `omitted-proofs.tex:228-236`, `intro.tex:104-112`.
- Algorithm 1 is stated in `low-precision.tex:27-61` for `2p` and re-indexed in
  `omitted-proofs.tex:229-235` to `p ≥ 2` by replacing `2p` with `p` and `p` with `p / 2`, so that
  `q = (p / 2) / (p / 2 - 1) = p / (p - 2)` and the search interval is
  `[‖x^{(0)}‖₂ / n^(1/2 - 1/p), ‖x^{(0)}‖₂]`.
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set
open scoped BigOperators Matrix

/-! ### 1. Algorithm 1 Binary Search (`low-precision.tex:27-61`) -/

section Algorithm1

variable {d n : ℕ}

/-- Lower integer exponent `L = ⌊log (‖x^{(0)}‖₂ / n^(1/2 - 1/p)) / log (1 + δ)⌋`
(`low-precision.tex:39`, `omitted-proofs.tex:231`). -/
noncomputable def lowPrecLower (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p δ : ℝ) : ℤ :=
  Int.floor (Real.log (lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p)) /
    Real.log (1 + δ))

/-- Definitional formula for `lowPrecLower`. -/
theorem lowPrecLower_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p δ : ℝ) :
    lowPrecLower A b p δ =
      Int.floor (Real.log (lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p)) /
        Real.log (1 + δ)) := by rfl

/-- Upper integer exponent `U = ⌈log ‖x^{(0)}‖₂ / log (1 + δ)⌉` (`low-precision.tex:40`). -/
noncomputable def lowPrecUpper (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) : ℤ :=
  Int.ceil (Real.log (lpNormVec 2 (initL2Sol A b)) / Real.log (1 + δ))

/-- Definitional formula for `lowPrecUpper`. -/
theorem lowPrecUpper_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) :
    lowPrecUpper A b δ = Int.ceil (Real.log (lpNormVec 2 (initL2Sol A b)) / Real.log (1 + δ)) := by
  rfl

/-- Binary-search loop of Algorithm 1 (`low-precision.tex:42-58`), returning
`(bestX, subproblemCalls, totalLinearSolves)`. -/
noncomputable def lowPrecBinaryLoop (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p δ : ℝ) : ℕ → ℤ → ℤ → (Fin n → ℝ) → ℕ → ℕ → (Fin n → ℝ) × ℕ × ℕ
  | 0, _, _, bestX, subs, solves => (bestX, subs, solves)
  | k + 1, L, U, bestX, subs, solves =>
    if L < U then
      let P : ℤ := (L + U) / 2
      let M : ℝ := (1 + δ) ^ P
      let q : ℝ := p / (p - 2)
      let budget : ℕ := subsolverMaxSteps n q δ
      let out := runSubsolver A b (p / 2) δ M budget
      let solves' := solves + subsolverSolveCount A b (p / 2) δ M budget
      match out with
      | .primal x' => lowPrecBinaryLoop A b p δ k L P x' (subs + 1) solves'
      | .dual _ => lowPrecBinaryLoop A b p δ k (P + 1) U bestX (subs + 1) solves'
      | .incomplete => (bestX, subs + 1, solves')
    else (bestX, subs, solves)

/-- Zero-fuel clause of `lowPrecBinaryLoop`. -/
theorem lowPrecBinaryLoop_zero (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p δ : ℝ)
    (L U : ℤ) (bestX : Fin n → ℝ) (subs solves : ℕ) :
    lowPrecBinaryLoop A b p δ 0 L U bestX subs solves = (bestX, subs, solves) := by rfl

/-- Step clause of `lowPrecBinaryLoop`. -/
theorem lowPrecBinaryLoop_succ (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p δ : ℝ)
    (k : ℕ) (L U : ℤ) (bestX : Fin n → ℝ) (subs solves : ℕ) :
    lowPrecBinaryLoop A b p δ (k + 1) L U bestX subs solves =
      if L < U then
        let P : ℤ := (L + U) / 2
        let M : ℝ := (1 + δ) ^ P
        let q : ℝ := p / (p - 2)
        let budget : ℕ := subsolverMaxSteps n q δ
        let out := runSubsolver A b (p / 2) δ M budget
        let solves' := solves + subsolverSolveCount A b (p / 2) δ M budget
        match out with
        | .primal x' => lowPrecBinaryLoop A b p δ k L P x' (subs + 1) solves'
        | .dual _ => lowPrecBinaryLoop A b p δ k (P + 1) U bestX (subs + 1) solves'
        | .incomplete => (bestX, subs + 1, solves')
      else (bestX, subs, solves) := by rfl

/-- Full Algorithm 1 (`low-precision.tex:27-61`) for `p ≥ 2` and step
accuracy `δ`, returning the approximate primal solution `x`. -/
noncomputable def runLowPrecAlg (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p δ : ℝ) : Fin n → ℝ :=
  if n = 0 then 0
  else
    let x0 := initL2Sol A b
    if x0 = 0 then 0
    else if p = 2 then x0
    else
      let L := lowPrecLower A b p δ
      let U := lowPrecUpper A b δ
      let fuel := Nat.log2 (U - L).toNat + 1
      (lowPrecBinaryLoop A b p δ fuel L U x0 0 1).1

/-- Definitional formula for `runLowPrecAlg`. -/
theorem runLowPrecAlg_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p δ : ℝ) :
    runLowPrecAlg A b p δ = if n = 0 then 0 else let x0 := initL2Sol A b
      if x0 = 0 then 0 else if p = 2 then x0 else
        let L := lowPrecLower A b p δ; let U := lowPrecUpper A b δ
        (lowPrecBinaryLoop A b p δ (Nat.log2 (U - L).toNat + 1) L U x0 0 1).1 := by rfl

/-- Number of subsolver calls made by Algorithm 1. -/
noncomputable def lowPrecSubproblemCount (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p δ : ℝ) : ℕ :=
  if n = 0 then 0
  else
    let x0 := initL2Sol A b
    if x0 = 0 then 0
    else if p = 2 then 0
    else
      let L := lowPrecLower A b p δ
      let U := lowPrecUpper A b δ
      let fuel := Nat.log2 (U - L).toNat + 1
      (lowPrecBinaryLoop A b p δ fuel L U x0 0 1).2.1

/-- Definitional formula for `lowPrecSubproblemCount`. -/
theorem lowPrecSubproblemCount_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p δ : ℝ) :
    lowPrecSubproblemCount A b p δ = if n = 0 then 0 else let x0 := initL2Sol A b
      if x0 = 0 then 0 else if p = 2 then 0 else
        let L := lowPrecLower A b p δ; let U := lowPrecUpper A b δ
        (lowPrecBinaryLoop A b p δ (Nat.log2 (U - L).toNat + 1) L U x0 0 1).2.1 := by rfl

/-- Total number of linear system solves (including the initial `ℓ₂` solve) made by
Algorithm 1. -/
noncomputable def lowPrecMaxLinearSolves (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p δ : ℝ) : ℕ :=
  if n = 0 then 0
  else
    let x0 := initL2Sol A b
    if x0 = 0 then 1
    else if p = 2 then 1
    else
      let L := lowPrecLower A b p δ
      let U := lowPrecUpper A b δ
      let fuel := Nat.log2 (U - L).toNat + 1
      (lowPrecBinaryLoop A b p δ fuel L U x0 0 1).2.2

/-- Definitional formula for `lowPrecMaxLinearSolves`. -/
theorem lowPrecMaxLinearSolves_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p δ : ℝ) :
    lowPrecMaxLinearSolves A b p δ = if n = 0 then 0 else let x0 := initL2Sol A b
      if x0 = 0 then 1 else if p = 2 then 1 else
        let L := lowPrecLower A b p δ; let U := lowPrecUpper A b δ
        (lowPrecBinaryLoop A b p δ (Nat.log2 (U - L).toNat + 1) L U x0 0 1).2.2 := by rfl

end Algorithm1

/-! ### 2. Guarantee of Algorithm 1 and Proof of Theorem 1.1 (`thm:low-precision`) -/

section LowPrecTheorems

variable {d n : ℕ}

private lemma exp_one_lt_three_lp : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_succ, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_succ, one_pow, abs_one] at hb
  have hle := (abs_le.mp hb).2; norm_num at hle; linarith

private lemma log_two_gt_half_lp : (1 / 2 : ℝ) < Real.log 2 := by
  have h5 : (3 / 5 : ℝ) < Real.log 2 := by
    have hexp5 : Real.exp (3 / 5 : ℝ) ^ 5 < (2 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      exact (pow_lt_pow_left₀ exp_one_lt_three_lp (Real.exp_pos 1).le (by norm_num)).trans
        (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_pow_lt_pow_left₀ 5 (by norm_num) hexp5)
  linarith

private lemma log_one_add_ge_half_lp {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ Real.log (1 + δ) := by
  have h1 : δ / 2 ≤ 1 - (1 + δ)⁻¹ := by
    rw [show (1 : ℝ) - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp [(by linarith : 1 + δ ≠ 0)]; ring]
    exact div_le_div_of_nonneg_left hδ (by linarith) (by linarith)
  exact h1.trans (Real.one_sub_inv_le_log_of_pos (by linarith))

private lemma dual_exp_eq {p : ℝ} (hp : 2 < p) :
    (p / 2) / (p / 2 - 1) = p / (p - 2) := by
  have hp2 : p - 2 ≠ 0 := by linarith
  field_simp [hp2]

private lemma binary_step_solves_le {solves sc budget subs c s2 : ℕ} (hsc : sc ≤ budget)
    (hge : subs + 1 ≤ c) (hs2 : s2 ≤ solves + sc + (c - (subs + 1)) * budget) :
    s2 ≤ solves + (c - subs) * budget := by
  have hmul : c - subs = (c - (subs + 1)) + 1 := by omega
  calc s2 ≤ solves + sc + (c - (subs + 1)) * budget := hs2
    _ ≤ solves + budget + (c - (subs + 1)) * budget := by gcongr
    _ = solves + (c - subs) * budget := by rw [hmul, Nat.add_mul, Nat.one_mul]; omega

private lemma lowPrecBinaryLoop_spec {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p δ : ℝ} (hp : 2 < p) (hδ : 0 < δ) (hδ_hi : δ ≤ (Real.sqrt 5 - 1) / 2)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∀ (fuel : ℕ) (L U : ℤ) (bestX : Fin n → ℝ) (subs solves : ℕ),
      L ≤ U → (1 + δ) ^ (L - 2 : ℤ) ≤ lpMinVal A b p →
      A *ᵥ bestX = b → lpNormVec p bestX ≤ (1 + δ) ^ (U + 1 : ℤ) →
      (U - L).toNat < 2 ^ fuel →
      let res := lowPrecBinaryLoop A b p δ fuel L U bestX subs solves
      A *ᵥ res.1 = b ∧ lpNormVec p res.1 ≤ (1 + δ) ^ (3 : ℕ) * lpMinVal A b p ∧
        subs ≤ res.2.1 ∧ res.2.1 ≤ subs + fuel ∧
        res.2.2 ≤ solves + (res.2.1 - subs) * subsolverMaxSteps n (p / (p - 2)) δ := by
  intro fuel
  have hp_half : 1 < p / 2 := by linarith
  have h2_half : 2 * (p / 2) = p := by ring
  have hq_eq : (p / 2) / (p / 2 - 1) = p / (p - 2) := dual_exp_eq hp
  induction fuel with
  | zero =>
    intro L U bestX subs solves hLU hL hfeas hU hpow
    rw [lowPrecBinaryLoop_zero]
    have hLU_eq : L = U := by omega
    subst hLU_eq
    have h1δ : 0 < 1 + δ := by linarith
    have hpow_eq : (1 + δ) ^ (L + 1 : ℤ) = (1 + δ) ^ (3 : ℕ) * (1 + δ) ^ (L - 2 : ℤ) := by
      rw [show (L + 1 : ℤ) = (3 : ℕ) + (L - 2) by omega, zpow_add₀ h1δ.ne', zpow_natCast]
    exact ⟨hfeas, hU.trans (hpow_eq ▸ mul_le_mul_of_nonneg_left hL (by positivity)),
      le_rfl, le_rfl, by simp⟩
  | succ k ih =>
    intro L U bestX subs solves hLU hL hfeas hU hpow
    rw [lowPrecBinaryLoop_succ]
    split_ifs with hlt
    · dsimp only
      let P : ℤ := (L + U) / 2; let M : ℝ := (1 + δ) ^ P
      let q : ℝ := p / (p - 2); let budget : ℕ := subsolverMaxSteps n q δ
      have h1δ : 0 < 1 + δ := by linarith
      have hM : 0 < M := zpow_pos h1δ P
      have hsub := subsolver_guarantee (A := A) (b := b) hn hp_half hδ hδ_hi hM hb
      rw [hq_eq] at hsub
      cases hout : runSubsolver A b (p / 2) δ M budget with
      | primal x' =>
        dsimp only
        obtain ⟨hx'_feas, hx'_norm⟩ := hsub.2.2.1 x' hout
        rw [h2_half] at hx'_norm
        have hx'_U : lpNormVec p x' ≤ (1 + δ) ^ (P + 1 : ℤ) :=
          hx'_norm.trans_eq (by rw [zpow_add₀ h1δ.ne', zpow_one, mul_comm])
        have hrec := ih L P x' (subs + 1)
          (solves + subsolverSolveCount A b (p / 2) δ M budget) (by omega) hL hx'_feas hx'_U
          (by omega)
        dsimp only [P, M, q, budget] at hrec
        exact ⟨hrec.1, hrec.2.1, Nat.le_trans (Nat.le_succ _) hrec.2.2.1,
          hrec.2.2.2.1.trans (by omega),
          binary_step_solves_le hsub.1 hrec.2.2.1 hrec.2.2.2.2⟩
      | dual r' =>
        dsimp only
        obtain ⟨hr'_pos, hr'_norm, hr'_en⟩ := hsub.2.2.2 r' hout
        have hr'_ne : r' ≠ 0 := fun h ↦ absurd (congrFun h ⟨0, hn⟩) (hr'_pos ⟨0, hn⟩).ne'
        have hwd := weak_duality_lp (A := A) (b := b) hp_half (fun i ↦ (hr'_pos i).le) hr'_ne hb
        rw [hq_eq, h2_half, hr'_norm, div_one] at hwd
        have hM_le : M / (1 + δ) ≤ lpMinVal A b p := by
          have hsq : (M / (1 + δ)) ^ 2 ≤ lpMinVal A b p ^ 2 :=
            (div_pow M _ 2).symm ▸ hr'_en.trans hwd
          nlinarith [div_nonneg hM.le h1δ.le, lpMinVal_nonneg A b p]
        have hL' : (1 + δ) ^ (P + 1 - 2 : ℤ) ≤ lpMinVal A b p := by
          have heq : (1 + δ) ^ (P + 1 - 2 : ℤ) = M / (1 + δ) := by
            dsimp [M]; rw [show (P + 1 - 2 : ℤ) = P - 1 by omega, zpow_sub₀ h1δ.ne', zpow_one]
          exact heq ▸ hM_le
        have hrec := ih (P + 1) U bestX (subs + 1)
          (solves + subsolverSolveCount A b (p / 2) δ M budget) (by omega) hL' hfeas hU
          (by omega)
        dsimp only [P, M, q, budget] at hrec
        exact ⟨hrec.1, hrec.2.1, Nat.le_trans (Nat.le_succ _) hrec.2.2.1,
          hrec.2.2.2.1.trans (by omega),
          binary_step_solves_le hsub.1 hrec.2.2.1 hrec.2.2.2.2⟩
      | incomplete => exact absurd hout hsub.2.1
    · have hLU_eq : L = U := by omega
      subst hLU_eq
      have h1δ : 0 < 1 + δ := by linarith
      have hpow_eq : (1 + δ) ^ (L + 1 : ℤ) = (1 + δ) ^ (3 : ℕ) * (1 + δ) ^ (L - 2 : ℤ) := by
        rw [show (L + 1 : ℤ) = (3 : ℕ) + (L - 2) by omega, zpow_add₀ h1δ.ne', zpow_natCast]
      exact ⟨hfeas, hU.trans (hpow_eq ▸ mul_le_mul_of_nonneg_left hL (by positivity)),
        le_rfl, Nat.le_add_right _ _, by simp⟩

/-- Guarantee for literal Algorithm 1 (`low-precision.tex:27-61`)
for `2 < p` and `0 < δ ≤ (√5 - 1) / 2`: returns `xOut` with `A *ᵥ xOut = b`,
`‖xOut‖_p ≤ (1 + δ) ^ 3 * min_{Ax=b} ‖x‖_p`, subproblem count bounded by
`2 * (log (log n + 2) + log (1 / δ)) + 4`, and each subproblem calling `runSubsolver` with
linear-system solve budget `≤ 52 * ((1/δ)^((q+3)/2) + n^(1/(2q+1)) * (1/δ)^((q^2+2q)/(2q+1))) *
log(n / δ^q)` where `q = p / (p - 2)`. -/
theorem alg_main_low_guarantee {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p δ : ℝ} (hp : 2 < p) (hδ : 0 < δ) (hδ_hi : δ ≤ (Real.sqrt 5 - 1) / 2)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    let xOut := runLowPrecAlg A b p δ
    let subs := lowPrecSubproblemCount A b p δ
    let q := p / (p - 2)
    A *ᵥ xOut = b ∧ lpNormVec p xOut ≤ (1 + δ) ^ (3 : ℕ) * lpMinVal A b p ∧
      (subs : ℝ) ≤ 2 * (Real.log (Real.log n + 2) + Real.log (1 / δ)) + 4 ∧
      (lowPrecMaxLinearSolves A b p δ : ℝ) ≤ 1 + (subs : ℝ) * (52 * ((1 / δ) ^ ((q + 3) / 2) +
        (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / δ) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
        Real.log ((n : ℝ) / δ ^ q)) := by
  intro xOut subs q
  have h1δ_gt1 : 1 < 1 + δ := by linarith
  have hlog1δ_pos : 0 < Real.log (1 + δ) := Real.log_pos h1δ_gt1
  have hδ_lt1 : δ < 1 := by
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]
  have hq_gt1 : 1 < q := (one_lt_div (by linarith : 0 < p - 2)).mpr (by linarith)
  have hmax_le := subsolverMaxSteps_le hn hq_gt1 hδ hδ_hi
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_d_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ_lt1.le)
  have hlog_in : 0 ≤ Real.log (Real.log n + 2) := Real.log_nonneg (by linarith)
  have hp_ne : p ≠ 2 := hp.ne'
  by_cases hx0 : initL2Sol A b = 0
  · have hx_eq : xOut = 0 := by simp [xOut, runLowPrecAlg, hn.ne', hx0]
    have hsubs_eq : subs = 0 := by simp [subs, lowPrecSubproblemCount, hn.ne', hx0]
    have hsol_eq : lowPrecMaxLinearSolves A b p δ = 1 := by
      simp [lowPrecMaxLinearSolves, hn.ne', hx0]
    have hfeas0 : A *ᵥ (0 : Fin n → ℝ) = b := by
      simpa only [hx0] using (mulVec_initL2Sol hb).1
    refine ⟨hx_eq ▸ hfeas0, ?_, ?_, ?_⟩
    · rw [hx_eq, lpNormVec_zero]; exact mul_nonneg (by positivity) (lpMinVal_nonneg A b p)
    · rw [hsubs_eq, Nat.cast_zero]; linarith
    · rw [hsubs_eq, hsol_eq, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero]
  · have hx0_feas := (mulVec_initL2Sol hb).1
    have hrange := init_norm_range (by linarith : (2 : ℝ) ≤ p) hb
    have hnorm0_pos : 0 < lpNormVec 2 (initL2Sol A b) := (lpNormVec_pos_iff 2 _).mpr hx0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hexp_nn : 0 ≤ 1 / 2 - 1 / p := by
      have h1 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp.le
      linarith
    have hpow_ge1 : 1 ≤ (n : ℝ) ^ (1 / 2 - 1 / p) :=
      Real.one_le_rpow (by exact_mod_cast hn) hexp_nn
    have hpow_pos : 0 < (n : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_pos_of_pos hn_pos _
    have hlo_pos : 0 < lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p) :=
      div_pos hnorm0_pos hpow_pos
    have hlo_le_hi : lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p) ≤
        lpNormVec 2 (initL2Sol A b) := div_le_self hnorm0_pos.le hpow_ge1
    let L := lowPrecLower A b p δ
    let U := lowPrecUpper A b δ
    let fuel := Nat.log2 (U - L).toNat + 1
    have hlog_le : Real.log (lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p)) /
        Real.log (1 + δ) ≤ Real.log (lpNormVec 2 (initL2Sol A b)) / Real.log (1 + δ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hlo_pos hlo_le_hi) hlog1δ_pos.le
    have hLU : L ≤ U := Int.cast_le.mp ((Int.floor_le _).trans (hlog_le.trans (Int.le_ceil _)))
    have hL_pow : (1 + δ) ^ (L : ℝ) ≤
        lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p) := by
      rw [← Real.exp_log hlo_pos, Real.rpow_def_of_pos (by linarith), mul_comm]
      exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog1δ_pos).mp (Int.floor_le _))
    have hL_inv : (1 + δ) ^ (L - 2 : ℤ) ≤ lpMinVal A b p := by
      have hpow_le : (1 + δ) ^ (L - 2 : ℤ) ≤ (1 + δ) ^ (L : ℝ) := by
        simpa only [Real.rpow_intCast] using zpow_le_zpow_right₀ h1δ_gt1.le (by omega)
      exact hpow_le.trans (hL_pow.trans hrange.1)
    have hU_pow : lpNormVec 2 (initL2Sol A b) ≤ (1 + δ) ^ (U : ℝ) := by
      rw [← Real.exp_log hnorm0_pos, Real.rpow_def_of_pos (by linarith), mul_comm]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hlog1δ_pos).mp (Int.le_ceil _))
    have hU_feas_norm : lpNormVec p (initL2Sol A b) ≤ (1 + δ) ^ (U + 1 : ℤ) := by
      have hpow_le : (1 + δ) ^ (U : ℝ) ≤ (1 + δ) ^ (U + 1 : ℤ) := by
        simpa only [Real.rpow_intCast] using zpow_le_zpow_right₀ h1δ_gt1.le (by omega)
      exact (lpNormVec_le_lpNormVec_two hp.le _).trans (hU_pow.trans hpow_le)
    have hspec := lowPrecBinaryLoop_spec hn hp hδ hδ_hi hb fuel L U (initL2Sol A b) 0 1 hLU
      hL_inv hx0_feas hU_feas_norm Nat.lt_log2_self
    have hx_def : xOut = (lowPrecBinaryLoop A b p δ fuel L U (initL2Sol A b) 0 1).1 := by
      simp [xOut, runLowPrecAlg, hn.ne', hx0, hp_ne, L, U, fuel]
    have hsubs_def : subs = (lowPrecBinaryLoop A b p δ fuel L U (initL2Sol A b) 0 1).2.1 := by
      simp [subs, lowPrecSubproblemCount, hn.ne', hx0, hp_ne, L, U, fuel]
    have hsol_def : lowPrecMaxLinearSolves A b p δ =
        (lowPrecBinaryLoop A b p δ fuel L U (initL2Sol A b) 0 1).2.2 := by
      simp [lowPrecMaxLinearSolves, hn.ne', hx0, hp_ne, L, U, fuel]
    refine ⟨hx_def ▸ hspec.1, hx_def ▸ hspec.2.1, ?_, ?_⟩
    · have hsubs_fuel : (subs : ℝ) ≤ fuel := by
        rw [hsubs_def]; exact_mod_cast (by simpa only [zero_add] using hspec.2.2.2.1)
      have hlog2 := log_two_gt_half_lp
      rcases Nat.eq_zero_or_pos (U - L).toNat with hD0 | hD_pos
      · have hfuel1 : (fuel : ℝ) = 1 := by simp [fuel, hD0]
        linarith only [hsubs_fuel, hfuel1, hlog_in, hlog_d_nn]
      · have hD_cast : ((U - L).toNat : ℝ) = (U : ℝ) - (L : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hLU)
        have hL_gt : Real.log (lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p)) /
            Real.log (1 + δ) - 1 < (L : ℝ) := Int.sub_one_lt_floor _
        have hU_lt : (U : ℝ) < Real.log (lpNormVec 2 (initL2Sol A b)) /
            Real.log (1 + δ) + 1 := Int.ceil_lt_add_one _
        have hlog_sub : Real.log (lpNormVec 2 (initL2Sol A b)) -
            Real.log (lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p)) ≤
            Real.log n / 2 := by
          rw [Real.log_div hnorm0_pos.ne' hpow_pos.ne', Real.log_rpow hn_pos]
          nlinarith only [sub_le_self (1 / 2 : ℝ) (by positivity : 0 ≤ 1 / p), hlog_n_nn]
        have hdiv_le : (Real.log n / 2) / Real.log (1 + δ) ≤ Real.log n / δ :=
          (div_le_div_of_nonneg_left (by linarith only [hlog_n_nn]) (by positivity)
            (log_one_add_ge_half_lp hδ.le hδ_lt1.le)).trans_eq (by field_simp [hδ.ne'])
        have hD_ub : ((U - L).toNat : ℝ) ≤ 2 * (Real.log n + 2) * (1 / δ) := by
          have h1 : (U : ℝ) - (L : ℝ) < (Real.log (lpNormVec 2 (initL2Sol A b)) -
              Real.log (lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p))) /
              Real.log (1 + δ) + 2 := by rw [sub_div]; linarith only [hL_gt, hU_lt]
          have h2 : (Real.log (lpNormVec 2 (initL2Sol A b)) -
              Real.log (lpNormVec 2 (initL2Sol A b) / (n : ℝ) ^ (1 / 2 - 1 / p))) /
              Real.log (1 + δ) ≤ (Real.log n / 2) / Real.log (1 + δ) :=
            div_le_div_of_nonneg_right hlog_sub hlog1δ_pos.le
          have h1δ : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ_lt1.le
          have hdeq : Real.log n / δ = Real.log n * (1 / δ) := by ring
          nlinarith only [hD_cast, h1, h2, hdiv_le, h1δ, hdeq, hlog_n_nn]
        have h2pow : (2 : ℝ) ^ (U - L).toNat.log2 ≤ ((U - L).toNat : ℝ) := by
          rw [Nat.log2_eq_log_two]; exact_mod_cast Nat.pow_log_le_self 2 hD_pos.ne'
        have hlog_pow := Real.log_le_log (pow_pos (by norm_num) _) (h2pow.trans hD_ub)
        rw [Real.log_pow, Real.log_mul (by positivity) (one_div_pos.mpr hδ).ne',
          Real.log_mul (by norm_num) (by positivity)] at hlog_pow
        have hlog_nat : ((U - L).toNat.log2 : ℝ) ≤
            1 + (Real.log (Real.log n + 2) + Real.log (1 / δ)) / Real.log 2 :=
          ((le_div_iff₀ (by linarith only [hlog2] : 0 < Real.log 2)).mpr hlog_pow).trans_eq
            (by field_simp [(by linarith only [hlog2] : Real.log 2 ≠ 0)]; ring)
        have hdiv2 : (Real.log (Real.log n + 2) + Real.log (1 / δ)) / Real.log 2 ≤
            2 * (Real.log (Real.log n + 2) + Real.log (1 / δ)) := by
          rw [div_le_iff₀ (by linarith only [hlog2])]
          nlinarith only [hlog2, add_nonneg hlog_in hlog_d_nn]
        have hfuel_cast : (fuel : ℝ) = ((U - L).toNat.log2 : ℝ) + 1 := by
          dsimp [fuel]; rw [Nat.cast_add, Nat.cast_one]
        linarith only [hsubs_fuel, hfuel_cast, hlog_nat, hdiv2]
    · have hsol_le : (lowPrecMaxLinearSolves A b p δ : ℝ) ≤
          1 + (subs : ℝ) * (subsolverMaxSteps n q δ : ℝ) := by
        rw [hsol_def, hsubs_def]
        exact_mod_cast (by simpa only [Nat.sub_zero] using hspec.2.2.2.2)
      exact hsol_le.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _)))

/-- Exact exponent identities substituting `q = p / (p - 2)` in Theorem 1.1
(`omitted-proofs.tex:234-235`, `intro.tex:108`). -/
theorem lowPrec_exponent_identities {p : ℝ} (hp : 2 < p) :
    let q := p / (p - 2)
    (q + 3) / 2 = (2 * p - 3) / (p - 2) ∧
      1 / (2 * q + 1) = (p - 2) / (3 * p - 2) ∧
      (q ^ 2 + 2 * q) / (2 * q + 1) = (3 * p ^ 2 - 4 * p) / (3 * p ^ 2 - 8 * p + 4) := by
  have hp2 : p - 2 ≠ 0 := by linarith
  have h3p2 : 3 * p - 2 ≠ 0 := by linarith
  have h2q1 : 2 * (p / (p - 2)) + 1 ≠ 0 := by
    rw [show 2 * (p / (p - 2)) + 1 = (3 * p - 2) / (p - 2) by field_simp [hp2]; ring]
    exact div_ne_zero h3p2 hp2
  have hquad : 3 * p ^ 2 - 8 * p + 4 ≠ 0 := by
    have hfac : 3 * p ^ 2 - 8 * p + 4 = (3 * p - 2) * (p - 2) := by ring
    rw [hfac]; exact mul_ne_zero h3p2 hp2
  dsimp only
  refine ⟨by field_simp [hp2]; ring, ?_, ?_⟩
  · rw [div_eq_div_iff h2q1 h3p2]; field_simp [hp2]; ring
  · rw [div_eq_div_iff h2q1 hquad]; field_simp [hp2]; ring

private lemma one_add_quarter_cube_le_lp {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + ε / 4) ^ 3 ≤ 1 + ε := by nlinarith [sq_nonneg ε]

private lemma quarter_le_phi_lp {ε : ℝ} (hε1 : ε ≤ 1) :
    ε / 4 ≤ (Real.sqrt 5 - 1) / 2 := by
  have hrt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- **Theorem 1.1 (`intro.tex:104-112`,
`omitted-proofs.tex:228-236`)**: For every `p ≥ 2`, there exist a universal constant `C₁ > 0`
(here `C₁ = 16`) and a constant `C₂ > 0` depending only on `p` such that for any `0 < n`,
`0 < ε ≤ (√5 - 1) / 2`, and feasible `∃ x, A *ᵥ x = b`, Algorithm 1 with `δ = ε / 4` returns
`xOut` satisfying `A *ᵥ xOut = b` and `‖xOut‖_p ≤ (1 + ε) * min_{Ax=b} ‖x‖_p`, solving
`≤ C₁ * (log (max 2 (log₂ n)) + log (1 / ε))` subproblems, each making `≤ 1` linear-system
solve when `p = 2` and `≤ C₂ * ((1 / ε)^((2p-3)/(p-2)) + n^((p-2)/(3p-2)) *
(1 / ε)^((3p^2-4p)/(3p^2-8p+4))) * log (n / ε^(p/(p-2)))` solves when `2 < p`. -/
theorem thm_low_precision {p : ℝ} (hp : 2 ≤ p) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
      {ε : ℝ}, 0 < n → 0 < ε → ε ≤ (Real.sqrt 5 - 1) / 2 →
      (∃ x : Fin n → ℝ, A *ᵥ x = b) →
      let δ := ε / 4
      let xOut := runLowPrecAlg A b p δ
      let subs := lowPrecSubproblemCount A b p δ
      let solves := lowPrecMaxLinearSolves A b p δ
      A *ᵥ xOut = b ∧ lpNormVec p xOut ≤ (1 + ε) * lpMinVal A b p ∧
        (subs : ℝ) ≤ C₁ * (Real.log (max 2 (log₂ (n : ℝ))) + Real.log (1 / ε)) ∧
        (p = 2 → solves ≤ 1) ∧
        (2 < p → (solves : ℝ) ≤ 1 + (subs : ℝ) * (C₂ *
          ((1 / ε) ^ ((2 * p - 3) / (p - 2)) +
            (n : ℝ) ^ ((p - 2) / (3 * p - 2)) *
              (1 / ε) ^ ((3 * p ^ 2 - 4 * p) / (3 * p ^ 2 - 8 * p + 4))) *
          Real.log ((n : ℝ) / ε ^ (p / (p - 2))))) := by
  refine ⟨16, by norm_num, ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp_gt2
  · refine ⟨1, by norm_num, fun {d n A b ε} hn hε _ hb ↦ ?_⟩
    dsimp only
    have hlog2_pos : 0 < Real.log (max 2 (log₂ (n : ℝ))) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    have hε_lt1 : ε < 1 := by
      linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]
    have hlog_eps_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε_lt1.le)
    have hx0_feas := (mulVec_initL2Sol hb).1
    by_cases hx0 : initL2Sol A b = 0
    · refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl 2)⟩
      · simpa only [runLowPrecAlg, hn.ne', hx0, ↓reduceIte] using hx0_feas
      · simp only [runLowPrecAlg, hn.ne', hx0, ↓reduceIte, lpNormVec_zero]
        exact mul_nonneg (by linarith) (lpMinVal_nonneg A b 2)
      · simp only [lowPrecSubproblemCount, hn.ne', hx0, ↓reduceIte, Nat.cast_zero]
        exact mul_nonneg (by norm_num) (add_nonneg hlog2_pos.le hlog_eps_nn)
      · simp only [lowPrecMaxLinearSolves, hn.ne', hx0, ↓reduceIte, le_rfl]
    · have hopt : lpNormVec 2 (initL2Sol A b) = lpMinVal A b 2 := by
        have hrange := init_norm_range (A := A) (b := b) le_rfl hb
        rw [show (n : ℝ) ^ (1 / 2 - 1 / (2 : ℝ)) = 1 by norm_num, div_one] at hrange
        exact le_antisymm hrange.1 hrange.2
      refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl 2)⟩
      · simpa only [runLowPrecAlg, hn.ne', hx0, ↓reduceIte] using hx0_feas
      · simp only [runLowPrecAlg, hn.ne', hx0, ↓reduceIte, hopt]
        exact le_mul_of_one_le_left (lpMinVal_nonneg A b 2) (by linarith)
      · simp only [lowPrecSubproblemCount, hn.ne', hx0, ↓reduceIte, Nat.cast_zero]
        exact mul_nonneg (by norm_num) (add_nonneg hlog2_pos.le hlog_eps_nn)
      · simp only [lowPrecMaxLinearSolves, hn.ne', hx0, ↓reduceIte, le_rfl]
  · let q := p / (p - 2)
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hq_gt1 : 1 < q := (one_lt_div (by linarith : 0 < p - 2)).mpr (by linarith)
    let C₂ : ℝ := 52 * (4 : ℝ) ^ ((q + 3) / 2) * (1 + 3 * q * Real.log 4)
    refine ⟨C₂, by positivity, fun {d n A b ε} hn hε hε_hi hb ↦ ?_⟩
    dsimp only; let δ := ε / 4
    have hδ_pos : 0 < δ := by positivity
    have hε_lt1 : ε < 1 := by
      linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]
    have halg := alg_main_low_guarantee hn hp_gt2 hδ_pos (quarter_le_phi_lp hε_lt1.le) hb
    refine ⟨halg.1, halg.2.1.trans (mul_le_mul_of_nonneg_right
      (one_add_quarter_cube_le_lp hε.le hε_lt1.le) (lpMinVal_nonneg A b p)), ?_,
      fun h2 ↦ absurd h2 hp_gt2.ne', fun _ ↦ ?_⟩
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
      have hlog_in : Real.log (Real.log n + 2) ≤
          Real.log (max 2 (log₂ (n : ℝ))) + Real.log 2 := by
        have hn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        have h1 : Real.log (n : ℝ) ≤ log₂ (n : ℝ) := by
          rw [log₂_def]; exact le_div_self hn_nn hlog2_pos hlog2_le1
        have hle : Real.log n + 2 ≤ 2 * max 2 (log₂ (n : ℝ)) := by
          linarith [le_max_right (2 : ℝ) (log₂ (n : ℝ)), le_max_left (2 : ℝ) (log₂ (n : ℝ))]
        calc Real.log (Real.log n + 2)
            ≤ Real.log (2 * max 2 (log₂ (n : ℝ))) := Real.log_le_log (by linarith only [hn_nn]) hle
          _ = Real.log (max 2 (log₂ (n : ℝ))) + Real.log 2 := by
              rw [Real.log_mul (by norm_num)
                (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne', add_comm]
      have hlog_d : Real.log (1 / δ) = Real.log (1 / ε) + 2 * Real.log 2 := by
        rw [show (1 / δ : ℝ) = 4 * (1 / ε) by dsimp [δ]; ring,
          Real.log_mul (by norm_num) (one_div_pos.mpr hε).ne',
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      have hlog_max : Real.log 2 ≤ Real.log (max 2 (log₂ (n : ℝ))) :=
        Real.log_le_log (by norm_num) (le_max_left _ _)
      have hlog_eps_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε_lt1.le)
      linarith only [halg.2.2.1, hlog_in, hlog_d, hlog_max, hlog_eps_nn, log_two_gt_half_lp]
    · have hid := lowPrec_exponent_identities hp_gt2
      dsimp only at hid
      rw [← hid.1, ← hid.2.1, ← hid.2.2]
      have h1ε_pos : 0 < 1 / ε := one_div_pos.mpr hε
      have hpow_le : (4 : ℝ) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) ≤ (4 : ℝ) ^ ((q + 3) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hdiff : (q + 3) / 2 - (q ^ 2 + 2 * q) / (2 * q + 1) =
            (3 * q + 3) / (2 * (2 * q + 1)) := by
          field_simp [(by linarith : 2 * q + 1 ≠ 0)]; ring
        linarith only [hdiff, show 0 ≤ (3 * q + 3) / (2 * (2 * q + 1)) by positivity]
      have hsum_le : (1 / δ) ^ ((q + 3) / 2) +
            (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / δ) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) ≤
          (4 : ℝ) ^ ((q + 3) / 2) * ((1 / ε) ^ ((q + 3) / 2) +
            (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) := by
        rw [show (1 / δ : ℝ) = 4 * (1 / ε) by dsimp [δ]; ring,
          Real.mul_rpow (by norm_num) h1ε_pos.le, Real.mul_rpow (by norm_num) h1ε_pos.le]
        have hterm2 := mul_le_mul_of_nonneg_right hpow_le
          (by positivity : 0 ≤ (n : ℝ) ^ (1 / (2 * q + 1)) *
            (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)))
        nlinarith only [hterm2]
      have hlog_gt : (1 / 3 : ℝ) < Real.log ((n : ℝ) / ε ^ q) := by
        have h13 : (1 / 3 : ℝ) < Real.log (3 / 2) := by
          have hexp3 : Real.exp (1 / 3 : ℝ) ^ 3 < (3 / 2 : ℝ) ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith only [exp_one_lt_three_lp]
          exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr
            (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hexp3)
        have hsqrt5 : Real.sqrt 5 < 7 / 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
        have hεq_le : ε ^ q ≤ ε := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε_lt1.le hq_gt1.le
        have h32_lt : (3 / 2 : ℝ) < (n : ℝ) / ε ^ q := (lt_div_iff₀ (Real.rpow_pos_of_pos hε _)).mpr
          (by nlinarith only [hε_hi, hsqrt5, hεq_le, (by exact_mod_cast hn : (1 : ℝ) ≤ n)])
        exact h13.trans (Real.log_lt_log (by norm_num) h32_lt)
      have hlog_le : Real.log ((n : ℝ) / δ ^ q) ≤
          (1 + 3 * q * Real.log 4) * Real.log ((n : ℝ) / ε ^ q) := by
        have hdiv_eq : (n : ℝ) / δ ^ q = (4 : ℝ) ^ q * ((n : ℝ) / ε ^ q) := by
          rw [show δ ^ q = ε ^ q / (4 : ℝ) ^ q from
            Real.div_rpow hε.le (by norm_num : (0 : ℝ) ≤ 4) q]
          field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) q).ne']
        rw [hdiv_eq, Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) q).ne'
            (div_pos (Nat.cast_pos.mpr hn) (Real.rpow_pos_of_pos hε q)).ne',
          Real.log_rpow (by norm_num : (0 : ℝ) < 4)]
        nlinarith only [hlog_gt, mul_nonneg hq_pos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]
      have hprod : 52 * ((1 / δ) ^ ((q + 3) / 2) +
            (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / δ) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
          Real.log ((n : ℝ) / δ ^ q) ≤
          C₂ * ((1 / ε) ^ ((q + 3) / 2) +
            (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
          Real.log ((n : ℝ) / ε ^ q) := by
        have hδq_le1 : δ ^ q ≤ 1 := Real.rpow_le_one hδ_pos.le (by dsimp [δ]; linarith) hq_pos.le
        have hlogd_nn : 0 ≤ Real.log ((n : ℝ) / δ ^ q) := Real.log_nonneg
          ((one_le_div (Real.rpow_pos_of_pos hδ_pos q)).mpr (hδq_le1.trans (by exact_mod_cast hn)))
        have h1 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 52)
        exact (mul_le_mul h1 hlog_le hlogd_nn (by positivity)).trans_eq (by dsimp [C₂]; ring)
      exact halg.2.2.2.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)))

/-- Non-vacuity witness on `Fin 3` instantiating `thm_low_precision` at `p = 4`, `ε = 1 / 4` on
`A = !![1, 1, 0; 0, 1, 1]`, `b = ![2, 2]`. -/
theorem lowPrec_fin3_witness :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1]]
      let b : Fin 2 → ℝ := ![2, 2]
      let p : ℝ := 4
      let ε : ℝ := 1 / 4
      let δ := ε / 4
      let xOut := runLowPrecAlg A b p δ
      let subs := lowPrecSubproblemCount A b p δ
      let solves := lowPrecMaxLinearSolves A b p δ
      A *ᵥ xOut = b ∧ lpNormVec p xOut ≤ (1 + ε) * lpMinVal A b p ∧
        (subs : ℝ) ≤ C₁ * (Real.log (max 2 (log₂ (3 : ℝ))) + Real.log (1 / ε)) ∧
        (solves : ℝ) ≤ 1 + (subs : ℝ) * (C₂ *
          ((1 / ε) ^ ((2 * p - 3) / (p - 2)) +
            (3 : ℝ) ^ ((p - 2) / (3 * p - 2)) *
              (1 / ε) ^ ((3 * p ^ 2 - 4 * p) / (3 * p ^ 2 - 8 * p + 4))) *
          Real.log ((3 : ℝ) / ε ^ (p / (p - 2)))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hthm⟩ := thm_low_precision (p := 4) (by norm_num)
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  have hrt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb : ∃ x : Fin 3 → ℝ,
      (Matrix.of ![![1, 1, 0], ![0, 1, 1]] : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ x = ![2, 2] :=
    ⟨![1, 1, 1], by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num⟩
  have h := hthm (by norm_num : 0 < 3) (by norm_num : (0 : ℝ) < 1 / 4) (by linarith) hb
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2 (by norm_num)⟩

end LowPrecTheorems

end Papers.arxiv_2510_01729
