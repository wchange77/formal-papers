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

public import Papers.arxiv_2510_01729.ResidualSolverCore

/-!
# Regularized Residual Solver: Convergence Bounds, Full Guarantee, and Schur Reduction

This module establishes the high- and low-scale iteration bounds (`residual_bound_t_hi`,
`residual_t_lo_cert`, `residual_bound_t_lo`), uniform and fixed-`p` step bounds
(`residualMaxSteps_le_uniform`, `residualMaxSteps_le_fixed_p`), full Algorithm 4 termination and
correctness (`residual_high_subsolver`, `residual_large_p`, `residual_solver_guarantee`), and the
rank-1 Schur-complement equivalence (`residual_schur_solve_pinv_eq`, `residual_schur_solve_eq`),
building on `Papers.arxiv_2510_01729.ResidualSolverCore`.

## Main declarations

- **Iteration bounds**: `residual_bound_t_hi`, `residual_t_lo_cert`, `residual_bound_t_lo`.
- **Complexity and full guarantee**: `residualMaxSteps_le_uniform`, `residualMaxSteps_le_fixed_p`,
  `residual_high_subsolver`, `residual_large_p`, `residual_solver_guarantee`.
- **Schur-complement solve reduction**: `residual_schur_solve_pinv_eq`,
  `residual_schur_solve_eq`.

## Source correspondence

- `high-precision.tex:60-116, 146-151` and `omitted-proofs.tex:415-425, 475-481, 608-736`
  (`arXiv:2510.01729v1`):
  - `omitted-proofs.tex:415-425` (Lemma E.1):
    `residualMaxSteps_le_uniform`, `residualMaxSteps_le_fixed_p`, `residual_solver_guarantee`.
  - `omitted-proofs.tex:608-623` (Lemma E.9): `residual_bound_t_hi`.
  - `omitted-proofs.tex:628-672` (Lemma E.10): `residual_t_lo_cert`.
  - `omitted-proofs.tex:676-722` (Lemma E.11): `residual_bound_t_lo`.
  - `omitted-proofs.tex:726-735` (Lemma E.12, Lemma E.4):
    `residual_high_subsolver`, `residual_large_p`.
  - `high-precision.tex:146-151`: `residual_schur_solve_pinv_eq`, `residual_schur_solve_eq`.

## Source notes

- Core discrepancies (`lem:high-case1` threshold `2M` vs `2M^2` and Case 3 unit-norm
  normalization) are handled in `Papers.arxiv_2510_01729.ResidualSolverCore`.
- `omitted-proofs.tex:644` writes `x_i^(t)` instead of `|x_i^(t)|` and lines 655, 671 estimate
  `2 - √2 ≥ 1/2`; `residual_t_lo_cert` uses `|x_i^(t)|` directly and proves `≥ 2/5 > 1/4`.
-/

public section

namespace Papers.arxiv_2510_01729

open Finset Real Set
open scoped BigOperators Matrix

/-! ### 1. Convergence Bounds (`T_hi` and `T_lo`) -/

section ConvergenceBounds

variable {d n : ℕ}

private lemma log₂_two_mul_nonneg (hn : 0 < n) : 0 ≤ log₂ (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [log₂_def]; exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le

private lemma thresh_rpow_gt_two (hn : 3 ≤ n) {q : ℝ} (hq : 1 < q) :
    2 < residualThresh n q ^ q := by
  have hpow : (2 : ℝ) ^ (3 : ℕ) < ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have h23 := lt_of_pow_lt_pow_left₀ 3 (Real.rpow_pos_of_pos (by norm_num) _).le hpow
  have hexp : (2 / 3 : ℝ) ≤ 2 / (2 * q + 1) * q := by
    rw [show 2 / (2 * q + 1) * q = (2 * q) / (2 * q + 1) by ring,
      div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  rw [residualThresh_def, ← Real.rpow_mul (Nat.cast_nonneg n)]
  exact h23.trans_le ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp).trans
    (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by positivity)))

private lemma residualInitLarge_rpow (hn : 0 < n) {q : ℝ} (hq : 1 < q) (i : Fin n) :
    residualInitLarge n q i ^ q = ((2 * q - 1) / (2 * q)) ^ q / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq0 : 0 < q := by linarith
  rw [residualInitLarge_def, show (2 * q - 1) / (2 * q * (n : ℝ) ^ (1 / q)) =
      ((2 * q - 1) / (2 * q)) / (n : ℝ) ^ (1 / q) by ring,
    Real.div_rpow (div_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]

private lemma residualInitLarge_norm (hn : 0 < n) {q : ℝ} (hq : 1 < q) :
    (∀ i : Fin n, 0 < residualInitLarge n q i) ∧
      lpNormVec q (residualInitLarge n q) = (2 * q - 1) / (2 * q) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq0 : 0 < q := by linarith
  have hpos : ∀ i : Fin n, 0 < residualInitLarge n q i := fun _ ↦ by
    rw [residualInitLarge_def]
    exact div_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos hn_pos _))
  refine ⟨hpos, ?_⟩
  rw [lpNormVec_eq_sum hq0, Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_of_pos (hpos i), residualInitLarge_rpow hn hq i], Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne',
    ← Real.rpow_mul (div_nonneg (by linarith) (by linarith)), mul_one_div_cancel hq0.ne',
    Real.rpow_one]

private lemma lpNormVec_rpow_eq_sum_of_pos {q : ℝ} (hq : 0 < q) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) : lpNormVec q v ^ q = ∑ i : Fin n, v i ^ q := by
  rw [lpNormVec_rpow_eq_sum hq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (hv i)]

private lemma lpNormVec_sum_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset ι)
    (f : ι → Fin n → ℝ) : lpNormVec p (∑ t ∈ s, f t) ≤ ∑ t ∈ s, lpNormVec p (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lpNormVec_add_le hp _ _).trans (by gcongr)

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow
      (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg fun i hi ↦ hf i (by simp [hi])),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_subset_le_of_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun x hx ↦ zero_le_one.trans (hf x (hst hx)))
    (Finset.prod_induction f (1 ≤ ·) (fun _ _ ha hb ↦ by nlinarith only [ha, hb]) le_rfl
      fun x hx ↦ hf x (Finset.sdiff_subset hx))

private lemma prod_residualAlpha_eq {q M : ℝ} {r x : ℕ → Fin n → ℝ} {k : ℕ}
    (hstep : ∀ t < k, r (t + 1) = residualNextR (r t) (x t) q M) (m : ℕ) (hm : m ≤ k)
    (i : Fin n) : r m i = r 0 i * ∏ t ∈ Finset.range m, residualAlpha (r t) (x t) q M i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hstep m hm, residualNextR_def, Finset.prod_range_succ]; dsimp only
    rw [ih (Nat.le_of_succ_le hm)]; ring

private lemma traj_props (hn : 0 < n) {q M : ℝ} (hq : 1 < q) (hM : 0 < M)
    {r x : ℕ → Fin n → ℝ} {k : ℕ} (hr0 : r 0 = residualInitLarge n q)
    (hstep : ∀ t < k, r (t + 1) = residualNextR (r t) (x t) q M) :
    (∀ t ≤ k, ∀ i, 0 < r t i) ∧ (∀ t ≤ k, ∀ i, r 0 i ≤ r t i) ∧
      (∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ k → ∀ i, r t₁ i ≤ r t₂ i) := by
  have h0 := (residualInitLarge_norm hn hq).1; rw [← hr0] at h0; have hq0 : 0 < q := by linarith
  have hpos : ∀ t ≤ k, ∀ i, 0 < r t i := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ h0
    | succ m ih =>
      intro hm i; rw [hstep m hm, residualNextR_def]; dsimp only
      exact mul_pos (by linarith [one_le_residualAlpha (r := r m) (x := x m) hq0 hM i])
        (ih (Nat.le_of_succ_le hm) i)
  have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ k → ∀ i, r t₁ i ≤ r t₂ i := by
    intro t₁ t₂ h12 h2k i; induction t₂ with
    | zero => cases Nat.le_zero.mp h12; exact le_rfl
    | succ m ih =>
      refine (eq_or_lt_of_le h12).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h2k)).trans ?_
      rw [hstep m h2k, residualNextR_def]; dsimp only
      exact le_mul_of_one_le_left (hpos m (Nat.le_of_succ_le h2k) i).le
        (one_le_residualAlpha hq0 hM i)
  exact ⟨hpos, fun t ht i ↦ hmono 0 t (Nat.zero_le t) ht i, hmono⟩

private lemma le_two_mul_sq_of_alpha_eq_one {r x : Fin n → ℝ} {q M : ℝ} (hq0 : 0 < q)
    (hM : 0 < M) {i : Fin n} (hα : residualAlpha r x q M i = 1) :
    lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1) ≤ 2 * M ^ 2 := by
  by_contra hc
  have hγ : residualGamma r x q M i =
      (lpNormVec q r ^ (q - 1) * x i ^ 2 / r i ^ (q - 1)) / M ^ 2 := by
    rw [residualGamma_def, ite_eq_left_of_eq_true _ _ (eq_true (lt_of_not_ge hc).le)]
  have hlt2 : 2 < residualGamma r x q M i := by
    rw [hγ, lt_div_iff₀ (sq_pos_of_pos hM)]; linarith [lt_of_not_ge hc]
  have h1 : 1 < residualAlpha r x q M i := by
    rw [residualAlpha_def]; exact Real.one_lt_rpow (by linarith) (one_div_pos.mpr hq0)
  linarith

/-- Upper bound on large-step iterations (Lemma E.9, `omitted-proofs.tex:608-623`).
-/
theorem residual_bound_t_hi (hn : 3 ≤ n) {q M : ℝ} (hq : 1 < q) (hM : 0 < M)
    {r x : ℕ → Fin n → ℝ} {k : ℕ} (hr0 : r 0 = residualInitLarge n q)
    (hstep : ∀ t < k, r (t + 1) = residualNextR (r t) (x t) q M)
    (hk : lpNormVec q (r k) ≤ 1) :
    let S := residualThresh n q
    let T'_hi := (Finset.range k).filter fun t ↦ ∃ i, S ≤ residualAlpha (r t) (x t) q M i
    let T_hi := (Finset.range (k + 1)).filter fun t ↦ ∃ i, S ≤ residualAlpha (r t) (x t) q M i
    (T'_hi.card : ℝ) ≤ (n : ℝ) / (S ^ q - 1) ∧ (n : ℝ) / (S ^ q - 1) ≤ 2 * (n : ℝ) / S ^ q ∧
      2 * (n : ℝ) / S ^ q = 2 * (n : ℝ) ^ (1 / (2 * q + 1)) ∧
      (T_hi.card : ℝ) ≤ 3 * (n : ℝ) ^ (1 / (2 * q + 1)) := by
  intro S T'_hi T_hi
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; have hq0 : 0 < q := by linarith
  have hSq_gt : 2 < S ^ q := thresh_rpow_gt_two hn hq
  have hS_pos : 0 < S := by
    rw [show S = residualThresh n q from rfl, residualThresh_def]; positivity
  obtain ⟨hpos_all, hr0_le, _⟩ := traj_props hn0 hq hM hr0 hstep
  let c : ℝ := ((2 * q - 1) / (2 * q)) ^ q
  have hc_half : (1 / 2 : ℝ) ≤ c := (half_le_one_sub_inv_two_mul_rpow hq.le).1
  have h0_norm : lpNormVec q (r 0) ^ q = c := by rw [hr0, (residualInitLarge_norm hn0 hq).2]
  have hterm_ge : ∀ t ∈ T'_hi, (S ^ q - 1) * c / (n : ℝ) ≤
      lpNormVec q (r (t + 1)) ^ q - lpNormVec q (r t) ^ q := fun t ht ↦ by
    obtain ⟨htk, i, hi⟩ := Finset.mem_filter.mp ht; rw [Finset.mem_range] at htk
    rw [lpNormVec_rpow_eq_sum_of_pos hq0 (hpos_all (t + 1) htk),
      lpNormVec_rpow_eq_sum_of_pos hq0 (hpos_all t htk.le), ← Finset.sum_sub_distrib]
    have hsingle := Finset.single_le_sum (fun j _ ↦ show 0 ≤ r (t + 1) j ^ q - r t j ^ q by
      rw [hstep t htk, residualNextR_def]; dsimp only
      exact sub_nonneg.mpr (Real.rpow_le_rpow (hpos_all t htk.le j).le
        (le_mul_of_one_le_left (hpos_all t htk.le j).le (one_le_residualAlpha hq0 hM j)) hq0.le))
      (Finset.mem_univ i)
    have hmul := mul_le_mul (sub_le_sub_right (Real.rpow_le_rpow hS_pos.le hi hq0.le) 1)
      (Real.rpow_le_rpow (hpos_all 0 (Nat.zero_le k) i).le (hr0_le t htk.le i) hq0.le)
      (Real.rpow_nonneg (hpos_all 0 (Nat.zero_le k) i).le _)
      (sub_nonneg.mpr (Real.one_le_rpow (one_le_residualAlpha (q := q) hq0 hM i) hq0.le))
    rw [show r 0 i ^ q = c / (n : ℝ) by rw [hr0]; exact residualInitLarge_rpow hn0 hq i] at hmul
    have hstep_i : (S ^ q - 1) * (c / (n : ℝ)) ≤ r (t + 1) i ^ q - r t i ^ q := by
      rw [hstep t htk, residualNextR_def]; dsimp only
      rw [Real.mul_rpow (by linarith [one_le_residualAlpha (r := r t) (x := x t) hq0 hM i])
        (hpos_all t htk.le i).le]; linarith
    rw [mul_div_assoc]; linarith
  have hsum_T' : (T'_hi.card : ℝ) * ((S ^ q - 1) * c / (n : ℝ)) ≤ 1 - c := by
    have h1 : (T'_hi.card : ℝ) * ((S ^ q - 1) * c / (n : ℝ)) ≤
        ∑ t ∈ T'_hi, (lpNormVec q (r (t + 1)) ^ q - lpNormVec q (r t) ^ q) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_ge
    have h2 : ∑ t ∈ T'_hi, (lpNormVec q (r (t + 1)) ^ q - lpNormVec q (r t) ^ q) ≤
        ∑ t ∈ Finset.range k, (lpNormVec q (r (t + 1)) ^ q - lpNormVec q (r t) ^ q) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t ht _ ↦ by
        rw [Finset.mem_range] at ht
        refine sub_nonneg.mpr (Real.rpow_le_rpow (lpNormVec_nonneg q _)
          (lpNormVec_le_lpNormVec_of_abs_le hq0 fun j ↦ ?_) hq0.le)
        rw [abs_of_pos (hpos_all t ht.le j), abs_of_pos (hpos_all (t + 1) ht j),
          hstep t ht, residualNextR_def]; dsimp only
        exact le_mul_of_one_le_left (hpos_all t ht.le j).le (one_le_residualAlpha hq0 hM j)
    have htele := Finset.sum_range_sub (fun t ↦ lpNormVec q (r t) ^ q) k
    have hk_q : lpNormVec q (r k) ^ q ≤ 1 := by
      simpa using Real.rpow_le_rpow (lpNormVec_nonneg q _) hk hq0.le
    linarith [h1, h2, htele, h0_norm, hk_q]
  have hb1 : (T'_hi.card : ℝ) ≤ (n : ℝ) / (S ^ q - 1) := by
    rw [le_div_iff₀ (by linarith)]; have hc_pos : 0 < c := by linarith
    have hc_ratio : (1 - c) / c ≤ 1 := by rw [div_le_one hc_pos]; linarith
    calc (T'_hi.card : ℝ) * (S ^ q - 1)
        = (T'_hi.card : ℝ) * ((S ^ q - 1) * c / (n : ℝ)) * ((n : ℝ) / c) := by
            field_simp [hc_pos.ne', hn_pos.ne']
      _ ≤ (1 - c) * ((n : ℝ) / c) := by gcongr
      _ = (n : ℝ) * ((1 - c) / c) := by ring
      _ ≤ (n : ℝ) := by simpa using mul_le_mul_of_nonneg_left hc_ratio hn_pos.le
  have hb2 : (n : ℝ) / (S ^ q - 1) ≤ 2 * (n : ℝ) / S ^ q := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hn_pos, hSq_gt]
  have hb3 : 2 * (n : ℝ) / S ^ q = 2 * (n : ℝ) ^ (1 / (2 * q + 1)) := by
    have hSq_eq : S ^ q = (n : ℝ) ^ (2 * q / (2 * q + 1)) := by
      dsimp [S]; rw [residualThresh_def, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hSq_eq, mul_div_assoc]; nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn_pos]
    congr 2; field_simp [(by linarith : 2 * q + 1 ≠ 0)]; ring
  have hT_sub : T_hi ⊆ T'_hi ∪ {k} := fun t ht ↦ by
    obtain ⟨htr, hex⟩ := Finset.mem_filter.mp ht; rw [Finset.mem_range, Nat.lt_succ_iff] at htr
    exact (eq_or_lt_of_le htr).elim (fun h ↦ Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hex⟩)
  have hcard_le : (T_hi.card : ℝ) ≤ (T'_hi.card : ℝ) + 1 := by
    have h := (Finset.card_le_card hT_sub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at h; exact_mod_cast h
  have hn_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * q + 1)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  exact ⟨hb1, hb2, hb3, by linarith⟩

private lemma residual_t_lo_cert_two_fifths {p M : ℝ} (hp : 1 < p) (hM : 0 < M)
    {r x : ℕ → Fin n → ℝ} {k : ℕ} (hr0 : r 0 = residualInitLarge n (p / (p - 1)))
    (hstep : ∀ t < k, r (t + 1) = residualNextR (r t) (x t) (p / (p - 1)) M)
    (hk : lpNormVec (p / (p - 1)) (r k) ≤ 1)
    {T'_lo : Finset ℕ} (hT : T'_lo ⊆ Finset.range k) (hT_ne : T'_lo.Nonempty)
    (havg : 2 * M < lpNormVec (2 * p) ((T'_lo.card : ℝ)⁻¹ • ∑ t ∈ T'_lo, x t)) :
    let q := p / (p - 1)
    ∃ i : Fin n, (2 / 5 : ℝ) * (T'_lo.card : ℝ) ≤
      ∑ t ∈ T'_lo.filter (fun t ↦ 1 < residualAlpha (r t) (x t) q M i),
        Real.sqrt (residualAlpha (r t) (x t) q M i) := by
  intro q
  have hn0 : 0 < n := by
    by_contra h; obtain rfl : n = 0 := by omega
    have h0 : ((T'_lo.card : ℝ)⁻¹ • ∑ t ∈ T'_lo, x t) = 0 := funext fun i ↦ Fin.elim0 i
    rw [h0, lpNormVec_zero] at havg; linarith
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 * p := by positivity
  have h2p1 : 1 ≤ 2 * p := by linarith
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hqp : (q - 1) * p = q := by dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
  obtain ⟨hpos_all, hr0_le, hmono⟩ := traj_props hn0 hq hM hr0 hstep
  have hnorm_pos : ∀ t ≤ k, 0 < lpNormVec q (r t) := fun t ht ↦
    (lpNormVec_pos_iff q (r t)).mpr fun h ↦ (hpos_all t ht ⟨0, hn0⟩).ne' (congrFun h ⟨0, hn0⟩)
  let u : ℕ → Fin n → ℝ := fun t i ↦ Real.sqrt (r t i ^ (q - 1) / lpNormVec q (r t) ^ (q - 1))
  let v : ℕ → Fin n → ℝ := fun t i ↦ if 1 < residualAlpha (r t) (x t) q M i then
    Real.sqrt (residualAlpha (r t) (x t) q M i ^ q * r t i ^ (q - 1) /
      lpNormVec q (r t) ^ (q - 1)) else 0
  have hx_bound : ∀ t ∈ T'_lo, ∀ i : Fin n, |x t i| / M ≤ Real.sqrt 2 * u t i + v t i := by
    intro t ht i; have htk := Finset.mem_range.mp (hT ht)
    have hnorm_t := Real.rpow_pos_of_pos (hnorm_pos t htk.le) (q - 1)
    have hrt_i := Real.rpow_pos_of_pos (hpos_all t htk.le i) (q - 1)
    rcases eq_or_lt_of_le (one_le_residualAlpha (r := r t) (x := x t) hq0 hM i) with h1 | hlt
    · have hle2 := (div_le_iff₀ hrt_i).mp (le_two_mul_sq_of_alpha_eq_one hq0 hM h1.symm)
      have hsq : (|x t i| / M) ^ 2 ≤ (Real.sqrt 2 * u t i) ^ 2 := by
        rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (div_nonneg hrt_i.le hnorm_t.le), div_le_iff₀ (sq_pos_of_pos hM)]
        rw [mul_comm] at hle2
        exact ((le_div_iff₀ hnorm_t).mpr hle2).trans_eq (by ring)
      have hu_nn : 0 ≤ Real.sqrt 2 * u t i := by dsimp [u]; positivity
      have hle : |x t i| / M ≤ Real.sqrt 2 * u t i := by
        nlinarith only [hsq, div_nonneg (abs_nonneg (x t i)) hM.le, hu_nn]
      exact hle.trans (le_add_of_nonneg_right (by dsimp [v]; split_ifs <;> positivity))
    · have hαq := (two_le_residualAlpha_rpow hq0 hM (hpos_all t htk.le i) hlt).2
      have hsq : (|x t i| / M) ^ 2 = v t i ^ 2 := by
        dsimp [v]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), Real.sq_sqrt (by positivity), hαq,
          div_pow, sq_abs]; field_simp [hnorm_t.ne', hrt_i.ne', (sq_pos_of_pos hM).ne']
      have hv_nn : 0 ≤ v t i := by dsimp [v]; split_ifs <;> positivity
      have hveq : |x t i| / M = v t i := by
        nlinarith only [hsq, div_nonneg (abs_nonneg (x t i)) hM.le, hv_nn]
      exact hveq ▸ le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))
  have hu_norm : ∀ t ≤ k, lpNormVec (2 * p) (u t) = 1 := fun t ht ↦ by
    rw [lpNormVec_eq_sum h2p]
    have hterm : ∀ i : Fin n, |u t i| ^ (2 * p) = r t i ^ q / lpNormVec q (r t) ^ q := fun i ↦ by
      have hrt_nn : 0 ≤ r t i ^ (q - 1) := Real.rpow_nonneg (hpos_all t ht i).le _
      have hnt_nn : 0 ≤ lpNormVec q (r t) ^ (q - 1) := Real.rpow_nonneg (lpNormVec_nonneg q _) _
      dsimp [u]; rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (div_nonneg hrt_nn hnt_nn), show (1 / 2 : ℝ) * (2 * p) = p by ring,
        Real.div_rpow hrt_nn hnt_nn, ← Real.rpow_mul (hpos_all t ht i).le,
        ← Real.rpow_mul (hnorm_pos t ht).le, hqp]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div,
      ← lpNormVec_rpow_eq_sum_of_pos hq0 (hpos_all t ht),
      div_self (Real.rpow_pos_of_pos (hnorm_pos t ht) _).ne', Real.one_rpow]
  have hcard_pos : (0 : ℝ) < T'_lo.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hT_ne)
  have havg_mul : 2 * (T'_lo.card : ℝ) < lpNormVec (2 * p) (M⁻¹ • ∑ t ∈ T'_lo, x t) := by
    rw [lpNormVec_smul h2p1, abs_of_pos (inv_pos.mpr hM), lt_inv_mul_iff₀ hM]
    rw [lpNormVec_smul h2p1, abs_of_pos (inv_pos.mpr hcard_pos), lt_inv_mul_iff₀ hcard_pos] at havg
    linarith
  have hv_gt : (2 - Real.sqrt 2) * (T'_lo.card : ℝ) < lpNormVec (2 * p) (∑ t ∈ T'_lo, v t) := by
    have hpt : ∀ i : Fin n, |(M⁻¹ • ∑ t ∈ T'_lo, x t) i| ≤
        |(∑ t ∈ T'_lo, (fun j ↦ Real.sqrt 2 * u t j)) i + (∑ t ∈ T'_lo, v t) i| := fun i ↦ by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, inv_mul_eq_div]
      have h1 : |∑ t ∈ T'_lo, x t i| / M ≤ ∑ t ∈ T'_lo, |x t i| / M := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hM.le
      rw [abs_div, abs_of_pos hM]
      exact h1.trans ((Finset.sum_le_sum fun t ht ↦ hx_bound t ht i).trans
        (by rw [Finset.sum_add_distrib]; exact le_abs_self _))
    have hu_sum : lpNormVec (2 * p) (∑ t ∈ T'_lo, fun j ↦ Real.sqrt 2 * u t j) ≤
        Real.sqrt 2 * (T'_lo.card : ℝ) := by
      refine (lpNormVec_sum_le h2p1 T'_lo _).trans ?_
      have hterm : ∀ t ∈ T'_lo, lpNormVec (2 * p) (fun j ↦ Real.sqrt 2 * u t j) = Real.sqrt 2 :=
        fun t ht ↦ by
          change lpNormVec (2 * p) (Real.sqrt 2 • u t) = Real.sqrt 2
          rw [lpNormVec_smul h2p1, abs_of_nonneg (Real.sqrt_nonneg _),
            hu_norm t (Finset.mem_range.mp (hT ht)).le, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith [(lpNormVec_le_lpNormVec_of_abs_le h2p hpt).trans (lpNormVec_add_le h2p1 _ _)]
  let F : Fin n → ℝ := fun i ↦
    ∑ t ∈ T'_lo.filter (fun t ↦ 1 < residualAlpha (r t) (x t) q M i),
      Real.sqrt (residualAlpha (r t) (x t) q M i)
  have hF_nn : ∀ i, 0 ≤ F i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hv_le_F : ∀ i : Fin n, (∑ t ∈ T'_lo, v t i) ^ (2 * p) ≤
      (r k i ^ q / lpNormVec q (r 0) ^ q) * F i ^ (2 * p) := fun i ↦ by
    have hterm_le : ∀ t ∈ T'_lo, v t i ≤
        (if 1 < residualAlpha (r t) (x t) q M i then Real.sqrt (residualAlpha (r t) (x t) q M i)
         else 0) * Real.sqrt (r k i ^ (q - 1) / lpNormVec q (r 0) ^ (q - 1)) := fun t ht ↦ by
      have htk := Finset.mem_range.mp (hT ht)
      by_cases hlt : 1 < residualAlpha (r t) (x t) q M i
      · simp only [v, hlt, ↓reduceIte]
        have hr_mono_t : residualAlpha (r t) (x t) q M i * r t i ≤ r k i := by
          have : r (t + 1) i = residualAlpha (r t) (x t) q M i * r t i := by
            rw [hstep t htk, residualNextR_def]
          exact this ▸ hmono (t + 1) k htk le_rfl i
        have hpow1 : residualAlpha (r t) (x t) q M i ^ q * r t i ^ (q - 1) =
            residualAlpha (r t) (x t) q M i *
              (residualAlpha (r t) (x t) q M i * r t i) ^ (q - 1) := by
          rw [Real.mul_rpow (by linarith) (hpos_all t htk.le i).le, ← mul_assoc,
            ← Real.rpow_one_add' (by linarith) (by linarith), show 1 + (q - 1) = q by ring]
        have hnorm_mono : lpNormVec q (r 0) ^ (q - 1) ≤ lpNormVec q (r t) ^ (q - 1) :=
          Real.rpow_le_rpow (lpNormVec_nonneg q _) (lpNormVec_le_lpNormVec_of_abs_le hq0 fun j ↦ by
            rw [abs_of_pos (hpos_all 0 (Nat.zero_le k) j), abs_of_pos (hpos_all t htk.le j)]
            exact hr0_le t htk.le j) hq1.le
        have hnum : residualAlpha (r t) (x t) q M i ^ q * r t i ^ (q - 1) ≤
            residualAlpha (r t) (x t) q M i * r k i ^ (q - 1) := by
          rw [hpow1]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (mul_nonneg (by linarith) (hpos_all t htk.le i).le) hr_mono_t hq1.le) (by linarith)
        have h1 :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (hnorm_pos t htk.le).le (q - 1))
        have h2 := div_le_div_of_nonneg_left
          (mul_nonneg (by linarith : 0 ≤ residualAlpha (r t) (x t) q M i)
            (Real.rpow_nonneg (hpos_all k le_rfl i).le (q - 1)))
          (Real.rpow_pos_of_pos (hnorm_pos 0 (Nat.zero_le k)) (q - 1)) hnorm_mono
        rw [← Real.sqrt_mul (by linarith)]
        exact Real.sqrt_le_sqrt ((h1.trans h2).trans_eq (by ring))
      · simp [v, hlt]
    have hsum_v : ∑ t ∈ T'_lo, v t i ≤
        F i * Real.sqrt (r k i ^ (q - 1) / lpNormVec q (r 0) ^ (q - 1)) := by
      refine (Finset.sum_le_sum hterm_le).trans_eq ?_
      rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun t _ ↦ by
      dsimp [v]; split_ifs <;> positivity) hsum_v h2p.le
    have hrk_nn : 0 ≤ r k i ^ (q - 1) := Real.rpow_nonneg (hpos_all k le_rfl i).le _
    have hr0_nn : 0 ≤ lpNormVec q (r 0) ^ (q - 1) := Real.rpow_nonneg (lpNormVec_nonneg q _) _
    rw [Real.mul_rpow (hF_nn i) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_nonneg hrk_nn hr0_nn), show (1 / 2 : ℝ) * (2 * p) = p by ring,
      Real.div_rpow hrk_nn hr0_nn, ← Real.rpow_mul (hpos_all k le_rfl i).le,
      ← Real.rpow_mul (hnorm_pos 0 (Nat.zero_le k)).le, hqp, mul_comm (F i ^ (2 * p))] at hpow
    exact hpow
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) F Finset.univ_nonempty
  have h2m_nn : 0 ≤ (2 - Real.sqrt 2) * (T'_lo.card : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)) hcard_pos.le
  have hsum_F : ((2 - Real.sqrt 2) * (T'_lo.card : ℝ)) ^ (2 * p) < 2 * F iMax ^ (2 * p) := by
    have hpow_gt := Real.rpow_lt_rpow h2m_nn hv_gt h2p; rw [lpNormVec_rpow_eq_sum h2p] at hpow_gt
    have hsum_abs : ∑ i : Fin n, |(∑ t ∈ T'_lo, v t) i| ^ (2 * p) =
        ∑ i : Fin n, (∑ t ∈ T'_lo, v t i) ^ (2 * p) := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_apply, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by
        dsimp [v]; split_ifs <;> positivity)]
    have hr0_q_nn : 0 ≤ lpNormVec q (r 0) ^ q := Real.rpow_nonneg (lpNormVec_nonneg q _) _
    have hbound_sum : ∑ i : Fin n, (∑ t ∈ T'_lo, v t i) ^ (2 * p) ≤
        (lpNormVec q (r k) ^ q / lpNormVec q (r 0) ^ q) * F iMax ^ (2 * p) := by
      refine (Finset.sum_le_sum fun i _ ↦ (hv_le_F i).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hF_nn i) (hiMax i (Finset.mem_univ i)) h2p.le)
        (div_nonneg (Real.rpow_nonneg (hpos_all k le_rfl i).le _) hr0_q_nn))).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_div, lpNormVec_rpow_eq_sum_of_pos hq0 (hpos_all k le_rfl)]
    have hk_q : lpNormVec q (r k) ^ q ≤ 1 := by
      simpa using Real.rpow_le_rpow (lpNormVec_nonneg q _) hk hq0.le
    have hr0_inv : (lpNormVec q (r 0) ^ q)⁻¹ ≤ 2 := by
      rw [hr0, (residualInitLarge_norm hn0 hq).2,
        ← Real.inv_rpow (div_nonneg (by linarith) (by linarith)), inv_div]
      exact (half_le_one_sub_inv_two_mul_rpow hq.le).2
    have hcoeff_le : lpNormVec q (r k) ^ q / lpNormVec q (r 0) ^ q ≤ 2 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hk_q hr0_inv (inv_nonneg.mpr hr0_q_nn) (by norm_num)).trans_eq (one_mul 2)
    have hfin := mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg (hF_nn iMax) (2 * p))
    linarith [hpow_gt, hsum_abs]
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg h2m_nn _) hsum_F.le (one_div_pos.mpr h2p).le
  rw [← Real.rpow_mul h2m_nn, mul_one_div_cancel h2p.ne', Real.rpow_one,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hF_nn iMax) _),
    ← Real.rpow_mul (hF_nn iMax), mul_one_div_cancel h2p.ne', Real.rpow_one] at hroot
  have h2_inv : (2 : ℝ) ^ (1 / (2 * p)) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hsqrt_le : Real.sqrt 2 ≤ 71 / 50 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have htwo_fifths : (2 / 5 : ℝ) ≤ (2 - Real.sqrt 2) / (2 : ℝ) ^ (1 / (2 * p)) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    linarith [h2_inv.trans hsqrt_le, hsqrt_le]
  refine ⟨iMax, (mul_le_mul_of_nonneg_right htwo_fifths hcard_pos.le).trans ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]; linarith

/-- Small-step certification (Lemma E.10, `omitted-proofs.tex:628-672`). -/
theorem residual_t_lo_cert {p M : ℝ} (hp : 1 < p) (hM : 0 < M)
    {r x : ℕ → Fin n → ℝ} {k : ℕ} (hr0 : r 0 = residualInitLarge n (p / (p - 1)))
    (hstep : ∀ t < k, r (t + 1) = residualNextR (r t) (x t) (p / (p - 1)) M)
    (hk : lpNormVec (p / (p - 1)) (r k) ≤ 1)
    {T'_lo : Finset ℕ} (hT : T'_lo ⊆ Finset.range k) (hT_ne : T'_lo.Nonempty)
    (havg : 2 * M < lpNormVec (2 * p) ((T'_lo.card : ℝ)⁻¹ • ∑ t ∈ T'_lo, x t)) :
    let q := p / (p - 1)
    ∃ i : Fin n, (T'_lo.card : ℝ) / 4 ≤
      ∑ t ∈ T'_lo.filter (fun t ↦ 1 < residualAlpha (r t) (x t) q M i),
        Real.sqrt (residualAlpha (r t) (x t) q M i) := by
  obtain ⟨i, hi⟩ := residual_t_lo_cert_two_fifths hp hM hr0 hstep hk hT hT_ne havg
  exact ⟨i, by linarith⟩

/-- Upper bound on small-step iterations (Lemma E.11, `omitted-proofs.tex:676-722`).
-/
theorem residual_bound_t_lo (hn : 3 ≤ n) {p M : ℝ} (hp : 1 < p) (hM : 0 < M)
    {r x : ℕ → Fin n → ℝ} {k : ℕ} (hr0 : r 0 = residualInitLarge n (p / (p - 1)))
    (hstep : ∀ t < k, r (t + 1) = residualNextR (r t) (x t) (p / (p - 1)) M)
    (hk : lpNormVec (p / (p - 1)) (r k) ≤ 1)
    {T'_lo : Finset ℕ} (hT : T'_lo ⊆ Finset.range k) (hT_ne : T'_lo.Nonempty)
    (hlo : ∀ t ∈ T'_lo, ∀ i, residualAlpha (r t) (x t) (p / (p - 1)) M i ≤
      residualThresh n (p / (p - 1)))
    (havg : 2 * M < lpNormVec (2 * p) ((T'_lo.card : ℝ)⁻¹ • ∑ t ∈ T'_lo, x t)) :
    let q := p / (p - 1)
    (T'_lo.card : ℝ) ≤ 6 * (n : ℝ) ^ (1 / (2 * q + 1)) + 8 * log₂ (2 * (n : ℝ)) := by
  intro q; classical
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  obtain ⟨i, hK⟩ := residual_t_lo_cert_two_fifths hp hM hr0 hstep hk hT hT_ne havg
  obtain ⟨hpos_all, _, _⟩ := traj_props hn0 hq hM hr0 hstep
  let s := T'_lo.filter (fun t ↦ 1 < residualAlpha (r t) (x t) q M i)
  let S := residualThresh n q; let K : ℝ := (2 / 5 : ℝ) * (T'_lo.card : ℝ)
  have hSq_gt : 2 < S ^ q := thresh_rpow_gt_two hn hq
  have hS_pos : 0 < S := by
    rw [show S = residualThresh n q from rfl, residualThresh_def]; positivity
  have hβ : ∀ t ∈ s, 1 + (1 : ℝ) ≤ residualAlpha (r t) (x t) q M i ^ q ∧
      residualAlpha (r t) (x t) q M i ^ q ≤ S ^ q := fun t ht ↦ by
    obtain ⟨htT, hgt⟩ := Finset.mem_filter.mp ht
    exact ⟨by linarith [(two_le_residualAlpha_rpow hq0 hM
        (hpos_all t (Finset.mem_range.mp (hT htT)).le i) hgt).1],
      Real.rpow_le_rpow (by linarith) (hlo t htT i) hq0.le⟩
  have hsum_rpow : ∑ t ∈ s, (residualAlpha (r t) (x t) q M i ^ q) ^ (1 / (2 * q)) =
      ∑ t ∈ s, Real.sqrt (residualAlpha (r t) (x t) q M i) := Finset.sum_congr rfl fun t _ ↦ by
    have hα_nn : 0 ≤ residualAlpha (r t) (x t) q M i :=
      zero_le_one.trans (one_le_residualAlpha hq0 hM i)
    rw [← Real.rpow_mul hα_nn, show q * (1 / (2 * q)) = 1 / 2 by field_simp [hq0.ne'],
      ← Real.sqrt_eq_rpow]
  have hprod_lb := prod_lb_formal s (β := fun t ↦ residualAlpha (r t) (x t) q M i ^ q)
    (ε := 1) (S := S ^ q) (K := K) (r := 2 * q) zero_le_one (by linarith) (by positivity) hβ
    (by positivity) (hsum_rpow ▸ hK)
  have hprod_ub : ∏ t ∈ s, residualAlpha (r t) (x t) q M i ^ q ≤ 2 * (n : ℝ) := by
    have hprod_alpha := prod_residualAlpha_eq hstep k le_rfl i
    have hsub := prod_subset_le_of_one_le
      ((Finset.filter_subset (fun t ↦ 1 < residualAlpha (r t) (x t) q M i) T'_lo).trans hT)
      fun t _ ↦ Real.one_le_rpow (one_le_residualAlpha (r := r t) (x := x t) hq0 hM i) hq0.le
    have hprod_pow : ∏ t ∈ Finset.range k, residualAlpha (r t) (x t) q M i ^ q =
        (∏ t ∈ Finset.range k, residualAlpha (r t) (x t) q M i) ^ q :=
      (prod_rpow_eq _ _ fun t _ ↦
        zero_le_one.trans (one_le_residualAlpha (r := r t) (x := x t) hq0 hM i)).symm
    have h0_pos := hpos_all 0 (Nat.zero_le k) i; have hk_pos := hpos_all k le_rfl i
    have hdiv : ∏ t ∈ Finset.range k, residualAlpha (r t) (x t) q M i = r k i / r 0 i := by
      rw [eq_div_iff h0_pos.ne', mul_comm, ← hprod_alpha]
    have hrk_q : r k i ^ q ≤ 1 := Real.rpow_le_one hk_pos.le
      ((abs_of_pos hk_pos ▸ abs_apply_le_lpNormVec hq0 _ i).trans hk) hq0.le
    have hr0_q : r 0 i ^ q = ((2 * q - 1) / (2 * q)) ^ q / (n : ℝ) := by
      rw [hr0]; exact residualInitLarge_rpow hn0 hq i
    have h2 : (((2 * q - 1) / (2 * q)) ^ q)⁻¹ ≤ 2 := by
      rw [← Real.inv_rpow (div_nonneg (by linarith) (by linarith)), inv_div]
      exact (half_le_one_sub_inv_two_mul_rpow hq.le).2
    have hden_pos : 0 < ((2 * q - 1) / (2 * q)) ^ q / (n : ℝ) :=
      div_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _) hn_pos
    calc ∏ t ∈ s, residualAlpha (r t) (x t) q M i ^ q
        ≤ r k i ^ q / r 0 i ^ q := by
          rw [hprod_pow, hdiv, Real.div_rpow hk_pos.le h0_pos.le] at hsub; exact hsub
      _ ≤ 1 / (((2 * q - 1) / (2 * q)) ^ q / (n : ℝ)) := by
          rw [hr0_q]; exact div_le_div_of_nonneg_right hrk_q hden_pos.le
      _ ≤ 2 * (n : ℝ) := by
          rw [one_div_div, div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_left h2 hn_pos.le).trans_eq (mul_comm _ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2n_nn : 0 ≤ log₂ (2 * (n : ℝ)) := log₂_two_mul_nonneg hn0
  rcases min_le_iff.mp (hprod_lb.trans hprod_ub) with hB2 | hB1
  · have hSq_pow : (S ^ q) ^ (1 / (2 * q)) = (n : ℝ) ^ (1 / (2 * q + 1)) := by
      dsimp [S]; rw [residualThresh_def, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
      congr 1; field_simp [hq0.ne']
    rw [hSq_pow] at hB2
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hB2
    have hlogS : Real.log S = (2 / (2 * q + 1)) * Real.log (n : ℝ) := by
      dsimp [S]; rw [residualThresh_def, Real.log_rpow hn_pos]
    rw [Real.log_rpow (by linarith), Real.log_rpow hS_pos, hlogS,
      Real.log_mul (by norm_num) hn_pos.ne'] at hlog_le
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_ratio : (2 * q + 1) / (2 * q) ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hK_le : K ≤ (3 / 2) * (1 + Real.log 2 / Real.log (n : ℝ)) *
        (n : ℝ) ^ (1 / (2 * q + 1)) := by
      have h1 : K / (n : ℝ) ^ (1 / (2 * q + 1)) * (2 * q / (2 * q + 1) * Real.log (n : ℝ)) ≤
          Real.log 2 + Real.log (n : ℝ) := (le_of_eq (by ring)).trans hlog_le
      have hden : 0 < 2 * q / (2 * q + 1) * Real.log (n : ℝ) := by positivity
      have h2 : K / (n : ℝ) ^ (1 / (2 * q + 1)) ≤
          ((2 * q + 1) / (2 * q)) * (1 + Real.log 2 / Real.log (n : ℝ)) := by
        refine ((le_div_iff₀ hden).mpr h1).trans_eq ?_
        field_simp [hq0.ne', (by linarith : 2 * q + 1 ≠ 0), hlogn_pos.ne']; ring
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp
        (h2.trans (mul_le_mul_of_nonneg_right hq_ratio (by positivity)))
    have hT_le : (T'_lo.card : ℝ) ≤ (15 / 4) * (1 + Real.log 2 / Real.log (n : ℝ)) *
        (n : ℝ) ^ (1 / (2 * q + 1)) := by dsimp [K] at hK_le; linarith
    have hn_rpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * q + 1)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    have hlog6 : (2 : ℝ) ≤ log₂ (2 * (n : ℝ)) := by
      rw [log₂_def, le_div_iff₀ hlog2_pos]
      have h2p : 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; ring
      exact h2p.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ 2 * n)))
    rcases le_or_gt 4 n with hn4 | hn4
    · have hlog4 : 2 * Real.log 2 ≤ Real.log (n : ℝ) :=
        (show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; ring).trans_le
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn4))
      have hrat : Real.log 2 / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hlogn_pos]; linarith
      have h6 : (T'_lo.card : ℝ) ≤ 6 * (n : ℝ) ^ (1 / (2 * q + 1)) :=
        hT_le.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _))
      linarith
    · have hn_eq3 : (n : ℝ) = 3 := by exact_mod_cast (by omega : n = 3)
      have h3_le : (n : ℝ) ^ (1 / (2 * q + 1)) ≤ 3 / 2 := by
        rw [hn_eq3]
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith) :
            1 / (2 * q + 1) ≤ 1 / 3)
        have h3_cub : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (3 / 2 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact h1.trans (le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3_cub)
      have hrat : Real.log 2 / Real.log (n : ℝ) ≤ 1 := by
        rw [hn_eq3]; exact (div_le_one (Real.log_pos (by norm_num))).mpr
          (Real.log_le_log (by norm_num) (by norm_num))
      have h15 : (15 / 4 : ℝ) * (1 + Real.log 2 / Real.log (n : ℝ)) ≤ 15 / 2 := by linarith
      have h11 : (T'_lo.card : ℝ) ≤ 45 / 4 := hT_le.trans ((mul_le_mul h15 h3_le
        (Real.rpow_nonneg hn_pos.le _) (by positivity)).trans_eq (by norm_num))
      calc (T'_lo.card : ℝ) ≤ 45 / 4 := h11
        _ ≤ 6 * 1 + 8 * 2 := by norm_num
        _ ≤ 6 * (n : ℝ) ^ (1 / (2 * q + 1)) + 8 * log₂ (2 * (n : ℝ)) := by gcongr
  · have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hB1
    rw [Real.log_rpow (by norm_num), show (1 : ℝ) + 1 = 2 by norm_num] at hlog_le
    have h2_le : (2 : ℝ) ^ (1 / (2 * q)) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 / (2 * q) ≤ 1 by rw [div_le_one (by linarith)]; linarith)
    have hK_le : K ≤ 2 * log₂ (2 * (n : ℝ)) := by
      have hdiv : K / (2 : ℝ) ^ (1 / (2 * q)) ≤ log₂ (2 * (n : ℝ)) := by
        rw [log₂_def]; exact (le_div_iff₀ hlog2_pos).mpr hlog_le
      have hm := mul_le_mul hdiv h2_le (Real.rpow_nonneg (by norm_num) _) hlog2n_nn
      rwa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne', mul_comm _ 2] at hm
    have hT_le : (T'_lo.card : ℝ) ≤ 8 * log₂ (2 * (n : ℝ)) := by dsimp [K] at hK_le; linarith
    have hn_nn : (0 : ℝ) ≤ 6 * (n : ℝ) ^ (1 / (2 * q + 1)) := by positivity
    linarith

end ConvergenceBounds

/-! ### 2. Termination Bounds, Full Subsolver Guarantee, and Schur Reduction -/

section GuaranteeAndSchur

variable {d n : ℕ}

private lemma exp_one_ge_eight_thirds : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_succ, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_succ, one_pow, abs_one] at hb
  have hge := (abs_le.mp hb).1; norm_num at hge; linarith

private lemma log_two_ge_two_thirds : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hb := Real.exp_bound (x := 2 / 3) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_succ, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_succ] at hb
  have hle := (abs_le.mp hb).2; norm_num at hle
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)

/-- Uniform step bound for `residualMaxSteps` (`9 * n^(1/(2κ+1)) + 8 * log₂(2n) + 2`). -/
theorem residualMaxSteps_le_uniform (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) :
    (residualMaxSteps n p : ℝ) ≤
      9 * (n : ℝ) ^ (1 / (2 * residualKappa n p + 1)) + 8 * log₂ (2 * (n : ℝ)) + 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2n_nn : 0 ≤ log₂ (2 * (n : ℝ)) := log₂_two_mul_nonneg hn
  rw [residualMaxSteps_def, residualKappa_def]; split_ifs with hsm
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * (1 : ℝ) + 1)) := Real.one_le_rpow hn1 (by norm_num)
    norm_num; linarith
  · obtain ⟨_, _, hq1, _⟩ := not_smallPRegime_props hp hsm; let q := p / (p - 1)
    have hB_nn : 0 ≤ 8 * (n : ℝ) ^ (1 / (2 * q + 1)) + 8 * log₂ (2 * (n : ℝ)) :=
      add_nonneg (by positivity) (mul_nonneg (by norm_num) hlog2n_nn)
    have hfl := Nat.floor_le hB_nn
    have hnr : (0 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * q + 1)) := Real.rpow_nonneg hn_pos.le _
    push_cast; linarith

/-- Fixed-`p` step bound for `residualMaxSteps` (`(9 + 24 * κ) * n^(1/(2κ+1))`). -/
theorem residualMaxSteps_le_fixed_p (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) :
    (residualMaxSteps n p : ℝ) ≤
      (9 + 24 * residualKappa n p) * (n : ℝ) ^ (1 / (2 * residualKappa n p + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [residualMaxSteps_def, residualKappa_def]; split_ifs with hsm
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * (1 : ℝ) + 1)) := Real.one_le_rpow hn1 (by norm_num)
    norm_num; linarith
  · obtain ⟨_, _, hq1, _⟩ := not_smallPRegime_props hp hsm
    let q := p / (p - 1); let α : ℝ := 1 / (2 * q + 1)
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hna_ge : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα_pos.le
    have hlog_n : Real.log (n : ℝ) ≤ (2 * q + 1) * (n : ℝ) ^ α / Real.exp 1 := by
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (Real.rpow_pos_of_pos hn_pos α) (Real.exp_pos 1))
      rw [Real.log_div (Real.rpow_pos_of_pos hn_pos α).ne' (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_rpow hn_pos] at h1
      calc Real.log (n : ℝ) = (2 * q + 1) * (α * Real.log (n : ℝ)) := by
            dsimp [α]; field_simp [(by linarith : 2 * q + 1 ≠ 0)]
        _ ≤ (2 * q + 1) * ((n : ℝ) ^ α / Real.exp 1) := by gcongr; linarith
        _ = (2 * q + 1) * (n : ℝ) ^ α / Real.exp 1 := by ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2n_le : 8 * log₂ (2 * (n : ℝ)) + 2 ≤ 24 * q * (n : ℝ) ^ α := by
      rw [log₂_def, Real.log_mul (by norm_num) hn_pos.ne', add_div, div_self hlog2_pos.ne']
      have hdiv_le : 8 * (Real.log (n : ℝ) / Real.log 2) ≤
          (9 / 2) * (2 * q + 1) * (n : ℝ) ^ α := by
        rw [show 8 * (Real.log (n : ℝ) / Real.log 2) = 8 * Real.log (n : ℝ) / Real.log 2 by ring,
          div_le_iff₀ hlog2_pos]
        have h8 : (8 : ℝ) ≤ (9 / 2) * Real.log 2 * Real.exp 1 := by
          nlinarith only [log_two_ge_two_thirds, exp_one_ge_eight_thirds]
        calc 8 * Real.log (n : ℝ) ≤ 8 * ((2 * q + 1) * (n : ℝ) ^ α / Real.exp 1) := by gcongr
          _ = (8 / Real.exp 1) * (2 * q + 1) * (n : ℝ) ^ α := by ring
          _ ≤ ((9 / 2) * Real.log 2) * (2 * q + 1) * (n : ℝ) ^ α := by
              gcongr; exact (div_le_iff₀ (Real.exp_pos 1)).mpr h8
          _ = (9 / 2) * (2 * q + 1) * (n : ℝ) ^ α * Real.log 2 := by ring
      have h10 : 10 ≤ 10 * q * (n : ℝ) ^ α := by nlinarith only [hq1, hna_ge]
      have hmul_pos : 0 < q * (n : ℝ) ^ α := mul_pos (by linarith) (zero_lt_one.trans_le hna_ge)
      calc 8 * (1 + Real.log (n : ℝ) / Real.log 2) + 2 = 10 + 8 * (Real.log (n : ℝ) / Real.log 2) :=
            by ring
        _ ≤ 10 * q * (n : ℝ) ^ α + (9 / 2) * (3 * q) * (n : ℝ) ^ α :=
            add_le_add h10 (hdiv_le.trans (by gcongr; linarith))
        _ ≤ 24 * q * (n : ℝ) ^ α := by linarith
    have hB_nn : 0 ≤ 8 * (n : ℝ) ^ α + 8 * log₂ (2 * (n : ℝ)) :=
      add_nonneg (by positivity) (mul_nonneg (by norm_num) (log₂_two_mul_nonneg hn))
    have hfl := Nat.floor_le hB_nn
    push_cast; linarith

private lemma loop_incomplete_traj {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} {θ : Fin n → ℝ} {M : ℝ} (r x s : ℕ → Fin n → ℝ) (cnt : ℕ → ℕ)
    (hx : ∀ t, x t = energyMinimizer A b (r t + θ))
    (hr : ∀ t, r (t + 1) = residualNextR (r t) (x t) (p / (p - 1)) M)
    (hs : ∀ t, s (t + 1) = if ∀ i, residualAlpha (r t) (x t) (p / (p - 1)) M i ≤
      residualThresh n (p / (p - 1)) then s t + x t else s t)
    (hcnt : ∀ t, cnt (t + 1) = if ∀ i, residualAlpha (r t) (x t) (p / (p - 1)) M i ≤
      residualThresh n (p / (p - 1)) then cnt t + 1 else cnt t) :
    ∀ k m : ℕ, residualLoop A b p θ M k (r m) (s m) (cnt m) = .incomplete →
      lpNormVec (p / (p - 1)) (r (m + k)) ≤ 1 ∧ ∀ t, m ≤ t → t < m + k →
        ¬ (0 < cnt (t + 1) ∧ lpNormVec (2 * p) ((cnt (t + 1) : ℝ)⁻¹ • s (t + 1)) ≤ 2 * M) := by
  intro k; induction k with
  | zero =>
    intro m hinc; rw [residualLoop_zero] at hinc
    by_cases hle : lpNormVec (p / (p - 1)) (r m) ≤ 1
    · exact ⟨hle, fun t hm hlt ↦ by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)] at hinc; cases hinc
  | succ k ih =>
    intro m hinc; rw [residualLoop_succ] at hinc; dsimp only at hinc
    by_cases hle : lpNormVec (p / (p - 1)) (r m) ≤ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ← hx m] at hinc
      by_cases hc1 : ∀ i, residualAlpha (r m) (x m) (p / (p - 1)) M i = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)] at hinc; cases hinc
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ← hr m, ← hs m, ← hcnt m] at hinc
        by_cases hc2 : 0 < cnt (m + 1) ∧
            lpNormVec (2 * p) ((cnt (m + 1) : ℝ)⁻¹ • s (m + 1)) ≤ 2 * M
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)] at hinc; cases hinc
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)] at hinc
          obtain ⟨hk_le, hno⟩ := ih (m + 1) hinc
          rw [show m + 1 + k = m + (k + 1) by ring] at hk_le hno
          exact ⟨hk_le, fun t hm hlt ↦
            (eq_or_lt_of_le hm).elim (fun h ↦ h ▸ hc2) (fun hgt ↦ hno t hgt hlt)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)] at hinc; cases hinc

/-- Termination of Algorithm 4 outside `smallPRegime` (Lemma E.12,
`omitted-proofs.tex:726-729`). -/
theorem residual_high_subsolver {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hbig : ¬ smallPRegime n p) {θ : Fin n → ℝ} {M : ℝ} (hM : 0 < M)
    {maxSteps : ℕ}
    (hsteps : 8 * (n : ℝ) ^ (1 / (2 * (p / (p - 1)) + 1)) + 8 * log₂ (2 * (n : ℝ)) < maxSteps) :
    runResidualSolver A b p θ M maxSteps ≠ .incomplete := by
  obtain ⟨hn3, hp_gt, hq_gt, _⟩ := not_smallPRegime_props hp hbig
  let q := p / (p - 1); rw [runResidualSolver_def, ite_eq_right_of_eq_false _ _ (eq_false hbig)]
  intro hinc
  let r : ℕ → Fin n → ℝ := Nat.rec (residualInitLarge n q) fun _ rt ↦
    residualNextR rt (energyMinimizer A b (rt + θ)) q M
  let x : ℕ → Fin n → ℝ := fun t ↦ energyMinimizer A b (r t + θ)
  let smallStep : ℕ → Prop := fun t ↦ ∀ i, residualAlpha (r t) (x t) q M i ≤ residualThresh n q
  classical
  let s : ℕ → Fin n → ℝ := Nat.rec 0 fun t st ↦ if smallStep t then st + x t else st
  let cnt : ℕ → ℕ := Nat.rec 0 fun t ct ↦ if smallStep t then ct + 1 else ct
  obtain ⟨hk_le, hno⟩ := loop_incomplete_traj r x s cnt (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) maxSteps 0 hinc
  rw [zero_add] at hk_le hno
  let T'_hi := (Finset.range maxSteps).filter fun t ↦
    ∃ i, residualThresh n q ≤ residualAlpha (r t) (x t) q M i
  let T'_lo := (Finset.range maxSteps).filter smallStep
  have hpart : maxSteps ≤ T'_hi.card + T'_lo.card := by
    rw [← Finset.card_range maxSteps]
    refine (Finset.card_le_card_of_injOn id (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ h)).trans
      (Finset.card_union_le T'_hi T'_lo)
    by_cases hsm : smallStep t
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hsm⟩))
    · obtain ⟨i, hi⟩ := not_forall.mp hsm
      exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ht, ⟨i, (lt_of_not_ge hi).le⟩⟩))
  have hhi := residual_bound_t_hi hn3 hq_gt hM rfl (fun _ _ ↦ rfl) hk_le
  have hhi_le : (T'_hi.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (2 * q + 1)) :=
    hhi.1.trans (hhi.2.1.trans hhi.2.2.1.le)
  have hlo_le : (T'_lo.card : ℝ) ≤ 6 * (n : ℝ) ^ (1 / (2 * q + 1)) + 8 * log₂ (2 * (n : ℝ)) := by
    by_cases hne : T'_lo.Nonempty
    · let tLast := T'_lo.max' hne
      have htLast_lt : tLast < maxSteps :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem T'_lo hne)).1
      have hsc : ∀ m : ℕ, s m = ∑ t ∈ (Finset.range m).filter smallStep, x t ∧
          cnt m = ((Finset.range m).filter smallStep).card := fun m ↦ by
        induction m with
        | zero => simp [s, cnt]
        | succ m ih =>
          rw [Finset.range_add_one, Finset.filter_insert]
          by_cases hm : smallStep m
          · simp only [hm, ↓reduceIte, s, cnt, ih.1, ih.2,
              Finset.sum_insert (by simp : m ∉ (Finset.range m).filter smallStep),
              Finset.card_insert_of_notMem (by simp : m ∉ (Finset.range m).filter smallStep)]
            exact ⟨add_comm _ _, trivial⟩
          · simp only [hm, ↓reduceIte, s, cnt, ih.1, ih.2, true_and]
      have hfilt_eq : (Finset.range (tLast + 1)).filter smallStep = T'_lo := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, T'_lo]
        exact ⟨fun ⟨ht, hsm⟩ ↦ ⟨lt_of_lt_of_le ht (Nat.succ_le_of_lt htLast_lt), hsm⟩,
          fun ⟨ht, hsm⟩ ↦ ⟨Nat.lt_succ_of_le (Finset.le_max' T'_lo t
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hsm⟩)), hsm⟩⟩
      have hnot := hno tLast (Nat.zero_le tLast) htLast_lt
      rw [(hsc (tLast + 1)).1, (hsc (tLast + 1)).2, hfilt_eq] at hnot
      exact residual_bound_t_lo hn3 hp_gt hM rfl (fun _ _ ↦ rfl) hk_le
        (Finset.filter_subset _ _) hne (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        (lt_of_not_ge fun hle ↦ hnot ⟨Finset.card_pos.mpr hne, hle⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := log₂_two_mul_nonneg (by omega : 0 < n); positivity
  have hcard_r : (maxSteps : ℝ) ≤ (T'_hi.card : ℝ) + (T'_lo.card : ℝ) := by exact_mod_cast hpart
  linarith

private lemma l2_avg_step {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {p : ℝ}
    {θ s x : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) (t' : ℕ)
    (hs : θ ⬝ᵥ vecSq s ≤ (t' : ℝ) ^ 2 * regLpMinVal A b p θ)
    (hx : θ ⬝ᵥ vecSq x ≤ regLpMinVal A b p θ) :
    θ ⬝ᵥ vecSq (s + x) ≤ ((t' + 1 : ℕ) : ℝ) ^ 2 * regLpMinVal A b p θ := by
  rcases Nat.eq_zero_or_pos t' with rfl | ht_pos
  · have hnn : 0 ≤ θ ⬝ᵥ vecSq s := by
      simp only [dotProduct, vecSq_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ i) (sq_nonneg _)
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at hs
    have h0 : ∀ i, θ i * s i ^ 2 = 0 := by
      have hs0 : θ ⬝ᵥ vecSq s = 0 := le_antisymm hs hnn
      simp only [dotProduct, vecSq_apply] at hs0
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hθ j) (sq_nonneg (s j))).mp hs0 i (Finset.mem_univ i)
    have hsx : θ ⬝ᵥ vecSq (s + x) = θ ⬝ᵥ vecSq x := by
      simp only [dotProduct, vecSq_apply, Pi.add_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hθ i) with hθ0 | hθp
      · simp [← hθ0]
      · simp [sq_eq_zero_iff.mp ((mul_eq_zero.mp (h0 i)).resolve_left hθp.ne')]
    simpa [hsx] using hx
  · have ht'_pos : (0 : ℝ) < t' := Nat.cast_pos.mpr ht_pos
    have hsum_step : θ ⬝ᵥ vecSq (s + x) ≤
        ((t' + 1 : ℝ) / (t' : ℝ)) * (θ ⬝ᵥ vecSq s) + (t' + 1 : ℝ) * (θ ⬝ᵥ vecSq x) := by
      simp only [dotProduct, vecSq_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq1 : (t' : ℝ) * (s i + x i) ^ 2 ≤
          (t' + 1 : ℝ) * s i ^ 2 + (t' + 1 : ℝ) * (t' : ℝ) * x i ^ 2 := by
        nlinarith only [sq_nonneg (s i - (t' : ℝ) * x i)]
      have hsq : (s i + x i) ^ 2 ≤
          ((t' + 1 : ℝ) / (t' : ℝ)) * s i ^ 2 + (t' + 1 : ℝ) * x i ^ 2 := by
        rw [← mul_le_mul_iff_right₀ ht'_pos]; convert hsq1 using 1; field_simp [ht'_pos.ne']
      calc θ i * (s i + x i) ^ 2
          ≤ θ i * (((t' + 1 : ℝ) / t') * s i ^ 2 + (t' + 1 : ℝ) * x i ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hθ i)
        _ = (t' + 1 : ℝ) / t' * (θ i * s i ^ 2) + (t' + 1 : ℝ) * (θ i * x i ^ 2) := by ring
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (t' + 1 : ℝ) / (t' : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (t' + 1 : ℝ))
    have hident : ((t' + 1 : ℝ) / (t' : ℝ)) * ((t' : ℝ) ^ 2 * regLpMinVal A b p θ) +
        (t' + 1 : ℝ) * regLpMinVal A b p θ = ((t' + 1 : ℝ) ^ 2) * regLpMinVal A b p θ := by
      field_simp [ht'_pos.ne']
    push_cast; linarith

private lemma loop_correct {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 < p) {θ r₀ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {M : ℝ} (hM : 0 < M) (hb : ∃ v : Fin n → ℝ, A *ᵥ v = b) (hr₀_nn : ∀ i, 0 ≤ r₀ i)
    (hr₀_norm : lpNormVec (p / (p - 1)) r₀ = (2 * (p / (p - 1)) - 1) / (2 * (p / (p - 1)))) :
    ∀ k : ℕ, ∀ r s : Fin n → ℝ, ∀ t' : ℕ, (∀ i, 0 < r i) →
      lpNormVec (p / (p - 1)) r₀ ≤ lpNormVec (p / (p - 1)) r →
      M ^ 2 * (lpNormVec (p / (p - 1)) r - lpNormVec (p / (p - 1)) r₀) ≤
        energy A b (r + θ) - energy A b (r₀ + θ) →
      A *ᵥ s = (t' : ℝ) • b → θ ⬝ᵥ vecSq s ≤ (t' : ℝ) ^ 2 * regLpMinVal A b p θ →
      match residualLoop A b p θ M k r s t' with
      | .primal x => A *ᵥ x = b ∧ lpNormVec (2 * p) x ≤ 2 * M ∧
          θ ⬝ᵥ vecSq x ≤ regLpMinVal A b p θ
      | .dual rOut => (∀ i, 0 < rOut i) ∧ lpNormVec (p / (p - 1)) rOut = 1 ∧
          M ^ 2 / (2 * (p / (p - 1))) ≤ energy A b (rOut + θ) ∧
          M ^ 2 / (2 * (p / (p - 1))) ≤ regLpMinVal A b p θ
      | .incomplete => True := by
  let q := p / (p - 1)
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have dual_ok : ∀ r : Fin n → ℝ, (∀ i, 0 < r i) → ¬ lpNormVec q r ≤ 1 →
      M ^ 2 * (lpNormVec q r - lpNormVec q r₀) ≤ energy A b (r + θ) - energy A b (r₀ + θ) →
      (∀ i, 0 < ((lpNormVec q r)⁻¹ • r) i) ∧ lpNormVec q ((lpNormVec q r)⁻¹ • r) = 1 ∧
        M ^ 2 / (2 * q) ≤ energy A b ((lpNormVec q r)⁻¹ • r + θ) ∧
        M ^ 2 / (2 * q) ≤ regLpMinVal A b p θ := fun r hr hgt hinv ↦ by
    have h1 : 1 ≤ lpNormVec q r := le_of_not_ge hgt; have hc : 0 < lpNormVec q r := by linarith
    have hcert :=
      residual_high_dual_solution hp hr₀_nn (fun i ↦ (hr i).le) hθ M hb hr₀_norm h1 hinv
    refine ⟨fun i ↦ mul_pos (inv_pos.mpr hc) (hr i), ?_, hcert.1, hcert.2⟩
    rw [lpNormVec_smul hq.le, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  intro k; induction k with
  | zero =>
    intro r s t' hr _ hinv _ _; rw [residualLoop_zero]
    by_cases hle : lpNormVec q r ≤ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]; trivial
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]; exact dual_ok r hr hle hinv
  | succ k ih =>
    intro r s t' hr hr0_le hinv hs ht'; rw [residualLoop_succ]; dsimp only
    by_cases hle : lpNormVec q r ≤ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
      by_cases hcase1 : ∀ i, residualAlpha r (energyMinimizer A b (r + θ)) q M i = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcase1)]
        have hx := mulVec_energyMinimizer (fun i ↦ add_pos_of_pos_of_nonneg (hr i) (hθ i)) hb
        have hinf : lpInfNormVec (fun i ↦ lpNormVec q r ^ (q - 1) *
            energyMinimizer A b (r + θ) i ^ 2 / r i ^ (q - 1)) ≤ 2 * M ^ 2 := by
          refine lpInfNormVec_le_of_forall (by positivity) fun i ↦ ?_
          rw [abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (lpNormVec_nonneg q r) _)
            (sq_nonneg _)) (Real.rpow_nonneg (hr i).le _))]
          exact le_two_mul_sq_of_alpha_eq_one hq0 hM (hcase1 i)
        have hc1 := residual_high_case1 hp hr hθ hM hle hb hinf
        exact ⟨hx, hc1.2.1, hc1.2.2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcase1)]
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hcase1
        have hex : ∃ i, 1 < residualAlpha r (energyMinimizer A b (r + θ)) q M i :=
          ⟨i₀, lt_of_le_of_ne (one_le_residualAlpha (q := q) hq0 hM i₀) (Ne.symm hi₀)⟩
        let x := energyMinimizer A b (r + θ); let rNext := residualNextR r x q M
        have hrNext_pos : ∀ i, 0 < rNext i := fun i ↦ by
          dsimp only [rNext]; rw [residualNextR_def]
          exact mul_pos (by linarith [one_le_residualAlpha (q := q) (r := r) (x := x) hq0 hM i])
            (hr i)
        have hr_le_next : lpNormVec q r ≤ lpNormVec q rNext :=
          lpNormVec_le_lpNormVec_of_abs_le hq0 fun i ↦ by
            rw [abs_of_pos (hr i), abs_of_pos (hrNext_pos i)]
            dsimp only [rNext]; rw [residualNextR_def]
            exact le_mul_of_one_le_left (hr i).le (one_le_residualAlpha (q := q) hq0 hM i)
        have hinv_step := residual_invariant hp hr hθ hb hex
        have hx_feas : A *ᵥ x = b :=
          mulVec_energyMinimizer (fun i ↦ add_pos_of_pos_of_nonneg (hr i) (hθ i)) hb
        have hx_l2 := residual_l2_part hp.le hr hθ
          (by rw [ite_eq_right_of_eq_false _ _ (eq_false hp.ne')]; exact hle) hb
        let smallStep := ∀ i, residualAlpha r x q M i ≤ residualThresh n q
        let sNext := if smallStep then s + x else s
        let t'Next := if smallStep then t' + 1 else t'
        have hsNext : A *ᵥ sNext = (t'Next : ℝ) • b := by
          dsimp [sNext, t'Next]; split_ifs
          · rw [Matrix.mulVec_add, hs, hx_feas, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          · exact hs
        have ht'Next : θ ⬝ᵥ vecSq sNext ≤ (t'Next : ℝ) ^ 2 * regLpMinVal A b p θ := by
          dsimp [sNext, t'Next]; split_ifs
          · exact l2_avg_step hθ t' ht' hx_l2
          · exact ht'
        by_cases hcase2 : 0 < t'Next ∧ lpNormVec (2 * p) ((t'Next : ℝ)⁻¹ • sNext) ≤ 2 * M
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcase2)]
          have hpos_t' : (0 : ℝ) < t'Next := Nat.cast_pos.mpr hcase2.1
          refine ⟨?_, hcase2.2, ?_⟩
          · rw [Matrix.mulVec_smul, hsNext, smul_smul, inv_mul_cancel₀ hpos_t'.ne', one_smul]
          · have heq : θ ⬝ᵥ vecSq ((t'Next : ℝ)⁻¹ • sNext) =
                ((t'Next : ℝ) ^ 2)⁻¹ * (θ ⬝ᵥ vecSq sNext) := by
              simp only [dotProduct, vecSq_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            rw [heq, inv_mul_le_iff₀ (sq_pos_of_pos hpos_t')]; simpa only [mul_comm] using ht'Next
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcase2)]
          exact ih rNext sNext t'Next hrNext_pos (hr0_le.trans hr_le_next) (by linarith) hsNext
            ht'Next
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]; exact dual_ok r hr hle hinv

/-- Correctness of `runResidualSolver` outside `smallPRegime` (Lemma E.4,
`omitted-proofs.tex:475-481, 731-735`). -/
theorem residual_large_p {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hbig : ¬ smallPRegime n p) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {M : ℝ} (hM : 0 < M) (hb : ∃ v : Fin n → ℝ, A *ᵥ v = b) (maxSteps : ℕ) :
    match runResidualSolver A b p θ M maxSteps with
    | .primal x => A *ᵥ x = b ∧ lpNormVec (2 * p) x ≤ 2 * M ∧
        θ ⬝ᵥ vecSq x ≤ regLpMinVal A b p θ
    | .dual r => (∀ i, 0 < r i) ∧ lpNormVec (p / (p - 1)) r = 1 ∧
        M ^ 2 / (2 * (p / (p - 1))) ≤ energy A b (r + θ) ∧
        M ^ 2 / (2 * (p / (p - 1))) ≤ regLpMinVal A b p θ
    | .incomplete => True := by
  obtain ⟨hn3, hp_gt, hq_gt, _⟩ := not_smallPRegime_props hp hbig
  rw [runResidualSolver_def, ite_eq_right_of_eq_false _ _ (eq_false hbig)]
  obtain ⟨hr0_pos, hr0_norm⟩ := residualInitLarge_norm (by omega : 0 < n) hq_gt
  refine loop_correct hp_gt hθ hM hb (fun i ↦ (hr0_pos i).le) hr0_norm maxSteps
    (residualInitLarge n (p / (p - 1))) 0 0 hr0_pos le_rfl (by simp)
    ((Matrix.mulVec_zero A).trans (by simp)) ?_
  simp only [dotProduct, vecSq_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero, Nat.cast_zero, zero_mul, le_refl]

/-- Full guarantee for `runResidualSolver` (Lemma E.1,
`omitted-proofs.tex:415-425`). -/
theorem residual_solver_guarantee (hn : 0 < n) {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {M : ℝ} (hM : 0 < M) (hb : ∃ v : Fin n → ℝ, A *ᵥ v = b) :
    (residualMaxSteps n p : ℝ) ≤
        9 * (n : ℝ) ^ (1 / (2 * residualKappa n p + 1)) + 8 * log₂ (2 * (n : ℝ)) + 2 ∧
      (residualMaxSteps n p : ℝ) ≤
        (9 + 24 * residualKappa n p) * (n : ℝ) ^ (1 / (2 * residualKappa n p + 1)) ∧
      match runResidualSolver A b p θ M (residualMaxSteps n p) with
      | .primal x => A *ᵥ x = b ∧ lpNormVec (2 * p) x ≤ 2 * M ∧
          θ ⬝ᵥ vecSq x ≤ regLpMinVal A b p θ
      | .dual r => (∀ i, 0 < r i) ∧
          (if p = 1 then lpInfNormVec r = 1 else lpNormVec (p / (p - 1)) r = 1) ∧
          M ^ 2 / (2 * residualKappa n p) ≤ energy A b (r + θ) ∧
          M ^ 2 / (2 * residualKappa n p) ≤ regLpMinVal A b p θ
      | .incomplete => False := by
  refine ⟨residualMaxSteps_le_uniform hn hp, residualMaxSteps_le_fixed_p hn hp, ?_⟩
  by_cases hsm : smallPRegime n p
  · have hsteps : 1 ≤ residualMaxSteps n p := by
      rw [residualMaxSteps_def, ite_eq_left_of_eq_true _ _ (eq_true hsm)]
    have hsm_res := residual_small_p hn hp hsm hθ hM hb hsteps
    rw [residualKappa_def, ite_eq_left_of_eq_true _ _ (eq_true hsm)]
    cases hres : runResidualSolver A b p θ M (residualMaxSteps n p) with
    | primal x => rw [hres] at hsm_res; exact hsm_res
    | dual r => rw [hres] at hsm_res; simpa only [mul_one] using hsm_res
    | incomplete => rw [hres] at hsm_res; exact hsm_res
  · obtain ⟨_, hp_gt, _, _⟩ := not_smallPRegime_props hp hsm
    have hlt : 8 * (n : ℝ) ^ (1 / (2 * (p / (p - 1)) + 1)) + 8 * log₂ (2 * (n : ℝ)) <
        (residualMaxSteps n p : ℝ) := by
      rw [residualMaxSteps_def, ite_eq_right_of_eq_false _ _ (eq_false hsm)]
      push_cast; exact Nat.lt_floor_add_one _
    have hne := residual_high_subsolver (A := A) (b := b) (θ := θ) hp hsm hM hlt
    have hcor := residual_large_p hp hsm hθ hM hb (residualMaxSteps n p)
    rw [residualKappa_def, ite_eq_right_of_eq_false _ _ (eq_false hsm)]
    cases hres : runResidualSolver A b p θ M (residualMaxSteps n p) with
    | primal x => rw [hres] at hcor; exact hcor
    | dual r =>
      rw [hres] at hcor
      exact ⟨hcor.1, by rw [ite_eq_right_of_eq_false _ _ (eq_false hp_gt.ne')]; exact hcor.2.1,
        hcor.2.2.1, hcor.2.2.2⟩
    | incomplete => exact absurd hres hne

/-- Rank-1 Schur-complement equivalence (`high-precision.tex:146-151`) in `appendRow` form. -/
theorem residual_schur_solve_pinv_eq (A : Matrix (Fin d) (Fin n) ℝ) (g w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i)
    (hden : 0 < Matrix.schurAugmentedDenom A g (fun i ↦ (w i)⁻¹)) (τ : ℝ) :
    Matrix.weightedMinNormSolPinv (Matrix.diagonal (fun i ↦ (w i)⁻¹))
        (Matrix.appendRow A g) (Sum.elim (0 : Fin d → ℝ) (fun _ ↦ τ)) =
      (τ / Matrix.schurAugmentedDenom A g (fun i ↦ (w i)⁻¹)) •
        Matrix.schurAugmentedDir A g (fun i ↦ (w i)⁻¹) :=
  Matrix.weightedMinNormSolPinv_appendRow_eq (fun i ↦ inv_pos.mpr (hw i)) hden τ

/-- Rank-1 Schur-complement equivalence (`high-precision.tex:146-151`) for the augmented
`Fin (d + 1)` system passed to `runResidualSolver` in Algorithm 3. -/
theorem residual_schur_solve_eq (A : Matrix (Fin d) (Fin n) ℝ) (g w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i)
    (hden : 0 < Matrix.schurAugmentedDenom A g (fun i ↦ (w i)⁻¹)) (τ : ℝ) :
    energyMinimizer (Matrix.of (Fin.snoc A g)) (Fin.snoc (0 : Fin d → ℝ) τ) w =
      (τ / Matrix.schurAugmentedDenom A g (fun i ↦ (w i)⁻¹)) •
        Matrix.schurAugmentedDir A g (fun i ↦ (w i)⁻¹) := by
  let dInv : Fin n → ℝ := fun i ↦ (w i)⁻¹
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal dInv
  let A' : Matrix (Fin (d + 1)) (Fin n) ℝ := Matrix.of (Fin.snoc A g)
  let b' : Fin (d + 1) → ℝ := Fin.snoc (0 : Fin d → ℝ) τ
  let ΔStar : Fin n → ℝ :=
    (τ / Matrix.schurAugmentedDenom A g dInv) • Matrix.schurAugmentedDir A g dInv
  have hdInv : ∀ i, 0 < dInv i := fun i ↦ inv_pos.mpr (hw i)
  have hW : W.PosDef := Matrix.posDef_diagonal_iff.mpr hdInv
  have hfeas_iff : ∀ Δ : Fin n → ℝ, A' *ᵥ Δ = b' ↔ A *ᵥ Δ = 0 ∧ g ⬝ᵥ Δ = τ := fun Δ ↦ by
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, ?_⟩, fun ⟨hA, hg⟩ ↦ funext (Fin.lastCases ?_ fun j ↦ ?_)⟩
    · simpa [A', b', Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℝ) g A] using congrFun h i.castSucc
    · simpa [A', b', Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.snoc_last (α := fun _ ↦ Fin n → ℝ) g A] using congrFun h (Fin.last d)
    · simpa [A', b', Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.snoc_last (α := fun _ ↦ Fin n → ℝ) g A] using hg
    · simpa [A', b', Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℝ) g A] using congrFun hA j
  have hΔStar_feas : A' *ᵥ ΔStar = b' := (hfeas_iff ΔStar).mpr
    ⟨by rw [Matrix.mulVec_smul, Matrix.mulVec_schurAugmentedDir_eq_zero hdInv, smul_zero],
      by rw [dotProduct_smul, smul_eq_mul, ← Matrix.schurAugmentedDenom_def,
        div_mul_cancel₀ _ hden.ne']⟩
  have hb' : ∃ Δ : Fin n → ℝ, A' *ᵥ Δ = b' := ⟨ΔStar, hΔStar_feas⟩
  have hWinv : W⁻¹ = Matrix.diagonal (fun i ↦ (dInv i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) using 2
    ext i; exact mul_inv_cancel₀ (hdInv i).ne'
  have hWinv_eq : ∀ Δ : Fin n → ℝ, Δ ⬝ᵥ (W⁻¹ *ᵥ Δ) = ∑ i : Fin n, (dInv i)⁻¹ * Δ i ^ 2 :=
    fun Δ ↦ by
      simp only [hWinv, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hle₁ := (Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hW A' hb').2
    ⟨ΔStar, hΔStar_feas, rfl⟩
  have hle₂ : ΔStar ⬝ᵥ (W⁻¹ *ᵥ ΔStar) ≤ Matrix.weightedMinNormSolPinv W A' b' ⬝ᵥ
      (W⁻¹ *ᵥ Matrix.weightedMinNormSolPinv W A' b') := by
    have h1 := Matrix.isLeast_schurAugmentedDir hdInv hden τ; dsimp only at h1
    simpa only [ΔStar, ← hWinv_eq] using
      h1.2 ⟨_, (hfeas_iff _).mp (Matrix.mulVec_weightedMinNormSolPinv hW hb'), rfl⟩
  rw [energyMinimizer_def]
  exact ((Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hW hb' hΔStar_feas).mp
    (le_antisymm hle₂ hle₁)).symm

end GuaranteeAndSchur

end Papers.arxiv_2510_01729
