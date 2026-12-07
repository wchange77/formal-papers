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

public import Papers.arxiv_2510_01729.LowPrecisionSubsolverCore

/-!
# Low-Precision $\ell_{2p}$ Regression Subsolver: `T_lo` Bounds and Final Guarantee

This module proves the low-scale coordinate certificate (`subsolver_t_lo_cert`), the low-scale
iteration bound (`subsolver_bound_t_lo`), and the full complexity and correctness guarantee
(`subsolverMaxSteps_le`, `subsolver_guarantee`) for Algorithm 2 (`\subsolver(A, b, \epsilon, M)`)
of Ene–Nguyen–Vladu (`arXiv:2510.01729v1`). Algorithm 2 definitions, invariant, Case 1/3 lemmas,
and the `T_hi` counterexample/repair live in `Papers.arxiv_2510_01729.LowPrecisionSubsolverCore`.

## Main declarations

- **Low-scale bounds**: `subsolver_t_lo_cert`, `subsolver_bound_t_lo`.
- **Complexity and guarantee**: `subsolverBound`, `subsolverMaxSteps`, `subsolverMaxSteps_le`,
  `subsolver_guarantee`.

## Source correspondence and notes

- `low-precision.tex:63-105` and `omitted-proofs.tex:217-226, 315-408`.
- **Notes**: `omitted-proofs.tex:333` (Lemma D.7) writes `x_i^(t)` instead of
  `|x_i^(t)|`; `subsolver_t_lo_cert` bounds `|x_i^(t)|` directly.
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set
open scoped BigOperators Matrix

/-! ### 1. Low-Scale Certificate and Bound (`lem-t-lo-cert` & `lem:bound-t-lo`) -/

section BoundTLo

variable {d n : ℕ}

private lemma rpow_sub_one_mul {a q : ℝ} (ha : 0 < a) : a ^ (q - 1) * a = a ^ q := by
  simpa using (Real.rpow_add_one ha.ne' (q - 1)).symm

private lemma sum_rpow_eq_lpNormVec_rpow {q : ℝ} (hq : 0 < q) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) : ∑ i : Fin n, r i ^ q = lpNormVec q r ^ q := by
  rw [lpNormVec_rpow_eq_sum hq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hr i)]

private lemma lpNormVec_sum_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset ι)
    (u : ι → Fin n → ℝ) : lpNormVec p (∑ t ∈ s, u t) ≤ ∑ t ∈ s, lpNormVec p (u t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lpNormVec_add_le hp _ _).trans (add_le_add le_rfl ih)

private lemma iter_prod_rpow_q_le {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hM : 0 < M) {T_pre : ℕ}
    (h_enter : lpNormVec (p / (p - 1)) (subsolverIterR A b p ε M T_pre) ≤ 1 / ε)
    (i : Fin n) {s : Finset ℕ} (hs : ∀ t ∈ s, t < T_pre) :
    ∏ t ∈ s, subsolverIterAlpha A b p ε M t i ^ (p / (p - 1)) ≤ (n : ℝ) / ε ^ (p / (p - 1)) := by
  classical
  let q := p / (p - 1); have hq : 0 < q := div_pos (by linarith) (sub_pos.mpr hp)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hiter : ∀ k : ℕ, ∀ tset : Finset ℕ, (∀ t ∈ tset, t < k) →
      subsolverIterR A b p ε M 0 i ^ q * ∏ t ∈ tset, subsolverIterAlpha A b p ε M t i ^ q ≤
        subsolverIterR A b p ε M k i ^ q := by
    intro k; induction k with
    | zero =>
      intro tset ht
      obtain rfl := Finset.eq_empty_of_forall_notMem fun t h ↦ Nat.not_lt_zero t (ht t h); simp
    | succ k ih =>
      intro tset ht
      have hih := ih (tset.erase k) fun t h ↦
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (ht t (Finset.mem_erase.mp h).2))
          (Finset.mem_erase.mp h).1
      have hrk := subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM k i
      have hα1 : 1 ≤ subsolverIterAlpha A b p ε M k i := by
        rw [subsolverIterAlpha_def]; exact one_le_subsolverAlpha _ _ hq hε.le hM i
      have hα_ge1 : 1 ≤ subsolverIterAlpha A b p ε M k i ^ q := Real.one_le_rpow hα1 hq.le
      rw [subsolverIterR_succ, subsolverNextR_apply, ← subsolverIterAlpha_def,
        Real.mul_rpow hrk.le (zero_le_one.trans hα1)]
      by_cases hmem : k ∈ tset
      · rw [← Finset.mul_prod_erase tset _ hmem,
          mul_comm (subsolverIterAlpha A b p ε M k i ^ q), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hih (zero_le_one.trans hα_ge1)
      · rw [Finset.erase_eq_of_notMem hmem] at hih
        exact hih.trans (le_mul_of_one_le_right (Real.rpow_nonneg hrk.le q) hα_ge1)
  have hprod := hiter T_pre s hs
  rw [subsolverIterR_zero, subsolverInit_apply, ← Real.rpow_mul hn_pos.le,
    show -(1 / q) * q = -1 by field_simp [hq.ne'], Real.rpow_neg_one] at hprod
  have hrTq : subsolverIterR A b p ε M T_pre i ^ q ≤ (1 / ε) ^ q :=
    Real.rpow_le_rpow (subsolverIterR_pos hn hp hε.le hM T_pre i).le
      ((abs_of_pos (subsolverIterR_pos hn hp hε.le hM T_pre i) ▸
        abs_apply_le_lpNormVec hq (subsolverIterR A b p ε M T_pre) i).trans h_enter) hq.le
  have h2 := mul_le_mul_of_nonneg_left (hprod.trans hrTq) hn_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul,
    Real.div_rpow zero_le_one hε.le, Real.one_rpow, mul_one_div] at h2

private lemma log_one_add_eps_ge_half {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    rw [show (1 : ℝ) - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp [(by linarith : 1 + ε ≠ 0)]; ring]
    exact div_le_div_of_nonneg_left hε (by linarith) (by linarith)
  exact h1.trans (Real.one_sub_inv_le_log_of_pos (by linarith))

private lemma alpha_rpow_q_ge_one_add_eps {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hM : 0 < M) {t : ℕ} {i : Fin n}
    (hgt : 1 < subsolverIterAlpha A b p ε M t i) :
    1 + ε ≤ subsolverIterAlpha A b p ε M t i ^ (p / (p - 1)) := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp)
  have hγ_gt : 1 < subsolverGamma (subsolverIterR A b p ε M t)
      (subsolverIterX A b p ε M t) (p / (p - 1)) ε M i := by
    by_contra hnot
    have hγ1 := le_antisymm (not_lt.mp hnot) (one_le_subsolverGamma _ _ (p / (p - 1)) hε.le hM i)
    rw [subsolverIterAlpha_def, subsolverAlpha_def, hγ1, Real.one_rpow] at hgt
    exact lt_irrefl 1 hgt
  have h1ε := one_plus_eps_le_subsolverGamma_of_one_lt hM hγ_gt
  rwa [← subsolverAlpha_rpow_q _ _ hq hε.le hM i, ← subsolverIterAlpha_def] at h1ε

private lemma t_lo_coord_abs {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hM : 0 < M) (t : ℕ) (i : Fin n) :
    let q := p / (p - 1); let r := subsolverIterR A b p ε M t
    let u := Real.sqrt (r i ^ (q - 1) / lpNormVec q r ^ (q - 1))
    let w := if 1 < subsolverIterAlpha A b p ε M t i then
      Real.sqrt (subsolverIterAlpha A b p ε M t i ^ q * r i ^ (q - 1) /
        lpNormVec q r ^ (q - 1)) else 0
    |subsolverIterX A b p ε M t i| / M ≤ (1 + ε / 2) * u + w := by
  intro q r u w; have hq : 0 < q := div_pos (by linarith) (sub_pos.mpr hp)
  let x := subsolverIterX A b p ε M t
  have hr_pos : 0 < r i := subsolverIterR_pos hn hp hε.le hM t i
  have hnorm_pos : 0 < lpNormVec q r :=
    (lpNormVec_pos_iff q r).mpr fun h ↦ absurd (congrFun h i) hr_pos.ne'
  have hri_pos := Real.rpow_pos_of_pos hr_pos (q - 1)
  have hnorm_q1 := Real.rpow_pos_of_pos hnorm_pos (q - 1)
  have hα_ge1 : 1 ≤ subsolverIterAlpha A b p ε M t i := by
    rw [subsolverIterAlpha_def]; exact one_le_subsolverAlpha _ _ hq hε.le hM i
  rcases eq_or_lt_of_le hα_ge1 with h1 | hgt
  · have hnot : ¬ (1 + ε) * M ^ 2 ≤ x i ^ 2 * lpNormVec q r ^ (q - 1) / r i ^ (q - 1) := by
      rw [← one_lt_subsolverAlpha_iff hq hε hM i]
      have h1' : subsolverAlpha r x q ε M i = 1 := by rw [← subsolverIterAlpha_def]; exact h1.symm
      rw [h1']; exact lt_irrefl 1
    have hsq : (|x i| / M) ^ 2 ≤ (1 + ε) * (r i ^ (q - 1) / lpNormVec q r ^ (q - 1)) := by
      have h1' : x i ^ 2 ≤ (1 + ε) * M ^ 2 * (r i ^ (q - 1) / lpNormVec q r ^ (q - 1)) := by
        rw [mul_div_assoc', le_div_iff₀ hnorm_q1]
        exact ((div_lt_iff₀ hri_pos).mp (not_le.mp hnot)).le
      rw [div_pow, sq_abs]; exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr (by linarith)
    have hsqrt : |x i| / M ≤ Real.sqrt (1 + ε) * u := by
      rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hM.le), ← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt hsq
    have h1ε_rt : Real.sqrt (1 + ε) ≤ 1 + ε / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hw_nn : 0 ≤ w := by dsimp [w]; split_ifs <;> positivity
    exact hsqrt.trans ((mul_le_mul_of_nonneg_right h1ε_rt (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right hw_nn))
  · have hgt' : 1 < subsolverAlpha r x q ε M i := by rwa [← subsolverIterAlpha_def]
    have hcond := (one_lt_subsolverAlpha_iff hq hε hM i).mp hgt'
    have hαq : subsolverIterAlpha A b p ε M t i ^ q =
        x i ^ 2 * lpNormVec q r ^ (q - 1) / (M ^ 2 * r i ^ (q - 1)) := by
      rw [subsolverIterAlpha_def, subsolverAlpha_rpow_q r x hq hε.le hM i, subsolverGamma_def]
      simp only [hcond, ↓reduceIte]
    have hw_eq : w = |x i| / M := by
      dsimp [w]; simp only [hgt, ↓reduceIte]
      rw [show subsolverIterAlpha A b p ε M t i ^ q * r i ^ (q - 1) / lpNormVec q r ^ (q - 1) =
          (|x i| / M) ^ 2 by rw [hαq, div_pow, sq_abs]; field_simp [hM.ne', hri_pos.ne',
          hnorm_q1.ne'], Real.sqrt_sq (div_nonneg (abs_nonneg _) hM.le)]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 + ε / 2)
      (Real.sqrt_nonneg (r i ^ (q - 1) / lpNormVec q r ^ (q - 1)))]

/-- Low-scale coordinate certificate (Lemma D.7, `omitted-proofs.tex:315-362`). -/
theorem subsolver_t_lo_cert {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hM : 0 < M)
    {T_pre : ℕ} (h_enter : lpNormVec (p / (p - 1)) (subsolverIterR A b p ε M T_pre) ≤ 1 / ε)
    {T'_lo : Finset ℕ} (h_sub : ∀ t ∈ T'_lo, t < T_pre) (h_ne : T'_lo.Nonempty)
    (h_avg : (1 + ε) * M <
      lpNormVec (2 * p) ((T'_lo.card : ℝ)⁻¹ • ∑ t ∈ T'_lo, subsolverIterX A b p ε M t)) :
    let q := p / (p - 1)
    ∃ i : Fin n, (T'_lo.card : ℝ) * ε ^ ((q + 1) / 2) / 2 ≤
      ∑ t ∈ T'_lo.filter (fun t ↦ 1 < subsolverIterAlpha A b p ε M t i),
        Real.sqrt (subsolverIterAlpha A b p ε M t i) := by
  intro q; have hp0 : 0 < p := by linarith
  have h2p_ge : 1 ≤ 2 * p := by linarith
  have h2p : 0 < 2 * p := by positivity
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hcard_pos : (0 : ℝ) < T'_lo.card := Nat.cast_pos.mpr h_ne.card_pos
  have hpq : p * (q - 1) = q := by dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
  let u : ℕ → Fin n → ℝ := fun t i ↦ Real.sqrt (subsolverIterR A b p ε M t i ^ (q - 1) /
    lpNormVec q (subsolverIterR A b p ε M t) ^ (q - 1))
  let w : ℕ → Fin n → ℝ := fun t i ↦
    if 1 < subsolverIterAlpha A b p ε M t i then
      Real.sqrt (subsolverIterAlpha A b p ε M t i ^ q * subsolverIterR A b p ε M t i ^ (q - 1) /
        lpNormVec q (subsolverIterR A b p ε M t) ^ (q - 1)) else 0
  have hu_norm : ∀ t : ℕ, lpNormVec (2 * p) (u t) = 1 := fun t ↦ by
    let r := subsolverIterR A b p ε M t
    have hr_pos := subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM t
    have hnorm_pos : 0 < lpNormVec q r :=
      (lpNormVec_pos_iff q r).mpr fun h ↦ absurd (congrFun h ⟨0, hn⟩) (hr_pos ⟨0, hn⟩).ne'
    have hterm : ∀ i : Fin n, |u t i| ^ (2 * p) = r i ^ q / lpNormVec q r ^ q := fun i ↦ by
      have hnn := div_nonneg (Real.rpow_nonneg (hr_pos i).le (q - 1))
        (Real.rpow_nonneg hnorm_pos.le (q - 1))
      change |Real.sqrt (r i ^ (q - 1) / lpNormVec q r ^ (q - 1))| ^ (2 * p) = _
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hnn,
        show (1 / 2 : ℝ) * (2 * p) = p by ring, Real.div_rpow (Real.rpow_nonneg (hr_pos i).le _)
          (Real.rpow_nonneg hnorm_pos.le _), ← Real.rpow_mul (hr_pos i).le,
        ← Real.rpow_mul hnorm_pos.le, mul_comm (q - 1) p, hpq]
    rw [lpNormVec_eq_sum h2p]; simp_rw [hterm]
    rw [← Finset.sum_div, sum_rpow_eq_lpNormVec_rpow hq fun i ↦ (hr_pos i).le,
      div_self (Real.rpow_pos_of_pos hnorm_pos q).ne', Real.one_rpow]
  let v : Fin n → ℝ := fun i ↦ ∑ t ∈ T'_lo, w t i
  have hnorm_v : (ε / 2) * T'_lo.card < lpNormVec (2 * p) v := by
    have hsum_le : ∀ i : Fin n, |(M⁻¹ • ∑ t ∈ T'_lo, subsolverIterX A b p ε M t) i| ≤
        ((1 + ε / 2) • ∑ t ∈ T'_lo, u t + v) i := fun i ↦ by
      simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul, inv_mul_eq_div]
      calc |(∑ t ∈ T'_lo, subsolverIterX A b p ε M t i) / M|
          = |∑ t ∈ T'_lo, subsolverIterX A b p ε M t i| / M := by rw [abs_div, abs_of_pos hM]
        _ ≤ (∑ t ∈ T'_lo, |subsolverIterX A b p ε M t i|) / M :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hM.le
        _ = ∑ t ∈ T'_lo, |subsolverIterX A b p ε M t i| / M := Finset.sum_div _ _ _
        _ ≤ ∑ t ∈ T'_lo, ((1 + ε / 2) * u t i + w t i) :=
            Finset.sum_le_sum fun t _ ↦ t_lo_coord_abs hn hp hε hM t i
        _ = (1 + ε / 2) * ∑ t ∈ T'_lo, u t i + v i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [lpNormVec_smul h2p_ge, abs_of_pos (inv_pos.mpr hcard_pos), inv_mul_eq_div,
      lt_div_iff₀ hcard_pos] at h_avg
    have hnorm_lhs : (1 + ε) * T'_lo.card <
        lpNormVec (2 * p) (M⁻¹ • ∑ t ∈ T'_lo, subsolverIterX A b p ε M t) := by
      rw [lpNormVec_smul h2p_ge, abs_of_pos (inv_pos.mpr hM), inv_mul_eq_div, lt_div_iff₀ hM]
      linarith
    have hnorm_rhs : lpNormVec (2 * p) (M⁻¹ • ∑ t ∈ T'_lo, subsolverIterX A b p ε M t) ≤
        (1 + ε / 2) * T'_lo.card + lpNormVec (2 * p) v := calc
      _ ≤ lpNormVec (2 * p) ((1 + ε / 2) • ∑ t ∈ T'_lo, u t + v) :=
          lpNormVec_le_lpNormVec_of_abs_le h2p fun i ↦ (hsum_le i).trans (le_abs_self _)
      _ ≤ lpNormVec (2 * p) ((1 + ε / 2) • ∑ t ∈ T'_lo, u t) + lpNormVec (2 * p) v :=
          lpNormVec_add_le h2p_ge _ _
      _ ≤ (1 + ε / 2) * (∑ t ∈ T'_lo, lpNormVec (2 * p) (u t)) + lpNormVec (2 * p) v := by
          rw [lpNormVec_smul h2p_ge, abs_of_pos (by linarith : 0 < 1 + ε / 2)]
          exact add_le_add (mul_le_mul_of_nonneg_left (lpNormVec_sum_le h2p_ge T'_lo u)
            (by linarith : 0 ≤ 1 + ε / 2)) le_rfl
      _ = (1 + ε / 2) * T'_lo.card + lpNormVec (2 * p) v := by simp [hu_norm]
    linarith [show (1 + ε) * (T'_lo.card : ℝ) - (1 + ε / 2) * T'_lo.card =
      (ε / 2) * T'_lo.card by ring]
  let A_fn : Fin n → ℝ := fun i ↦ ∑ t ∈ T'_lo.filter (fun t ↦ 1 < subsolverIterAlpha A b p ε M t i),
    Real.sqrt (subsolverIterAlpha A b p ε M t i)
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_max_image Finset.univ A_fn ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hv_le : ∀ i : Fin n, v i ≤ subsolverIterR A b p ε M T_pre i ^ ((q - 1) / 2) * A_fn i := by
    intro i; have hrT_nn := (subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM T_pre i).le
    have hzero : ∑ t ∈ T'_lo.filter (fun t ↦ ¬ 1 < subsolverIterAlpha A b p ε M t i), w t i = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        dsimp [w]; split_ifs with h <;> [exact absurd h (Finset.mem_filter.mp ht).2; rfl]
    calc v i = ∑ t ∈ T'_lo.filter (fun t ↦ 1 < subsolverIterAlpha A b p ε M t i), w t i := by
          dsimp [v]; linarith [Finset.sum_filter_add_sum_filter_not T'_lo
            (fun t ↦ 1 < subsolverIterAlpha A b p ε M t i) (fun t ↦ w t i)]
      _ ≤ ∑ t ∈ T'_lo.filter (fun t ↦ 1 < subsolverIterAlpha A b p ε M t i),
            Real.sqrt (subsolverIterAlpha A b p ε M t i *
              subsolverIterR A b p ε M T_pre i ^ (q - 1)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_; rw [Finset.mem_filter] at ht
          have hr_t_pos := subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM t i
          have hα_pos : 0 < subsolverIterAlpha A b p ε M t i := by linarith [ht.2]
          have hnorm_ge1 : 1 ≤ lpNormVec q (subsolverIterR A b p ε M t) ^ (q - 1) :=
            Real.one_le_rpow (lpNormVec_subsolverIterR_ge_one hn hp hε.le hM t)
              (sub_nonneg.mpr ((one_lt_div (sub_pos.mpr hp)).mpr (by linarith)).le)
          dsimp [w]; simp only [ht.2, ↓reduceIte]
          refine Real.sqrt_le_sqrt ((div_le_self (mul_nonneg (Real.rpow_nonneg hα_pos.le _)
            (Real.rpow_nonneg hr_t_pos.le _)) hnorm_ge1).trans ?_)
          rw [show subsolverIterAlpha A b p ε M t i ^ q * subsolverIterR A b p ε M t i ^ (q - 1) =
              subsolverIterAlpha A b p ε M t i * subsolverIterR A b p ε M (t + 1) i ^ (q - 1) by
            rw [subsolverIterR_succ, subsolverNextR_apply, ← subsolverIterAlpha_def,
              Real.mul_rpow hr_t_pos.le hα_pos.le, ← rpow_sub_one_mul hα_pos]; ring]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM (t + 1) i).le
            (subsolverIterR_mono hn hp hε.le hM (h_sub t ht.1) i)
            (sub_nonneg.mpr ((one_lt_div (sub_pos.mpr hp)).mpr (by linarith)).le)) hα_pos.le
      _ = subsolverIterR A b p ε M T_pre i ^ ((q - 1) / 2) * A_fn i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hα_nn : 0 ≤ subsolverIterAlpha A b p ε M t i := by
            linarith [(Finset.mem_filter.mp ht).2]
          rw [Real.sqrt_mul hα_nn, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hrT_nn, show (q - 1) * (1 / 2) = (q - 1) / 2 by ring, mul_comm]
  have hA_nn : 0 ≤ A_fn iStar := Finset.sum_nonneg fun t _ ↦ Real.sqrt_nonneg _
  have hv_norm_pow : lpNormVec (2 * p) v ^ (2 * p) ≤ (1 / ε) ^ q * A_fn iStar ^ (2 * p) := by
    calc lpNormVec (2 * p) v ^ (2 * p)
        = ∑ i : Fin n, |v i| ^ (2 * p) := lpNormVec_rpow_eq_sum h2p v
      _ ≤ ∑ i : Fin n, subsolverIterR A b p ε M T_pre i ^ q * A_fn iStar ^ (2 * p) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hv_nn : 0 ≤ v i := Finset.sum_nonneg fun t _ ↦ by dsimp [w]; split_ifs <;> positivity
          have hrT_nn := (subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM T_pre i).le
          have hv_le' : |v i| ≤ subsolverIterR A b p ε M T_pre i ^ ((q - 1) / 2) * A_fn iStar :=
            (abs_of_nonneg hv_nn).symm ▸ (hv_le i).trans (mul_le_mul_of_nonneg_left
              (hiStar i (Finset.mem_univ i)) (Real.rpow_nonneg hrT_nn _))
          exact (Real.rpow_le_rpow (abs_nonneg _) hv_le' h2p.le).trans_eq (by
            rw [Real.mul_rpow (Real.rpow_nonneg hrT_nn _) hA_nn, ← Real.rpow_mul hrT_nn,
              show (q - 1) / 2 * (2 * p) = p * (q - 1) by ring, hpq])
      _ = (∑ i : Fin n, subsolverIterR A b p ε M T_pre i ^ q) * A_fn iStar ^ (2 * p) :=
          (Finset.sum_mul Finset.univ _ _).symm
      _ ≤ (1 / ε) ^ q * A_fn iStar ^ (2 * p) := by
          rw [sum_rpow_eq_lpNormVec_rpow hq
            fun i ↦ (subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM T_pre i).le]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (lpNormVec_nonneg _ _) h_enter hq.le)
            (Real.rpow_nonneg hA_nn _)
  have hmul_eps :
      (ε ^ (q / (2 * p)) * ((ε / 2) * T'_lo.card)) ^ (2 * p) ≤ A_fn iStar ^ (2 * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) (mul_nonneg (by positivity) hcard_pos.le),
      ← Real.rpow_mul hε.le, div_mul_cancel₀ _ h2p.ne']
    have h1 := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (mul_nonneg (by positivity)
      hcard_pos.le) hnorm_v.le h2p.le).trans hv_norm_pow) (Real.rpow_nonneg hε.le q)
    rwa [← mul_assoc, ← Real.mul_rpow hε.le (one_div_pos.mpr hε).le,
      mul_one_div_cancel hε.ne', Real.one_rpow, one_mul] at h1
  have hbase_nn : 0 ≤ ε ^ (q / (2 * p)) * ((ε / 2) * T'_lo.card) := by positivity
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hmul_eps (one_div_pos.mpr h2p).le
  rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel h2p.ne', Real.rpow_one,
    ← Real.rpow_mul hA_nn, mul_one_div_cancel h2p.ne', Real.rpow_one] at hroot
  have hexp_eq : q / (2 * p) + 1 = (q + 1) / 2 := by
    have hqp : q / p = q - 1 := by dsimp [q]; field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]; ring
    linarith [show q / (2 * p) + 1 = (q / p) / 2 + 1 by ring]
  refine ⟨iStar, le_trans ?_ hroot⟩
  rw [show (T'_lo.card : ℝ) * ε ^ ((q + 1) / 2) / 2 = ε ^ ((q + 1) / 2) * (T'_lo.card / 2) by ring,
    ← hexp_eq, Real.rpow_add hε, Real.rpow_one]
  ring_nf; exact le_rfl
/-- Low-scale iteration bound (Lemma D.5, `omitted-proofs.tex:217-219, 366-408`)
using `prod_lb_formal`. -/
theorem subsolver_bound_t_lo {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    {T_pre : ℕ} (h_enter : lpNormVec (p / (p - 1)) (subsolverIterR A b p ε M T_pre) ≤ 1 / ε)
    {T'_lo : Finset ℕ} (h_sub : ∀ t ∈ T'_lo, t < T_pre)
    (h_lo : ∀ t ∈ T'_lo, ∀ i : Fin n,
      subsolverIterAlpha A b p ε M t i ≤ subsolverThresh n (p / (p - 1)) ε)
    (h_fail : T'_lo.Nonempty → (1 + ε) * M <
      lpNormVec (2 * p) ((T'_lo.card : ℝ)⁻¹ • ∑ t ∈ T'_lo, subsolverIterX A b p ε M t)) :
    let q := p / (p - 1); let S := subsolverThresh n q ε
    (T'_lo.card : ℝ) ≤ 8 * (1 / ε + S ^ (1 / 2 : ℝ) / (q * Real.log S)) *
      (1 / ε) ^ ((q + 1) / 2) * Real.log ((n : ℝ) / ε ^ q) := by
  intro q S; have hq_gt1 : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq : 0 < q := by linarith
  have hS_gt1 : 1 < S := one_lt_subsolverThresh hn hq_gt1 hε hε1
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  have hlogS_pos : 0 < Real.log S := Real.log_pos hS_gt1
  have hlogL_pos : 0 < Real.log ((n : ℝ) / ε ^ q) := Real.log_pos
    ((one_lt_div (Real.rpow_pos_of_pos hε q)).mpr
      ((Real.rpow_lt_one hε.le hε1 hq).trans_le (by exact_mod_cast hn)))
  rcases Finset.eq_empty_or_nonempty T'_lo with rfl | h_ne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨i, hi_cert⟩ := subsolver_t_lo_cert hn hp hε hM h_enter h_sub h_ne (h_fail h_ne)
    let s := T'_lo.filter fun t ↦ 1 < subsolverIterAlpha A b p ε M t i
    let K := (T'_lo.card : ℝ) * ε ^ ((q + 1) / 2) / 2
    have hK_pos : 0 < K :=
      div_pos (mul_pos (Nat.cast_pos.mpr h_ne.card_pos) (Real.rpow_pos_of_pos hε _)) two_pos
    have hs_ne : s.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      change _ ≤ ∑ t ∈ s, _ at hi_cert; rw [hemp, Finset.sum_empty] at hi_cert
      dsimp only [K] at hK_pos; linarith
    have hα_ge : ∀ t ∈ T'_lo, 1 < subsolverIterAlpha A b p ε M t i →
        1 + ε ≤ subsolverIterAlpha A b p ε M t i ^ q ∧
          subsolverIterAlpha A b p ε M t i ^ q ≤ S ^ q :=
      fun t ht hgt ↦ ⟨alpha_rpow_q_ge_one_add_eps hp hε hM hgt,
        Real.rpow_le_rpow (by linarith) (h_lo t ht i) hq.le⟩
    obtain ⟨t₀, ht₀⟩ := hs_ne; rw [Finset.mem_filter] at ht₀
    have h1ε_le_Sq := (hα_ge t₀ ht₀.1 ht₀.2).1.trans (hα_ge t₀ ht₀.1 ht₀.2).2
    have hK_sum : K ≤ ∑ t ∈ s, (subsolverIterAlpha A b p ε M t i ^ q) ^ (1 / (2 * q)) :=
      hi_cert.trans_eq (Finset.sum_congr rfl fun t ht ↦ by
        have hnn : 0 ≤ subsolverIterAlpha A b p ε M t i := by linarith [(Finset.mem_filter.mp ht).2]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]; congr 1; field_simp [hq.ne'])
    have hprod_lb := prod_lb_formal s hε.le h1ε_le_Sq (by positivity : 0 < 2 * q)
      (fun t ht ↦ hα_ge t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
      hK_pos.le hK_sum
    have hprod_ub := iter_prod_rpow_q_le (s := s) hn hp hε hM h_enter i
      (fun t ht ↦ h_sub t (Finset.mem_filter.mp ht).1)
    have hmin_le : min ((S ^ q) ^ (K / S ^ (1 / 2 : ℝ)))
        ((1 + ε) ^ (K / (1 + ε) ^ (1 / (2 * q)))) ≤ (n : ℝ) / ε ^ q := by
      have hS_root : (S ^ q) ^ (1 / (2 * q)) = S ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hS_pos.le]; congr 1; field_simp [hq.ne']
      exact hS_root ▸ hprod_lb.trans hprod_ub
    have hK_bound : K ≤ max (S ^ (1 / 2 : ℝ) / (q * Real.log S)) (4 / ε) *
        Real.log ((n : ℝ) / ε ^ q) := by
      rcases min_le_iff.mp hmin_le with hcaseS | hcaseE
      · have hlog := Real.log_le_log (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hS_pos q) _) hcaseS
        rw [Real.log_rpow (Real.rpow_pos_of_pos hS_pos q), Real.log_rpow hS_pos] at hlog
        have hS2_pos : 0 < S ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hS_pos _
        have h1 : K ≤ S ^ (1 / 2 : ℝ) / (q * Real.log S) * Real.log ((n : ℝ) / ε ^ q) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hq hlogS_pos)]
          have h2 := mul_le_mul_of_nonneg_right hlog hS2_pos.le
          rwa [mul_right_comm, div_mul_cancel₀ _ hS2_pos.ne', mul_comm (Real.log _)] at h2
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogL_pos.le)
      · have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hcaseE
        rw [Real.log_rpow (by linarith)] at hlog
        have hpow1ε : (1 + ε) ^ (1 / (2 * q)) ≤ 2 := by
          have h1 : (1 + ε) ^ (1 / (2 * q)) ≤ 1 + ε := by
            nth_rw 2 [← Real.rpow_one (1 + ε)]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith)
              ((div_le_one (by positivity)).mpr (by linarith))
          linarith
        have hdiv : ε / 4 ≤ Real.log (1 + ε) / (1 + ε) ^ (1 / (2 * q)) :=
          (by ring : ε / 4 = (ε / 2) / 2).symm ▸ div_le_div₀ (Real.log_nonneg (by linarith))
            (log_one_add_eps_ge_half hε.le hε1.le) (by positivity) hpow1ε
        have h1 : K * (ε / 4) ≤ Real.log ((n : ℝ) / ε ^ q) :=
          (mul_le_mul_of_nonneg_left hdiv hK_pos.le).trans
            ((by ring : K * (Real.log (1 + ε) / (1 + ε) ^ (1 / (2 * q))) =
              K / (1 + ε) ^ (1 / (2 * q)) * Real.log (1 + ε)).symm ▸ hlog)
        have h2 : K ≤ 4 / ε * Real.log ((n : ℝ) / ε ^ q) :=
          ((le_div_iff₀ (by positivity)).mpr h1).trans_eq (by field_simp [hε.ne'])
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL_pos.le)
    have hS_nn : 0 ≤ S ^ (1 / 2 : ℝ) / (q * Real.log S) := by positivity
    have hmax_le : max (S ^ (1 / 2 : ℝ) / (q * Real.log S)) (4 / ε) ≤
        4 * (1 / ε + S ^ (1 / 2 : ℝ) / (q * Real.log S)) := max_le
      (by linarith [one_div_pos.mpr hε]) (by rw [show (4 : ℝ) / ε = 4 * (1 / ε) by ring]; linarith)
    have hmul2 := mul_le_mul_of_nonneg_left (hK_bound.trans
      (mul_le_mul_of_nonneg_right hmax_le hlogL_pos.le))
      (mul_nonneg zero_le_two (Real.rpow_nonneg (one_div_pos.mpr hε).le ((q + 1) / 2)))
    have hlhs : 2 * (1 / ε) ^ ((q + 1) / 2) * K = (T'_lo.card : ℝ) := by
      dsimp [K]; rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow]
      field_simp [(Real.rpow_pos_of_pos hε _).ne']
    exact (hlhs ▸ hmul2).trans_eq (by ring)

end BoundTLo

/-! ### 2. Final Complexity Guarantee (`lem:final-time`) -/

section FinalTime

variable {d n : ℕ}

/-- Explicit prefix bound matching `lem:final-time` (`omitted-proofs.tex:223-226`). -/
noncomputable def subsolverBound (n : ℕ) (q ε : ℝ) : ℝ :=
  46 * ((1 / ε) ^ ((q + 3) / 2) +
    (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
    Real.log ((n : ℝ) / ε ^ q)
/-- Definitional formula for `subsolverBound`. -/
theorem subsolverBound_def (n : ℕ) (q ε : ℝ) : subsolverBound n q ε =
    46 * ((1 / ε) ^ ((q + 3) / 2) +
      (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
      Real.log ((n : ℝ) / ε ^ q) := by rfl
/-- Step budget `⌈subsolverBound n q ε⌉₊ + 1` guaranteeing termination of Algorithm 2. -/
noncomputable def subsolverMaxSteps (n : ℕ) (q ε : ℝ) : ℕ := Nat.ceil (subsolverBound n q ε) + 1
/-- Definitional formula for `subsolverMaxSteps`. -/
theorem subsolverMaxSteps_def (n : ℕ) (q ε : ℝ) :
    subsolverMaxSteps n q ε = Nat.ceil (subsolverBound n q ε) + 1 := by rfl

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_succ, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_succ, one_pow, abs_one] at hb
  have hle := (abs_le.mp hb).2; norm_num at hle; linarith

private lemma one_third_lt_log_n_div_eps_pow {n : ℕ} (hn : 0 < n) {q ε : ℝ} (hq : 1 < q)
    (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) :
    (1 / 3 : ℝ) < Real.log ((n : ℝ) / ε ^ q) := by
  have h13 : (1 / 3 : ℝ) < Real.log (3 / 2) := by
    have hexp3 : Real.exp (1 / 3 : ℝ) ^ 3 < (3 / 2 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [exp_one_lt_three]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hexp3)
  have hsqrt5 : Real.sqrt 5 < 7 / 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h32_lt : (3 / 2 : ℝ) < 1 / ε := (lt_div_iff₀ hε).mpr (by nlinarith)
  have h1ε_pow : 1 / ε ≤ (1 / ε) ^ q := by
    nth_rw 1 [← Real.rpow_one (1 / ε)]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hq.le
  have hle : (3 / 2 : ℝ) < (n : ℝ) / ε ^ q := by
    rw [show (n : ℝ) / ε ^ q = (n : ℝ) * (1 / ε) ^ q by
      rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow, mul_one_div]]
    exact h32_lt.trans_le (h1ε_pow.trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (one_div_pos.mpr hε).le _) (by exact_mod_cast hn)))
  exact h13.trans (Real.log_lt_log (by norm_num) hle)

private lemma eps_lt_one_of_le_phi {ε : ℝ} (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) : ε < 1 := by
  linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]

/-- Explicit asymptotic upper bound on `subsolverMaxSteps n q ε` (`omitted-proofs.tex:224`). -/
theorem subsolverMaxSteps_le {n : ℕ} (hn : 0 < n) {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε)
    (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) : (subsolverMaxSteps n q ε : ℝ) ≤
      52 * ((1 / ε) ^ ((q + 3) / 2) +
        (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
        Real.log ((n : ℝ) / ε ^ q) := by
  have hlog_gt := one_third_lt_log_n_div_eps_pow hn hq hε hε_hi
  have h1ε_pow : 1 < (1 / ε) ^ ((q + 3) / 2) :=
    Real.one_lt_rpow ((one_lt_div hε).mpr (eps_lt_one_of_le_phi hε_hi)) (by linarith)
  have hbound_nn : 0 ≤ subsolverBound n q ε := by rw [subsolverBound_def]; positivity
  have hceil : (subsolverMaxSteps n q ε : ℝ) < subsolverBound n q ε + 2 := by
    rw [subsolverMaxSteps_def, Nat.cast_add, Nat.cast_one]; linarith [Nat.ceil_lt_add_one hbound_nn]
  have hnn : 0 ≤ (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) := by
    positivity
  have h2_le : 2 ≤ 6 * ((1 / ε) ^ ((q + 3) / 2) +
      (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
      Real.log ((n : ℝ) / ε ^ q) := by nlinarith
  rw [subsolverBound_def] at hceil; linarith

private lemma runSubsolverLoop_spec {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2)
    (hM : 0 < M) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∀ (stepsLeft t loCount solves₀ : ℕ) (r sSum : Fin n → ℝ),
      r = subsolverIterR A b p ε M t → loCount = (subsolverLoSet A b p ε M t).card →
      sSum = ∑ k ∈ subsolverLoSet A b p ε M t, subsolverIterX A b p ε M k →
      (∀ k < t, ∃ i : Fin n, 1 < subsolverIterAlpha A b p ε M k i) →
      ((subsolverLoSet A b p ε M t).Nonempty → (1 + ε) * M < lpNormVec (2 * p)
        (((subsolverLoSet A b p ε M t).card : ℝ)⁻¹ •
          ∑ k ∈ subsolverLoSet A b p ε M t, subsolverIterX A b p ε M k)) →
      let res := runSubsolverLoop A b p ε M stepsLeft r sSum loCount solves₀; let q := p / (p - 1)
      res.2 ≤ solves₀ + stepsLeft ∧
        (∀ x, res.1 = .primal x → A *ᵥ x = b ∧ lpNormVec (2 * p) x ≤ (1 + ε) * M) ∧
        (∀ rOut, res.1 = .dual rOut →
          (∀ i, 0 < rOut i) ∧ lpNormVec q rOut = 1 ∧ M ^ 2 / (1 + ε) ^ 2 ≤ energy A b rOut) ∧
        (res.1 = .incomplete → lpNormVec q (subsolverIterR A b p ε M (t + stepsLeft)) ≤ 1 / ε ∧
          ((subsolverLoSet A b p ε M (t + stepsLeft)).Nonempty → (1 + ε) * M < lpNormVec (2 * p)
            (((subsolverLoSet A b p ε M (t + stepsLeft)).card : ℝ)⁻¹ •
              ∑ k ∈ subsolverLoSet A b p ε M (t + stepsLeft), subsolverIterX A b p ε M k))) := by
  intro stepsLeft
  have hdual : ∀ (t : ℕ) (r : Fin n → ℝ), r = subsolverIterR A b p ε M t →
      1 / ε < lpNormVec (p / (p - 1)) r →
      (∀ k < t, ∃ i : Fin n, 1 < subsolverIterAlpha A b p ε M k i) →
      (∀ i, 0 < ((lpNormVec (p / (p - 1)) r)⁻¹ • r) i) ∧
        lpNormVec (p / (p - 1)) ((lpNormVec (p / (p - 1)) r)⁻¹ • r) = 1 ∧
        M ^ 2 / (1 + ε) ^ 2 ≤ energy A b ((lpNormVec (p / (p - 1)) r)⁻¹ • r) := by
    intro t r hr hexit hne1; let q := p / (p - 1)
    have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
    have hnorm_pos : 0 < lpNormVec q (subsolverIterR A b p ε M t) :=
      lt_of_lt_of_le (one_div_pos.mpr hε) (hr ▸ hexit).le
    have hinv : ∀ k < t, M ^ 2 * (lpNormVec q (subsolverIterR A b p ε M (k + 1)) -
          lpNormVec q (subsolverIterR A b p ε M k)) ≤
        energy A b (subsolverIterR A b p ε M (k + 1)) -
          energy A b (subsolverIterR A b p ε M k) := fun k hk ↦ by
      have hα : ∃ i, 1 < subsolverAlpha (subsolverIterR A b p ε M k)
          (energyMinimizer A b (subsolverIterR A b p ε M k)) q ε M i := by
        simpa only [subsolverIterAlpha_def, subsolverIterX_def] using hne1 k hk
      simpa only [subsolverIterR_succ, subsolverIterX_def] using
        (subsolver_invariant hp hε hM (subsolverIterR_pos (A := A) (b := b) hn hp hε.le hM k)
          hb hα).2
    have hc3 := subsolver_case3 hq.le hε hε_hi t
      (fun i ↦ (subsolverIterR_pos hn hp hε.le hM 0 i).le)
      (by rw [subsolverIterR_zero]; exact lpNormVec_subsolverInit hn (by linarith))
      hinv (hr ▸ hexit.le)
    subst hr; exact ⟨fun i ↦ mul_pos (inv_pos.mpr hnorm_pos)
      (subsolverIterR_pos hn hp hε.le hM t i), hc3.2.2.1, hc3.2.2.2⟩
  induction stepsLeft with
  | zero =>
    intro t loCount solves₀ r sSum hr hlo hsSum hne1 hfail
    rw [runSubsolverLoop_zero]; dsimp only
    by_cases hexit : 1 / ε < lpNormVec (p / (p - 1)) r <;> simp only [hexit, ↓reduceIte]
    · exact ⟨le_rfl, (fun _ h ↦ by cases h),
        (fun _ h ↦ by cases h; exact hdual t r hr hexit hne1), (fun h ↦ by cases h)⟩
    · exact ⟨le_rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
        fun _ ↦ by simpa only [add_zero] using And.intro (hr ▸ not_lt.mp hexit) hfail⟩
  | succ k ih =>
    intro t loCount solves₀ r sSum hr hlo hsSum hne1 hfail
    rw [runSubsolverLoop_succ]; dsimp only
    by_cases hexit : 1 / ε < lpNormVec (p / (p - 1)) r
    · simp only [hexit, ↓reduceIte]
      exact ⟨Nat.le_add_right _ _, (fun _ h ↦ by cases h),
        (fun _ h ↦ by cases h; exact hdual t r hr hexit hne1), (fun h ↦ by cases h)⟩
    · simp only [hexit, ↓reduceIte]; let q := p / (p - 1)
      have hq0 : 0 < q := div_pos (by linarith) (sub_pos.mpr hp)
      have hr_pos : ∀ i, 0 < r i := hr ▸ subsolverIterR_pos hn hp hε.le hM t
      by_cases hcase1 : ∀ i, subsolverAlpha r (energyMinimizer A b r) (p / (p - 1)) ε M i = 1
      · simp only [eq_true hcase1, ↓reduceIte]
        refine ⟨by omega, fun x hx ↦ ?_, (fun _ h ↦ by cases h), (fun h ↦ by cases h)⟩
        cases hx; refine ⟨mulVec_energyMinimizer hr_pos hb,
          subsolver_valid_rule hn hp hε.le hM.le hr_pos fun i ↦ ?_⟩
        have hnot : ¬ (1 + ε) * M ^ 2 ≤ energyMinimizer A b r i ^ 2 *
            lpNormVec q r ^ (q - 1) / r i ^ (q - 1) := by
          rw [← one_lt_subsolverAlpha_iff hq0 hε hM i, hcase1 i]; exact lt_irrefl 1
        exact (not_le.mp hnot).le
      · simp only [eq_false hcase1, ↓reduceIte]
        have hgt_ex : ∃ i : Fin n, 1 < subsolverIterAlpha A b p ε M t i := by
          by_contra hnot; push Not at hnot
          exact hcase1 fun i ↦ le_antisymm
            (by simpa only [hr, subsolverIterAlpha_def, subsolverIterX_def] using hnot i)
            (one_le_subsolverAlpha _ _ hq0 hε.le hM i)
        have hne1' : ∀ j < t + 1, ∃ i : Fin n, 1 < subsolverIterAlpha A b p ε M j i :=
          fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hne1 j) (fun h ↦ h ▸ hgt_ex)
        let cond := ∀ i, subsolverAlpha r (energyMinimizer A b r) (p / (p - 1)) ε M i ≤
          subsolverThresh n (p / (p - 1)) ε
        let sSum' := if cond then sSum + energyMinimizer A b r else sSum
        let loCount' := if cond then loCount + 1 else loCount
        have hcond_iff : (∀ i, subsolverIterAlpha A b p ε M t i ≤
            subsolverThresh n (p / (p - 1)) ε) ↔ cond := by
          rw [subsolverIterAlpha_def, subsolverIterX_def, ← hr]
        have ht_notmem : t ∉ subsolverLoSet A b p ε M t := fun h ↦
          lt_irrefl t (mem_subsolverLoSet.mp h).1
        have hstate : loCount' = (subsolverLoSet A b p ε M (t + 1)).card ∧
            sSum' = ∑ j ∈ subsolverLoSet A b p ε M (t + 1), subsolverIterX A b p ε M j := by
          have hloSet_eq : subsolverLoSet A b p ε M (t + 1) =
              if cond then insert t (subsolverLoSet A b p ε M t)
              else subsolverLoSet A b p ε M t := by
            rw [subsolverLoSet_def, Finset.range_add_one, Finset.filter_insert,
              ← subsolverLoSet_def]
            by_cases hc : cond
            · simp only [eq_true hc, eq_true (hcond_iff.mpr hc), ↓reduceIte]
            · simp only [eq_false hc, eq_false (mt hcond_iff.mp hc), ↓reduceIte]
          by_cases hc : cond
          · simp only [loCount', sSum', hloSet_eq, eq_true hc, ↓reduceIte]
            exact ⟨by rw [Finset.card_insert_of_notMem ht_notmem, hlo],
              by rw [Finset.sum_insert ht_notmem, hsSum, hr, subsolverIterX_def, add_comm]⟩
          · simp only [loCount', sSum', hloSet_eq, eq_false hc, ↓reduceIte]; exact ⟨hlo, hsSum⟩
        obtain ⟨hlo', hsSum'⟩ := hstate
        by_cases hcase2 : 0 < loCount' ∧ lpNormVec (2 * p) ((loCount' : ℝ)⁻¹ • sSum') ≤ (1 + ε) * M
        · have hcase2' := hcase2; dsimp only [loCount', sSum', cond] at hcase2'
          simp only [eq_true hcase2', ↓reduceIte]
          refine ⟨by omega, fun x hx ↦ ?_, (fun _ h ↦ by cases h), (fun h ↦ by cases h)⟩
          cases hx; refine ⟨?_, hcase2.2⟩
          have hlo_pos : (loCount' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcase2.1.ne'
          change A *ᵥ ((loCount' : ℝ)⁻¹ • sSum') = b
          rw [hsSum', Matrix.mulVec_smul, show A *ᵥ ∑ j ∈ subsolverLoSet A b p ε M (t + 1),
              subsolverIterX A b p ε M j = ∑ j ∈ subsolverLoSet A b p ε M (t + 1),
              A *ᵥ subsolverIterX A b p ε M j from map_sum (Matrix.mulVecLin A) _ _,
            Finset.sum_congr rfl (fun j _ ↦ by
              rw [subsolverIterX_def]
              exact mulVec_energyMinimizer (subsolverIterR_pos hn hp hε.le hM j) hb :
              ∀ j ∈ subsolverLoSet A b p ε M (t + 1), A *ᵥ subsolverIterX A b p ε M j = b),
            Finset.sum_const, ← hlo', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ hlo_pos, one_smul]
        · have hcase2' := hcase2; dsimp only [loCount', sSum', cond] at hcase2'
          simp only [eq_false hcase2', ↓reduceIte]
          have hfail' : (subsolverLoSet A b p ε M (t + 1)).Nonempty → (1 + ε) * M <
              lpNormVec (2 * p) (((subsolverLoSet A b p ε M (t + 1)).card : ℝ)⁻¹ •
                ∑ j ∈ subsolverLoSet A b p ε M (t + 1), subsolverIterX A b p ε M j) := by
            intro hne'; rw [← hlo', ← hsSum']; by_contra hle
            exact hcase2 ⟨hlo' ▸ hne'.card_pos, not_lt.mp hle⟩
          have hih := ih (t + 1) loCount' (solves₀ + 1)
            (subsolverNextR r (energyMinimizer A b r) q ε M) sSum'
            (by rw [hr, subsolverIterR_succ, subsolverIterX_def]) hlo' hsSum' hne1' hfail'
          dsimp only [loCount', sSum', cond] at hih
          rw [show (t + 1) + k = t + (k + 1) by omega] at hih
          exact ⟨hih.1.trans (by omega), hih.2.1, hih.2.2.1, hih.2.2.2⟩

private lemma hiSet_card_le_bound {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2)
    (hM : 0 < M) {Tmax : ℕ}
    (hnorm_le : lpNormVec (p / (p - 1)) (subsolverIterR A b p ε M Tmax) ≤ 1 / ε) :
    let q := p / (p - 1)
    ((subsolverHiSet A b p ε M Tmax).card : ℝ) ≤
      6 * ((1 / ε) ^ ((q + 3) / 2) +
        (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
        Real.log ((n : ℝ) / ε ^ q) := by
  intro q; have hq_gt1 : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq : 0 < q := by linarith
  have hε1 : ε < 1 := eps_lt_one_of_le_phi hε_hi
  have hS_gt1 : 1 < subsolverThresh n q ε := one_lt_subsolverThresh hn hq_gt1 hε hε1
  have hlog_gt := one_third_lt_log_n_div_eps_pow hn hq_gt1 hε hε_hi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1ε_gt1 : 1 < 1 / ε := (one_lt_div hε).mpr hε1
  let S := subsolverThresh n q ε
  have hSpow : S ^ q = (n : ℝ) ^ (2 * q / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 - q) / (2 * q + 1)) := by
    dsimp [S]; rw [subsolverThresh_def, Real.mul_rpow (Real.rpow_nonneg hn_pos.le _)
      (Real.rpow_nonneg (one_div_pos.mpr hε).le _), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul (one_div_pos.mpr hε).le]; congr 2 <;> ring
  by_cases hSq2 : 2 ≤ S ^ q
  · have hpre := (subsolver_bound_t_hi hn hp hε hM hS_gt1 (T := Tmax + 1)
      (fun _ ↦ by simpa only [Nat.add_sub_cancel] using hnorm_le)).1
    rw [Nat.add_sub_cancel] at hpre
    have hinv : 1 / (S ^ q - 1) ≤ 2 / S ^ q := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have hne : 2 * q + 1 ≠ 0 := by linarith
    have hstep2 : (n : ℝ) / (S ^ q * ε ^ q) =
        (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) := by
      have hn_eq : (n : ℝ) / (n : ℝ) ^ (2 * q / (2 * q + 1)) = (n : ℝ) ^ (1 / (2 * q + 1)) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn_pos]; congr 1
        field_simp [hne]; ring
      have hε_eq : (1 / ε) ^ q / (1 / ε) ^ ((q ^ 2 - q) / (2 * q + 1)) =
          (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) := by
        rw [← Real.rpow_sub (one_div_pos.mpr hε)]; congr 1; field_simp [hne]; ring
      rw [hSpow, show ε ^ q = ((1 / ε) ^ q)⁻¹ by rw [one_div, Real.inv_rpow hε.le, inv_inv],
        ← hn_eq, ← hε_eq]
      field_simp [(Real.rpow_pos_of_pos hn_pos _).ne',
        (Real.rpow_pos_of_pos (one_div_pos.mpr hε) _).ne']
    have hstep1 : (n : ℝ) / ((S ^ q - 1) * ε ^ q) ≤
        2 * ((n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) := by
      rw [← hstep2, show (n : ℝ) / ((S ^ q - 1) * ε ^ q) = ((n : ℝ) / ε ^ q) * (1 / (S ^ q - 1)) by
        field_simp [(Real.rpow_pos_of_pos hε q).ne', (show S ^ q - 1 ≠ 0 by linarith)],
        show 2 * ((n : ℝ) / (S ^ q * ε ^ q)) = ((n : ℝ) / ε ^ q) * (2 / S ^ q) by
        field_simp [(Real.rpow_pos_of_pos hε q).ne', (show S ^ q ≠ 0 by positivity)]]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have hY : 0 ≤ (1 / ε) ^ ((q + 3) / 2) := by positivity
    have hlog1 : 1 ≤ 3 * Real.log ((n : ℝ) / ε ^ q) := by linarith
    calc ((subsolverHiSet A b p ε M Tmax).card : ℝ) ≤ (n : ℝ) / ((S ^ q - 1) * ε ^ q) := hpre
      _ ≤ 2 * ((1 / ε) ^ ((q + 3) / 2) + (n : ℝ) ^ (1 / (2 * q + 1)) *
            (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) := by linarith
      _ ≤ 2 * ((1 / ε) ^ ((q + 3) / 2) + (n : ℝ) ^ (1 / (2 * q + 1)) *
            (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) * (3 * Real.log ((n : ℝ) / ε ^ q)) :=
          le_mul_of_one_le_right (by positivity) hlog1
      _ = _ := by ring
  · have hSq_lt2 : S ^ q < 2 := not_le.mp hSq2
    have hn_le2 : n ≤ 2 := by
      have hge1 : 1 ≤ (1 / ε) ^ ((q ^ 2 - q) / (2 * q + 1)) :=
        Real.one_le_rpow h1ε_gt1.le (div_nonneg (by nlinarith) (by linarith))
      have hn2q : (n : ℝ) ^ (2 * q / (2 * q + 1)) < 2 := by
        have := le_mul_of_one_le_right (Real.rpow_nonneg hn_pos.le (2 * q / (2 * q + 1))) hge1
        linarith [hSpow ▸ hSq_lt2]
      have hn23 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (2 * q / (2 * q + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith)
      have hn2_lt : (n : ℝ) ^ 2 < 8 := by
        have h3 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 :=
          pow_lt_pow_left₀ (hn23.trans_lt hn2q) (Real.rpow_nonneg hn_pos.le _) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
        linarith
      by_contra hnot
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (not_le.mp hnot)
      nlinarith
    let H : Fin n → Finset ℕ := fun i ↦
      (subsolverHiSet A b p ε M Tmax).filter fun t ↦ S < subsolverIterAlpha A b p ε M t i
    have hH_le : ∀ i : Fin n, ((H i).card : ℝ) ≤ (2 / ε) * Real.log ((n : ℝ) / ε ^ q) := fun i ↦ by
      have hprod1 : (1 + ε) ^ (H i).card ≤ ∏ t ∈ H i, subsolverIterAlpha A b p ε M t i ^ q := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun t ht ↦
          alpha_rpow_q_ge_one_add_eps hp hε hM (lt_trans hS_gt1 (Finset.mem_filter.mp ht).2)
      have hle_div := hprod1.trans (iter_prod_rpow_q_le (s := H i) hn hp hε hM hnorm_le i
        fun t ht ↦ (mem_subsolverHiSet.mp (Finset.mem_filter.mp ht).1).1)
      have hlog := Real.log_le_log (pow_pos (by linarith) _) hle_div; rw [Real.log_pow] at hlog
      have h1 := (mul_le_mul_of_nonneg_left (log_one_add_eps_ge_half hε.le hε1.le)
        (Nat.cast_nonneg (H i).card)).trans hlog
      exact ((le_div_iff₀ (by positivity)).mpr h1).trans_eq (by ring)
    have hsub_u : subsolverHiSet A b p ε M Tmax ⊆ Finset.univ.biUnion H := fun t ht ↦ by
      obtain ⟨_, i, hi⟩ := mem_subsolverHiSet.mp ht
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨ht, hi⟩⟩
    have hcard_u : ((subsolverHiSet A b p ε M Tmax).card : ℝ) ≤
        (n : ℝ) * ((2 / ε) * Real.log ((n : ℝ) / ε ^ q)) :=
      ((by exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le :
          _ ≤ ∑ i : Fin n, ((H i).card : ℝ)).trans
        (Finset.sum_le_sum fun i _ ↦ hH_le i)).trans_eq (by simp)
    have h1ε_pow : 1 / ε ≤ (1 / ε) ^ ((q + 3) / 2) := by
      nth_rw 1 [← Real.rpow_one (1 / ε)]
      exact Real.rpow_le_rpow_of_exponent_le h1ε_gt1.le (by linarith)
    have hX : 0 ≤ (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) := by
      positivity
    have hL : 0 ≤ Real.log ((n : ℝ) / ε ^ q) := by linarith
    calc ((subsolverHiSet A b p ε M Tmax).card : ℝ)
        ≤ 2 * ((2 / ε) * Real.log ((n : ℝ) / ε ^ q)) :=
          hcard_u.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn_le2) (by positivity))
      _ = (4 * (1 / ε)) * Real.log ((n : ℝ) / ε ^ q) := by ring
      _ ≤ (6 * ((1 / ε) ^ ((q + 3) / 2) + (n : ℝ) ^ (1 / (2 * q + 1)) *
            (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)))) * Real.log ((n : ℝ) / ε ^ q) :=
          mul_le_mul_of_nonneg_right (by linarith) hL
      _ = _ := by ring

private lemma loSet_card_le_bound {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2)
    (hM : 0 < M) {Tmax : ℕ}
    (hnorm_le : lpNormVec (p / (p - 1)) (subsolverIterR A b p ε M Tmax) ≤ 1 / ε)
    (hfail : (subsolverLoSet A b p ε M Tmax).Nonempty → (1 + ε) * M < lpNormVec (2 * p)
      (((subsolverLoSet A b p ε M Tmax).card : ℝ)⁻¹ •
        ∑ k ∈ subsolverLoSet A b p ε M Tmax, subsolverIterX A b p ε M k)) :
    let q := p / (p - 1)
    ((subsolverLoSet A b p ε M Tmax).card : ℝ) ≤
      40 * ((1 / ε) ^ ((q + 3) / 2) +
        (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) *
        Real.log ((n : ℝ) / ε ^ q) := by
  intro q; have hq_gt1 : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hq : 0 < q := by linarith
  have hε1 : ε < 1 := eps_lt_one_of_le_phi hε_hi
  let S := subsolverThresh n q ε
  have hS_gt1 : 1 < S := one_lt_subsolverThresh hn hq_gt1 hε hε1
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  have hlog_pos : 0 < Real.log ((n : ℝ) / ε ^ q) := by
    linarith [one_third_lt_log_n_div_eps_pow hn hq_gt1 hε hε_hi]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases Finset.eq_empty_or_nonempty (subsolverLoSet A b p ε M Tmax) with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hlo_raw := subsolver_bound_t_lo hn hp hε hε1 hM hnorm_le
      (fun t ht ↦ (mem_subsolverLoSet.mp ht).1) (fun t ht ↦ (mem_subsolverLoSet.mp ht).2) hfail
    have hSq_ge : 1 + ε ≤ S ^ q := by
      obtain ⟨i, hi_cert⟩ := subsolver_t_lo_cert hn hp hε hM hnorm_le
        (fun t ht ↦ (mem_subsolverLoSet.mp ht).1) hne (hfail hne)
      have hpos : 0 < ((subsolverLoSet A b p ε M Tmax).card : ℝ) * ε ^ ((q + 1) / 2) / 2 :=
        div_pos (mul_pos (Nat.cast_pos.mpr hne.card_pos) (Real.rpow_pos_of_pos hε _)) two_pos
      have hs_ne : ((subsolverLoSet A b p ε M Tmax).filter
          fun t ↦ 1 < subsolverIterAlpha A b p ε M t i).Nonempty := by
        by_contra hemp'; rw [Finset.not_nonempty_iff_eq_empty] at hemp'
        change _ ≤ ∑ t ∈ _, _ at hi_cert; rw [hemp', Finset.sum_empty] at hi_cert; linarith
      obtain ⟨t₀, ht₀⟩ := hs_ne; rw [Finset.mem_filter] at ht₀
      exact (alpha_rpow_q_ge_one_add_eps hp hε hM ht₀.2).trans (Real.rpow_le_rpow (by linarith)
        ((mem_subsolverLoSet.mp ht₀.1).2 i) hq.le)
    have hS_half_eq : S ^ (1 / 2 : ℝ) * (1 / ε) ^ ((q + 1) / 2) =
        (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) := by
      have hne' : 2 * q + 1 ≠ 0 := by linarith
      dsimp [S]; rw [subsolverThresh_def, Real.mul_rpow (Real.rpow_nonneg hn_pos.le _)
        (Real.rpow_nonneg (one_div_pos.mpr hε).le _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul (one_div_pos.mpr hε).le, mul_assoc, ← Real.rpow_add (one_div_pos.mpr hε)]
      congr 2; · ring
      · field_simp [hne']; ring
    have hexp1 : 1 / ε * (1 / ε) ^ ((q + 1) / 2) = (1 / ε) ^ ((q + 3) / 2) := by
      nth_rw 1 [← Real.rpow_one (1 / ε)]; rw [← Real.rpow_add (one_div_pos.mpr hε)]; congr 1; ring
    have hterm_le : S ^ (1 / 2 : ℝ) / (q * Real.log S) * (1 / ε) ^ ((q + 1) / 2) ≤
        4 * (1 / ε) ^ ((q + 3) / 2) +
          (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) := by
      have hlogS_pos : 0 < Real.log S := Real.log_pos hS_gt1
      by_cases hlog1 : 1 ≤ q * Real.log S
      · have h2 := (mul_le_mul_of_nonneg_right (div_le_self (Real.rpow_nonneg hS_pos.le _) hlog1)
          (Real.rpow_nonneg (one_div_pos.mpr hε).le ((q + 1) / 2))).trans_eq hS_half_eq
        linarith [show 0 ≤ 4 * (1 / ε) ^ ((q + 3) / 2) by positivity]
      · have hqlog_ge : ε / 2 ≤ q * Real.log S := by
          have h :=
            (log_one_add_eps_ge_half hε.le hε1.le).trans (Real.log_le_log (by linarith) hSq_ge)
          rwa [Real.log_rpow hS_pos] at h
        have hS_lt_exp1 : S < Real.exp 1 := (Real.log_lt_iff_lt_exp hS_pos).mp
          (by have : q * Real.log S < 1 := not_le.mp hlog1; nlinarith)
        have hS_half : S ^ (1 / 2 : ℝ) ≤ 2 := by
          have h4 := Real.rpow_le_rpow hS_pos.le (hS_lt_exp1.trans
            (exp_one_lt_three.trans (by norm_num : (3 : ℝ) < 4))).le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow] at h4
        have hdiv_le : S ^ (1 / 2 : ℝ) / (q * Real.log S) ≤ 4 / ε :=
          (div_le_div₀ (by positivity) hS_half (by positivity) hqlog_ge).trans_eq (by ring)
        have hmul := mul_le_mul_of_nonneg_right hdiv_le
          (Real.rpow_nonneg (one_div_pos.mpr hε).le ((q + 1) / 2))
        rw [show (4 : ℝ) / ε * (1 / ε) ^ ((q + 1) / 2) =
            4 * (1 / ε * (1 / ε) ^ ((q + 1) / 2)) by ring, hexp1] at hmul
        linarith [show 0 ≤ (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))
          by positivity]
    have hY : 0 ≤ (1 / ε) ^ ((q + 3) / 2) := by positivity
    have hX : 0 ≤ (n : ℝ) ^ (1 / (2 * q + 1)) * (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1)) := by
      positivity
    calc ((subsolverLoSet A b p ε M Tmax).card : ℝ)
        ≤ 8 * ((1 / ε) ^ ((q + 3) / 2) +
            S ^ (1 / 2 : ℝ) / (q * Real.log S) * (1 / ε) ^ ((q + 1) / 2)) *
            Real.log ((n : ℝ) / ε ^ q) := hlo_raw.trans_eq (by rw [← hexp1]; ring)
      _ ≤ 8 * (5 * (1 / ε) ^ ((q + 3) / 2) + (n : ℝ) ^ (1 / (2 * q + 1)) *
            (1 / ε) ^ ((q ^ 2 + 2 * q) / (2 * q + 1))) * Real.log ((n : ℝ) / ε ^ q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
            hlog_pos.le
      _ ≤ _ := by nlinarith

/-- Final convergence and correctness guarantee for Algorithm 2 (Lemma D.6,
`omitted-proofs.tex:222-226`). -/
theorem subsolver_guarantee {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2)
    (hM : 0 < M) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    let q := p / (p - 1); let Tmax := subsolverMaxSteps n q ε
    let out := runSubsolver A b p ε M Tmax
    subsolverSolveCount A b p ε M Tmax ≤ Tmax ∧ (out = SubsolverOutcome.incomplete → False) ∧
      (∀ x, out = SubsolverOutcome.primal x → A *ᵥ x = b ∧ lpNormVec (2 * p) x ≤ (1 + ε) * M) ∧
      (∀ r, out = SubsolverOutcome.dual r →
        (∀ i, 0 < r i) ∧ lpNormVec q r = 1 ∧ M ^ 2 / (1 + ε) ^ 2 ≤ energy A b r) := by
  intro q Tmax out
  have hspec := runSubsolverLoop_spec hn hp hε hε_hi hM hb Tmax 0 0 0 (subsolverInit n q) 0
    (subsolverIterR_zero A b p ε M).symm (by simp [subsolverLoSet_def])
    (by simp [subsolverLoSet_def]) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    (fun h ↦ by simp [subsolverLoSet_def] at h)
  rw [zero_add] at hspec; dsimp only [out]; rw [runSubsolver_def, subsolverSolveCount_def]
  refine ⟨hspec.1, ?_, hspec.2.1, hspec.2.2.1⟩
  intro hinc; obtain ⟨hnorm_le, hfail⟩ := hspec.2.2.2 hinc
  have hhi_le := hiSet_card_le_bound hn hp hε hε_hi hM hnorm_le
  have hlo_le := loSet_card_le_bound hn hp hε hε_hi hM hnorm_le hfail
  have hpart : Tmax = (subsolverHiSet A b p ε M Tmax).card +
      (subsolverLoSet A b p ε M Tmax).card := by
    have heq : Finset.range Tmax =
        subsolverHiSet A b p ε M Tmax ∪ subsolverLoSet A b p ε M Tmax := by
      ext t; simp only [Finset.mem_union, mem_subsolverHiSet, mem_subsolverLoSet, Finset.mem_range]
      exact ⟨fun ht ↦ if h : ∀ i, subsolverIterAlpha A b p ε M t i ≤ subsolverThresh n q ε
          then Or.inr ⟨ht, h⟩ else Or.inl ⟨ht, (not_forall.mp h).imp fun _ hi ↦ not_le.mp hi⟩,
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (subsolverHiSet A b p ε M Tmax) (subsolverLoSet A b p ε M Tmax) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨_, i, hi⟩ := mem_subsolverHiSet.mp ht1; linarith [(mem_subsolverLoSet.mp ht2).2 i]
    conv_lhs => rw [← Finset.card_range Tmax, heq, Finset.card_union_of_disjoint hdisj]
  have hTmax_le : (Tmax : ℝ) ≤ subsolverBound n q ε := by
    have h1 : (Tmax : ℝ) = ((subsolverHiSet A b p ε M Tmax).card : ℝ) +
        ((subsolverLoSet A b p ε M Tmax).card : ℝ) := by exact_mod_cast hpart
    rw [subsolverBound_def]; linarith
  have hTmax_gt : subsolverBound n q ε < (Tmax : ℝ) := by
    dsimp [Tmax]; rw [subsolverMaxSteps_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (subsolverBound n q ε)]
  linarith

end FinalTime

end Papers.arxiv_2510_01729
