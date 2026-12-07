module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Lion, Liang Zhang, Bingcong Li, Niao
   He, "PoLAR: Polar-Decomposed Low-Rank Adapter Representation", arXiv:2506.03133 (v1),
   https://arxiv.org/abs/2506.03133v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03133.Defs
public import Papers.arxiv_2506_03133.GaussianStiefel
public import Papers.arxiv_2506_03133.AsymmetricDynamics

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Global Last-Iterate Convergence of Asymmetric PoLAR RGD (`thm.convergence`)

Appendix B.3 (`lemma.phi-converge`, `lemma.psi-converge`), Appendix B.4 (`lemma.required-acc`),
and Theorem 1 (`thm.convergence`) of Lion–Zhang–Li–He (`arXiv:2506.03133v1`), inside
`namespace Papers.arxiv_2506_03133`, under standard Lean axioms.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.Frobenius
namespace Papers.arxiv_2506_03133

/-! ### 1. Private Spectral Helpers and Three-Phase Trace Engine -/
section ThreePhaseEngine

private lemma trace_eq_sum_eigenvalues₀ {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) : H.trace = ∑ i, hH.eigenvalues₀ i := by
  rw [hH.trace_eq_sum_eigenvalues]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)) hH.eigenvalues).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ hH.eigenvalues_apply_equivOfCardEq i)

private lemma eigenvalues₀_le_one_of_one_sub_psd {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) (h1 : (1 - H).PosSemidef) (i : Fin (Fintype.card (Fin r))) :
    hH.eigenvalues₀ i ≤ 1 := by
  have he := eigenvalues₀_one_sub hH i.rev; rw [Fin.rev_rev] at he
  linarith [h1.eigenvalues₀_nonneg i.rev]

private lemma singularValue_zero_le_one_of_psd {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ}
    (hB0 : B.PosSemidef) (hB1 : (1 - B).PosSemidef) : B.singularValue 0 ≤ 1 := by
  by_cases hr : r = 0
  · subst hr; rw [Subsingleton.elim B 0, singularValue_zero]; norm_num
  · let _ : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
    rw [singularValue_zero_eq_spectralNorm]
    refine (spectralNorm_le_iff zero_le_one).mpr fun v ↦ ?_; rw [one_mul]
    exact (hB0.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (eigenvalues₀_le_one_of_one_sub_psd _ hB1 _))

private lemma trace_one_sub_mul_eq_sum {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) :
    ((1 - H) * H).trace = ∑ i, (1 - hH.eigenvalues₀ i) * hH.eigenvalues₀ i := by
  let UQ := hH.eigenvectorUnitary; let Q : Matrix (Fin r) (Fin r) ℝ := UQ
  have hQQ : Q * Qᵀ = 1 := by simpa only [Q, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self UQ
  have hQtQ : Qᵀ * Q = 1 := by simpa only [Q, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self UQ
  have hHe : H = Q * diagonal hH.eigenvalues * Qᵀ := by simpa only [Q,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] using hH.spectral_theorem
  have h1H : (1 : Matrix (Fin r) (Fin r) ℝ) - H =
      Q * diagonal (fun i ↦ 1 - hH.eigenvalues i) * Qᵀ := by
    rw [← diagonal_sub (fun _ ↦ 1) hH.eigenvalues, diagonal_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, hQQ, ← hHe]
  rw [h1H]; nth_rw 2 [hHe]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal, ← Matrix.mul_assoc Q, trace_mul_comm (Q * _) Qᵀ,
    ← Matrix.mul_assoc Qᵀ Q _, hQtQ, Matrix.one_mul, trace_diagonal]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)) _).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ by simp only [hH.eigenvalues_apply_equivOfCardEq])

private lemma singularValue_zero_one_sub_le_trace {r : ℕ} (hr : 1 ≤ r)
    {H : Matrix (Fin r) (Fin r) ℝ} (h1 : (1 - H).PosSemidef) :
    (1 - H).singularValue 0 ≤ (1 - H).trace := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩; rw [singularValue_zero_eq_spectralNorm]
  refine ((spectralNorm_le_iff (h1.eigenvalues₀_nonneg _)).mpr fun x ↦
    h1.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x).trans ?_
  rw [trace_eq_sum_eigenvalues₀ h1.isHermitian]
  exact Finset.single_le_sum (fun j _ ↦ h1.eigenvalues₀_nonneg j) (Finset.mem_univ _)

private lemma trace_one_sub_mul_phase1 {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (h0 : H.PosSemidef) (hle : H.trace ≤ 1 / 2) :
    (1 / 2 : ℝ) * H.trace ≤ ((1 - H) * H).trace := by
  have hH := h0.isHermitian
  rw [trace_eq_sum_eigenvalues₀ hH, trace_one_sub_mul_eq_sum hH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hs := Finset.single_le_sum (fun j _ ↦ h0.eigenvalues₀_nonneg j) (Finset.mem_univ i)
  have hi : hH.eigenvalues₀ i ≤ 1 / 2 := by linarith [trace_eq_sum_eigenvalues₀ hH]
  nlinarith [h0.eigenvalues₀_nonneg i]

private lemma trace_one_sub_mul_phase2 {rA m : ℕ} (hrA : 2 ≤ rA) (h2rA : 2 * rA ≤ m)
    {H : Matrix (Fin rA) (Fin rA) ℝ} (h0 : H.PosSemidef) (h1 : (1 - H).PosSemidef)
    (hlt : H.trace < (rA : ℝ) - 1 / 2) {a : ℝ} (ha0 : 0 ≤ a)
    (hmin : a ≤ h0.isHermitian.eigenvalues₀
      (Fin.cast (Fintype.card_fin rA).symm ⟨rA - 1, by omega⟩)) :
    min (1 / (m : ℝ)) (5184 * a) / 10368 ≤ ((1 - H) * H).trace := by
  set ρ := min (1 / (m : ℝ)) (5184 * a); have hH := h0.isHermitian
  let k0 : Fin (Fintype.card (Fin rA)) := Fin.cast (Fintype.card_fin rA).symm ⟨rA - 1, by omega⟩
  have hrA_pos : (0 : ℝ) < rA := Nat.cast_pos.mpr (by omega)
  have hlam_sum : (rA : ℝ) * hH.eigenvalues₀ k0 ≤ H.trace := by
    rw [trace_eq_sum_eigenvalues₀ hH]
    exact (by simp [Finset.sum_const, Fintype.card_fin] : (rA : ℝ) * hH.eigenvalues₀ k0 =
      ∑ _j, hH.eigenvalues₀ k0).trans_le (Finset.sum_le_sum fun j _ ↦
        hH.eigenvalues₀_antitone <| by
          have hj : (j : ℕ) < rA := by simpa only [Fintype.card_fin] using j.isLt
          change (j : ℕ) ≤ (k0 : ℕ); simp only [k0, Fin.val_cast]; omega)
  have hlam_ub : hH.eigenvalues₀ k0 ≤ 1 - 1 / (m : ℝ) := by
    have hdiv := (lt_div_iff₀' hrA_pos).mpr (hlam_sum.trans_lt hlt)
    rw [show ((rA : ℝ) - 1 / 2) / rA = 1 - 1 / (2 * (rA : ℝ)) by field_simp] at hdiv
    exact hdiv.le.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast h2rA : 2 * (rA : ℝ) ≤ m)) 1)
  have hquad : ρ / 10368 ≤ (1 - hH.eigenvalues₀ k0) * hH.eigenvalues₀ k0 := by
    have hρm := min_le_left (1 / (m : ℝ)) (5184 * a)
    have hρa := min_le_right (1 / (m : ℝ)) (5184 * a)
    by_cases hhalf : hH.eigenvalues₀ k0 ≤ 1 / 2
    · nlinarith only [hmin, hhalf, hρa, ha0]
    · nlinarith only [hlam_ub, hhalf, hρm, (by positivity : 0 ≤ 1 / (m : ℝ))]
  refine hquad.trans ?_; rw [trace_one_sub_mul_eq_sum hH]
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (sub_nonneg.mpr
    (eigenvalues₀_le_one_of_one_sub_psd hH h1 j)) (h0.eigenvalues₀_nonneg j)) (Finset.mem_univ k0)

private lemma trace_one_sub_mul_phase3 {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (h0 : H.PosSemidef) (h1 : (1 - H).PosSemidef) (hle : (1 - H).trace ≤ 1 / 2) :
    (1 / 2 : ℝ) * (1 - H).trace ≤ ((1 - H) * H).trace := by
  have hH := h0.isHermitian
  have hsum : (1 - H).trace = ∑ i, (1 - hH.eigenvalues₀ i) := by
    rw [trace_eq_sum_eigenvalues₀ ((Matrix.isHermitian_one (n := Fin r) (α := ℝ)).sub hH)]
    refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have he := eigenvalues₀_one_sub hH i.rev; rwa [Fin.rev_rev] at he
  rw [hsum, trace_one_sub_mul_eq_sum hH, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1i : 0 ≤ 1 - hH.eigenvalues₀ i := sub_nonneg.mpr (eigenvalues₀_le_one_of_one_sub_psd _ h1 i)
  have hs := Finset.single_le_sum (fun j _ ↦
    sub_nonneg.mpr (eigenvalues₀_le_one_of_one_sub_psd hH h1 j)) (Finset.mem_univ i)
  nlinarith [hsum]

private lemma exp_half_le_one_add {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Real.exp (δ / 2) ≤ 1 + δ := by
  have hpos : 0 < 1 - δ / 2 := by linarith
  have hexp : Real.exp (δ / 2) ≤ (1 - δ / 2)⁻¹ := by
    rw [← inv_inv (Real.exp (δ / 2)), ← Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (-(δ / 2))])
  refine hexp.trans ?_; rw [inv_le_comm₀ hpos (by linarith : 0 < 1 + δ), inv_eq_one_div,
    div_le_iff₀ (by linarith : 0 < 1 + δ)]; nlinarith

private lemma log_div_le_bound {m r rA : ℕ} (hm : 2 ≤ m) (hr : 0 < r) (hrm : r ≤ m) (hrA : 1 ≤ rA)
    (d : ℝ) (hd : 1 ≤ d) : Real.log (2592 * (m : ℝ) * r / d ^ 2) ≤
      8 * ((rA : ℝ) / min (1 / (m : ℝ)) (d ^ 2 / ((m : ℝ) * r))) := by
  set ρ := min (1 / (m : ℝ)) (d ^ 2 / ((m : ℝ) * r))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have harg : 2592 * (m : ℝ) * r / d ^ 2 ≤ (2 : ℝ) ^ 12 * (m : ℝ) ^ 2 :=
    (div_le_self (by positivity) (one_le_pow₀ hd)).trans
      (by have : (r : ℝ) ≤ m := Nat.cast_le.mpr hrm; nlinarith only [this, hm_pos])
  have hlog_le : Real.log (2592 * (m : ℝ) * r / d ^ 2) ≤ 12 + 2 * (m : ℝ) := by
    refine (Real.log_le_log (by positivity) harg).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hm_le : (m : ℝ) ≤ (rA : ℝ) / ρ := (le_div_iff₀ hρ_pos).mpr <|
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hm_pos.le).trans_eq
      (mul_one_div_cancel hm_pos.ne') |>.trans (Nat.one_le_cast.mpr hrA)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact hlog_le.trans <| (by linarith only [hm2] : 12 + 2 * (m : ℝ) ≤ 8 * m).trans
    (mul_le_mul_of_nonneg_left hm_le (by norm_num))

private lemma abstract_three_phase_seq {rA : ℕ} (hrA : 1 ≤ rA) {a δ Δ ε : ℝ} (ha0 : 0 < a)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hΔ0 : 0 < Δ) (hε0 : 0 < ε) (x y : ℕ → ℝ)
    (hy_eq : ∀ t, y t = (rA : ℝ) - x t) (hx_nn : ∀ t, 0 ≤ x t) (hy_nn : ∀ t, 0 ≤ y t)
    (hx_init : a ≤ x 0) (hp1 : ∀ t, x t ≤ 1 / 2 → (1 + δ) * x t ≤ x (t + 1))
    (hp2 : ∀ t, 2 ≤ rA → 1 / 2 < x t → x t < (rA : ℝ) - 1 / 2 → x t + Δ ≤ x (t + 1))
    (hp3 : ∀ t, y t ≤ 1 / 2 → y (t + 1) ≤ (1 - δ) * y t) {T : ℕ}
    (hT : Nat.floor ((2 / δ) * Real.log (1 / (2 * a))) + 1 +
      (if rA = 1 then 0 else Nat.floor ((rA : ℝ) / Δ) + 1) +
      Nat.ceil ((1 / δ) * Real.log (1 / ε)) ≤ T) : y T ≤ ε / 2 := by
  have hx_mono : ∀ t, x t ≤ x (t + 1) := fun t ↦ by
    by_cases h1 : x t ≤ 1 / 2
    · linarith [hp1 t h1, mul_nonneg hδ0.le (hx_nn t)]
    · by_cases h2 : x t < (rA : ℝ) - 1 / 2
      · have hrA2 : 2 ≤ rA := by
          by_contra hr1
          have hrA1 : (rA : ℝ) = 1 := by exact_mod_cast (by omega : rA = 1)
          linarith only [h1, h2, hrA1]
        linarith [hp2 t hrA2 (lt_of_not_ge h1) h2]
      · linarith [hp3 t (by linarith [hy_eq t]), mul_nonneg hδ0.le (hy_nn t),
          hy_eq t, hy_eq (t + 1)]
  have hy_anti : Antitone y :=
    antitone_nat_of_succ_le fun t ↦ by linarith [hx_mono t, hy_eq t, hy_eq (t + 1)]
  let T1 := Nat.floor ((2 / δ) * Real.log (1 / (2 * a))) + 1
  let T2 := if rA = 1 then 0 else Nat.floor ((rA : ℝ) / Δ) + 1
  let T3 := Nat.ceil ((1 / δ) * Real.log (1 / ε))
  have hx_T1 : 1 / 2 < x T1 := by
    by_contra hle; have hle' : x T1 ≤ 1 / 2 := le_of_not_gt hle
    have hpow : ∀ k ≤ T1, a * (1 + δ) ^ k ≤ x k := fun k hk ↦ by
      induction k with
      | zero => simpa using hx_init
      | succ k ih =>
        have hs := hp1 k ((monotone_nat_of_le_succ hx_mono (Nat.le_of_succ_le hk)).trans hle')
        have hm := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by linarith : 0 ≤ 1 + δ)
        linarith [(by ring : a * (1 + δ) ^ (k + 1) = (1 + δ) * (a * (1 + δ) ^ k))]
    have hexp_le : Real.exp ((T1 : ℝ) * (δ / 2)) ≤ 1 / (2 * a) :=
      (Real.exp_nat_mul _ _).symm ▸ (pow_le_pow_left₀ (Real.exp_pos _).le
        (exp_half_le_one_add hδ0.le (by linarith)) T1).trans
        (((le_div_iff₀' ha0).mpr ((hpow T1 le_rfl).trans hle')).trans_eq (by ring))
    have hT1_lt : (T1 : ℝ) ≤ (2 / δ) * Real.log (1 / (2 * a)) :=
      (mul_le_mul_iff_left₀ (by positivity : 0 < δ / 2)).mp (((Real.le_log_iff_exp_le
        (by positivity)).mpr hexp_le).trans_eq (by field_simp [hδ0.ne']))
    have hlt := Nat.lt_floor_add_one ((2 / δ) * Real.log (1 / (2 * a)))
    simp only [T1, Nat.cast_add, Nat.cast_one] at hT1_lt; linarith
  have hy_T12 : y (T1 + T2) ≤ 1 / 2 := by
    by_cases hrA1 : rA = 1
    · simp only [T2, hrA1, ↓reduceIte, add_zero]
      have : (rA : ℝ) = 1 := Nat.cast_eq_one.mpr hrA1; linarith [hy_eq T1]
    · have hrA2 : 2 ≤ rA := by omega
      by_contra hgt; have hlt' : x (T1 + T2) < (rA : ℝ) - 1 / 2 := by linarith [hy_eq (T1 + T2)]
      have hlin : ∀ k ≤ T2, x T1 + (k : ℝ) * Δ ≤ x (T1 + k) := fun k hk ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have h2 := hp2 (T1 + k) hrA2 (hx_T1.trans_le (monotone_nat_of_le_succ hx_mono
            (Nat.le_add_right T1 k))) ((monotone_nat_of_le_succ hx_mono
            (Nat.add_le_add_left (Nat.le_of_succ_le hk) T1)).trans_lt hlt')
          have ih' := ih (Nat.le_of_succ_le hk); rw [← add_assoc]; push_cast; linarith
      have hT2_le : (T2 : ℝ) < (rA : ℝ) / Δ :=
        (lt_div_iff₀ hΔ0).mpr (by linarith [hlin T2 le_rfl])
      have hlt := Nat.lt_floor_add_one ((rA : ℝ) / Δ)
      simp only [T2, hrA1, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hT2_le; linarith
  have hy_T3 : y (T1 + T2 + T3) ≤ ε / 2 := by
    have hpow : ∀ k : ℕ, y (T1 + T2 + k) ≤ (1 - δ) ^ k * y (T1 + T2) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have h3 := hp3 (T1 + T2 + k) ((hy_anti (Nat.le_add_right (T1 + T2) k)).trans hy_T12)
        have hm := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - δ); rw [← add_assoc]
        linarith [(by ring : (1 - δ) ^ (k + 1) * y (T1 + T2) =
          (1 - δ) * ((1 - δ) ^ k * y (T1 + T2)))]
    have hlog_le : -((T3 : ℝ) * δ) ≤ Real.log ε := by
      have h1 : Real.log (1 / ε) ≤ (T3 : ℝ) * δ :=
        (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ0.le).trans_eq' (by field_simp [hδ0.ne'])
      rw [one_div, Real.log_inv] at h1; linarith
    have hpow_exp : (1 - δ) ^ T3 ≤ ε := (pow_le_pow_left₀ (by linarith)
      (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)) T3).trans <|
      (by rw [← Real.exp_nat_mul]; congr 1; ring : (Real.exp (-δ)) ^ T3 =
        Real.exp (-((T3 : ℝ) * δ))).trans_le
        ((Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log hε0))
    exact ((hpow T3).trans (mul_le_mul hpow_exp hy_T12 (hy_nn _) hε0.le)).trans_eq (by ring)
  exact (hy_anti hT).trans hy_T3

private lemma three_phase_step_constants {m r rA : ℕ} (hrA : 1 ≤ rA) (hrAr : rA < r)
    (hrm : r ≤ m) {κ : ℝ} (hκ : 1 ≤ κ) :
    let d := (r : ℝ) - rA; let ρ := min (1 / (m : ℝ)) (d ^ 2 / ((m : ℝ) * r))
    let a := d ^ 2 / (5184 * (m : ℝ) * r); let α := d ^ 2 / (5184 * κ ^ 2 * m * r)
    let η := (1 / 2 ^ 28 : ℝ) * ρ * d ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let δ := (1 / 2 : ℝ) * η * α; let Δ := (η * α * ρ) / 13824
    0 < a ∧ 0 < η ∧ η ≤ 1 / 2 ∧ 0 < α ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < Δ ∧
      η ^ 2 ≤ (1 / 4 : ℝ) * η * α ∧ η ^ 2 * rA ≤ (1 / 4 : ℝ) * η * α ∧
      η ^ 2 * rA ≤ Δ ∧ min (1 / (m : ℝ)) (5184 * a) = ρ := by
  intro d ρ a α η δ Δ
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hrA_pos : (0 : ℝ) < rA := Nat.cast_pos.mpr hrA
  have hrA1 : (rA : ℝ) + 1 ≤ r := by exact_mod_cast hrAr
  have hd_ge1 : 1 ≤ d := by dsimp [d]; linarith only [hrA1]
  have hd_le_r : d ≤ r := by dsimp [d]; linarith only [hrA_pos]
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le1 : ρ ≤ 1 :=
    (min_le_left _ _).trans ((div_le_one hm_pos).mpr (Nat.one_le_cast.mpr (by omega)))
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr <| by
    have hk1 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ; have hrm_r : (r : ℝ) ≤ m := Nat.cast_le.mpr hrm
    have h1 : d ^ 2 ≤ κ ^ 2 * m * r :=
      (pow_le_pow_left₀ (zero_le_one.trans hd_ge1) hd_le_r 2).trans
        ((by ring : (r : ℝ) ^ 2 = 1 * r * r).le.trans (by gcongr))
    nlinarith only [h1]
  have hη_pos : 0 < η := by positivity
  have hη_ub : η ≤ (α * ρ) / (13824 * r) := by
    rw [show (α * ρ) / (13824 * r) =
      (1 / (5184 * 13824 : ℝ)) * ρ * d ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m) by dsimp [α]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hρ_pos.le) (sq_nonneg d)) (by positivity)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have hη_half : η ≤ 1 / 2 := hη_ub.trans
    ((by gcongr : (α * ρ) / (13824 * r) ≤ (1 / 2 * 1) / (13824 * 2)).trans (by norm_num))
  have hη_p1 : η ≤ α / 4 := hη_ub.trans
    ((by gcongr : (α * ρ) / (13824 * r) ≤ (α * 1) / (13824 * 2)).trans (by linarith))
  have hη_p3 : η ≤ α / (4 * (rA : ℝ)) := by
    have hrA_lt : (rA : ℝ) < r := Nat.cast_lt.mpr hrAr
    exact hη_ub.trans ((by gcongr : (α * ρ) / (13824 * r) ≤ (α * 1) / (13824 * rA)).trans <| by
      rw [mul_one]; exact div_le_div_of_nonneg_left hα_pos.le (by positivity) (by linarith))
  have hη_sq_p1 : η ^ 2 ≤ (1 / 4 : ℝ) * η * α := by
    rw [sq]; exact (mul_le_mul_of_nonneg_left hη_p1 hη_pos.le).trans_eq (by ring)
  have hη_sq_p3 : η ^ 2 * rA ≤ (1 / 4 : ℝ) * η * α := by
    have h1 : η * rA ≤ α / 4 := (le_div_iff₀ hrA_pos).mp
      (hη_p3.trans_eq (by ring : α / (4 * (rA : ℝ)) = (α / 4) / rA))
    rw [sq, mul_assoc]; exact (mul_le_mul_of_nonneg_left h1 hη_pos.le).trans_eq (by ring)
  have hη_p2 : η ^ 2 * rA ≤ Δ := by
    have hrA_le : (rA : ℝ) ≤ r := Nat.cast_le.mpr hrAr.le
    calc η ^ 2 * rA = η * η * rA := by ring
      _ ≤ η * ((α * ρ) / (13824 * r)) * r := by gcongr
      _ = Δ := by dsimp [Δ]; field_simp [hr_pos.ne']
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 := mul_le_mul hη_half hα_le hα_pos.le (by norm_num); dsimp [δ]; linarith only [h1]
  exact ⟨by positivity, hη_pos, hη_half, hα_pos, by positivity, hδ_le_half, by positivity,
    hη_sq_p1, hη_sq_p3, hη_p2, by congr 1; dsimp [a]; field_simp [hm_pos.ne', hr_pos.ne']⟩

private lemma three_phase_step_budget {m r rA : ℕ} (hrA : 1 ≤ rA) (hrAr : rA < r)
    (hrm : r ≤ m) {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT : let d := (r : ℝ) - rA; let ρ := min (1 / (m : ℝ)) (d ^ 2 / ((m : ℝ) * r))
      (2 ^ 55 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * d ^ 4)) +
        (2 ^ 42 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * d ^ 4)) * Real.log (1 / ε) ≤ T) :
    let d := (r : ℝ) - rA; let ρ := min (1 / (m : ℝ)) (d ^ 2 / ((m : ℝ) * r))
    let a := d ^ 2 / (5184 * (m : ℝ) * r); let α := d ^ 2 / (5184 * κ ^ 2 * m * r)
    let η := (1 / 2 ^ 28 : ℝ) * ρ * d ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let δ := (1 / 2 : ℝ) * η * α; let Δ := (η * α * ρ) / 13824
    Nat.floor ((2 / δ) * Real.log (1 / (2 * a))) + 1 +
      (if rA = 1 then 0 else Nat.floor ((rA : ℝ) / Δ) + 1) +
      Nat.ceil ((1 / δ) * Real.log (1 / ε)) ≤ T := by
  dsimp only at hT ⊢; set d := (r : ℝ) - rA; set ρ := min (1 / (m : ℝ)) (d ^ 2 / ((m : ℝ) * r))
  set a := d ^ 2 / (5184 * (m : ℝ) * r); set α := d ^ 2 / (5184 * κ ^ 2 * m * r)
  set η := (1 / 2 ^ 28 : ℝ) * ρ * d ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
  set δ := (1 / 2 : ℝ) * η * α; set Δ := (η * α * ρ) / 13824
  set B1 := (m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * d ^ 4)
  set B2 := (m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * d ^ 4)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hrA1 : (rA : ℝ) + 1 ≤ r := by exact_mod_cast hrAr
  have hd_ge1 : 1 ≤ d := by dsimp [d]; linarith only [hrA1]
  have hd_ne : d ≠ 0 := (zero_lt_one.trans_le hd_ge1).ne'
  have hκ_ne : κ ≠ 0 := (zero_lt_one.trans_le hκ).ne'
  have hd_le_r : d ≤ r := by dsimp [d]; linarith only [(Nat.cast_pos.mpr hrA : (0 : ℝ) < rA)]
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hB1_ge1 : 1 ≤ B1 := (one_le_div (by positivity)).mpr <| by
    have hρ1 : ρ ≤ 1 :=
      (min_le_left _ _).trans ((div_le_one hm_pos).mpr (Nat.one_le_cast.mpr (by omega)))
    have h1 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_pos, hρ1]
    have h2 : d ^ 4 ≤ (r : ℝ) ^ 4 := pow_le_pow_left₀ (zero_le_one.trans hd_ge1) hd_le_r 4
    have hrm_r : (r : ℝ) ≤ m := Nat.cast_le.mpr hrm; have hk1 : 1 ≤ κ ^ 4 := one_le_pow₀ hκ
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
    have hrA1' : (1 : ℝ) ≤ rA := Nat.one_le_cast.mpr hrA
    exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans <|
      (by ring : 1 * (r : ℝ) ^ 4 = 1 * r * r ^ 3 * 1 * 1).le.trans
        ((by gcongr : 1 * (r : ℝ) * r ^ 3 * 1 * 1 ≤ m * m * r ^ 3 * rA * κ ^ 4).trans_eq (by ring))
  have hinv_δ : 1 / δ = (2 ^ 29 * 5184 : ℝ) * B2 := by
    dsimp [δ, η, α, B2]; field_simp [hρ_pos.ne', hr_pos.ne', hm_pos.ne', hd_ne, hκ_ne]
  have h2a_ge1 : 1 ≤ 1 / (2 * a) := (one_le_div (by positivity)).mpr <| by
    rw [show 2 * a = 2 * d ^ 2 / (5184 * (m : ℝ) * r) by dsimp [a]; ring,
      div_le_one (by positivity)]
    nlinarith only [pow_le_pow_left₀ (zero_le_one.trans hd_ge1) hd_le_r 2,
      (Nat.cast_le.mpr hrm : (r : ℝ) ≤ m), hr_pos]
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hT1 : ((Nat.floor ((2 / δ) * Real.log (1 / (2 * a))) + 1 : ℕ) : ℝ) ≤
      (2 ^ 33 * 5184 : ℝ) * B1 + 1 := by
    have hfl : ((Nat.floor ((2 / δ) * Real.log (1 / (2 * a))) + 1 : ℕ) : ℝ) ≤
        (2 / δ) * Real.log (1 / (2 * a)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg h2a_ge1))) le_rfl
    have hlog := log_div_le_bound (by omega : 2 ≤ m) (by omega : 0 < r) hrm hrA d hd_ge1
    rw [show 2592 * (m : ℝ) * r / d ^ 2 = 1 / (2 * a) by
      dsimp [a]; field_simp [hd_ne, hr_pos.ne', hm_pos.ne']; ring] at hlog
    have h2δ : 2 / δ = (2 ^ 30 * 5184 : ℝ) * B2 := by
      rw [show 2 / δ = 2 * (1 / δ) by ring, hinv_δ]; ring
    have hmul0 : (2 / δ) * Real.log (1 / (2 * a)) ≤
        (2 ^ 30 * 5184 : ℝ) * B2 * (8 * ((rA : ℝ) / ρ)) := by
      rw [h2δ]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
    exact hfl.trans (add_le_add (hmul0.trans_eq
      (by dsimp [B1, B2]; field_simp [hρ_pos.ne', hd_ne]; ring)) le_rfl)
  have hT2 : ((if rA = 1 then 0 else Nat.floor ((rA : ℝ) / Δ) + 1 : ℕ) : ℝ) ≤
      (2 ^ 28 * 5184 * 13824 : ℝ) * B1 + 1 := by
    by_cases hrA1' : rA = 1
    · simp only [hrA1', ↓reduceIte, Nat.cast_zero]; positivity
    · have hrA_Δ : (rA : ℝ) / Δ = (2 ^ 28 * 5184 * 13824 : ℝ) * B1 := by
        dsimp [Δ, η, α, B1]; field_simp [hρ_pos.ne', hr_pos.ne', hm_pos.ne', hd_ne, hκ_ne]
      simp only [hrA1', ↓reduceIte, Nat.cast_add, Nat.cast_one]
      exact add_le_add ((Nat.floor_le (by positivity : 0 ≤ (rA : ℝ) / Δ)).trans_eq hrA_Δ) le_rfl
  have hT3 : ((Nat.ceil ((1 / δ) * Real.log (1 / ε)) : ℕ) : ℝ) ≤
      (2 ^ 29 * 5184 : ℝ) * B2 * Real.log (1 / ε) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlog_nn)).le.trans_eq (by rw [hinv_δ])
  have hsum : ((Nat.floor ((2 / δ) * Real.log (1 / (2 * a))) + 1 +
      (if rA = 1 then 0 else Nat.floor ((rA : ℝ) / Δ) + 1) +
      Nat.ceil ((1 / δ) * Real.log (1 / ε)) : ℕ) : ℝ) ≤
      (2 ^ 55 : ℝ) * B1 + (2 ^ 42 : ℝ) * B2 * Real.log (1 / ε) := by
    have h3 : (3 : ℝ) ≤ 3 * B1 := by linarith only [hB1_ge1]
    have ht1 := mul_le_mul_of_nonneg_right (by norm_num :
      (2 ^ 33 * 5184 + 2 ^ 28 * 5184 * 13824 + 3 : ℝ) ≤ 2 ^ 55) (by positivity : 0 ≤ B1)
    have ht2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2 ^ 29 * 5184 : ℝ) ≤ 2 ^ 42) (by positivity : 0 ≤ B2)) hlog_nn
    rw [Nat.cast_add, Nat.cast_add]; linarith only [hT1, hT2, hT3, h3, ht1, ht2]
  exact_mod_cast (hsum.trans hT)

private lemma three_phase_trace_convergence
    {rA m r : ℕ} (hrA : 1 ≤ rA) (hrAr : rA < r) (hrm : r ≤ m) (h2rA : 2 * rA ≤ m)
    {κ : ℝ} (hκ : 1 ≤ κ) (H : ℕ → Matrix (Fin rA) (Fin rA) ℝ)
    (hH0 : ∀ t, (H t).PosSemidef) (hH1 : ∀ t, (1 - H t).PosSemidef)
    (hmin : ∀ t, ((r : ℝ) - rA) ^ 2 / (5184 * m * r) ≤ (hH0 t).isHermitian.eigenvalues₀
      (Fin.cast (Fintype.card_fin rA).symm ⟨rA - 1, Nat.sub_lt hrA zero_lt_one⟩))
    (hstep : ∀ t, let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
      let η := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
      let α := ((r : ℝ) - rA) ^ 2 / (5184 * κ ^ 2 * m * r); let β := (1 - H t).singularValue 0
      2 * η * α * (1 - η ^ 2 * β) * ((1 - H t) * H t).trace - η ^ 2 * β * (H t).trace ≤
        (H (t + 1)).trace - (H t).trace)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {T : ℕ} (hT : let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
      (2 ^ 55 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
        (2 ^ 42 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
          Real.log (1 / ε) ≤ (T : ℝ)) : (1 - H T).trace ≤ ε / 2 := by
  obtain ⟨ha_pos, hη_pos, hη_half, hα_pos, hδ_pos, hδ_half, hΔ_pos, hη_sq_p1, hη_sq_p3,
    hη_p2, hρ_eq⟩ := three_phase_step_constants hrA hrAr hrm hκ
  set d := (r : ℝ) - rA; set ρ := min (1 / (m : ℝ)) (d ^ 2 / ((m : ℝ) * r))
  set a := d ^ 2 / (5184 * (m : ℝ) * r); set α := d ^ 2 / (5184 * κ ^ 2 * m * r)
  set η := (1 / 2 ^ 28 : ℝ) * ρ * d ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
  set δ := (1 / 2 : ℝ) * η * α; set Δ := (η * α * ρ) / 13824
  let x : ℕ → ℝ := fun t ↦ (H t).trace; let y : ℕ → ℝ := fun t ↦ (1 - H t).trace
  have hy_eq : ∀ t, y t = (rA : ℝ) - x t := fun t ↦ by
    simp only [y, x, trace_sub, trace_one, Fintype.card_fin]
  have hx_nn : ∀ t, 0 ≤ x t := fun t ↦ by
    dsimp only [x]; rw [trace_eq_sum_eigenvalues₀ (hH0 t).isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ (hH0 t).eigenvalues₀_nonneg i
  have hx_le_rA : ∀ t, x t ≤ rA := fun t ↦ by
    dsimp only [x]; rw [trace_eq_sum_eigenvalues₀ (hH0 t).isHermitian]
    exact (Finset.sum_le_sum fun i _ ↦ eigenvalues₀_le_one_of_one_sub_psd _ (hH1 t) i).trans_eq
      (by simp [Finset.sum_const, Fintype.card_fin])
  have hy_nn : ∀ t, 0 ≤ y t := fun t ↦ by linarith only [hx_le_rA t, hy_eq t]
  have hx_init : a ≤ x 0 := by
    dsimp only [x]; rw [trace_eq_sum_eigenvalues₀ (hH0 0).isHermitian]
    exact (hmin 0).trans (Finset.single_le_sum (fun i _ ↦ (hH0 0).eigenvalues₀_nonneg i)
      (Finset.mem_univ _))
  have hβ_le1 : ∀ t, (1 - H t).singularValue 0 ≤ 1 := fun t ↦
    singularValue_zero_le_one_of_psd (hH1 t) (by simpa only [sub_sub_cancel] using hH0 t)
  have hstep_gen : ∀ t, (3 / 2 : ℝ) * η * α * ((1 - H t) * H t).trace -
      η ^ 2 * (1 - H t).singularValue 0 * x t ≤ x (t + 1) - x t := fun t ↦ by
    have hs := hstep t; dsimp only at hs
    have h1ηβ : 3 / 4 ≤ 1 - η ^ 2 * (1 - H t).singularValue 0 := by
      linarith only [(by nlinarith only [hη_pos, hη_half] : η ^ 2 ≤ 1 / 4),
        mul_le_of_le_one_right (sq_nonneg η) (hβ_le1 t), singularValue_nonneg (1 - H t) 0]
    have htr_nn : 0 ≤ ((1 - H t) * H t).trace := by
      rw [trace_one_sub_mul_eq_sum (hH0 t).isHermitian]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr
        (eigenvalues₀_le_one_of_one_sub_psd _ (hH1 t) i)) ((hH0 t).eigenvalues₀_nonneg i)
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1ηβ
      (by positivity : 0 ≤ 2 * η * α)).trans_eq' (by ring)) htr_nn) _).trans hs
  have hp1 : ∀ t, x t ≤ 1 / 2 → (1 + δ) * x t ≤ x (t + 1) := fun t hxt ↦ by
    have hsub1 : (3 / 4 : ℝ) * η * α * x t ≤ (3 / 2 : ℝ) * η * α * ((1 - H t) * H t).trace :=
      (mul_le_mul_of_nonneg_left (trace_one_sub_mul_phase1 (hH0 t) hxt)
        (by positivity : 0 ≤ (3 / 2 : ℝ) * η * α)).trans_eq' (by ring)
    have hsub2 := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (sq_nonneg η) (hβ_le1 t)).trans hη_sq_p1) (hx_nn t)
    have hgain : δ * x t ≤ x (t + 1) - x t := by
      dsimp [δ]; linarith only [hsub1, hsub2, hstep_gen t]
    linarith only [hgain]
  have hp2 : ∀ t, 2 ≤ rA → 1 / 2 < x t → x t < (rA : ℝ) - 1 / 2 →
      x t + Δ ≤ x (t + 1) := fun t hrA2 _ hxt2 ↦ by
    have htr := hρ_eq ▸ trace_one_sub_mul_phase2 hrA2 h2rA (hH0 t) (hH1 t) hxt2 ha_pos.le (hmin t)
    have hsub1 : 2 * Δ ≤ (3 / 2 : ℝ) * η * α * ((1 - H t) * H t).trace :=
      (by dsimp [Δ]; ring : 2 * Δ = (3 / 2 : ℝ) * η * α * (ρ / 10368)).trans_le
        (mul_le_mul_of_nonneg_left htr (by positivity))
    have hsub2 : η ^ 2 * (1 - H t).singularValue 0 * x t ≤ Δ := (mul_le_mul
      (mul_le_of_le_one_right (sq_nonneg η) (hβ_le1 t)) (hx_le_rA t) (hx_nn t)
      (sq_nonneg η)).trans hη_p2
    linarith only [hsub1, hsub2, hstep_gen t]
  have hp3 : ∀ t, y t ≤ 1 / 2 → y (t + 1) ≤ (1 - δ) * y t := fun t hyt ↦ by
    have hsub1 : (3 / 4 : ℝ) * η * α * y t ≤ (3 / 2 : ℝ) * η * α * ((1 - H t) * H t).trace :=
      (mul_le_mul_of_nonneg_left (trace_one_sub_mul_phase3 (hH0 t) (hH1 t) hyt)
        (by positivity : 0 ≤ (3 / 2 : ℝ) * η * α)).trans_eq' (by ring)
    have hsub2 : η ^ 2 * (1 - H t).singularValue 0 * x t ≤ (1 / 4 : ℝ) * η * α * y t :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left (singularValue_zero_one_sub_le_trace hrA (hH1 t))
        (sq_nonneg η)) (hx_le_rA t) (hx_nn t) (mul_nonneg (sq_nonneg η) (hy_nn t))).trans_eq
        (by ring : η ^ 2 * y t * rA = (η ^ 2 * rA) * y t)).trans
        (mul_le_mul_of_nonneg_right hη_sq_p3 (hy_nn t))
    have hgain : δ * y t ≤ x (t + 1) - x t := by
      dsimp [δ]; linarith only [hsub1, hsub2, hstep_gen t]
    linarith only [hgain, hy_eq t, hy_eq (t + 1)]
  exact abstract_three_phase_seq hrA ha_pos hδ_pos hδ_half hΔ_pos hε0 x y hy_eq hx_nn hy_nn
    hx_init hp1 hp2 hp3 (three_phase_step_budget hrA hrAr hrm hκ hε0 hε1 hT)

end ThreePhaseEngine

/-! ### 2. Convergence of `Φ_t` and `Ψ_t` (`lemma.phi-converge`, `lemma.psi-converge`) -/
section AlignmentConvergence

private lemma sv_sq_ge_of_init_div {m n k rA r : ℕ} (hrAr : rA < r) (hrn : r ≤ n) (hnm : n ≤ m)
    {M : Matrix (Fin k) (Fin r) ℝ}
    (hinit : ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) ≤ M.singularValue (rA - 1)) :
    ((r : ℝ) - rA) ^ 2 / (5184 * m * r) ≤ M.singularValue (rA - 1) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hnm_r : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  have hnum_nn : 0 ≤ (r : ℝ) - rA := sub_nonneg.mpr (Nat.cast_le.mpr hrAr.le)
  have hle : ((r : ℝ) - rA) / Real.sqrt (5184 * m * r) ≤
      ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) :=
    div_le_div_of_nonneg_left hnum_nn (by positivity) (Real.sqrt_le_sqrt (by gcongr))
  have hsq := pow_le_pow_left₀ (div_nonneg hnum_nn (Real.sqrt_nonneg _)) (hle.trans hinit) 2
  rwa [div_pow, Real.sq_sqrt (by positivity)] at hsq

private lemma scaled_gram_step_le {rA m r : ℕ} {κ η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {H H' : Matrix (Fin rA) (Fin rA) ℝ} (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef)
    {S : Matrix (Fin rA) (Fin r) ℝ}
    (hS : ((r : ℝ) - rA) ^ 2 / (5184 * m * r) ≤ S.singularValue (rA - 1) ^ 2)
    (hs : 2 * η * S.singularValue (rA - 1) ^ 2 / κ ^ 2 *
        (1 - η ^ 2 * (1 - H).singularValue 0) * ((1 - H) * H).trace -
        η ^ 2 * (1 - H).singularValue 0 * H.trace ≤ H'.trace - H.trace) :
    2 * η * (((r : ℝ) - rA) ^ 2 / (5184 * κ ^ 2 * m * r)) *
        (1 - η ^ 2 * (1 - H).singularValue 0) * ((1 - H) * H).trace -
        η ^ 2 * (1 - H).singularValue 0 * H.trace ≤ H'.trace - H.trace := by
  have hα_le : ((r : ℝ) - rA) ^ 2 / (5184 * κ ^ 2 * m * r) ≤
      S.singularValue (rA - 1) ^ 2 / κ ^ 2 :=
    (div_le_div_of_nonneg_right hS (sq_nonneg κ)).trans_eq' (by ring)
  have hβ_le1 := singularValue_zero_le_one_of_psd hH1 (by simpa only [sub_sub_cancel] using hH0)
  have h1ηβ : 0 ≤ 1 - η ^ 2 * (1 - H).singularValue 0 := by nlinarith
  have htr_nn : 0 ≤ ((1 - H) * H).trace := by
    rw [trace_one_sub_mul_eq_sum hH0.isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (sub_nonneg.mpr (eigenvalues₀_le_one_of_one_sub_psd _ hH1 i)) (hH0.eigenvalues₀_nonneg i)
  have h_a : 2 * η * (((r : ℝ) - rA) ^ 2 / (5184 * κ ^ 2 * m * r)) ≤
      2 * η * S.singularValue (rA - 1) ^ 2 / κ ^ 2 :=
    (mul_le_mul_of_nonneg_left hα_le (by linarith : 0 ≤ 2 * η)).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_a h1ηβ) htr_nn]

/-- **Convergence of `tr(I_{r_A} - Φ_t Φ_tᵀ)` (`lemma.phi-converge`, explicit constants)**. -/
theorem asymPhi_one_sub_trace_le_of_init {m n r rA : ℕ} (hrA : 1 ≤ rA) (hrAr : rA < r)
    (hrn : r ≤ n) (hnm : n ≤ m) (h2rA : 2 * rA ≤ n) {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) {σ : Fin rA → ℝ} {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)} (hs₀X : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hs₀Y : s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hinitX : ((r : ℝ) - rA) / Real.sqrt (5184 * m * r) ≤ (Uᵀ * s₀.X).singularValue (rA - 1))
    (hinitY : ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) ≤ (Vᵀ * s₀.Y).singularValue (rA - 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT : let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
      (2 ^ 55 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
        (2 ^ 42 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
          Real.log (1 / ε) ≤ (T : ℝ)) :
    let A := U * diagonal σ * Vᵀ
    let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
    let η := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let Φ_T := Uᵀ * (asymRGDIter A η 1 s₀ T).X
    ((1 : Matrix (Fin rA) (Fin rA) ℝ) - Φ_T * Φ_Tᵀ).trace ≤ ε / 2 := by
  intro A ρ η Φ_T; have hrm := hrn.trans hnm; have hκ0 : 0 < κ := by linarith
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ (inv_nonneg.mpr hκ0.le).trans (hσ_lo i)
  have hc := three_phase_step_constants hrA hrAr hrm hκ
  have hη0 : 0 < η := hc.2.1; have hη1 : η < 1 := hc.2.2.1.trans_lt (by norm_num)
  let H : ℕ → Matrix (Fin rA) (Fin rA) ℝ := fun t ↦
    (Uᵀ * (asymRGDIter A η 1 s₀ t).X) * (Uᵀ * (asymRGDIter A η 1 s₀ t).X)ᵀ
  have hm := asymRGDIter_mem_stiefel A η 1 hs₀X hs₀Y
  refine three_phase_trace_convergence hrA hrAr hrm (h2rA.trans hnm) hκ H
    (fun t ↦ (posSemidef_phi_mul_transpose_and_one_sub hU (hm t).1).1)
    (fun t ↦ (posSemidef_phi_mul_transpose_and_one_sub hU (hm t).1).2.1) (fun t ↦
      ((sv_sq_ge_of_init_div hrAr hrm le_rfl hinitX).trans
        (asymPhi_minSingularValue_sq_ge_init hU hV hσ_nn hσ_hi hη0.le hη1 hrA hs₀X hs₀Y t)
        ).trans_eq (singularValue_sq_eq_eigenvalues₀_mul_transpose _
          ⟨rA - 1, Nat.sub_lt hrA zero_lt_one⟩))
    (fun t ↦ ?_) hε0 hε1 hT
  have hs := asymPhi_trace_sub_ge hrA hU hV hκ0 hσ_lo hσ_hi hη0.le hη1 (hm t).1 (hm t).2
  have hY := (sv_sq_ge_of_init_div hrAr hrn hnm hinitY).trans
    (asymPsi_minSingularValue_sq_ge_init hU hV hσ_nn hσ_hi hη0.le hη1 hrA hs₀X hs₀Y t)
  dsimp only [H] at hs ⊢; rw [asymRGDIter_succ]
  exact scaled_gram_step_le hη0.le hη1 (posSemidef_phi_mul_transpose_and_one_sub hU (hm t).1).1
    (posSemidef_phi_mul_transpose_and_one_sub hU (hm t).1).2.1 hY hs

/-- **Convergence of `tr(I_{r_A} - Φ_t Φ_tᵀ)` (`lemma.phi-converge`, existential constants)**. -/
theorem asymPhi_one_sub_trace_le_exists :
    ∃ c_η C₁ C₂ : ℝ, 0 < c_η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n r rA : ℕ}, 1 ≤ rA → rA < r → r ≤ n → n ≤ m → 2 * rA ≤ n →
        ∀ {U : Matrix (Fin m) (Fin rA) ℝ} {V : Matrix (Fin n) (Fin rA) ℝ},
          U ∈ stiefelMatrixSet (Fin m) (Fin rA) → V ∈ stiefelMatrixSet (Fin n) (Fin rA) →
          ∀ {σ : Fin rA → ℝ} {κ : ℝ}, 1 ≤ κ → (∀ i, κ⁻¹ ≤ σ i) → (∀ i, σ i ≤ 1) →
          ∀ {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)},
            s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r) → s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r) →
            ((r : ℝ) - rA) / Real.sqrt (5184 * m * r) ≤ (Uᵀ * s₀.X).singularValue (rA - 1) →
            ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) ≤ (Vᵀ * s₀.Y).singularValue (rA - 1) →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {T : ℕ},
              (let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
               C₁ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
                 C₂ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
                   Real.log (1 / ε) ≤ (T : ℝ)) →
              let A := U * diagonal σ * Vᵀ
              let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
              let η := c_η * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
              let Φ_T := Uᵀ * (asymRGDIter A η 1 s₀ T).X
              ((1 : Matrix (Fin rA) (Fin rA) ℝ) - Φ_T * Φ_Tᵀ).trace ≤ ε := by
  refine ⟨1 / 2 ^ 28, 2 ^ 55, 2 ^ 42, by norm_num, by norm_num, by norm_num, ?_⟩
  intro _ _ _ _ hrA hrAr hrn hnm h2rA _ _ hU hV _ _ hκ hσ_lo hσ_hi _ hs₀X hs₀Y hX hY _ hε0 hε1
    _ hT
  exact (asymPhi_one_sub_trace_le_of_init hrA hrAr hrn hnm h2rA hU hV hκ hσ_lo hσ_hi
    hs₀X hs₀Y hX hY hε0 hε1 hT).trans (by linarith)

/-- **Convergence of `tr(I_{r_A} - Ψ_t Ψ_tᵀ)` (`lemma.psi-converge`, explicit constants)**. -/
theorem asymPsi_one_sub_trace_le_of_init {m n r rA : ℕ} (hrA : 1 ≤ rA) (hrAr : rA < r)
    (hrn : r ≤ n) (hnm : n ≤ m) (h2rA : 2 * rA ≤ n) {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) {σ : Fin rA → ℝ} {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)} (hs₀X : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hs₀Y : s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hinitX : ((r : ℝ) - rA) / Real.sqrt (5184 * m * r) ≤ (Uᵀ * s₀.X).singularValue (rA - 1))
    (hinitY : ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) ≤ (Vᵀ * s₀.Y).singularValue (rA - 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT : let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
      (2 ^ 55 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
        (2 ^ 42 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
          Real.log (1 / ε) ≤ (T : ℝ)) :
    let A := U * diagonal σ * Vᵀ
    let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
    let η := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let Ψ_T := Vᵀ * (asymRGDIter A η 1 s₀ T).Y
    ((1 : Matrix (Fin rA) (Fin rA) ℝ) - Ψ_T * Ψ_Tᵀ).trace ≤ ε / 2 := by
  intro A ρ η Ψ_T; have hrm := hrn.trans hnm; have hκ0 : 0 < κ := by linarith
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ (inv_nonneg.mpr hκ0.le).trans (hσ_lo i)
  have hc := three_phase_step_constants hrA hrAr hrm hκ
  have hη0 : 0 < η := hc.2.1; have hη1 : η < 1 := hc.2.2.1.trans_lt (by norm_num)
  let H : ℕ → Matrix (Fin rA) (Fin rA) ℝ := fun t ↦
    (Vᵀ * (asymRGDIter A η 1 s₀ t).Y) * (Vᵀ * (asymRGDIter A η 1 s₀ t).Y)ᵀ
  have hm := asymRGDIter_mem_stiefel A η 1 hs₀X hs₀Y
  refine three_phase_trace_convergence hrA hrAr hrm (h2rA.trans hnm) hκ H
    (fun t ↦ (posSemidef_phi_mul_transpose_and_one_sub hV (hm t).2).1)
    (fun t ↦ (posSemidef_phi_mul_transpose_and_one_sub hV (hm t).2).2.1) (fun t ↦
      ((sv_sq_ge_of_init_div hrAr hrn hnm hinitY).trans
        (asymPsi_minSingularValue_sq_ge_init hU hV hσ_nn hσ_hi hη0.le hη1 hrA hs₀X hs₀Y t)
        ).trans_eq (singularValue_sq_eq_eigenvalues₀_mul_transpose _
          ⟨rA - 1, Nat.sub_lt hrA zero_lt_one⟩))
    (fun t ↦ ?_) hε0 hε1 hT
  have hs := asymPsi_trace_sub_ge hrA hU hV hκ0 hσ_lo hσ_hi hη0.le hη1 (hm t).1 (hm t).2
  have hX := (sv_sq_ge_of_init_div hrAr hrm le_rfl hinitX).trans
    (asymPhi_minSingularValue_sq_ge_init hU hV hσ_nn hσ_hi hη0.le hη1 hrA hs₀X hs₀Y t)
  dsimp only [H] at hs ⊢; rw [asymRGDIter_succ]
  exact scaled_gram_step_le hη0.le hη1 (posSemidef_phi_mul_transpose_and_one_sub hV (hm t).2).1
    (posSemidef_phi_mul_transpose_and_one_sub hV (hm t).2).2.1 hX hs

/-- **Convergence of `tr(I_{r_A} - Ψ_t Ψ_tᵀ)` (`lemma.psi-converge`, existential constants)**. -/
theorem asymPsi_one_sub_trace_le_exists :
    ∃ c_η C₁ C₂ : ℝ, 0 < c_η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n r rA : ℕ}, 1 ≤ rA → rA < r → r ≤ n → n ≤ m → 2 * rA ≤ n →
        ∀ {U : Matrix (Fin m) (Fin rA) ℝ} {V : Matrix (Fin n) (Fin rA) ℝ},
          U ∈ stiefelMatrixSet (Fin m) (Fin rA) → V ∈ stiefelMatrixSet (Fin n) (Fin rA) →
          ∀ {σ : Fin rA → ℝ} {κ : ℝ}, 1 ≤ κ → (∀ i, κ⁻¹ ≤ σ i) → (∀ i, σ i ≤ 1) →
          ∀ {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)},
            s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r) → s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r) →
            ((r : ℝ) - rA) / Real.sqrt (5184 * m * r) ≤ (Uᵀ * s₀.X).singularValue (rA - 1) →
            ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) ≤ (Vᵀ * s₀.Y).singularValue (rA - 1) →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {T : ℕ},
              (let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
               C₁ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
                 C₂ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
                   Real.log (1 / ε) ≤ (T : ℝ)) →
              let A := U * diagonal σ * Vᵀ
              let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
              let η := c_η * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
              let Ψ_T := Vᵀ * (asymRGDIter A η 1 s₀ T).Y
              ((1 : Matrix (Fin rA) (Fin rA) ℝ) - Ψ_T * Ψ_Tᵀ).trace ≤ ε := by
  refine ⟨1 / 2 ^ 28, 2 ^ 55, 2 ^ 42, by norm_num, by norm_num, by norm_num, ?_⟩
  intro _ _ _ _ hrA hrAr hrn hnm h2rA _ _ hU hV _ _ hκ hσ_lo hσ_hi _ hs₀X hs₀Y hX hY _ hε0 hε1
    _ hT
  exact (asymPsi_one_sub_trace_le_of_init hrA hrAr hrn hnm h2rA hU hV hκ hσ_lo hσ_hi
    hs₀X hs₀Y hX hY hε0 hε1 hT).trans (by linarith)

end AlignmentConvergence

/-! ### 3. Objective Bound from Alignment Errors (`lemma.required-acc`) -/
section RequiredAccuracy

private lemma frobenius_norm_sq_one_sub_proj_mul {m rA r : ℕ}
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA))
    {X : Matrix (Fin m) (Fin r) ℝ} (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    ‖((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * U‖ ^ 2 =
      ((1 : Matrix (Fin rA) (Fin rA) ℝ) - (Uᵀ * X) * (Uᵀ * X)ᵀ).trace := by
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)
  have hid : ((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * (1 - X * Xᵀ) = 1 - X * Xᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc X Xᵀ (X * Xᵀ), ← Matrix.mul_assoc Xᵀ X Xᵀ, hXtX, Matrix.one_mul]; abel
  have hsym : ((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ)ᵀ = 1 - X * Xᵀ := by
    simp only [transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_mul, hsym,
    show Uᵀ * (1 - X * Xᵀ) * ((1 - X * Xᵀ) * U) = Uᵀ * ((1 - X * Xᵀ) * (1 - X * Xᵀ)) * U by
      simp only [Matrix.mul_assoc], hid, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUtU]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma spectralNorm_diag_le_one' {rA : ℕ} {σ : Fin rA → ℝ}
    (h0 : ∀ i, 0 ≤ σ i) (h1 : ∀ i, σ i ≤ 1) : spectralNorm (diagonal σ) ≤ 1 := by
  refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_; rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (by nlinarith [h0 i, h1 i] : σ i ^ 2 ≤ 1) (sq_nonneg _)

/-- **Squared Frobenius residual bound (`lemma.required-acc`)**. -/
theorem frobenius_norm_sq_polarUpdate_sub_le {m n r rA : ℕ}
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA))
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA))
    {σ : Fin rA → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {X : Matrix (Fin m) (Fin r) ℝ} (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r))
    {Y : Matrix (Fin n) (Fin r) ℝ} (hY : Y ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := Xᵀ * A * Y
    ‖polarUpdate X Θ Y - A‖ ^ 2 ≤
      2 * (((1 : Matrix (Fin rA) (Fin rA) ℝ) - (Uᵀ * X) * (Uᵀ * X)ᵀ).trace +
        ((1 : Matrix (Fin rA) (Fin rA) ℝ) - (Vᵀ * Y) * (Vᵀ * Y)ᵀ).trace) := by
  intro A Θ
  have hsplit : polarUpdate X Θ Y - A = -((1 - X * Xᵀ) * A * (Y * Yᵀ)) - A * (1 - Y * Yᵀ) := by
    rw [polarUpdate_def]; simp only [Θ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]; abel
  have hsn_U := (mem_stiefelMatrixSet_iff.mp hU).spectralNorm_le_one
  have hsn_V := (mem_stiefelMatrixSet_iff.mp hV).spectralNorm_le_one
  have hsn_Y := (mem_stiefelMatrixSet_iff.mp hY).spectralNorm_le_one
  have hsn_D := spectralNorm_diag_le_one' hσ_nn hσ_hi
  have hsn_right : spectralNorm (diagonal σ * Vᵀ * Y * Yᵀ) ≤ 1 := by
    have h1 := spectralNorm_mul_le (diagonal σ * Vᵀ * Y) Yᵀ
    have h2 := spectralNorm_mul_le (diagonal σ * Vᵀ) Y
    have h3 := spectralNorm_mul_le (diagonal σ) Vᵀ; rw [spectralNorm_transpose] at h1 h3
    nlinarith [spectralNorm_nonneg (diagonal σ), spectralNorm_nonneg V, spectralNorm_nonneg Y,
      spectralNorm_nonneg (diagonal σ * Vᵀ), spectralNorm_nonneg (diagonal σ * Vᵀ * Y)]
  have hsn_left : spectralNorm (U * diagonal σ) ≤ 1 := by
    have h1 := spectralNorm_mul_le U (diagonal σ)
    nlinarith [spectralNorm_nonneg U, spectralNorm_nonneg (diagonal σ)]
  have hterm1 : ‖((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * A * (Y * Yᵀ)‖ ≤
      ‖((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * U‖ := by
    rw [show ((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * A * (Y * Yᵀ) =
      ((1 - X * Xᵀ) * U) * (diagonal σ * Vᵀ * Y * Yᵀ) by simp only [A, Matrix.mul_assoc]]
    exact (frobenius_norm_mul_le_mul_spectralNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hsn_right)
  have hterm2 : ‖A * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Yᵀ)‖ ≤
      ‖((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Yᵀ) * V‖ := by
    have htr : ‖Vᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Yᵀ)‖ =
        ‖((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Yᵀ) * V‖ := by
      rw [← frobenius_norm_transpose]
      simp only [transpose_mul, transpose_sub, transpose_one, transpose_transpose]
    rw [show A * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Yᵀ) =
      (U * diagonal σ) * (Vᵀ * (1 - Y * Yᵀ)) by simp only [A, Matrix.mul_assoc], ← htr]
    exact (frobenius_norm_mul_le_spectralNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hsn_left)
  have hnorm_le : ‖polarUpdate X Θ Y - A‖ ≤ ‖((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * U‖ +
      ‖((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Yᵀ) * V‖ := by
    rw [hsplit]
    exact ((norm_sub_le _ _).trans_eq (by rw [norm_neg])).trans (add_le_add hterm1 hterm2)
  have hsq : ‖polarUpdate X Θ Y - A‖ ^ 2 ≤
      2 * (‖((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * U‖ ^ 2 +
        ‖((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Yᵀ) * V‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    nlinarith [sq_nonneg (‖(1 - X * Xᵀ) * U‖ - ‖(1 - Y * Yᵀ) * V‖)]
  rwa [frobenius_norm_sq_one_sub_proj_mul hU hX, frobenius_norm_sq_one_sub_proj_mul hV hY] at hsq

/-- **PoLAR objective bound (`lemma.required-acc`)**: `asymPolarObj A X Y Θ ≤ ρ₁ + ρ₂`. -/
theorem asymPolarObj_le_one_sub_trace_add {m n r rA : ℕ}
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA))
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA))
    {σ : Fin rA → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {X : Matrix (Fin m) (Fin r) ℝ} (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r))
    {Y : Matrix (Fin n) (Fin r) ℝ} (hY : Y ∈ stiefelMatrixSet (Fin n) (Fin r))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ((1 : Matrix (Fin rA) (Fin rA) ℝ) - (Uᵀ * X) * (Uᵀ * X)ᵀ).trace ≤ ρ₁)
    (hρ₂ : ((1 : Matrix (Fin rA) (Fin rA) ℝ) - (Vᵀ * Y) * (Vᵀ * Y)ᵀ).trace ≤ ρ₂) :
    let A := U * diagonal σ * Vᵀ; let Θ := Xᵀ * A * Y; asymPolarObj A X Y Θ ≤ ρ₁ + ρ₂ := by
  intro A Θ; rw [asymPolarObj_def, ← polarUpdate_def]
  have h := frobenius_norm_sq_polarUpdate_sub_le hU hV hσ_nn hσ_hi hX hY
  dsimp only at h; linarith

end RequiredAccuracy

/-! ### 4. Global Convergence (`thm.convergence`) and Joint Non-Vacuity -/
section GlobalConvergence

/-- **Deterministic Global Convergence (`thm.convergence`)**. -/
theorem asymRGD_convergence_of_init {m n r rA : ℕ} (hrA : 1 ≤ rA) (hrAr : rA < r)
    (hrn : r ≤ n) (hnm : n ≤ m) (h2rA : 2 * rA ≤ n) {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) {σ : Fin rA → ℝ} {κ : ℝ} (hκ : 1 ≤ κ)
    (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)} (hs₀X : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hs₀Y : s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hinitX : ((r : ℝ) - rA) / Real.sqrt (5184 * m * r) ≤ (Uᵀ * s₀.X).singularValue (rA - 1))
    (hinitY : ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) ≤ (Vᵀ * s₀.Y).singularValue (rA - 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT : let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
      (2 ^ 55 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
        (2 ^ 42 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
          Real.log (1 / ε) ≤ (T : ℝ)) :
    let A := U * diagonal σ * Vᵀ
    let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
    let η := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let s_T := asymRGDIter A η 1 s₀ T
    asymPolarObj A s_T.X s_T.Y (asymTheta A 1 s_T) ≤ ε := by
  intro A ρ η s_T; have hκ0 : 0 < κ := by linarith
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ (inv_nonneg.mpr hκ0.le).trans (hσ_lo i)
  have hmT := asymRGDIter_mem_stiefel A η 1 hs₀X hs₀Y T
  have hΦ := asymPhi_one_sub_trace_le_of_init hrA hrAr hrn hnm h2rA hU hV hκ hσ_lo hσ_hi
    hs₀X hs₀Y hinitX hinitY hε0 hε1 hT
  have hΨ := asymPsi_one_sub_trace_le_of_init hrA hrAr hrn hnm h2rA hU hV hκ hσ_lo hσ_hi
    hs₀X hs₀Y hinitX hinitY hε0 hε1 hT
  have hacc := asymPolarObj_le_one_sub_trace_add hU hV hσ_nn hσ_hi hmT.1 hmT.2 hΦ hΨ
  dsimp only [A, ρ, η, s_T] at hacc ⊢; rw [asymTheta_one]; linarith

/-- **Deterministic Global Convergence (`thm.convergence`, existential constants)**. -/
theorem asymRGD_convergence_of_init_exists :
    ∃ c_η C₁ C₂ : ℝ, 0 < c_η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n r rA : ℕ}, 1 ≤ rA → rA < r → r ≤ n → n ≤ m → 2 * rA ≤ n →
        ∀ {U : Matrix (Fin m) (Fin rA) ℝ} {V : Matrix (Fin n) (Fin rA) ℝ},
          U ∈ stiefelMatrixSet (Fin m) (Fin rA) → V ∈ stiefelMatrixSet (Fin n) (Fin rA) →
          ∀ {σ : Fin rA → ℝ} {κ : ℝ}, 1 ≤ κ → (∀ i, κ⁻¹ ≤ σ i) → (∀ i, σ i ≤ 1) →
          ∀ {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)},
            s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r) → s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r) →
            ((r : ℝ) - rA) / Real.sqrt (5184 * m * r) ≤ (Uᵀ * s₀.X).singularValue (rA - 1) →
            ((r : ℝ) - rA) / Real.sqrt (5184 * n * r) ≤ (Vᵀ * s₀.Y).singularValue (rA - 1) →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {T : ℕ},
              (let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
               C₁ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
                 C₂ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
                   Real.log (1 / ε) ≤ (T : ℝ)) →
              let A := U * diagonal σ * Vᵀ
              let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
              let η := c_η * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
              let s_T := asymRGDIter A η 1 s₀ T
              asymPolarObj A s_T.X s_T.Y (asymTheta A 1 s_T) ≤ ε := by
  refine ⟨1 / 2 ^ 28, 2 ^ 55, 2 ^ 42, by norm_num, by norm_num, by norm_num, ?_⟩
  intro _ _ _ _ hrA hrAr hrn hnm h2rA _ _ hU hV _ _ hκ hσ_lo hσ_hi _ hs₀X hs₀Y hX hY _ hε0 hε1
    _ hT
  exact asymRGD_convergence_of_init hrA hrAr hrn hnm h2rA hU hV hκ hσ_lo hσ_hi
    hs₀X hs₀Y hX hY hε0 hε1 hT

/-- **Global Convergence of Asymmetric PoLAR RGD (`thm.convergence`, Stiefel Haar form)**. -/
theorem asymRGD_global_convergence_stiefelHaarProb {m n r rA : ℕ}
    (hrA : 1 ≤ rA) (hrAr : rA < r) (hrn : r ≤ n) (hnm : n ≤ m) (h2rA : 2 * rA ≤ n)
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA))
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA))
    {σ : Fin rA → ℝ} {κ : ℝ} (hκ : 1 ≤ κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let hrm : r ≤ m := hrn.trans hnm; let A := U * diagonal σ * Vᵀ
    let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
    let η := (1 / 2 ^ 28 : ℝ) * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
    let p_lb := 1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) -
      2 * (1 / 4 : ℝ) ^ (r - rA + 1)
    0 < p_lb ∧ p_lb ≤ ((Matrix.stiefelHaarProb m r hrm).prod
        (Matrix.stiefelHaarProb n r hrn)).real
      {p | ∀ (Θ_init : Matrix (Fin r) (Fin r) ℝ) (T : ℕ),
        ((2 ^ 55 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
          (2 ^ 42 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
            Real.log (1 / ε) ≤ (T : ℝ)) →
        let s_T := asymRGDIter A η 1 ⟨p.1, p.2, Θ_init⟩ T
        asymPolarObj A s_T.X s_T.Y (asymTheta A 1 s_T) ≤ ε} := by
  intro hrm A ρ η p_lb
  have hpos := asymmetric_initialization_prob_pos hrA hrAr hrm hrn
  have hinit := asymmetric_initialization_stiefelHaarProb hrA hrAr hrm hrn hU hV
  let μ := (Matrix.stiefelHaarProb m r hrm).prod (Matrix.stiefelHaarProb n r hrn)
  let S₁ := Matrix.stiefelMatrixSet (Fin m) (Fin r)
  let S₂ := Matrix.stiefelMatrixSet (Fin n) (Fin r)
  have hS₁ : Matrix.stiefelHaarProb m r hrm S₁ = 1 := by
    rw [show S₁ = {X : Matrix (Fin m) (Fin r) ℝ | Xᵀ * X = 1} from by
      ext X; simp only [S₁, Set.mem_ofPred_eq, mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]]
    exact Matrix.stiefelHaarProb_orthonormalCols m r hrm
  have hS₂ : Matrix.stiefelHaarProb n r hrn S₂ = 1 := by
    rw [show S₂ = {Y : Matrix (Fin n) (Fin r) ℝ | Yᵀ * Y = 1} from by
      ext Y; simp only [S₂, Set.mem_ofPred_eq, mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]]
    exact Matrix.stiefelHaarProb_orthonormalCols n r hrn
  have hae : ∀ᵐ p ∂μ, p.1 ∈ S₁ ∧ p.2 ∈ S₂ := by
    have hprod1 : μ (S₁ ×ˢ S₂) = 1 := by simp only [μ, Measure.prod_prod, hS₁, hS₂, mul_one]
    have hmeas : MeasurableSet (S₁ ×ˢ S₂) :=
      (Matrix.isClosed_stiefelMatrixSet (Fin m) (Fin r)).measurableSet.prod
        (Matrix.isClosed_stiefelMatrixSet (Fin n) (Fin r)).measurableSet
    rw [← prob_compl_eq_zero_iff hmeas] at hprod1; exact ae_iff.mpr hprod1
  have hle : μ {p |
      ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * p.1).singularValue (rA - 1) ∧
      ((r : ℝ) - rA) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * p.1).singularValue (rA - 1) ∧
      ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (n : ℝ) * r) ≤ (Vᵀ * p.2).singularValue (rA - 1) ∧
      ((r : ℝ) - rA) / Real.sqrt (5184 * (n : ℝ) * r) ≤ (Vᵀ * p.2).singularValue (rA - 1)} ≤
      μ {p | ∀ (Θ_init : Matrix (Fin r) (Fin r) ℝ) (T : ℕ),
        ((2 ^ 55 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
          (2 ^ 42 : ℝ) * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
            Real.log (1 / ε) ≤ (T : ℝ)) →
        let s_T := asymRGDIter A η 1 ⟨p.1, p.2, Θ_init⟩ T
        asymPolarObj A s_T.X s_T.Y (asymTheta A 1 s_T) ≤ ε} := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with p ⟨hp1, hp2⟩ hpi Θ_init T hT
    obtain ⟨-, hX, -, hY⟩ := hpi
    exact asymRGD_convergence_of_init hrA hrAr hrn hnm h2rA hU hV hκ hσ_lo hσ_hi
      (s₀ := ⟨p.1, p.2, Θ_init⟩) hp1 hp2 hX hY hε0 hε1 hT
  exact ⟨hpos, hinit.trans (ENNReal.toReal_mono (measure_ne_top μ _) hle)⟩

/-- **Global Convergence (`thm.convergence`, existential constants)**. -/
theorem asymRGD_global_convergence_stiefelHaarProb_exists :
    ∃ c_η C₁ C₂ : ℝ, 0 < c_η ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n r rA : ℕ}, 1 ≤ rA → rA < r → ∀ (hrn : r ≤ n) (hnm : n ≤ m), 2 * rA ≤ n →
        ∀ {U : Matrix (Fin m) (Fin rA) ℝ} {V : Matrix (Fin n) (Fin rA) ℝ},
          U ∈ stiefelMatrixSet (Fin m) (Fin rA) → V ∈ stiefelMatrixSet (Fin n) (Fin rA) →
          ∀ {σ : Fin rA → ℝ} {κ : ℝ}, 1 ≤ κ → (∀ i, κ⁻¹ ≤ σ i) → (∀ i, σ i ≤ 1) →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            let hrm : r ≤ m := hrn.trans hnm; let A := U * diagonal σ * Vᵀ
            let ρ := min (1 / (m : ℝ)) (((r : ℝ) - rA) ^ 2 / ((m : ℝ) * r))
            let η := c_η * ρ * ((r : ℝ) - rA) ^ 2 / ((r : ℝ) ^ 2 * κ ^ 2 * m)
            let p_lb := 1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) -
              2 * (1 / 4 : ℝ) ^ (r - rA + 1)
            0 < p_lb ∧ p_lb ≤ ((Matrix.stiefelHaarProb m r hrm).prod
                (Matrix.stiefelHaarProb n r hrn)).real
              {p | ∀ (Θ_init : Matrix (Fin r) (Fin r) ℝ) (T : ℕ),
                (C₁ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * rA * κ ^ 4 / (ρ ^ 2 * ((r : ℝ) - rA) ^ 4)) +
                  C₂ * ((m : ℝ) ^ 2 * (r : ℝ) ^ 3 * κ ^ 4 / (ρ * ((r : ℝ) - rA) ^ 4)) *
                    Real.log (1 / ε) ≤ (T : ℝ)) →
                let s_T := asymRGDIter A η 1 ⟨p.1, p.2, Θ_init⟩ T
                asymPolarObj A s_T.X s_T.Y (asymTheta A 1 s_T) ≤ ε} := by
  refine ⟨1 / 2 ^ 28, 2 ^ 55, 2 ^ 42, by norm_num, by norm_num, by norm_num, ?_⟩
  intro _ _ _ _ hrA hrAr hrn hnm h2rA _ _ hU hV _ _ hκ hσ_lo hσ_hi _ hε0 hε1
  exact asymRGD_global_convergence_stiefelHaarProb hrA hrAr hrn hnm h2rA hU hV
    hκ hσ_lo hσ_hi hε0 hε1

private lemma singularValue_eq_one_of_mul_transpose_eq_one {rA r : ℕ}
    {M : Matrix (Fin rA) (Fin r) ℝ} (hM : M * Mᵀ = 1) (k : Fin rA) : M.singularValue k = 1 := by
  have hM' : M * Mᴴ = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hM
  have hH0 := Matrix.posSemidef_self_mul_conjTranspose M
  have h1 : (1 - M * Mᴴ).PosSemidef := by rw [hM', sub_self]; exact Matrix.PosSemidef.zero
  have hle := eigenvalues₀_le_one_of_one_sub_psd hH0.isHermitian h1
  have hsum : ∑ i, (1 - hH0.isHermitian.eigenvalues₀ i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← trace_eq_sum_eigenvalues₀ hH0.isHermitian, hM', trace_one,
      Fintype.card_fin, sub_self]
  have heig : hH0.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin rA).symm k) = 1 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)).mp hsum
      (Fin.cast (Fintype.card_fin rA).symm k) (Finset.mem_univ _)
    linarith
  have hsq : M.singularValue k ^ 2 = 1 := by
    rw [singularValue_sq_eq_eigenvalues₀_mul_transpose M k]
    simpa only [conjTranspose_eq_transpose_of_trivial] using heig
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [singularValue_nonneg M k])

/-- **Joint Non-Vacuity Witness** (`m = 4, n = 4, r = 3, rA = 2, κ = 2`, `ε = 1/4`). -/
theorem asymRGD_joint_hypotheses_inhabited :
    ∃ (U : Matrix (Fin 4) (Fin 2) ℝ) (V : Matrix (Fin 4) (Fin 2) ℝ) (σ : Fin 2 → ℝ)
      (s₀ : AsymRGDState (Fin 4) (Fin 4) (Fin 3)),
      U ∈ stiefelMatrixSet (Fin 4) (Fin 2) ∧ V ∈ stiefelMatrixSet (Fin 4) (Fin 2) ∧
      (∀ i, (2 : ℝ)⁻¹ ≤ σ i ∧ σ i ≤ 1) ∧
      s₀.X ∈ stiefelMatrixSet (Fin 4) (Fin 3) ∧ s₀.Y ∈ stiefelMatrixSet (Fin 4) (Fin 3) ∧
      ((3 : ℝ) - 2) / Real.sqrt (5184 * 4 * 3) ≤ (Uᵀ * s₀.X).singularValue (2 - 1) ∧
      ((3 : ℝ) - 2) / Real.sqrt (5184 * 4 * 3) ≤ (Vᵀ * s₀.Y).singularValue (2 - 1) ∧
      0 < 1 - Real.exp (-(4 : ℝ) / 2) - Real.exp (-(4 : ℝ) / 2) -
        2 * (1 / 4 : ℝ) ^ (3 - 2 + 1) ∧
      (∀ T : ℕ,
        let ρ := min (1 / (4 : ℝ)) (((3 : ℝ) - 2) ^ 2 / ((4 : ℝ) * 3))
        (2 ^ 55 : ℝ) * ((4 : ℝ) ^ 2 * (3 : ℝ) ^ 3 * 2 * (2 : ℝ) ^ 4 /
            (ρ ^ 2 * ((3 : ℝ) - 2) ^ 4)) +
          (2 ^ 42 : ℝ) * ((4 : ℝ) ^ 2 * (3 : ℝ) ^ 3 * (2 : ℝ) ^ 4 /
            (ρ * ((3 : ℝ) - 2) ^ 4)) * Real.log (1 / (1 / 4 : ℝ)) ≤ (T : ℝ) →
        let A := U * diagonal σ * Vᵀ
        let η := (1 / 2 ^ 28 : ℝ) * ρ * ((3 : ℝ) - 2) ^ 2 / ((3 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * 4)
        let s_T := asymRGDIter A η 1 s₀ T
        asymPolarObj A s_T.X s_T.Y (asymTheta A 1 s_T) ≤ 1 / 4) := by
  let U : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let X₀ : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let σ : Fin 2 → ℝ := ![1, 1 / 2]; let s₀ : AsymRGDState (Fin 4) (Fin 4) (Fin 3) := ⟨X₀, X₀, 0⟩
  have hU : U ∈ stiefelMatrixSet (Fin 4) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext a b
    simp only [U, transpose_apply, of_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> norm_num
  have hX₀ : X₀ ∈ stiefelMatrixSet (Fin 4) (Fin 3) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext a b
    simp only [X₀, transpose_apply, of_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> norm_num
  have hσ : ∀ i, (2 : ℝ)⁻¹ ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hinit : ((3 : ℝ) - 2) / Real.sqrt (5184 * 4 * 3) ≤ (Uᵀ * X₀).singularValue (2 - 1) := by
    have hgram : (Uᵀ * X₀) * (Uᵀ * X₀)ᵀ = 1 := by
      ext a b; simp only [U, X₀, transpose_apply, of_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_four]; fin_cases a <;> fin_cases b <;> norm_num
    rw [show (2 - 1 : ℕ) = (⟨1, by norm_num⟩ : Fin 2).1 from rfl,
      singularValue_eq_one_of_mul_transpose_eq_one hgram ⟨1, by norm_num⟩]
    exact div_le_one_of_le₀ ((by norm_num : (3 : ℝ) - 2 ≤ 1).trans
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))) (Real.sqrt_nonneg _)
  refine ⟨U, U, σ, s₀, hU, hU, hσ, hX₀, hX₀, hinit, hinit,
    asymmetric_initialization_prob_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun T hT ↦ ?_⟩
  have hT' :
      let ρ := min (1 / ((4 : ℕ) : ℝ))
        ((((3 : ℕ) : ℝ) - (2 : ℕ)) ^ 2 / (((4 : ℕ) : ℝ) * (3 : ℕ)))
      (2 ^ 55 : ℝ) * (((4 : ℕ) : ℝ) ^ 2 * ((3 : ℕ) : ℝ) ^ 3 * (2 : ℕ) * (2 : ℝ) ^ 4 /
          (ρ ^ 2 * (((3 : ℕ) : ℝ) - (2 : ℕ)) ^ 4)) +
        (2 ^ 42 : ℝ) * (((4 : ℕ) : ℝ) ^ 2 * ((3 : ℕ) : ℝ) ^ 3 * (2 : ℕ) ^ 4 /
          (ρ * (((3 : ℕ) : ℝ) - (2 : ℕ)) ^ 4)) * Real.log (1 / (1 / 4 : ℝ)) ≤ (T : ℝ) := by
    simpa only [Nat.cast_ofNat] using hT
  exact @asymRGD_convergence_of_init 4 4 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) U hU U hU σ 2 (by norm_num) (fun i ↦ (hσ i).1)
    (fun i ↦ (hσ i).2) s₀ hX₀ hX₀ hinit hinit (1 / 4) (by norm_num) (by norm_num) T hT'

end GlobalConvergence
end Papers.arxiv_2506_03133
