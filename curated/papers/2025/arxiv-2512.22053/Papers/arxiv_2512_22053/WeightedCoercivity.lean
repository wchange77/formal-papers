/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22053.AsymptoticZeros
public import Papers.arxiv_2512_22053.FunctionNorms
public import Papers.arxiv_2512_22053.MininormEndpointDeriv

import Papers.arxiv_2512_22053.MatrixMininorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Weighted $L^1$ Coercivity Inequalities for Singular Matrix Families

This module proves the weighted integral coercivity estimates for `Matrix.toEuclideanLin` on
closed intervals `[a, b]` used in `arXiv:2512.22053v1` (`main.tex`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General interior-compactness coercivity**:
   `Papers.arxiv_2512_22053.exists_pos_l1Norm_mulVec_ge_of_ker_eq_bot` establishes
   $\|A r\|_{i,a,b} \ge \lambda \|r\|_{i,a,b}$ for continuous $n \times l$ families ($l \ne 0$)
   having trivial kernel on $(a, b)$ and continuous functions $r$ with
   $\|r\|_{i,a,b} \ge \alpha \|r\|_{a,b}$.
2. **Lemma 1**:
   `Papers.arxiv_2512_22053.l1Norm_mulVec_ge_of_det_asymp` follows the paper's proof on $[a, b]$
   for square $C^1([a, b])$ matrix families nonsingular on $(a, b)$ with finite-order determinant
   asymptotics at boundary zeros, combining the adjugate lower bound
   $\mu(A(t)) \ge |\det A(t)| / \|\mathrm{adj}(A(t))\|$, interior compactness, and boundary-decay
   subtraction across the four boundary cases.
3. **Lemma 3**:
   `Papers.arxiv_2512_22053.l1Norm_mulVec_ge_of_det_transpose_mul_self_asymp` follows the
   paper's proof for rectangular $C^1([a, b])$ matrix families ($l \le n$, $l \ne 0$) with
   second-order Gram determinant zeros at endpoints, using the one-sided mininorm derivatives from
   `contDiffOn_mininorm_of_det_asymp_left` and `contDiffOn_mininorm_of_det_asymp_right`, interior
   compactness, and boundary-decay subtraction across the four boundary cases.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `exists_pos_l1Norm_mulVec_ge_of_ker_eq_bot`
* `l1Norm_mulVec_ge_of_det_asymp`
* `l1Norm_mulVec_ge_of_det_transpose_mul_self_asymp`

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 351–492: `l1Norm_mulVec_ge_of_det_asymp`.
  * Lines 759–885:
    `l1Norm_mulVec_ge_of_det_transpose_mul_self_asymp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_22053

open Filter Set Topology
open scoped InnerProductSpace Matrix

/-! ### 1. Continuity, Adjugate Bounds, and Interior-Compactness Coercivity -/

section InteriorCompactness

private noncomputable def toEuclideanCLMMap (n l : ℕ) :
    (Fin n → Fin l → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap (Matrix.of M).toEuclideanLin
      map_add' := fun A B ↦ by
        ext x i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext x i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }

private lemma continuousOn_toEuclideanCLM_rect {n l : ℕ} {S : Set ℝ}
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) S) :
    ContinuousOn (fun t ↦ LinearMap.toContinuousLinearMap (A t).toEuclideanLin) S :=
  (toEuclideanCLMMap n l).continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hA i j)

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {S : Set ℝ} (hg : ∀ j ∈ s, ContinuousOn (g j) S) :
    ContinuousOn (fun t ↦ ∑ j ∈ s, g j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ j ∈ insert a s, g j t) = fun t ↦ g a t + ∑ j ∈ s, g j t := by
      ext t; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_prod_finset {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {S : Set ℝ} (hg : ∀ j ∈ s, ContinuousOn (g j) S) :
    ContinuousOn (fun t ↦ ∏ j ∈ s, g j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∏ j ∈ insert a s, g j t) = fun t ↦ g a t * ∏ j ∈ s, g j t := by
      ext t; rw [Finset.prod_insert ha]
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_det_of_entry_continuousOn {n : ℕ} {S : Set ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContinuousOn (fun t ↦ M t i j) S) :
    ContinuousOn (fun t ↦ (M t).det) S := by
  have heq : (fun t ↦ (M t).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M t (σ i) i := by
    ext t
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuousOn_sum_finset Finset.univ fun σ _ ↦
    continuousOn_const.mul (continuousOn_prod_finset Finset.univ fun i _ ↦ hM (σ i) i)

section
open scoped Matrix.Norms.L2Operator

private lemma exists_l2OpNorm_adjugate_bound {n : ℕ} [NeZero n] {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b)) :
    ∃ K > 0, ∀ t ∈ Set.Icc a b, ‖(A t).adjugate‖ ≤ K := by
  classical
  have hadj_cont : ∀ i j : Fin n,
      ContinuousOn (fun t ↦ (A t).adjugate i j) (Set.Icc a b) := fun i j ↦ by
    have heq : (fun t ↦ (A t).adjugate i j) =
        fun t ↦ ((A t).updateRow j (Pi.single i 1)).det := by
      ext t; exact Matrix.adjugate_apply (A t) i j
    rw [heq]
    refine continuousOn_det_of_entry_continuousOn fun r s ↦ ?_
    by_cases hr : r = j
    · subst hr
      simpa only [Matrix.updateRow_self] using continuousOn_const
    · simpa only [Matrix.updateRow_ne hr] using hA r s
  have hex_entry : ∀ p : Fin n × Fin n, ∃ C : ℝ,
      ∀ t ∈ Set.Icc a b, |(A t).adjugate p.1 p.2| ≤ C := fun p ↦ by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
      (hadj_cont p.1 p.2).abs
    exact ⟨|(A t₀).adjugate p.1 p.2|, fun t ht ↦ ht₀ ht⟩
  choose C hC using hex_entry
  let K₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty C)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨(n : ℝ) * K₀, mul_pos hn_pos hK₀_pos, fun t ht ↦ ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hentry : ∀ i j : Fin n, ‖(A t).adjugate i j‖ ≤ K₀ := fun i j ↦ by
    rw [Real.norm_eq_abs]
    exact (hC (i, j) t ht).trans
      ((Finset.le_sup' C (Finset.mem_univ (i, j))).trans (le_max_right _ _))
  change ‖(Matrix.toEuclideanLin (A t).adjugate) x‖ ≤ (n : ℝ) * K₀ * ‖x‖
  simpa only [Fintype.card_fin] using
    Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := (A t).adjugate) hentry x

end

private lemma abs_ge_const_mul_abs_pow_of_hasAbsZeroAsympOrder
    {g : ℝ → ℝ} {c : ℝ} {ν : ℕ} {h : ℝ} {S : Set ℝ}
    (hasymp : HasAbsZeroAsympOrder g c ν h S) (hh : h ≠ 0) :
    ∃ M > 0, ∃ δ > 0, ∀ t ∈ S, |t - c| < δ → M * |t - c| ^ ν ≤ |g t| := by
  have hbound : {x : ℝ | ‖g (c + x) - h * |x| ^ ν‖ ≤ (|h| / 2) * ‖|x| ^ ν‖} ∈
      𝓝[{u : ℝ | c + u ∈ S}] 0 :=
    (hasAbsZeroAsympOrder_iff.mp hasymp).bound (half_pos (abs_pos.mpr hh))
  rw [Metric.mem_nhdsWithin_iff] at hbound
  obtain ⟨δ, hδ_pos, hδ⟩ := hbound
  refine ⟨|h| / 2, half_pos (abs_pos.mpr hh), δ, hδ_pos, fun t htS ht_lt ↦ ?_⟩
  have hu_ball : t - c ∈ Metric.ball (0 : ℝ) δ := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht_lt
  have hu_S : t - c ∈ {u : ℝ | c + u ∈ S} := by
    change c + (t - c) ∈ S
    simpa only [add_sub_cancel] using htS
  have h_ineq := hδ ⟨hu_ball, hu_S⟩
  have hadd : c + (t - c) = t := add_sub_cancel c t
  simp only [Set.mem_ofPred_eq, hadd, Real.norm_eq_abs, abs_pow, abs_abs] at h_ineq
  have hrev : |h| * |t - c| ^ ν - |g t| ≤ |g t - h * |t - c| ^ ν| := by
    calc |h| * |t - c| ^ ν - |g t|
        = |h * |t - c| ^ ν| - |g t| := by rw [abs_mul, abs_pow, abs_abs]
      _ ≤ |h * |t - c| ^ ν - g t| := abs_sub_abs_le_abs_sub _ _
      _ = |g t - h * |t - c| ^ ν| := abs_sub_comm _ _
  linarith

private lemma mininorm_ge_const_mul_sub_left_of_hasDerivWithinAt
    {μ : ℝ → ℝ} {a b d : ℝ} (hμa : μ a = 0) (hd : 0 < d)
    (hderiv : HasDerivWithinAt μ d (Set.Icc a b) a) :
    ∃ M > 0, ∃ δ > 0, ∀ t ∈ Set.Icc a b, t - a < δ → M * (t - a) ≤ μ t := by
  have ho : (fun t ↦ μ t - μ a - (t - a) • d) =o[𝓝[Set.Icc a b] a] fun t ↦ t - a :=
    hderiv.isLittleO
  have hbound : {t : ℝ | ‖μ t - μ a - (t - a) • d‖ ≤ (d / 2) * ‖t - a‖} ∈ 𝓝[Set.Icc a b] a :=
    ho.bound (half_pos hd)
  rw [Metric.mem_nhdsWithin_iff] at hbound
  obtain ⟨δ, hδ_pos, hδ⟩ := hbound
  refine ⟨d / 2, half_pos hd, δ, hδ_pos, fun t ht hta ↦ ?_⟩
  have hnonneg : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have ht_ball : t ∈ Metric.ball a δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hnonneg] using hta
  have h_ineq := hδ ⟨ht_ball, ht⟩
  simp only [Set.mem_ofPred_eq, hμa, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg hnonneg] at h_ineq
  have hle : d * (t - a) - μ t ≤ |μ t - (t - a) * d| := by
    rw [abs_sub_comm, mul_comm d (t - a)]
    exact le_abs_self _
  linarith

private lemma mininorm_ge_const_mul_sub_right_of_hasDerivWithinAt
    {μ : ℝ → ℝ} {a b d : ℝ} (hμb : μ b = 0) (hd : 0 < d)
    (hderiv : HasDerivWithinAt μ (-d) (Set.Icc a b) b) :
    ∃ M > 0, ∃ δ > 0, ∀ t ∈ Set.Icc a b, b - t < δ → M * (b - t) ≤ μ t := by
  have ho : (fun t ↦ μ t - μ b - (t - b) • (-d)) =o[𝓝[Set.Icc a b] b] fun t ↦ t - b :=
    hderiv.isLittleO
  have hbound : {t : ℝ | ‖μ t - μ b - (t - b) • (-d)‖ ≤ (d / 2) * ‖t - b‖} ∈
      𝓝[Set.Icc a b] b :=
    ho.bound (half_pos hd)
  rw [Metric.mem_nhdsWithin_iff] at hbound
  obtain ⟨δ, hδ_pos, hδ⟩ := hbound
  refine ⟨d / 2, half_pos hd, δ, hδ_pos, fun t ht hbt ↦ ?_⟩
  have hbt_nonneg : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have ht_ball : t ∈ Metric.ball b δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg hbt_nonneg]
    exact hbt
  have h_ineq := hδ ⟨ht_ball, ht⟩
  have hnorm_tb : ‖t - b‖ = b - t := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hbt_nonneg]
  have hsmul : (t - b) • (-d) = d * (b - t) := by
    rw [smul_eq_mul]; ring
  simp only [Set.mem_ofPred_eq] at h_ineq
  rw [hμb, sub_zero, hsmul, hnorm_tb, Real.norm_eq_abs] at h_ineq
  have hle : d * (b - t) - μ t ≤ |μ t - d * (b - t)| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

private lemma min_mininorm_pos_of_compact_pos {n l : ℕ} {u v : ℝ} (huv : u ≤ v)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc u v))
    (hμ_pos : ∀ t ∈ Set.Icc u v, 0 < mininorm (A t)) :
    ∃ m > 0, ∀ t ∈ Set.Icc u v, m ≤ mininorm (A t) := by
  have hμ_cont : ContinuousOn (fun t ↦ mininorm (A t)) (Set.Icc u v) :=
    continuous_mininorm.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hA i j)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr huv) hμ_cont
  exact ⟨mininorm (A t₀), hμ_pos t₀ ht₀_mem, fun t ht ↦ ht₀_min ht⟩

private lemma l1NormOn_mul_le_mulVec_of_mininorm_ge {n l : ℕ} {a b u v K : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    {r : ℝ → EuclideanSpace ℝ (Fin l)} (hr : ContinuousOn r (Set.Icc a b))
    (hmin : ∀ t ∈ Set.Icc u v, K ≤ mininorm (A t)) :
    K * l1NormOn u v r ≤ l1NormOn u v (fun t ↦ (A t).toEuclideanLin (r t)) := by
  have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
  have hAr_cont : ContinuousOn (fun t ↦ (A t).toEuclideanLin (r t)) (Set.Icc u v) :=
    ((continuousOn_toEuclideanCLM_rect hA).clm_apply hr).mono hsub
  rw [l1NormOn_def, l1NormOn_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on huv
    (((hr.mono hsub).norm).const_mul K |>.intervalIntegrable_of_Icc huv)
    (hAr_cont.norm.intervalIntegrable_of_Icc huv)
    fun t ht ↦ (mul_le_mul_of_nonneg_right (hmin t ht) (norm_nonneg (r t))).trans
      (mininorm_mul_norm_le_norm_toEuclideanLin (A t) (r t))

private lemma l1Norm_mulVec_ge_of_compact_mininorm
    {n l : ℕ} [NeZero l] {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    (hker : ∀ t ∈ Set.Icc a b, LinearMap.ker (A t).toEuclideanLin = ⊥) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn r (Set.Icc a b) →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  obtain ⟨m, hm_pos, hm_min⟩ := min_mininorm_pos_of_compact_pos hab hA
    fun t ht ↦ (mininorm_pos_iff_ker_eq_bot (A t)).mpr (hker t ht)
  exact ⟨m, hm_pos, fun r hr_cont ↦
    l1NormOn_mul_le_mulVec_of_mininorm_ge le_rfl hab le_rfl hA hr_cont hm_min⟩

private lemma l1Norm_mulVec_ge_of_ker_eq_bot_at_scale
    {n l : ℕ} [NeZero l] {a b c α : ℝ} (hab : a < b) (hc_pos : 0 < c)
    (hmid_le : a + c ≤ b - c) (hc_le_α : c ≤ α / 4)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    (hker : ∀ t ∈ Set.Ioo a b, LinearMap.ker (A t).toEuclideanLin = ⊥) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn r (Set.Icc a b) →
      α * supNormOn a b r ≤ l1NormOn a b r →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  have hsub_Ioo : Set.Icc (a + c) (b - c) ⊆ Set.Ioo a b := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_Icc : Set.Icc (a + c) (b - c) ⊆ Set.Icc a b := hsub_Ioo.trans Set.Ioo_subset_Icc_self
  obtain ⟨m, hm_pos, hm_bound⟩ := l1Norm_mulVec_ge_of_compact_mininorm hmid_le
    (fun i j ↦ (hA i j).mono hsub_Icc) (fun t ht ↦ hker t (hsub_Ioo ht))
  refine ⟨m / 2, half_pos hm_pos, fun r hr_cont hr_sup ↦ ?_⟩
  have hAr_cont : ContinuousOn (fun t ↦ (A t).toEuclideanLin (r t)) (Set.Icc a b) :=
    (continuousOn_toEuclideanCLM_rect hA).clm_apply hr_cont
  have h_mono := l1NormOn_mono_Icc (by linarith) hmid_le (by linarith) hAr_cont
  have h_mid := hm_bound r (hr_cont.mono hsub_Icc)
  have hsplit1 := l1NormOn_split (c := a + c) ⟨by linarith, by linarith⟩ hr_cont
  have hsplit2 := l1NormOn_split (c := b - c) ⟨hmid_le, by linarith⟩
    (hr_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
  have htail_bound : c * supNormOn a b r ≤ (1 / 4 : ℝ) * l1NormOn a b r :=
    (mul_le_mul_of_nonneg_right hc_le_α (supNormOn_nonneg hab.le r)).trans
      (by rw [show α / 4 * supNormOn a b r = 1 / 4 * (α * supNormOn a b r) by ring]; gcongr)
  have htail_sub : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → v - u = c →
      l1NormOn u v r ≤ (1 / 4 : ℝ) * l1NormOn a b r := fun {u v} hau huv hvb hvu ↦
    calc l1NormOn u v r ≤ c * supNormOn u v r := by
          simpa [hvu] using l1NormOn_le_sub_mul_supNormOn huv
            (hr_cont.mono (Set.Icc_subset_Icc hau hvb))
      _ ≤ c * supNormOn a b r :=
          mul_le_mul_of_nonneg_left (supNormOn_mono_Icc hau huv hvb hr_cont) hc_pos.le
      _ ≤ (1 / 4 : ℝ) * l1NormOn a b r := htail_bound
  have htail_left : l1NormOn a (a + c) r ≤ (1 / 4 : ℝ) * l1NormOn a b r :=
    htail_sub le_rfl (by linarith) (by linarith) (by ring)
  have htail_right : l1NormOn (b - c) b r ≤ (1 / 4 : ℝ) * l1NormOn a b r :=
    htail_sub (by linarith) (by linarith) le_rfl (by ring)
  have hmid_l1 : (1 / 2 : ℝ) * l1NormOn a b r ≤ l1NormOn (a + c) (b - c) r := by linarith
  calc (m / 2) * l1NormOn a b r
      = m * ((1 / 2 : ℝ) * l1NormOn a b r) := by ring
    _ ≤ m * l1NormOn (a + c) (b - c) r := mul_le_mul_of_nonneg_left hmid_l1 hm_pos.le
    _ ≤ l1NormOn (a + c) (b - c) (fun t ↦ (A t).toEuclideanLin (r t)) := h_mid
    _ ≤ l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := h_mono

/-- Core interior-compactness coercivity theorem: if `A : ℝ → Matrix (Fin n) (Fin l) ℝ` (`l ≠ 0`)
is continuous on `[a, b]` (`a < b`) and has trivial kernel everywhere on `(a, b)`, then for any
`α > 0` there is `lam > 0` (depending only on `A` and `α`) such that
`lam * ‖r‖_{i,a,b} ≤ ‖Ar‖_{i,a,b}` whenever `r` is continuous and `‖r‖_{i,a,b} ≥ α ‖r‖_{a,b}`. -/
theorem exists_pos_l1Norm_mulVec_ge_of_ker_eq_bot
    {n l : ℕ} [NeZero l] {a b : ℝ} (hab : a < b)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    (hker : ∀ t ∈ Set.Ioo a b, LinearMap.ker (A t).toEuclideanLin = ⊥)
    {α : ℝ} (hα : 0 < α) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn r (Set.Icc a b) →
      α * supNormOn a b r ≤ l1NormOn a b r →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  let c : ℝ := min ((b - a) / 4) (α / 4)
  have hc_pos : 0 < c := lt_min (div_pos (sub_pos.mpr hab) (by norm_num)) (div_pos hα (by norm_num))
  have hc_le_ba : c ≤ (b - a) / 4 := min_le_left _ _
  exact l1Norm_mulVec_ge_of_ker_eq_bot_at_scale hab hc_pos (by linarith) (min_le_right _ _) hA hker

end InteriorCompactness

/-! ### 2. Boundary-Decay Partition and Subtraction Core -/

section BoundaryDecayCoercivity

private lemma l1NormOn_mulVec_le_of_left_decay
    {n l : ℕ} {a b c α γ κ : ℝ} (hab : a < b) (hc_pos : 0 < c) (hcb : a + c ≤ b)
    (hcγ : c < γ) (hα : 0 < α) (hκ : 0 < κ) (ν : ℕ)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    {r : ℝ → EuclideanSpace ℝ (Fin l)} (hr : ContinuousOn r (Set.Icc a b))
    (hsup : α * supNormOn a b r ≤ l1NormOn a b r)
    (hleft : ∀ t ∈ Set.Icc a b ∩ Set.Ico a (a + γ),
      ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (t - a) ^ ν * supNormOn a b r) :
    l1NormOn a (a + c) (fun t ↦ (A t).toEuclideanLin (r t)) ≤
      (κ * c ^ (ν + 1) / α) * l1NormOn a b r := by
  have hAr_cont : ContinuousOn (fun t ↦ (A t).toEuclideanLin (r t)) (Set.Icc a (a + c)) :=
    ((continuousOn_toEuclideanCLM_rect hA).clm_apply hr).mono (Set.Icc_subset_Icc_right hcb)
  have h_sup_nn : 0 ≤ supNormOn a b r := supNormOn_nonneg hab.le r
  have hpt : ∀ t ∈ Set.Icc a (a + c),
      ‖(A t).toEuclideanLin (r t)‖ ≤ κ * c ^ ν * supNormOn a b r := fun t ht ↦ by
    have ht_ab : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hcb⟩
    have ht_γ : t ∈ Set.Ico a (a + γ) := ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
    have hpow : (t - a) ^ ν ≤ c ^ ν :=
      pow_le_pow_left₀ (sub_nonneg.mpr ht.1) (by linarith [ht.2]) ν
    calc ‖(A t).toEuclideanLin (r t)‖
        ≤ κ * (t - a) ^ ν * supNormOn a b r := hleft t ⟨ht_ab, ht_γ⟩
      _ ≤ κ * c ^ ν * supNormOn a b r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hκ.le) h_sup_nn
  have hint : l1NormOn a (a + c) (fun t ↦ (A t).toEuclideanLin (r t)) ≤
      κ * c ^ (ν + 1) * supNormOn a b r := by
    rw [l1NormOn_def]
    calc ∫ t in a..(a + c), ‖(A t).toEuclideanLin (r t)‖
        ≤ ∫ _ in a..(a + c), κ * c ^ ν * supNormOn a b r :=
          intervalIntegral.integral_mono_on (by linarith)
            (hAr_cont.norm.intervalIntegrable_of_Icc (by linarith))
            intervalIntegrable_const hpt
      _ = κ * c ^ (ν + 1) * supNormOn a b r := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, pow_succ]
          ring
  have hsup_div : supNormOn a b r ≤ l1NormOn a b r / α := (le_div_iff₀ hα).mpr
    (by simpa only [mul_comm] using hsup)
  calc l1NormOn a (a + c) (fun t ↦ (A t).toEuclideanLin (r t))
      ≤ κ * c ^ (ν + 1) * supNormOn a b r := hint
    _ ≤ κ * c ^ (ν + 1) * (l1NormOn a b r / α) :=
        mul_le_mul_of_nonneg_left hsup_div (by positivity)
    _ = (κ * c ^ (ν + 1) / α) * l1NormOn a b r := by ring

private lemma l1NormOn_mulVec_le_of_right_decay
    {n l : ℕ} {a b c α γ κ : ℝ} (hab : a < b) (hc_pos : 0 < c) (hac : a ≤ b - c)
    (hcγ : c < γ) (hα : 0 < α) (hκ : 0 < κ) (ν : ℕ)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    {r : ℝ → EuclideanSpace ℝ (Fin l)} (hr : ContinuousOn r (Set.Icc a b))
    (hsup : α * supNormOn a b r ≤ l1NormOn a b r)
    (hright : ∀ t ∈ Set.Icc a b ∩ Set.Ioc (b - γ) b,
      ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (b - t) ^ ν * supNormOn a b r) :
    l1NormOn (b - c) b (fun t ↦ (A t).toEuclideanLin (r t)) ≤
      (κ * c ^ (ν + 1) / α) * l1NormOn a b r := by
  have hAr_cont : ContinuousOn (fun t ↦ (A t).toEuclideanLin (r t)) (Set.Icc (b - c) b) :=
    ((continuousOn_toEuclideanCLM_rect hA).clm_apply hr).mono (Set.Icc_subset_Icc_left hac)
  have h_sup_nn : 0 ≤ supNormOn a b r := supNormOn_nonneg hab.le r
  have hpt : ∀ t ∈ Set.Icc (b - c) b,
      ‖(A t).toEuclideanLin (r t)‖ ≤ κ * c ^ ν * supNormOn a b r := fun t ht ↦ by
    have ht_ab : t ∈ Set.Icc a b := ⟨hac.trans ht.1, ht.2⟩
    have ht_γ : t ∈ Set.Ioc (b - γ) b := ⟨by linarith [ht.1], ht.2⟩
    have hpow : (b - t) ^ ν ≤ c ^ ν :=
      pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]) ν
    calc ‖(A t).toEuclideanLin (r t)‖
        ≤ κ * (b - t) ^ ν * supNormOn a b r := hright t ⟨ht_ab, ht_γ⟩
      _ ≤ κ * c ^ ν * supNormOn a b r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hκ.le) h_sup_nn
  have hint : l1NormOn (b - c) b (fun t ↦ (A t).toEuclideanLin (r t)) ≤
      κ * c ^ (ν + 1) * supNormOn a b r := by
    rw [l1NormOn_def]
    calc ∫ t in (b - c)..b, ‖(A t).toEuclideanLin (r t)‖
        ≤ ∫ _ in (b - c)..b, κ * c ^ ν * supNormOn a b r :=
          intervalIntegral.integral_mono_on (by linarith)
            (hAr_cont.norm.intervalIntegrable_of_Icc (by linarith))
            intervalIntegrable_const hpt
      _ = κ * c ^ (ν + 1) * supNormOn a b r := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, pow_succ]
          ring
  have hsup_div : supNormOn a b r ≤ l1NormOn a b r / α := (le_div_iff₀ hα).mpr
    (by simpa only [mul_comm] using hsup)
  calc l1NormOn (b - c) b (fun t ↦ (A t).toEuclideanLin (r t))
      ≤ κ * c ^ (ν + 1) * supNormOn a b r := hint
    _ ≤ κ * c ^ (ν + 1) * (l1NormOn a b r / α) :=
        mul_le_mul_of_nonneg_left hsup_div (by positivity)
    _ = (κ * c ^ (ν + 1) / α) * l1NormOn a b r := by ring

private lemma l1NormOn_subinterval_r_le
    {l : ℕ} {a b u v c α : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hvu : v - u = c) (hc : 0 < c) (hα : 0 < α)
    {r : ℝ → EuclideanSpace ℝ (Fin l)} (hr : ContinuousOn r (Set.Icc a b))
    (hsup : α * supNormOn a b r ≤ l1NormOn a b r) :
    l1NormOn u v r ≤ (c / α) * l1NormOn a b r := by
  have hsup_div : supNormOn a b r ≤ l1NormOn a b r / α := (le_div_iff₀ hα).mpr
    (by simpa only [mul_comm] using hsup)
  calc l1NormOn u v r
      ≤ c * supNormOn u v r := by
        simpa only [hvu] using l1NormOn_le_sub_mul_supNormOn huv
          (hr.mono (Set.Icc_subset_Icc hau hvb))
    _ ≤ c * supNormOn a b r :=
        mul_le_mul_of_nonneg_left (supNormOn_mono_Icc hau huv hvb hr) hc.le
    _ ≤ c * (l1NormOn a b r / α) := mul_le_mul_of_nonneg_left hsup_div hc.le
    _ = (c / α) * l1NormOn a b r := by ring

private lemma coercivity_two_sided_of_endpoint_mininorm
    {n l : ℕ} {a b M_a δ_a M_b δ_b α γ κ : ℝ} (hab : a < b)
    (hM_a : 0 < M_a) (hδ_a : 0 < δ_a) (hM_b : 0 < M_b) (hδ_b : 0 < δ_b)
    (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (ν : ℕ)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    (hμ_Ioo : ∀ t ∈ Set.Ioo a b, 0 < mininorm (A t))
    (h_a : ∀ t ∈ Set.Icc a b, t ≠ a → t - a < δ_a → M_a * (t - a) ^ ν ≤ mininorm (A t))
    (h_b : ∀ t ∈ Set.Icc a b, t ≠ b → b - t < δ_b → M_b * (b - t) ^ ν ≤ mininorm (A t)) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn r (Set.Icc a b) →
      α * supNormOn a b r ≤ l1NormOn a b r →
      (∀ t ∈ Set.Icc a b ∩ Set.Ico a (a + γ),
        ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (t - a) ^ ν * supNormOn a b r) →
      (∀ t ∈ Set.Icc a b ∩ Set.Ioc (b - γ) b,
        ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (b - t) ^ ν * supNormOn a b r) →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  let δ : ℝ := min ((b - a) / 4) (min (γ / 2) (min 1 (min (δ_a / 2) (δ_b / 2))))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (half_pos hγ)
    (lt_min one_pos (lt_min (half_pos hδ_a) (half_pos hδ_b))))
  have hδ_ba : δ ≤ (b - a) / 4 := min_le_left _ _
  have hδ_γ : δ < γ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hγ)
  have hδ_one : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_a' : δ < δ_a := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))) (half_lt_self hδ_a)
  have hδ_b' : δ < δ_b := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))) (half_lt_self hδ_b)
  have hmid_Ioo : Set.Icc (a + δ) (b - δ) ⊆ Set.Ioo a b := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨m_mid, hm_mid_pos, hm_mid⟩ := min_mininorm_pos_of_compact_pos
    (by linarith : a + δ ≤ b - δ)
    (fun i j ↦ (hA i j).mono (hmid_Ioo.trans Set.Ioo_subset_Icc_self))
    (fun t ht ↦ hμ_Ioo t (hmid_Ioo ht))
  let M : ℝ := min M_a (min M_b m_mid)
  have hM_pos : 0 < M := lt_min hM_a (lt_min hM_b hm_mid_pos)
  let c : ℝ := min δ (α * M / (4 * (M + κ)))
  have hc_pos : 0 < c := lt_min hδ_pos (by positivity)
  have hc_le_δ : c ≤ δ := min_le_left _ _
  have hc_le1 : c ≤ 1 := hc_le_δ.trans hδ_one
  have hc_le_ba : c ≤ (b - a) / 4 := hc_le_δ.trans hδ_ba
  have hc_lt_γ : c < γ := hc_le_δ.trans_lt hδ_γ
  have hmid_le : a + c ≤ b - c := by linarith
  have hc_le_frac : c ≤ α * M / (4 * (M + κ)) := min_le_right _ _
  have hcoeff_le : 2 * c * (M + κ) / α ≤ M / 2 := by
    have hmul : c * (4 * (M + κ)) ≤ α * M := (le_div_iff₀ (by positivity)).mp hc_le_frac
    rw [div_le_div_iff₀ hα two_pos]
    linarith
  have hmin : ∀ t ∈ Set.Icc (a + c) (b - c), M * c ^ ν ≤ mininorm (A t) := fun t ht ↦ by
    have ht_Ioo : t ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_Icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht_Ioo
    rcases le_or_gt t (a + δ) with htl | htl
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hc_pos.le ν)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le (by linarith [ht.1]) ν)
          hM_a.le).trans (h_a t ht_Icc ht_Ioo.1.ne' (by linarith)))
    · rcases le_or_gt (b - δ) t with htr | htr
      · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
            (pow_nonneg hc_pos.le ν)).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le (by linarith [ht.2]) ν)
            hM_b.le).trans (h_b t ht_Icc ht_Ioo.2.ne (by linarith)))
      · exact (mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
          (pow_le_one₀ hc_pos.le hc_le1) (pow_nonneg hc_pos.le ν) hm_mid_pos.le).trans
          (by simpa only [mul_one] using hm_mid t ⟨htl.le, htr.le⟩)
  refine ⟨M * c ^ ν / 2, by positivity, fun r hr hsup hleft hright ↦ ?_⟩
  have hAr_cont : ContinuousOn (fun t ↦ (A t).toEuclideanLin (r t)) (Set.Icc a b) :=
    (continuousOn_toEuclideanCLM_rect hA).clm_apply hr
  have h_mid : M * c ^ ν * l1NormOn (a + c) (b - c) r ≤
      l1NormOn (a + c) (b - c) (fun t ↦ (A t).toEuclideanLin (r t)) :=
    l1NormOn_mul_le_mulVec_of_mininorm_ge (by linarith) hmid_le (by linarith) hA hr hmin
  have hleft_Ar := l1NormOn_mulVec_le_of_left_decay hab hc_pos (by linarith) hc_lt_γ hα hκ ν
    hA hr hsup hleft
  have hright_Ar := l1NormOn_mulVec_le_of_right_decay hab hc_pos (by linarith) hc_lt_γ hα hκ ν
    hA hr hsup hright
  have hleft_r := l1NormOn_subinterval_r_le le_rfl (by linarith : a ≤ a + c) (by linarith)
    (by ring) hc_pos hα hr hsup
  have hright_r := l1NormOn_subinterval_r_le (by linarith) (by linarith : b - c ≤ b) le_rfl
    (by ring) hc_pos hα hr hsup
  have hr_sp1 := l1NormOn_split (c := a + c) ⟨by linarith, by linarith⟩ hr
  have hr_sp2 := l1NormOn_split (c := b - c) ⟨hmid_le, by linarith⟩
    (hr.mono (Set.Icc_subset_Icc_left (by linarith)))
  have hAr_sp1 := l1NormOn_split (c := a + c) ⟨by linarith, by linarith⟩ hAr_cont
  have hAr_sp2 := l1NormOn_split (c := b - c) ⟨hmid_le, by linarith⟩
    (hAr_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
  have hL_nn : 0 ≤ l1NormOn a b r := l1NormOn_nonneg hab.le r
  have hLA_l_nn : 0 ≤ l1NormOn a (a + c) (fun t ↦ (A t).toEuclideanLin (r t)) :=
    l1NormOn_nonneg (by linarith) _
  have hLA_r_nn : 0 ≤ l1NormOn (b - c) b (fun t ↦ (A t).toEuclideanLin (r t)) :=
    l1NormOn_nonneg (by linarith) _
  have hmid_r_ge : l1NormOn a b r - 2 * (c / α) * l1NormOn a b r ≤
      l1NormOn (a + c) (b - c) r := by linarith
  calc (M * c ^ ν / 2) * l1NormOn a b r
      = (M / 2) * (c ^ ν * l1NormOn a b r) := by ring
    _ ≤ (M - 2 * c * (M + κ) / α) * (c ^ ν * l1NormOn a b r) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = M * c ^ ν * (l1NormOn a b r - 2 * (c / α) * l1NormOn a b r) -
          2 * (κ * c ^ (ν + 1) / α) * l1NormOn a b r := by rw [pow_succ]; ring
    _ ≤ M * c ^ ν * l1NormOn (a + c) (b - c) r -
          l1NormOn a (a + c) (fun t ↦ (A t).toEuclideanLin (r t)) -
          l1NormOn (b - c) b (fun t ↦ (A t).toEuclideanLin (r t)) := by
        have h1 := mul_le_mul_of_nonneg_left hmid_r_ge (by positivity : 0 ≤ M * c ^ ν)
        linarith
    _ ≤ l1NormOn (a + c) (b - c) (fun t ↦ (A t).toEuclideanLin (r t)) - 0 - 0 := by linarith
    _ ≤ l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by linarith

private lemma coercivity_left_of_endpoint_mininorm
    {n l : ℕ} {a b M_a δ_a α γ κ : ℝ} (hab : a < b)
    (hM_a : 0 < M_a) (hδ_a : 0 < δ_a) (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (ν : ℕ)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    (hμ_Ioc : ∀ t ∈ Set.Ioc a b, 0 < mininorm (A t))
    (h_a : ∀ t ∈ Set.Icc a b, t ≠ a → t - a < δ_a → M_a * (t - a) ^ ν ≤ mininorm (A t)) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn r (Set.Icc a b) →
      α * supNormOn a b r ≤ l1NormOn a b r →
      (∀ t ∈ Set.Icc a b ∩ Set.Ico a (a + γ),
        ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (t - a) ^ ν * supNormOn a b r) →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  let δ : ℝ := min ((b - a) / 2) (min (γ / 2) (min 1 (δ_a / 2)))
  have hδ_pos : 0 < δ := lt_min (by linarith)
    (lt_min (half_pos hγ) (lt_min one_pos (half_pos hδ_a)))
  have hδ_ba : δ ≤ (b - a) / 2 := min_le_left _ _
  have hδ_γ : δ < γ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hγ)
  have hδ_one : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_a' : δ < δ_a := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hδ_a)
  have hright_Ioc : Set.Icc (a + δ) b ⊆ Set.Ioc a b := fun t ht ↦
    ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨m_right, hm_right_pos, hm_right⟩ := min_mininorm_pos_of_compact_pos
    (by linarith : a + δ ≤ b)
    (fun i j ↦ (hA i j).mono (hright_Ioc.trans Set.Ioc_subset_Icc_self))
    (fun t ht ↦ hμ_Ioc t (hright_Ioc ht))
  let M : ℝ := min M_a m_right
  have hM_pos : 0 < M := lt_min hM_a hm_right_pos
  let c : ℝ := min δ (α * M / (2 * (M + κ)))
  have hc_pos : 0 < c := lt_min hδ_pos (by positivity)
  have hc_le_δ : c ≤ δ := min_le_left _ _
  have hc_le1 : c ≤ 1 := hc_le_δ.trans hδ_one
  have hc_le_ba : c ≤ (b - a) / 2 := hc_le_δ.trans hδ_ba
  have hc_lt_γ : c < γ := hc_le_δ.trans_lt hδ_γ
  have hmid_le : a + c ≤ b := by linarith
  have hc_le_frac : c ≤ α * M / (2 * (M + κ)) := min_le_right _ _
  have hcoeff_le : c * (M + κ) / α ≤ M / 2 := by
    have hmul : c * (2 * (M + κ)) ≤ α * M := (le_div_iff₀ (by positivity)).mp hc_le_frac
    rw [div_le_div_iff₀ hα two_pos]
    linarith
  have hmin : ∀ t ∈ Set.Icc (a + c) b, M * c ^ ν ≤ mininorm (A t) := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc a b := ⟨by linarith [ht.1], ht.2⟩
    have hat : t ≠ a := by linarith [ht.1]
    rcases le_or_gt t (a + δ) with htl | htl
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hc_pos.le ν)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le (by linarith [ht.1]) ν)
          hM_a.le).trans (h_a t ht_Icc hat (by linarith)))
    · exact (mul_le_mul (min_le_right _ _) (pow_le_one₀ hc_pos.le hc_le1)
        (pow_nonneg hc_pos.le ν) hm_right_pos.le).trans
        (by simpa only [mul_one] using hm_right t ⟨htl.le, ht.2⟩)
  refine ⟨M * c ^ ν / 2, by positivity, fun r hr hsup hleft ↦ ?_⟩
  have hAr_cont : ContinuousOn (fun t ↦ (A t).toEuclideanLin (r t)) (Set.Icc a b) :=
    (continuousOn_toEuclideanCLM_rect hA).clm_apply hr
  have h_mid : M * c ^ ν * l1NormOn (a + c) b r ≤
      l1NormOn (a + c) b (fun t ↦ (A t).toEuclideanLin (r t)) :=
    l1NormOn_mul_le_mulVec_of_mininorm_ge (by linarith) hmid_le le_rfl hA hr hmin
  have hleft_Ar := l1NormOn_mulVec_le_of_left_decay hab hc_pos hmid_le hc_lt_γ hα hκ ν
    hA hr hsup hleft
  have hleft_r := l1NormOn_subinterval_r_le le_rfl (by linarith : a ≤ a + c) hmid_le
    (by ring) hc_pos hα hr hsup
  have hr_sp := l1NormOn_split (c := a + c) ⟨by linarith, hmid_le⟩ hr
  have hAr_sp := l1NormOn_split (c := a + c) ⟨by linarith, hmid_le⟩ hAr_cont
  have hL_nn : 0 ≤ l1NormOn a b r := l1NormOn_nonneg hab.le r
  have hLA_l_nn : 0 ≤ l1NormOn a (a + c) (fun t ↦ (A t).toEuclideanLin (r t)) :=
    l1NormOn_nonneg (by linarith) _
  have hmid_r_ge : l1NormOn a b r - (c / α) * l1NormOn a b r ≤ l1NormOn (a + c) b r := by linarith
  calc (M * c ^ ν / 2) * l1NormOn a b r
      = (M / 2) * (c ^ ν * l1NormOn a b r) := by ring
    _ ≤ (M - c * (M + κ) / α) * (c ^ ν * l1NormOn a b r) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = M * c ^ ν * (l1NormOn a b r - (c / α) * l1NormOn a b r) -
          (κ * c ^ (ν + 1) / α) * l1NormOn a b r := by rw [pow_succ]; ring
    _ ≤ M * c ^ ν * l1NormOn (a + c) b r -
          l1NormOn a (a + c) (fun t ↦ (A t).toEuclideanLin (r t)) := by
        have h1 := mul_le_mul_of_nonneg_left hmid_r_ge (by positivity : 0 ≤ M * c ^ ν)
        linarith
    _ ≤ l1NormOn (a + c) b (fun t ↦ (A t).toEuclideanLin (r t)) - 0 := by linarith
    _ ≤ l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by linarith

private lemma coercivity_right_of_endpoint_mininorm
    {n l : ℕ} {a b M_b δ_b α γ κ : ℝ} (hab : a < b)
    (hM_b : 0 < M_b) (hδ_b : 0 < δ_b) (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (ν : ℕ)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b))
    (hμ_Ico : ∀ t ∈ Set.Ico a b, 0 < mininorm (A t))
    (h_b : ∀ t ∈ Set.Icc a b, t ≠ b → b - t < δ_b → M_b * (b - t) ^ ν ≤ mininorm (A t)) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn r (Set.Icc a b) →
      α * supNormOn a b r ≤ l1NormOn a b r →
      (∀ t ∈ Set.Icc a b ∩ Set.Ioc (b - γ) b,
        ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (b - t) ^ ν * supNormOn a b r) →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  let δ : ℝ := min ((b - a) / 2) (min (γ / 2) (min 1 (δ_b / 2)))
  have hδ_pos : 0 < δ := lt_min (by linarith)
    (lt_min (half_pos hγ) (lt_min one_pos (half_pos hδ_b)))
  have hδ_ba : δ ≤ (b - a) / 2 := min_le_left _ _
  have hδ_γ : δ < γ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hγ)
  have hδ_one : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_b' : δ < δ_b := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hδ_b)
  have hleft_Ico : Set.Icc a (b - δ) ⊆ Set.Ico a b := fun t ht ↦
    ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨m_left, hm_left_pos, hm_left⟩ := min_mininorm_pos_of_compact_pos
    (by linarith : a ≤ b - δ)
    (fun i j ↦ (hA i j).mono (hleft_Ico.trans Set.Ico_subset_Icc_self))
    (fun t ht ↦ hμ_Ico t (hleft_Ico ht))
  let M : ℝ := min m_left M_b
  have hM_pos : 0 < M := lt_min hm_left_pos hM_b
  let c : ℝ := min δ (α * M / (2 * (M + κ)))
  have hc_pos : 0 < c := lt_min hδ_pos (by positivity)
  have hc_le_δ : c ≤ δ := min_le_left _ _
  have hc_le1 : c ≤ 1 := hc_le_δ.trans hδ_one
  have hc_le_ba : c ≤ (b - a) / 2 := hc_le_δ.trans hδ_ba
  have hc_lt_γ : c < γ := hc_le_δ.trans_lt hδ_γ
  have hmid_le : a ≤ b - c := by linarith
  have hc_le_frac : c ≤ α * M / (2 * (M + κ)) := min_le_right _ _
  have hcoeff_le : c * (M + κ) / α ≤ M / 2 := by
    have hmul : c * (2 * (M + κ)) ≤ α * M := (le_div_iff₀ (by positivity)).mp hc_le_frac
    rw [div_le_div_iff₀ hα two_pos]
    linarith
  have hmin : ∀ t ∈ Set.Icc a (b - c), M * c ^ ν ≤ mininorm (A t) := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc a b := ⟨ht.1, by linarith [ht.2]⟩
    have htb : t ≠ b := by linarith [ht.2]
    rcases le_or_gt (b - δ) t with htr | htr
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hc_pos.le ν)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le (by linarith [ht.2]) ν)
          hM_b.le).trans (h_b t ht_Icc htb (by linarith)))
    · exact (mul_le_mul (min_le_left _ _) (pow_le_one₀ hc_pos.le hc_le1)
        (pow_nonneg hc_pos.le ν) hm_left_pos.le).trans
        (by simpa only [mul_one] using hm_left t ⟨ht.1, htr.le⟩)
  refine ⟨M * c ^ ν / 2, by positivity, fun r hr hsup hright ↦ ?_⟩
  have hAr_cont : ContinuousOn (fun t ↦ (A t).toEuclideanLin (r t)) (Set.Icc a b) :=
    (continuousOn_toEuclideanCLM_rect hA).clm_apply hr
  have h_mid : M * c ^ ν * l1NormOn a (b - c) r ≤
      l1NormOn a (b - c) (fun t ↦ (A t).toEuclideanLin (r t)) :=
    l1NormOn_mul_le_mulVec_of_mininorm_ge le_rfl hmid_le (by linarith) hA hr hmin
  have hright_Ar := l1NormOn_mulVec_le_of_right_decay hab hc_pos hmid_le hc_lt_γ hα hκ ν
    hA hr hsup hright
  have hright_r := l1NormOn_subinterval_r_le hmid_le (by linarith : b - c ≤ b) le_rfl
    (by ring) hc_pos hα hr hsup
  have hr_sp := l1NormOn_split (c := b - c) ⟨hmid_le, by linarith⟩ hr
  have hAr_sp := l1NormOn_split (c := b - c) ⟨hmid_le, by linarith⟩ hAr_cont
  have hL_nn : 0 ≤ l1NormOn a b r := l1NormOn_nonneg hab.le r
  have hLA_r_nn : 0 ≤ l1NormOn (b - c) b (fun t ↦ (A t).toEuclideanLin (r t)) :=
    l1NormOn_nonneg (by linarith) _
  have hmid_r_ge : l1NormOn a b r - (c / α) * l1NormOn a b r ≤ l1NormOn a (b - c) r := by linarith
  calc (M * c ^ ν / 2) * l1NormOn a b r
      = (M / 2) * (c ^ ν * l1NormOn a b r) := by ring
    _ ≤ (M - c * (M + κ) / α) * (c ^ ν * l1NormOn a b r) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = M * c ^ ν * (l1NormOn a b r - (c / α) * l1NormOn a b r) -
          (κ * c ^ (ν + 1) / α) * l1NormOn a b r := by rw [pow_succ]; ring
    _ ≤ M * c ^ ν * l1NormOn a (b - c) r -
          l1NormOn (b - c) b (fun t ↦ (A t).toEuclideanLin (r t)) := by
        have h1 := mul_le_mul_of_nonneg_left hmid_r_ge (by positivity : 0 ≤ M * c ^ ν)
        linarith
    _ ≤ l1NormOn a (b - c) (fun t ↦ (A t).toEuclideanLin (r t)) - 0 := by linarith
    _ ≤ l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by linarith

end BoundaryDecayCoercivity

/-! ### 3. Lemma 1: Square Case with General Asymptotic Determinant Zeros -/

section Lemma1Square

open scoped Matrix.Norms.L2Operator

private lemma lemma1_left_mininorm_bound {n : ℕ} [NeZero n] {a b K_adj h_a : ℝ} (hab : a < b)
    (hK : 0 < K_adj) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_nz : ∀ t ∈ Set.Ioo a b, (A t).det ≠ 0)
    (hK_adj : ∀ t ∈ Set.Icc a b, ‖(A t).adjugate‖ ≤ K_adj)
    {ν_a : ℕ} (ν : ℕ) (hν : ν_a ≤ ν) (hh_a : h_a ≠ 0)
    (hasy_a : HasAbsZeroAsympOrder (fun t ↦ (A t).det) a ν_a h_a (Set.Icc a b)) :
    ∃ M > 0, ∃ δ > 0,
      ∀ t ∈ Set.Icc a b, t ≠ a → t - a < δ → M * (t - a) ^ ν ≤ mininorm (A t) := by
  obtain ⟨M_a, hM_a_pos, δ_a, hδ_a_pos, h_a_bound⟩ :=
    abs_ge_const_mul_abs_pow_of_hasAbsZeroAsympOrder hasy_a hh_a
  refine ⟨M_a / K_adj, div_pos hM_a_pos hK, min 1 (min δ_a ((b - a) / 2)),
    lt_min one_pos (lt_min hδ_a_pos (half_pos (sub_pos.mpr hab))), fun t ht hta hlt ↦ ?_⟩
  have ht_Ioo : t ∈ Set.Ioo a b := ⟨ht.1.lt_of_ne' hta,
    by linarith [hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))]⟩
  have hnz := hA_nz t ht_Ioo
  have hta_pos : 0 < t - a := sub_pos.mpr ht_Ioo.1
  have hta_le1 : t - a ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
  have hdet_ge := h_a_bound t ht
    (by simpa only [abs_of_pos hta_pos] using
      hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [abs_of_pos hta_pos] at hdet_ge
  have hadj_div : |(A t).det| / K_adj ≤ mininorm (A t) :=
    (div_le_div_of_nonneg_left (abs_nonneg _) (l2OpNorm_adjugate_pos (A t) hnz)
      (hK_adj t ht)).trans (mininorm_ge_abs_det_div_l2OpNorm_adjugate (A t) hnz)
  calc (M_a / K_adj) * (t - a) ^ ν
      ≤ (M_a / K_adj) * (t - a) ^ ν_a := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hta_pos.le hta_le1 hν) (div_nonneg hM_a_pos.le hK.le)
    _ = (M_a * (t - a) ^ ν_a) / K_adj := by ring
    _ ≤ |(A t).det| / K_adj := div_le_div_of_nonneg_right hdet_ge hK.le
    _ ≤ mininorm (A t) := hadj_div

private lemma lemma1_right_mininorm_bound {n : ℕ} [NeZero n] {a b K_adj h_b : ℝ} (hab : a < b)
    (hK : 0 < K_adj) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_nz : ∀ t ∈ Set.Ioo a b, (A t).det ≠ 0)
    (hK_adj : ∀ t ∈ Set.Icc a b, ‖(A t).adjugate‖ ≤ K_adj)
    {ν_b : ℕ} (ν : ℕ) (hν : ν_b ≤ ν) (hh_b : h_b ≠ 0)
    (hasy_b : HasAbsZeroAsympOrder (fun t ↦ (A t).det) b ν_b h_b (Set.Icc a b)) :
    ∃ M > 0, ∃ δ > 0,
      ∀ t ∈ Set.Icc a b, t ≠ b → b - t < δ → M * (b - t) ^ ν ≤ mininorm (A t) := by
  obtain ⟨M_b, hM_b_pos, δ_b, hδ_b_pos, h_b_bound⟩ :=
    abs_ge_const_mul_abs_pow_of_hasAbsZeroAsympOrder hasy_b hh_b
  refine ⟨M_b / K_adj, div_pos hM_b_pos hK, min 1 (min δ_b ((b - a) / 2)),
    lt_min one_pos (lt_min hδ_b_pos (half_pos (sub_pos.mpr hab))), fun t ht htb hlt ↦ ?_⟩
  have ht_Ioo : t ∈ Set.Ioo a b :=
    ⟨by linarith [hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))], ht.2.lt_of_ne htb⟩
  have hnz := hA_nz t ht_Ioo
  have hbt_pos : 0 < b - t := sub_pos.mpr ht_Ioo.2
  have hbt_le1 : b - t ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
  have hdet_ge := h_b_bound t ht
    (by simpa only [abs_sub_comm, abs_of_pos hbt_pos] using
      hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [abs_sub_comm, abs_of_pos hbt_pos] at hdet_ge
  have hadj_div : |(A t).det| / K_adj ≤ mininorm (A t) :=
    (div_le_div_of_nonneg_left (abs_nonneg _) (l2OpNorm_adjugate_pos (A t) hnz)
      (hK_adj t ht)).trans (mininorm_ge_abs_det_div_l2OpNorm_adjugate (A t) hnz)
  calc (M_b / K_adj) * (b - t) ^ ν
      ≤ (M_b / K_adj) * (b - t) ^ ν_b := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hbt_pos.le hbt_le1 hν) (div_nonneg hM_b_pos.le hK.le)
    _ = (M_b * (b - t) ^ ν_b) / K_adj := by ring
    _ ≤ |(A t).det| / K_adj := div_le_div_of_nonneg_right hdet_ge hK.le
    _ ≤ mininorm (A t) := hadj_div

/-- Weighted $L^1$ integral coercivity for a square $C^1([a, b])$ matrix family `A` nonsingular
on `(a, b)` with finite-order determinant asymptotics at boundary zeros and matching boundary
decay on `r`. -/
theorem l1Norm_mulVec_ge_of_det_asymp
    {n : ℕ} {a b : ℝ} (hab : a < b)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) (Set.Icc a b))
    (hA_nz : ∀ t ∈ Set.Ioo a b, (A t).det ≠ 0)
    {ν_a ν_b : ℕ} {h_a h_b : ℝ}
    (ha_asymp : (A a).det = 0 →
      h_a ≠ 0 ∧ HasAbsZeroAsympOrder (fun t ↦ (A t).det) a ν_a h_a (Set.Icc a b))
    (hb_asymp : (A b).det = 0 →
      h_b ≠ 0 ∧ HasAbsZeroAsympOrder (fun t ↦ (A t).det) b ν_b h_b (Set.Icc a b))
    {α γ κ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn r (Set.Icc a b) →
      α * supNormOn a b r ≤ l1NormOn a b r →
      (((A a).det = 0 ∧ (A b).det = 0 ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ico a (a + γ),
            ‖(A t).toEuclideanLin (r t)‖ ≤
              κ * (t - a) ^ max ν_a ν_b * supNormOn a b r) ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ioc (b - γ) b,
            ‖(A t).toEuclideanLin (r t)‖ ≤
              κ * (b - t) ^ max ν_a ν_b * supNormOn a b r)) ∨
        ((A a).det ≠ 0 ∧ (A b).det = 0 ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ioc (b - γ) b,
            ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (b - t) ^ ν_b * supNormOn a b r)) ∨
        ((A a).det = 0 ∧ (A b).det ≠ 0 ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ico a (a + γ),
            ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (t - a) ^ ν_a * supNormOn a b r)) ∨
        ((A a).det ≠ 0 ∧ (A b).det ≠ 0)) →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, ?_⟩
    intro r hr hsup hcond
    have hr0 : ∀ t, r t = 0 := fun t ↦ Subsingleton.elim (r t) 0
    simp only [l1NormOn_def, hr0, map_zero, norm_zero, intervalIntegral.integral_zero, mul_zero,
      le_refl]
  · have : NeZero n := ⟨hn.ne'⟩
    have hA_cont : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b) :=
      fun i j ↦ (hA i j).continuousOn
    obtain ⟨K_adj, hK_adj_pos, hK_adj⟩ := exists_l2OpNorm_adjugate_bound hab.le hA_cont
    have hμ_pos_det : ∀ t, (A t).det ≠ 0 → 0 < mininorm (A t) := fun t hnz ↦ by
      rw [mininorm_pos_iff_ker_eq_bot, ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero,
        det_transpose_mul_self_sq]
      exact pow_ne_zero 2 hnz
    by_cases ha : (A a).det = 0 <;> by_cases hb : (A b).det = 0
    · obtain ⟨hh_a, hasy_a⟩ := ha_asymp ha
      obtain ⟨hh_b, hasy_b⟩ := hb_asymp hb
      obtain ⟨M_a, hM_a_pos, δ_a, hδ_a_pos, h_a_bound⟩ := lemma1_left_mininorm_bound hab
        hK_adj_pos hA_nz hK_adj (max ν_a ν_b) (le_max_left _ _) hh_a hasy_a
      obtain ⟨M_b, hM_b_pos, δ_b, hδ_b_pos, h_b_bound⟩ := lemma1_right_mininorm_bound hab
        hK_adj_pos hA_nz hK_adj (max ν_a ν_b) (le_max_right _ _) hh_b hasy_b
      obtain ⟨lam, hlam_pos, hbound⟩ := coercivity_two_sided_of_endpoint_mininorm hab hM_a_pos
        hδ_a_pos hM_b_pos hδ_b_pos hα hγ hκ (max ν_a ν_b) hA_cont
        (fun t ht ↦ hμ_pos_det t (hA_nz t ht)) h_a_bound h_b_bound
      refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
      rcases hcond with h1 | h2 | h3 | h4
      · exact hbound r hr hsup h1.2.2.1 h1.2.2.2
      · exact absurd ha h2.1
      · exact absurd hb h3.2.1
      · exact absurd ha h4.1
    · obtain ⟨hh_a, hasy_a⟩ := ha_asymp ha
      obtain ⟨M_a, hM_a_pos, δ_a, hδ_a_pos, h_a_bound⟩ := lemma1_left_mininorm_bound hab
        hK_adj_pos hA_nz hK_adj ν_a le_rfl hh_a hasy_a
      have hμ_Ioc : ∀ t ∈ Set.Ioc a b, 0 < mininorm (A t) := fun t ht ↦
        hμ_pos_det t
          (lt_or_eq_of_le ht.2 |>.elim (fun htb ↦ hA_nz t ⟨ht.1, htb⟩) fun htb ↦ htb ▸ hb)
      obtain ⟨lam, hlam_pos, hbound⟩ := coercivity_left_of_endpoint_mininorm hab hM_a_pos
        hδ_a_pos hα hγ hκ ν_a hA_cont hμ_Ioc h_a_bound
      refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
      rcases hcond with h1 | h2 | h3 | h4
      · exact absurd h1.2.1 hb
      · exact absurd ha h2.1
      · exact hbound r hr hsup h3.2.2
      · exact absurd ha h4.1
    · obtain ⟨hh_b, hasy_b⟩ := hb_asymp hb
      obtain ⟨M_b, hM_b_pos, δ_b, hδ_b_pos, h_b_bound⟩ := lemma1_right_mininorm_bound hab
        hK_adj_pos hA_nz hK_adj ν_b le_rfl hh_b hasy_b
      have hμ_Ico : ∀ t ∈ Set.Ico a b, 0 < mininorm (A t) := fun t ht ↦
        hμ_pos_det t
          (eq_or_lt_of_le ht.1 |>.elim (fun hat ↦ hat ▸ ha) fun hat ↦ hA_nz t ⟨hat, ht.2⟩)
      obtain ⟨lam, hlam_pos, hbound⟩ := coercivity_right_of_endpoint_mininorm hab hM_b_pos
        hδ_b_pos hα hγ hκ ν_b hA_cont hμ_Ico h_b_bound
      refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
      rcases hcond with h1 | h2 | h3 | h4
      · exact absurd h1.1 ha
      · exact hbound r hr hsup h2.2.2
      · exact absurd h3.1 ha
      · exact absurd hb h4.2
    · have hker : ∀ t ∈ Set.Icc a b, LinearMap.ker (A t).toEuclideanLin = ⊥ := fun t ht ↦ by
        rw [ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero (A t),
          det_transpose_mul_self_sq]
        refine pow_ne_zero 2 ?_
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · exact ha
        · rcases lt_or_eq_of_le ht.2 with htb | rfl
          · exact hA_nz t ⟨hat, htb⟩
          · exact hb
      obtain ⟨lam, hlam_pos, hbound⟩ := l1Norm_mulVec_ge_of_compact_mininorm hab.le hA_cont hker
      refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
      rcases hcond with h1 | h2 | h3 | h4
      · exact absurd h1.1 ha
      · exact absurd h2.2.1 hb
      · exact absurd h3.1 ha
      · exact hbound r hr

end Lemma1Square

/-! ### 4. Lemma 3: Rectangular Case via Lemma 2 One-Sided Derivatives -/

section Lemma3Rectangular

private lemma mininorm_eq_zero_of_det_transpose_mul_self_eq_zero {n l : ℕ} [NeZero l]
    (A : Matrix (Fin n) (Fin l) ℝ) (hB0 : (Aᵀ * A).det = 0) :
    mininorm A = 0 := by
  have hnot : ¬ (0 < mininorm A) := by
    rw [mininorm_pos_iff_det_transpose_mul_self_ne_zero]
    exact not_not.mpr hB0
  exact le_antisymm (not_lt.mp hnot) (mininorm_nonneg A)

private lemma lemma3_left_mininorm_bound {n l : ℕ} [NeZero l] (hle : l ≤ n) {a b h_a : ℝ}
    (hab : a < b) {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) (Set.Icc a b))
    (hB_nz : ∀ t ∈ Set.Ioo a b, ((A t)ᵀ * A t).det ≠ 0)
    (ha : ((A a)ᵀ * A a).det = 0) (hh_a : 0 < h_a)
    (hasy_a : HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) a 2 (h_a ^ 2) (Set.Icc a b)) :
    ∃ M > 0, ∃ δ > 0,
      ∀ t ∈ Set.Icc a b, t ≠ a → t - a < δ → M * (t - a) ^ 1 ≤ mininorm (A t) := by
  obtain ⟨_, _, _, _, hderiv_a⟩ :=
    contDiffOn_mininorm_of_det_asymp_left hle hab hA hB_nz ha hh_a hasy_a
  have hda_pos : 0 < h_a / Real.sqrt (nonzeroEigenvalueProd ((A a)ᵀ * A a)
      (posSemidef_transpose_mul_self_rect (A a)).isHermitian) :=
    div_pos hh_a (Real.sqrt_pos.mpr (nonzeroEigenvalueProd_pos
      (posSemidef_transpose_mul_self_rect (A a))))
  obtain ⟨M_a, hM_a_pos, δ_a, hδ_a_pos, h_a_bound⟩ :=
    mininorm_ge_const_mul_sub_left_of_hasDerivWithinAt
      (mininorm_eq_zero_of_det_transpose_mul_self_eq_zero (A a) ha) hda_pos hderiv_a
  exact ⟨M_a, hM_a_pos, δ_a, hδ_a_pos, fun t ht _ hlt ↦ by
    simpa only [pow_one] using h_a_bound t ht hlt⟩

private lemma lemma3_right_mininorm_bound {n l : ℕ} [NeZero l] (hle : l ≤ n) {a b h_b : ℝ}
    (hab : a < b) {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) (Set.Icc a b))
    (hB_nz : ∀ t ∈ Set.Ioo a b, ((A t)ᵀ * A t).det ≠ 0)
    (hb : ((A b)ᵀ * A b).det = 0) (hh_b : 0 < h_b)
    (hasy_b : HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) b 2 (h_b ^ 2) (Set.Icc a b)) :
    ∃ M > 0, ∃ δ > 0,
      ∀ t ∈ Set.Icc a b, t ≠ b → b - t < δ → M * (b - t) ^ 1 ≤ mininorm (A t) := by
  obtain ⟨_, _, _, _, hderiv_b⟩ :=
    contDiffOn_mininorm_of_det_asymp_right hle hab hA hB_nz hb hh_b hasy_b
  have hdb_pos : 0 < h_b / Real.sqrt (nonzeroEigenvalueProd ((A b)ᵀ * A b)
      (posSemidef_transpose_mul_self_rect (A b)).isHermitian) :=
    div_pos hh_b (Real.sqrt_pos.mpr (nonzeroEigenvalueProd_pos
      (posSemidef_transpose_mul_self_rect (A b))))
  obtain ⟨M_b, hM_b_pos, δ_b, hδ_b_pos, h_b_bound⟩ :=
    mininorm_ge_const_mul_sub_right_of_hasDerivWithinAt
      (mininorm_eq_zero_of_det_transpose_mul_self_eq_zero (A b) hb) hdb_pos hderiv_b
  exact ⟨M_b, hM_b_pos, δ_b, hδ_b_pos, fun t ht _ hlt ↦ by
    simpa only [pow_one] using h_b_bound t ht hlt⟩

/-- Weighted $L^1$ integral coercivity for a rectangular $C^1([a, b])$ matrix family `A`
(`l ≤ n`, `l ≠ 0`) whose Gram matrix `(A t)ᵀ * A t` is nonsingular on `(a, b)` and has
second-order determinant asymptotics at boundary zeros, with matching linear boundary decay
on `r`. -/
theorem l1Norm_mulVec_ge_of_det_transpose_mul_self_asymp
    {n l : ℕ} [NeZero l] (hle : l ≤ n) {a b : ℝ} (hab : a < b)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) (Set.Icc a b))
    (hB_nz : ∀ t ∈ Set.Ioo a b, ((A t)ᵀ * A t).det ≠ 0)
    {h_a h_b : ℝ}
    (ha_asymp : ((A a)ᵀ * A a).det = 0 →
      0 < h_a ∧ HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) a 2 (h_a ^ 2)
        (Set.Icc a b))
    (hb_asymp : ((A b)ᵀ * A b).det = 0 →
      0 < h_b ∧ HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) b 2 (h_b ^ 2)
        (Set.Icc a b))
    {α γ κ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ lam > 0, ∀ r : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn r (Set.Icc a b) →
      α * supNormOn a b r ≤ l1NormOn a b r →
      ((((A a)ᵀ * A a).det = 0 ∧ ((A b)ᵀ * A b).det = 0 ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ico a (a + γ),
            ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (t - a) * supNormOn a b r) ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ioc (b - γ) b,
            ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (b - t) * supNormOn a b r)) ∨
        (((A a)ᵀ * A a).det ≠ 0 ∧ ((A b)ᵀ * A b).det = 0 ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ioc (b - γ) b,
            ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (b - t) * supNormOn a b r)) ∨
        (((A a)ᵀ * A a).det = 0 ∧ ((A b)ᵀ * A b).det ≠ 0 ∧
          (∀ t ∈ Set.Icc a b ∩ Set.Ico a (a + γ),
            ‖(A t).toEuclideanLin (r t)‖ ≤ κ * (t - a) * supNormOn a b r)) ∨
        (((A a)ᵀ * A a).det ≠ 0 ∧ ((A b)ᵀ * A b).det ≠ 0)) →
      lam * l1NormOn a b r ≤
        l1NormOn a b (fun t ↦ (A t).toEuclideanLin (r t)) := by
  have hA_cont : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Set.Icc a b) :=
    fun i j ↦ (hA i j).continuousOn
  have hμ_pos_gram : ∀ t, ((A t)ᵀ * A t).det ≠ 0 → 0 < mininorm (A t) := fun t hnz ↦
    (mininorm_pos_iff_det_transpose_mul_self_ne_zero (A t)).mpr hnz
  by_cases ha : ((A a)ᵀ * A a).det = 0 <;> by_cases hb : ((A b)ᵀ * A b).det = 0
  · obtain ⟨hh_a, hasy_a⟩ := ha_asymp ha
    obtain ⟨hh_b, hasy_b⟩ := hb_asymp hb
    obtain ⟨M_a, hM_a_pos, δ_a, hδ_a_pos, h_a_bound⟩ :=
      lemma3_left_mininorm_bound hle hab hA hB_nz ha hh_a hasy_a
    obtain ⟨M_b, hM_b_pos, δ_b, hδ_b_pos, h_b_bound⟩ :=
      lemma3_right_mininorm_bound hle hab hA hB_nz hb hh_b hasy_b
    obtain ⟨lam, hlam_pos, hbound⟩ := coercivity_two_sided_of_endpoint_mininorm hab hM_a_pos
      hδ_a_pos hM_b_pos hδ_b_pos hα hγ hκ 1 hA_cont (fun t ht ↦ hμ_pos_gram t (hB_nz t ht))
      h_a_bound h_b_bound
    refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
    rcases hcond with h1 | h2 | h3 | h4
    · exact hbound r hr hsup
        (fun t ht ↦ by simpa only [pow_one] using h1.2.2.1 t ht)
        (fun t ht ↦ by simpa only [pow_one] using h1.2.2.2 t ht)
    · exact absurd ha h2.1
    · exact absurd hb h3.2.1
    · exact absurd ha h4.1
  · obtain ⟨hh_a, hasy_a⟩ := ha_asymp ha
    obtain ⟨M_a, hM_a_pos, δ_a, hδ_a_pos, h_a_bound⟩ :=
      lemma3_left_mininorm_bound hle hab hA hB_nz ha hh_a hasy_a
    have hμ_Ioc : ∀ t ∈ Set.Ioc a b, 0 < mininorm (A t) := fun t ht ↦
      hμ_pos_gram t (lt_or_eq_of_le ht.2 |>.elim (fun htb ↦ hB_nz t ⟨ht.1, htb⟩) fun htb ↦ htb ▸ hb)
    obtain ⟨lam, hlam_pos, hbound⟩ := coercivity_left_of_endpoint_mininorm hab hM_a_pos
      hδ_a_pos hα hγ hκ 1 hA_cont hμ_Ioc h_a_bound
    refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
    rcases hcond with h1 | h2 | h3 | h4
    · exact absurd h1.2.1 hb
    · exact absurd ha h2.1
    · exact hbound r hr hsup (fun t ht ↦ by simpa only [pow_one] using h3.2.2 t ht)
    · exact absurd ha h4.1
  · obtain ⟨hh_b, hasy_b⟩ := hb_asymp hb
    obtain ⟨M_b, hM_b_pos, δ_b, hδ_b_pos, h_b_bound⟩ :=
      lemma3_right_mininorm_bound hle hab hA hB_nz hb hh_b hasy_b
    have hμ_Ico : ∀ t ∈ Set.Ico a b, 0 < mininorm (A t) := fun t ht ↦
      hμ_pos_gram t (eq_or_lt_of_le ht.1 |>.elim (fun hat ↦ hat ▸ ha) fun hat ↦ hB_nz t ⟨hat, ht.2⟩)
    obtain ⟨lam, hlam_pos, hbound⟩ := coercivity_right_of_endpoint_mininorm hab hM_b_pos
      hδ_b_pos hα hγ hκ 1 hA_cont hμ_Ico h_b_bound
    refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
    rcases hcond with h1 | h2 | h3 | h4
    · exact absurd h1.1 ha
    · exact hbound r hr hsup (fun t ht ↦ by simpa only [pow_one] using h2.2.2 t ht)
    · exact absurd h3.1 ha
    · exact absurd hb h4.2
  · have hker : ∀ t ∈ Set.Icc a b, LinearMap.ker (A t).toEuclideanLin = ⊥ := fun t ht ↦ by
      rw [ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero (A t)]
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · exact ha
      · rcases lt_or_eq_of_le ht.2 with htb | rfl
        · exact hB_nz t ⟨hat, htb⟩
        · exact hb
    obtain ⟨lam, hlam_pos, hbound⟩ := l1Norm_mulVec_ge_of_compact_mininorm hab.le hA_cont hker
    refine ⟨lam, hlam_pos, fun r hr hsup hcond ↦ ?_⟩
    rcases hcond with h1 | h2 | h3 | h4
    · exact absurd h1.1 ha
    · exact absurd h2.2.1 hb
    · exact absurd h3.1 ha
    · exact hbound r hr

end Lemma3Rectangular

end Papers.arxiv_2512_22053
