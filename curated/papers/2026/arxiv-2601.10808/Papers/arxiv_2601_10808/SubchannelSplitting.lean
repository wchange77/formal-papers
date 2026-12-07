module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10808.Subchannels

import Mathlib.Tactic.Ring
import Papers.arxiv_2601_10808.LayerVectors

/-!
# Single-Layer Pre-Transform Coordinate Splitting and Tail Equivalences

This module formalizes the single-layer pre-transform vector $\tilde{u}_1^{2n} =
u_1^{2n} Q_{k+1}^{\mathrm{ABS}+}(I_{2^k} \otimes F)$, its even/odd half coordinate formulas,
congruence of prefixes and suffixes across uncoupled cuts $2 m_{\mathrm{cut}} \notin
\mathcal{I}^{(k+1)}$, the tail bijections `tailStepEquiv` and `tailStepEquivOne`, and the
max-product splitting lemmas for `approxDBISubchannel` used in the Appendix proof of Lemma 1 of
Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"*
(`arXiv:2601.10808v2`).

## Main declarations

* `Papers.arxiv_2601_10808.pretransformVec`,
  `Papers.arxiv_2601_10808.evenHalf_absStepMatrix_apply`,
  `Papers.arxiv_2601_10808.oddHalf_absStepMatrix_apply`
* `Papers.arxiv_2601_10808.vecMul_absStepMatrix_lt_congr`,
  `Papers.arxiv_2601_10808.absStepMatrix_preserves_prefix`,
  `Papers.arxiv_2601_10808.vecMul_absStepMatrix_ge_congr`,
  `Papers.arxiv_2601_10808.vecMul_absStepMatrixInv_lt_congr`,
  `Papers.arxiv_2601_10808.vecMul_absStepMatrixInv_ge_congr`,
  `Papers.arxiv_2601_10808.vecMul_absStepMatrix_eq_two_mul_add_succ`
* `Papers.arxiv_2601_10808.tailStepEquiv`, `Papers.arxiv_2601_10808.tailStepEquivOne`
* `Papers.arxiv_2601_10808.approxDBISubchannel_sup_split`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_sup_split_even_of_not_curr`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_sup_split_even_of_not_next`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_sup_split_odd_of_not_curr`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_sup_split_odd_of_not_next`,
  `Papers.arxiv_2601_10808.approxDBISubchannel_sup_split_last`

## Source correspondence

* Appendix (`\label{sect:appendix}`, steps (c)--(e)):
  all declarations in this module.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

private theorem zmod2_add_self (b : ZMod 2) : b + b = 0 := by fin_cases b <;> rfl

private theorem zmod2_add_cancel_right (a b : ZMod 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2_add_eq_iff (a b c : ZMod 2) : a + b = c ↔ a = c + b :=
  ⟨fun h ↦ h ▸ (zmod2_add_cancel_right a b).symm, fun h ↦ h ▸ zmod2_add_cancel_right c b⟩

/-! ### Single-layer pre-transform vector and coordinate formulas -/

/-- Single-layer pre-transformed message vector
$\tilde{u}_1^{2^{k+1}} = u_1^{2^{k+1}} Q_{k+1}^{\mathrm{ABS}+}(I_{2^k} \otimes F)$. -/
def pretransformVec (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) : Fin (2 ^ (k + 1)) → ZMod 2 :=
  u ᵥ* absStepMatrix layers k

/-- Definitional unfolding of `pretransformVec`. -/
theorem pretransformVec_def (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    pretransformVec layers k u = u ᵥ* absStepMatrix layers k := by rfl

/-- Coordinate evaluation of `pretransformVec`. -/
@[simp]
theorem pretransformVec_apply (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) (j : Fin (2 ^ (k + 1))) :
    pretransformVec layers k u j = (u ᵥ* absStepMatrix layers k) j := by rfl

/-- Closed-form coordinate decomposition of `evenHalf (u ᵥ* absStepMatrix layers k)`
(corresponding to 1-based odd positions $\tilde{u}_{2j-1}$) at $1 \le j \le 2^k$. -/
theorem evenHalf_absStepMatrix_apply (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 ^ k) :
    evenHalf (u ᵥ* absStepMatrix layers k) ⟨j - 1, by omega⟩ =
      if hs : 2 * j ∈ (layers (k + 1)).swapSet then
        u ⟨2 * (j - 1), by rw [Nat.pow_succ]; omega⟩ +
          u ⟨2 * j, ((layers (k + 1)).swap_mem_bounds (2 * j) hs).2⟩
      else if ha : 2 * j ∈ (layers (k + 1)).addSet then
        u ⟨2 * (j - 1), by rw [Nat.pow_succ]; omega⟩ +
          u ⟨2 * (j - 1) + 1, by rw [Nat.pow_succ]; omega⟩ +
          u ⟨2 * j, ((layers (k + 1)).add_mem_bounds (2 * j) ha).2⟩
      else if hsp : 2 * (j - 1) ∈ (layers (k + 1)).swapSet then
        u ⟨2 * (j - 1) - 1, by
          have hb := (layers (k + 1)).swap_mem_bounds (2 * (j - 1)) hsp
          omega⟩ +
          u ⟨2 * (j - 1) + 1, by rw [Nat.pow_succ]; omega⟩
      else
        u ⟨2 * (j - 1), by rw [Nat.pow_succ]; omega⟩ +
          u ⟨2 * (j - 1) + 1, by rw [Nat.pow_succ]; omega⟩ := by
  have h := (vecMul_preTransform_mul_one_kronecker_arikan (layers (k + 1)) u j hj1 hj2).1
  rw [← absStepMatrix_def] at h
  rw [evenHalf_apply_mk _ _ (by rw [Nat.pow_succ]; omega)]
  exact h

/-- Closed-form coordinate decomposition of `oddHalf (u ᵥ* absStepMatrix layers k)`
(corresponding to 1-based even positions $\tilde{u}_{2j}$) at $1 \le j \le 2^k$. -/
theorem oddHalf_absStepMatrix_apply (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 ^ k) :
    oddHalf (u ᵥ* absStepMatrix layers k) ⟨j - 1, by omega⟩ =
      if hs : 2 * j ∈ (layers (k + 1)).swapSet then
        u ⟨2 * j, ((layers (k + 1)).swap_mem_bounds (2 * j) hs).2⟩
      else if ha : 2 * j ∈ (layers (k + 1)).addSet then
        u ⟨2 * (j - 1) + 1, by rw [Nat.pow_succ]; omega⟩ +
          u ⟨2 * j, ((layers (k + 1)).add_mem_bounds (2 * j) ha).2⟩
      else
        u ⟨2 * (j - 1) + 1, by rw [Nat.pow_succ]; omega⟩ := by
  have h := (vecMul_preTransform_mul_one_kronecker_arikan (layers (k + 1)) u j hj1 hj2).2
  rw [← absStepMatrix_def] at h
  rw [oddHalf_apply_mk _ _ (by rw [Nat.pow_succ]; omega)]
  exact h

/-- Cancellation along an uncoupled pair `(2 * i, 2 * i + 1)`: whenever `2 * i ∉ allSet`,
$\tilde{u}_{2i+1} + \tilde{u}_{2i+2} = u_{2i+1}$ regardless of `2 * (i + 1) ∈ allSet`. -/
theorem vecMul_absStepMatrix_eq_two_mul_add_succ
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi : i < 2 ^ k)
    (hnot : 2 * i ∉ (layers (k + 1)).allSet) (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    (u ᵥ* absStepMatrix layers k) ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ +
      (u ᵥ* absStepMatrix layers k) ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ =
        u ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ := by
  have hev := evenHalf_absStepMatrix_apply layers k u (i + 1) (by omega) hi
  have hod := oddHalf_absStepMatrix_apply layers k u (i + 1) (by omega) hi
  rw [evenHalf_apply] at hev
  rw [oddHalf_apply] at hod
  have hidx0 : (⟨2 * ((⟨(i + 1) - 1, by omega⟩ : Fin (2 ^ k)).val),
      by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp)
  have hidx1 : (⟨2 * ((⟨(i + 1) - 1, by omega⟩ : Fin (2 ^ k)).val) + 1,
      by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp)
  rw [hidx0] at hev
  rw [hidx1] at hod
  have hnot_swap : 2 * ((i + 1) - 1) ∉ (layers (k + 1)).swapSet := fun hmem ↦
    hnot ((layers (k + 1)).mem_allSet.mpr (Or.inl (by simpa using hmem)))
  have hsub1 : (⟨2 * (i + 1 - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext (by simp)
  rw [hev, hod]
  by_cases hs : 2 * (i + 1) ∈ (layers (k + 1)).swapSet
  · simp only [hs, ↓reduceDIte]
    exact zmod2_add_cancel_right _ _
  · by_cases ha : 2 * (i + 1) ∈ (layers (k + 1)).addSet
    · simp only [hs, ha, ↓reduceDIte, hsub1]
      have hx : ∀ x y z : ZMod 2, x + y + z + (y + z) = x := by
        intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
      exact hx _ _ _
    · simp only [hs, ha, hnot_swap, ↓reduceDIte, hsub1]
      exact zmod2_add_cancel_right _ _

/-! ### Block-separation across uncoupled cuts -/

private theorem vecMul_one_kroneckerRight_arikan_apply {k : ℕ}
    (v : Fin (2 ^ (k + 1)) → ZMod 2) (r : Fin (2 ^ k)) (b : Fin 2)
    (hrb : r.val * 2 + b.val < 2 ^ (k + 1)) :
    (v ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
      arikanKernel (Nat.pow_succ 2 k).symm) ⟨r.val * 2 + b.val, hrb⟩ =
      if b = 0 then
        v ⟨r.val * 2, by have := r.isLt; rw [Nat.pow_succ]; omega⟩ +
          v ⟨r.val * 2 + 1, by have := r.isLt; rw [Nat.pow_succ]; omega⟩
      else
        v ⟨r.val * 2 + 1, by have := r.isLt; rw [Nat.pow_succ]; omega⟩ := by
  have hprod : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
  let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) := finProdFinEquiv.trans (finCongr hprod)
  have hidx_e : (⟨r.val * 2 + b.val, hrb⟩ : Fin (2 ^ (k + 1))) = e (r, b) := by
    ext; simp [e, Nat.add_comm, Nat.mul_comm]
  have he0 : e (r, 0) = ⟨r.val * 2, by have := r.isLt; rw [Nat.pow_succ]; omega⟩ := by
    ext; simp [e, Nat.mul_comm]
  have he1 : e (r, 1) = ⟨r.val * 2 + 1, by have := r.isLt; rw [Nat.pow_succ]; omega⟩ := by
    ext; simp [e, Nat.add_comm, Nat.mul_comm]
  have hsum : (v ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
      arikanKernel hprod) (e (r, b)) =
      v (e (r, 0)) * arikanKernel 0 b + v (e (r, 1)) * arikanKernel 1 b := by
    simp only [Matrix.vecMul, dotProduct]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · rw [Fin.sum_univ_two, kroneckerRight_apply_equiv, kroneckerRight_apply_equiv,
        Matrix.one_apply_eq, one_mul, one_mul]
    · intro r₀ _ hr₀
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [kroneckerRight_apply_equiv, Matrix.one_apply_ne hr₀, zero_mul, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hidx_e, hsum, he0, he1]
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · simp
  · simp

private theorem vecMul_one_kroneckerRight_arikan_lt_congr {k m_cut : ℕ}
    {v₁ v₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hv : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * m_cut → v₁ j = v₂ j)
    (j : Fin (2 ^ (k + 1))) (hj : j.val < 2 * m_cut) :
    (v₁ ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
      arikanKernel (Nat.pow_succ 2 k).symm) j =
      (v₂ ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 k).symm) j := by
  have hdiv := Nat.div_add_mod j.val 2
  have hj_lt := j.isLt
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  let r : Fin (2 ^ k) := ⟨j.val / 2, by omega⟩
  let b : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
  have hrb : r.val * 2 + b.val < 2 ^ (k + 1) := by simp [r, b]; omega
  have hjeq : j = ⟨r.val * 2 + b.val, hrb⟩ := Fin.ext (by simp [r, b]; omega)
  rw [hjeq, vecMul_one_kroneckerRight_arikan_apply v₁ r b hrb,
    vecMul_one_kroneckerRight_arikan_apply v₂ r b hrb]
  have h0_lt : r.val * 2 < 2 * m_cut := by simp [r]; omega
  have h1_lt : r.val * 2 + 1 < 2 * m_cut := by simp [r]; omega
  split_ifs
  · rw [hv _ h0_lt, hv _ h1_lt]
  · rw [hv _ h1_lt]

private theorem vecMul_one_kroneckerRight_arikan_ge_congr {k m_cut : ℕ}
    {v₁ v₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hv : ∀ j : Fin (2 ^ (k + 1)), 2 * m_cut ≤ j.val → v₁ j = v₂ j)
    (j : Fin (2 ^ (k + 1))) (hj : 2 * m_cut ≤ j.val) :
    (v₁ ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
      arikanKernel (Nat.pow_succ 2 k).symm) j =
      (v₂ ᵥ* kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 k).symm) j := by
  have hdiv := Nat.div_add_mod j.val 2
  have hj_lt := j.isLt
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  let r : Fin (2 ^ k) := ⟨j.val / 2, by omega⟩
  let b : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
  have hrb : r.val * 2 + b.val < 2 ^ (k + 1) := by simp [r, b]; omega
  have hjeq : j = ⟨r.val * 2 + b.val, hrb⟩ := Fin.ext (by simp [r, b]; omega)
  rw [hjeq, vecMul_one_kroneckerRight_arikan_apply v₁ r b hrb,
    vecMul_one_kroneckerRight_arikan_apply v₂ r b hrb]
  have h0_ge : 2 * m_cut ≤ r.val * 2 := by simp [r]; omega
  have h1_ge : 2 * m_cut ≤ r.val * 2 + 1 := by simp [r]; omega
  split_ifs
  · rw [hv _ h0_ge, hv _ h1_ge]
  · rw [hv _ h1_ge]

private theorem vecMul_absPreTransform_lt_congr {m cut : ℕ} (L : ABSLayerSpec m)
    (hcut : cut ∉ L.allSet) {x₁ x₂ : Fin (2 ^ m) → ZMod 2}
    (hx : ∀ j : Fin (2 ^ m), j.val < cut → x₁ j = x₂ j)
    (j : Fin (2 ^ m)) (hj : j.val < cut) :
    (x₁ ᵥ* absPreTransform L) j = (x₂ ᵥ* absPreTransform L) j := by
  rw [vecMul_absPreTransform L x₁ j, vecMul_absPreTransform L x₂ j]
  split_ifs with hs hs' ha
  · refine hx _ ?_
    have hne : j.val + 1 ≠ cut := fun heq ↦ hcut (L.mem_allSet.mpr (Or.inl (heq ▸ hs)))
    simp; omega
  · refine hx _ ?_
    have hb := L.swap_mem_bounds _ hs'
    simp; omega
  · have hne : j.val + 1 ≠ cut := fun heq ↦ hcut (L.mem_allSet.mpr (Or.inr (heq ▸ ha)))
    rw [hx j hj, hx _ (by simp; omega)]
  · exact hx j hj

private theorem vecMul_absPreTransform_ge_congr {m cut : ℕ} (L : ABSLayerSpec m)
    (hcut : cut ∉ L.allSet) {x₁ x₂ : Fin (2 ^ m) → ZMod 2}
    (hx : ∀ j : Fin (2 ^ m), cut ≤ j.val → x₁ j = x₂ j)
    (j : Fin (2 ^ m)) (hj : cut ≤ j.val) :
    (x₁ ᵥ* absPreTransform L) j = (x₂ ᵥ* absPreTransform L) j := by
  rw [vecMul_absPreTransform L x₁ j, vecMul_absPreTransform L x₂ j]
  split_ifs with hs hs' ha
  · exact hx _ (by simp; omega)
  · refine hx _ ?_
    have hne : j.val ≠ cut := fun heq ↦ hcut (L.mem_allSet.mpr (Or.inl (heq ▸ hs')))
    have hb := L.swap_mem_bounds _ hs'
    simp; omega
  · rw [hx j hj, hx _ (by simp; omega)]
  · exact hx j hj

/-- Across an uncoupled cut `2 * m_cut ∉ (layers (k + 1)).allSet`, `u ᵥ* absStepMatrix layers k`
at indices `< 2 * m_cut` depends only on `u` at indices `< 2 * m_cut`. -/
theorem vecMul_absStepMatrix_lt_congr (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k m_cut : ℕ} (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    {u₁ u₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hu : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * m_cut → u₁ j = u₂ j)
    (j : Fin (2 ^ (k + 1))) (hj : j.val < 2 * m_cut) :
    (u₁ ᵥ* absStepMatrix layers k) j = (u₂ ᵥ* absStepMatrix layers k) j := by
  rw [absStepMatrix_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact vecMul_one_kroneckerRight_arikan_lt_congr
    (fun r hr ↦ vecMul_absPreTransform_lt_congr (layers (k + 1)) hcut hu r hr) j hj

/-- Across an uncoupled cut `2 * m_cut ∉ (layers (k + 1)).allSet`, both `evenHalf` and `oddHalf`
of `u ᵥ* absStepMatrix layers k` at indices `< m_cut` depend only on `u` at `< 2 * m_cut`. -/
theorem absStepMatrix_preserves_prefix (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k m_cut : ℕ} (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    {u₁ u₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hu : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * m_cut → u₁ j = u₂ j) :
    (∀ r : Fin (2 ^ k), r.val < m_cut →
      evenHalf (u₁ ᵥ* absStepMatrix layers k) r =
        evenHalf (u₂ ᵥ* absStepMatrix layers k) r) ∧
    (∀ r : Fin (2 ^ k), r.val < m_cut →
      oddHalf (u₁ ᵥ* absStepMatrix layers k) r =
        oddHalf (u₂ ᵥ* absStepMatrix layers k) r) := by
  constructor
  · intro r hr
    rw [evenHalf_apply, evenHalf_apply]
    exact vecMul_absStepMatrix_lt_congr layers hcut hu _ (by simp; omega)
  · intro r hr
    rw [oddHalf_apply, oddHalf_apply]
    exact vecMul_absStepMatrix_lt_congr layers hcut hu _ (by simp; omega)

/-- Across an uncoupled cut `2 * m_cut ∉ (layers (k + 1)).allSet`, `u ᵥ* absStepMatrix layers k`
at indices `≥ 2 * m_cut` depends only on `u` at indices `≥ 2 * m_cut`. -/
theorem vecMul_absStepMatrix_ge_congr (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k m_cut : ℕ} (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    {u₁ u₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hu : ∀ j : Fin (2 ^ (k + 1)), 2 * m_cut ≤ j.val → u₁ j = u₂ j)
    (j : Fin (2 ^ (k + 1))) (hj : 2 * m_cut ≤ j.val) :
    (u₁ ᵥ* absStepMatrix layers k) j = (u₂ ᵥ* absStepMatrix layers k) j := by
  rw [absStepMatrix_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact vecMul_one_kroneckerRight_arikan_ge_congr
    (fun r hr ↦ vecMul_absPreTransform_ge_congr (layers (k + 1)) hcut hu r hr) j hj

/-- Across an uncoupled cut `2 * m_cut ∉ (layers (k + 1)).allSet`, the inverse step
`w ᵥ* absStepMatrixInv layers k` at indices `< 2 * m_cut` depends only on `w` at `< 2 * m_cut`. -/
theorem vecMul_absStepMatrixInv_lt_congr (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k m_cut : ℕ} (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    {w₁ w₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hw : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * m_cut → w₁ j = w₂ j)
    (j : Fin (2 ^ (k + 1))) (hj : j.val < 2 * m_cut) :
    (w₁ ᵥ* absStepMatrixInv layers k) j = (w₂ ᵥ* absStepMatrixInv layers k) j := by
  rw [absStepMatrixInv_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact vecMul_absPreTransform_lt_congr (layers (k + 1)) hcut
    (fun r hr ↦ vecMul_one_kroneckerRight_arikan_lt_congr hw r hr) j hj

/-- Across an uncoupled cut `2 * m_cut ∉ (layers (k + 1)).allSet`, the inverse step
`w ᵥ* absStepMatrixInv layers k` at indices `≥ 2 * m_cut` depends only on `w` at `≥ 2 * m_cut`. -/
theorem vecMul_absStepMatrixInv_ge_congr (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k m_cut : ℕ} (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    {w₁ w₂ : Fin (2 ^ (k + 1)) → ZMod 2}
    (hw : ∀ j : Fin (2 ^ (k + 1)), 2 * m_cut ≤ j.val → w₁ j = w₂ j)
    (j : Fin (2 ^ (k + 1))) (hj : 2 * m_cut ≤ j.val) :
    (w₁ ᵥ* absStepMatrixInv layers k) j = (w₂ ᵥ* absStepMatrixInv layers k) j := by
  rw [absStepMatrixInv_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact vecMul_absPreTransform_ge_congr (layers (k + 1)) hcut
    (fun r hr ↦ vecMul_one_kroneckerRight_arikan_ge_congr hw r hr) j hj

/-! ### Prefix/tail concatenation, interleaving, and tail bijections -/

/-- Extract the leading `m` entries from `u : Fin n → α` when `m ≤ n`. -/
def cutPrefix {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (u : Fin n → α) : Fin m → α :=
  fun j ↦ u ⟨j.val, by omega⟩

/-- Extract the trailing `n - m` entries from `u : Fin n → α` when `m ≤ n`. -/
def cutTail {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (u : Fin n → α) : Fin (n - m) → α :=
  fun j ↦ u ⟨m + j.val, by omega⟩

/-- Concatenate a prefix `uPref : Fin m → α` and tail `uTail : Fin (n - m) → α` into
`Fin n → α`. -/
def concatVec {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (uPref : Fin m → α)
    (uTail : Fin (n - m) → α) : Fin n → α :=
  fun j ↦ if hj : j.val < m then uPref ⟨j.val, hj⟩ else uTail ⟨j.val - m, by omega⟩

/-- Append one element `a` to the end of `v : Fin m → α`. -/
def appendBit {α : Type*} {m : ℕ} (v : Fin m → α) (a : α) : Fin (m + 1) → α :=
  fun j ↦ if hj : j.val < m then v ⟨j.val, hj⟩ else a

/-- Interleave `evenHalf` and `oddHalf` vectors of length `2 ^ k` into `Fin (2 ^ (k + 1)) → α`. -/
def interleaveHalves {α : Type*} {k : ℕ} (e o : Fin (2 ^ k) → α) : Fin (2 ^ (k + 1)) → α :=
  fun j ↦
    if hj : j.val % 2 = 0 then
      e ⟨j.val / 2, by have h := j.isLt; have hpow := Nat.pow_succ 2 k; omega⟩
    else
      o ⟨j.val / 2, by have h := j.isLt; have hpow := Nat.pow_succ 2 k; omega⟩

theorem cutPrefix_def {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (u : Fin n → α) :
    cutPrefix m hm u = fun j ↦ u ⟨j.val, by omega⟩ := by
  rfl

@[simp]
theorem cutPrefix_apply {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (u : Fin n → α) (j : Fin m) :
    cutPrefix m hm u j = u ⟨j.val, by omega⟩ := by
  rfl

theorem cutTail_def {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (u : Fin n → α) :
    cutTail m hm u = fun j ↦ u ⟨m + j.val, by omega⟩ := by
  rfl

@[simp]
theorem cutTail_apply {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (u : Fin n → α)
    (j : Fin (n - m)) :
    cutTail m hm u j = u ⟨m + j.val, by omega⟩ := by
  rfl

theorem concatVec_def {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (uPref : Fin m → α)
    (uTail : Fin (n - m) → α) :
    concatVec m hm uPref uTail =
      fun j ↦ if hj : j.val < m then uPref ⟨j.val, hj⟩ else uTail ⟨j.val - m, by omega⟩ := by
  rfl

@[simp]
theorem concatVec_lt {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (uPref : Fin m → α)
    (uTail : Fin (n - m) → α) (j : Fin n) (hj : j.val < m) :
    concatVec m hm uPref uTail j = uPref ⟨j.val, hj⟩ := by
  simp [concatVec_def, hj]

@[simp]
theorem concatVec_ge {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (uPref : Fin m → α)
    (uTail : Fin (n - m) → α) (j : Fin n) (hj : m ≤ j.val) :
    concatVec m hm uPref uTail j = uTail ⟨j.val - m, by omega⟩ := by
  have hnot : ¬ j.val < m := by omega
  simp [concatVec_def, hnot]

@[simp]
theorem cutPrefix_concatVec {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (uPref : Fin m → α)
    (uTail : Fin (n - m) → α) :
    cutPrefix m hm (concatVec m hm uPref uTail) = uPref := by
  ext j
  simp [j.isLt]

@[simp]
theorem cutTail_concatVec {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (uPref : Fin m → α)
    (uTail : Fin (n - m) → α) :
    cutTail m hm (concatVec m hm uPref uTail) = uTail := by
  ext j
  simp

theorem concatVec_cutPrefix_cutTail {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (u : Fin n → α) :
    concatVec m hm (cutPrefix m hm u) (cutTail m hm u) = u := by
  ext j
  by_cases hj : j.val < m
  · simp [hj]
  · have hge : m ≤ j.val := by omega
    simp only [concatVec_ge _ _ _ _ j hge, cutTail_apply]
    exact congrArg u (Fin.ext (by simp; omega))

theorem appendBit_def {α : Type*} {m : ℕ} (v : Fin m → α) (a : α) :
    appendBit v a = fun j ↦ if hj : j.val < m then v ⟨j.val, hj⟩ else a := by
  rfl

@[simp]
theorem appendBit_lt {α : Type*} {m : ℕ} (v : Fin m → α) (a : α) (j : Fin (m + 1))
    (hj : j.val < m) :
    appendBit v a j = v ⟨j.val, hj⟩ := by
  simp [appendBit_def, hj]

@[simp]
theorem appendBit_last {α : Type*} {m : ℕ} (v : Fin m → α) (a : α) :
    appendBit v a ⟨m, Nat.lt_succ_self m⟩ = a := by
  simp [appendBit_def]

theorem interleaveHalves_def {α : Type*} {k : ℕ} (e o : Fin (2 ^ k) → α) :
    interleaveHalves e o = fun j ↦
      if hj : j.val % 2 = 0 then
        e ⟨j.val / 2, by have := j.isLt; have := Nat.pow_succ 2 k; omega⟩
      else
        o ⟨j.val / 2, by have := j.isLt; have := Nat.pow_succ 2 k; omega⟩ := by
  rfl

@[simp]
theorem evenHalf_interleaveHalves {α : Type*} {k : ℕ} (e o : Fin (2 ^ k) → α) :
    evenHalf (interleaveHalves e o) = e := by
  ext j
  rw [evenHalf_apply]
  dsimp only [interleaveHalves]
  simp only [Nat.mul_mod_right, ↓reduceDIte]
  exact congrArg e (Fin.ext (by simp))

@[simp]
theorem oddHalf_interleaveHalves {α : Type*} {k : ℕ} (e o : Fin (2 ^ k) → α) :
    oddHalf (interleaveHalves e o) = o := by
  ext j
  rw [oddHalf_apply]
  dsimp only [interleaveHalves]
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceDIte]
  exact congrArg o (Fin.ext (by simp; omega))

theorem interleaveHalves_evenHalf_oddHalf {α : Type*} {k : ℕ} (w : Fin (2 ^ (k + 1)) → α) :
    interleaveHalves (evenHalf w) (oddHalf w) = w := by
  ext j
  dsimp only [interleaveHalves]
  by_cases hj : j.val % 2 = 0
  · simp only [hj, ↓reduceDIte, evenHalf_apply]
    exact congrArg w (Fin.ext (by simp; omega))
  · simp only [hj, ↓reduceDIte, oddHalf_apply]
    exact congrArg w (Fin.ext (by simp; omega))

/-- Canonical even-half prefix induced by `uPref : Fin (2 * m_cut) → ZMod 2` across the
single-layer pre-transform. -/
def stepEvenPrefix (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (uPref : Fin (2 * m_cut) → ZMod 2) : Fin m_cut → ZMod 2 :=
  have h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  cutPrefix m_cut hm (evenHalf (concatVec (2 * m_cut) h2m uPref 0 ᵥ* absStepMatrix layers k))

/-- Canonical odd-half prefix induced by `uPref : Fin (2 * m_cut) → ZMod 2` across the
single-layer pre-transform. -/
def stepOddPrefix (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (uPref : Fin (2 * m_cut) → ZMod 2) : Fin m_cut → ZMod 2 :=
  have h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  cutPrefix m_cut hm (oddHalf (concatVec (2 * m_cut) h2m uPref 0 ᵥ* absStepMatrix layers k))

theorem stepEvenPrefix_def (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (uPref : Fin (2 * m_cut) → ZMod 2) :
    stepEvenPrefix layers hm uPref =
      cutPrefix m_cut hm
        (evenHalf (concatVec (2 * m_cut) (by rw [Nat.pow_succ]; omega) uPref 0 ᵥ*
          absStepMatrix layers k)) := by rfl

theorem stepOddPrefix_def (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (uPref : Fin (2 * m_cut) → ZMod 2) :
    stepOddPrefix layers hm uPref =
      cutPrefix m_cut hm
        (oddHalf (concatVec (2 * m_cut) (by rw [Nat.pow_succ]; omega) uPref 0 ᵥ*
          absStepMatrix layers k)) := by rfl

theorem stepEvenPrefix_eq_of_cut (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    cutPrefix m_cut hm (evenHalf (u ᵥ* absStepMatrix layers k)) =
      stepEvenPrefix layers hm (cutPrefix (2 * m_cut) (by rw [Nat.pow_succ]; omega) u) := by
  ext r
  rw [stepEvenPrefix_def, cutPrefix_apply, cutPrefix_apply]
  refine (absStepMatrix_preserves_prefix layers hcut ?_).1 ⟨r.val, by omega⟩ r.isLt
  intro j hj
  simp [hj]

theorem stepOddPrefix_eq_of_cut (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    (u : Fin (2 ^ (k + 1)) → ZMod 2) :
    cutPrefix m_cut hm (oddHalf (u ᵥ* absStepMatrix layers k)) =
      stepOddPrefix layers hm (cutPrefix (2 * m_cut) (by rw [Nat.pow_succ]; omega) u) := by
  ext r
  rw [stepOddPrefix_def, cutPrefix_apply, cutPrefix_apply]
  refine (absStepMatrix_preserves_prefix layers hcut ?_).2 ⟨r.val, by omega⟩ r.isLt
  intro j hj
  simp [hj]

/-- Tail bijection at an uncoupled cut `2 * m_cut ∉ (layers (k + 1)).allSet` (`m_cut ≤ 2 ^ k`):
for any fixed prefix `uPref : Fin (2 * m_cut) → ZMod 2`, the suffix `uTail` of length
`2 ^ (k + 1) - 2 * m_cut` is in bijection with the pair `(evenTail, oddTail)` of suffixes of
`evenHalf (u ᵥ* absStepMatrix layers k)` and `oddHalf (u ᵥ* absStepMatrix layers k)`. -/
def tailStepEquiv (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * m_cut) → ZMod 2) :
    (Fin (2 ^ (k + 1) - 2 * m_cut) → ZMod 2) ≃
      (Fin (2 ^ k - m_cut) → ZMod 2) × (Fin (2 ^ k - m_cut) → ZMod 2) where
  toFun uTail :=
    let h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let w := concatVec (2 * m_cut) h2m uPref uTail ᵥ* absStepMatrix layers k
    (cutTail m_cut hm (evenHalf w), cutTail m_cut hm (oddHalf w))
  invFun p :=
    let h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let w' := interleaveHalves
      (concatVec m_cut hm (stepEvenPrefix layers hm uPref) p.1)
      (concatVec m_cut hm (stepOddPrefix layers hm uPref) p.2)
    cutTail (2 * m_cut) h2m (w' ᵥ* absStepMatrixInv layers k)
  left_inv uTail := by
    dsimp only
    have h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    set u := concatVec (2 * m_cut) h2m uPref uTail
    set w := u ᵥ* absStepMatrix layers k
    have he_eq : concatVec m_cut hm (stepEvenPrefix layers hm uPref)
        (cutTail m_cut hm (evenHalf w)) = evenHalf w := by
      have hp : stepEvenPrefix layers hm uPref = cutPrefix m_cut hm (evenHalf w) := by
        rw [stepEvenPrefix_eq_of_cut layers hm hcut u, cutPrefix_concatVec]
      rw [hp, concatVec_cutPrefix_cutTail]
    have ho_eq : concatVec m_cut hm (stepOddPrefix layers hm uPref)
        (cutTail m_cut hm (oddHalf w)) = oddHalf w := by
      have hp : stepOddPrefix layers hm uPref = cutPrefix m_cut hm (oddHalf w) := by
        rw [stepOddPrefix_eq_of_cut layers hm hcut u, cutPrefix_concatVec]
      rw [hp, concatVec_cutPrefix_cutTail]
    rw [he_eq, ho_eq, interleaveHalves_evenHalf_oddHalf]
    change cutTail (2 * m_cut) h2m (w ᵥ* absStepMatrixInv layers k) = uTail
    rw [vecMul_absStepMatrix_inv layers k u]
    exact cutTail_concatVec (2 * m_cut) h2m uPref uTail
  right_inv p := by
    rcases p with ⟨eTail, oTail⟩
    dsimp only
    have h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    set uZero := concatVec (2 * m_cut) h2m uPref 0
    set wZero := uZero ᵥ* absStepMatrix layers k
    set w' := interleaveHalves
      (concatVec m_cut hm (stepEvenPrefix layers hm uPref) eTail)
      (concatVec m_cut hm (stepOddPrefix layers hm uPref) oTail)
    set u' := w' ᵥ* absStepMatrixInv layers k
    have hw'_lt : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * m_cut → w' j = wZero j := by
      intro j hj
      have hdiv := Nat.div_add_mod j.val 2
      have hlt : j.val / 2 < m_cut := by omega
      have hdiv2 : j.val / 2 < 2 ^ k := by have := j.isLt; have hpow := Nat.pow_succ 2 k; omega
      rw [← interleaveHalves_evenHalf_oddHalf wZero]
      dsimp only [w', interleaveHalves]
      split_ifs with hmod
      · rw [concatVec_lt m_cut hm _ _ ⟨j.val / 2, hdiv2⟩ hlt, stepEvenPrefix_def, cutPrefix_apply,
          evenHalf_apply]
      · rw [concatVec_lt m_cut hm _ _ ⟨j.val / 2, hdiv2⟩ hlt, stepOddPrefix_def, cutPrefix_apply,
          oddHalf_apply]
    have hu'_lt : ∀ j : Fin (2 ^ (k + 1)), j.val < 2 * m_cut → u' j = uZero j := by
      intro j hj
      have hinv := vecMul_absStepMatrixInv_lt_congr layers hcut hw'_lt j hj
      rwa [vecMul_absStepMatrix_inv layers k uZero] at hinv
    have hu'_eq : concatVec (2 * m_cut) h2m uPref (cutTail (2 * m_cut) h2m u') = u' := by
      ext j
      by_cases hj : j.val < 2 * m_cut
      · rw [concatVec_lt _ _ _ _ j hj, hu'_lt j hj]
        simp [uZero, hj]
      · have hge : 2 * m_cut ≤ j.val := by omega
        rw [concatVec_ge _ _ _ _ j hge, cutTail_apply]
        exact congrArg u' (Fin.ext (by simp; omega))
    have hw_eq : concatVec (2 * m_cut) h2m uPref (cutTail (2 * m_cut) h2m u') ᵥ*
        absStepMatrix layers k = w' := by
      rw [hu'_eq]
      exact vecMul_absStepMatrixInv_step layers k w'
    rw [hw_eq, evenHalf_interleaveHalves, oddHalf_interleaveHalves,
      cutTail_concatVec, cutTail_concatVec]

theorem tailStepEquiv_evenHalf (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * m_cut) → ZMod 2) (uTail : Fin (2 ^ (k + 1) - 2 * m_cut) → ZMod 2) :
    evenHalf (concatVec (2 * m_cut) (by rw [Nat.pow_succ]; omega) uPref uTail ᵥ*
        absStepMatrix layers k) =
      concatVec m_cut hm (stepEvenPrefix layers hm uPref)
        (tailStepEquiv layers hm hcut uPref uTail).1 := by
  have h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  set u := concatVec (2 * m_cut) h2m uPref uTail
  have hp : stepEvenPrefix layers hm uPref =
      cutPrefix m_cut hm (evenHalf (u ᵥ* absStepMatrix layers k)) := by
    rw [stepEvenPrefix_eq_of_cut layers hm hcut u, cutPrefix_concatVec]
  rw [hp]
  exact (concatVec_cutPrefix_cutTail m_cut hm (evenHalf (u ᵥ* absStepMatrix layers k))).symm

theorem tailStepEquiv_oddHalf (layers : (lam : ℕ) → ABSLayerSpec lam) {k m_cut : ℕ}
    (hm : m_cut ≤ 2 ^ k) (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * m_cut) → ZMod 2) (uTail : Fin (2 ^ (k + 1) - 2 * m_cut) → ZMod 2) :
    oddHalf (concatVec (2 * m_cut) (by rw [Nat.pow_succ]; omega) uPref uTail ᵥ*
        absStepMatrix layers k) =
      concatVec m_cut hm (stepOddPrefix layers hm uPref)
        (tailStepEquiv layers hm hcut uPref uTail).2 := by
  have h2m : 2 * m_cut ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  set u := concatVec (2 * m_cut) h2m uPref uTail
  have hp : stepOddPrefix layers hm uPref =
      cutPrefix m_cut hm (oddHalf (u ᵥ* absStepMatrix layers k)) := by
    rw [stepOddPrefix_eq_of_cut layers hm hcut u, cutPrefix_concatVec]
  rw [hp]
  exact (concatVec_cutPrefix_cutTail m_cut hm (oddHalf (u ᵥ* absStepMatrix layers k))).symm

private def headTailEquiv {α : Type*} (n : ℕ) :
    (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p j := Fin.cases p.1 p.2 j
  left_inv f := by
    ext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j' => rfl
  right_inv p := by
    rcases p with ⟨a, f⟩
    ext <;> rfl

private theorem headTailEquiv_symm_zero {α : Type*} (n : ℕ) (a : α) (f : Fin n → α) :
    (headTailEquiv n).symm (a, f) 0 = a := rfl

private theorem headTailEquiv_symm_succ {α : Type*} (n : ℕ) (a : α) (f : Fin n → α) (j : Fin n) :
    (headTailEquiv n).symm (a, f) j.succ = f j := rfl

private theorem concatVec_appendBit {α : Type*} {n m : ℕ} (hm1 : m + 1 ≤ n)
    (uPref : Fin m → α) (a : α) (uTail : Fin (n - (m + 1)) → α) :
    concatVec (m + 1) hm1 (appendBit uPref a) uTail =
      concatVec m (by omega) uPref ((headTailEquiv (n - (m + 1))).symm (a, uTail) ∘
        finCongr (by omega : n - m = n - (m + 1) + 1)) := by
  ext j
  by_cases hj1 : j.val < m
  · rw [concatVec_lt (m + 1) hm1 _ _ j (by omega), concatVec_lt m (by omega) _ _ j hj1,
      appendBit_lt _ _ _ hj1]
  · by_cases hj2 : j.val = m
    · rw [concatVec_lt (m + 1) hm1 _ _ j (by omega), concatVec_ge m (by omega) _ _ j (by omega)]
      have hsub : (⟨j.val, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj2
      rw [hsub, appendBit_last]
      have h0 : finCongr (by omega : n - m = n - (m + 1) + 1) ⟨j.val - m, by omega⟩ = 0 :=
        Fin.ext (by simp [hj2])
      rw [Function.comp_apply, h0, headTailEquiv_symm_zero]
    · rw [concatVec_ge (m + 1) hm1 _ _ j (by omega), concatVec_ge m (by omega) _ _ j (by omega)]
      have hsucc : finCongr (by omega : n - m = n - (m + 1) + 1) ⟨j.val - m, by omega⟩ =
          Fin.succ ⟨j.val - (m + 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [Function.comp_apply, hsucc, headTailEquiv_symm_succ]

/-- One-step shifted tail bijection when `2 * i ∉ (layers (k + 1)).allSet` (`i < 2 ^ k`,
without requiring any assumption on `2 * (i + 1)`): fixing `uPref : Fin (2 * i) → ZMod 2` and
`u_2i1 : ZMod 2` at index `2 * i`, the suffix `uTail` of length `2 ^ (k + 1) - (2 * i + 1)`
maps bijectively to `(u', evenTail, oddTail)` where `oddHalf` has `⟨i, _⟩ ↦ u'` and tail
`oddTail`, while `evenHalf` has `⟨i, _⟩ ↦ u_2i1 + u'` and tail `evenTail`. -/
def tailStepEquivOne (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi : i < 2 ^ k) (hnot : 2 * i ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * i) → ZMod 2) (u_2i1 : ZMod 2) :
    (Fin (2 ^ (k + 1) - (2 * i + 1)) → ZMod 2) ≃
      ZMod 2 × (Fin (2 ^ k - (i + 1)) → ZMod 2) × (Fin (2 ^ k - (i + 1)) → ZMod 2) where
  toFun uTail :=
    let eTail := tailStepEquiv layers hi.le hnot uPref
      ((headTailEquiv (2 ^ (k + 1) - (2 * i + 1))).symm (u_2i1, uTail) ∘
        finCongr (by rw [Nat.pow_succ]; omega :
          2 ^ (k + 1) - 2 * i = 2 ^ (k + 1) - (2 * i + 1) + 1))
    let pe := headTailEquiv (2 ^ k - (i + 1))
      (eTail.1 ∘ finCongr (by omega : 2 ^ k - (i + 1) + 1 = 2 ^ k - i))
    let po := headTailEquiv (2 ^ k - (i + 1))
      (eTail.2 ∘ finCongr (by omega : 2 ^ k - (i + 1) + 1 = 2 ^ k - i))
    (po.1, pe.2, po.2)
  invFun q :=
    let ePart : Fin (2 ^ k - i) → ZMod 2 :=
      (headTailEquiv (2 ^ k - (i + 1))).symm (u_2i1 + q.1, q.2.1) ∘
        finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1)
    let oPart : Fin (2 ^ k - i) → ZMod 2 :=
      (headTailEquiv (2 ^ k - (i + 1))).symm (q.1, q.2.2) ∘
        finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1)
    let uFullTail := (tailStepEquiv layers hi.le hnot uPref).symm (ePart, oPart)
    (headTailEquiv (2 ^ (k + 1) - (2 * i + 1))
      (uFullTail ∘ finCongr (by rw [Nat.pow_succ]; omega :
        2 ^ (k + 1) - (2 * i + 1) + 1 = 2 ^ (k + 1) - 2 * i))).2
  left_inv uTail := by
    dsimp only
    have h2i1 : 2 * i + 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    set uFullTail : Fin (2 ^ (k + 1) - 2 * i) → ZMod 2 :=
      (headTailEquiv (2 ^ (k + 1) - (2 * i + 1))).symm (u_2i1, uTail) ∘
        finCongr (by rw [Nat.pow_succ]; omega :
          2 ^ (k + 1) - 2 * i = 2 ^ (k + 1) - (2 * i + 1) + 1)
    set res := tailStepEquiv layers hi.le hnot uPref uFullTail
    have hsum := vecMul_absStepMatrix_eq_two_mul_add_succ layers hi hnot
      (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail)
    have he_hd : res.1 ⟨0, by omega⟩ =
        (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail ᵥ*
          absStepMatrix layers k) ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ := by
      have hev := tailStepEquiv_evenHalf layers hi.le hnot uPref uFullTail
      have h0 := congrArg (fun f ↦ f ⟨i, hi⟩) hev
      rw [evenHalf_apply, concatVec_ge i hi.le _ _ _ le_rfl] at h0
      simpa [res] using h0.symm
    have ho_hd : res.2 ⟨0, by omega⟩ =
        (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail ᵥ*
          absStepMatrix layers k) ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ := by
      have hod := tailStepEquiv_oddHalf layers hi.le hnot uPref uFullTail
      have h0 := congrArg (fun f ↦ f ⟨i, hi⟩) hod
      rw [oddHalf_apply, concatVec_ge i hi.le _ _ _ le_rfl] at h0
      simpa [res] using h0.symm
    have hu_hd : (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail)
        ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ = u_2i1 := by
      rw [concatVec_ge (2 * i) (by rw [Nat.pow_succ]; omega) _ _ _ le_rfl]
      simp [uFullTail, headTailEquiv]
    rw [← he_hd, ← ho_hd, hu_hd] at hsum
    have he_hd_eq : res.1 ⟨0, by omega⟩ = u_2i1 + res.2 ⟨0, by omega⟩ :=
      (zmod2_add_eq_iff _ _ _).mp hsum
    have he_rec : (headTailEquiv (2 ^ k - (i + 1))).symm
        (u_2i1 + (headTailEquiv (2 ^ k - (i + 1))
          (res.2 ∘ finCongr (by omega : 2 ^ k - (i + 1) + 1 = 2 ^ k - i))).1,
        (headTailEquiv (2 ^ k - (i + 1))
          (res.1 ∘ finCongr (by omega : 2 ^ k - (i + 1) + 1 = 2 ^ k - i))).2) ∘
        finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1) = res.1 := by
      have ho1 : (headTailEquiv (2 ^ k - (i + 1))
          (res.2 ∘ finCongr (by omega : 2 ^ k - (i + 1) + 1 = 2 ^ k - i))).1 =
          res.2 ⟨0, by omega⟩ := rfl
      rw [ho1, ← he_hd_eq]
      ext j
      by_cases hj : j.val = 0
      · have hj0 : finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1) j = 0 :=
          Fin.ext (by simp [hj])
        rw [Function.comp_apply, hj0, headTailEquiv_symm_zero]
        exact congrArg res.1 (Fin.ext (by simp [hj]))
      · have hsucc : finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1) j =
            Fin.succ ⟨j.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [Function.comp_apply, hsucc, headTailEquiv_symm_succ]
        exact congrArg res.1 (Fin.ext (by simp; omega))
    have ho_rec : (headTailEquiv (2 ^ k - (i + 1))).symm
        ((headTailEquiv (2 ^ k - (i + 1))
          (res.2 ∘ finCongr (by omega : 2 ^ k - (i + 1) + 1 = 2 ^ k - i))).1,
        (headTailEquiv (2 ^ k - (i + 1))
          (res.2 ∘ finCongr (by omega : 2 ^ k - (i + 1) + 1 = 2 ^ k - i))).2) ∘
        finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1) = res.2 := by
      rw [Equiv.symm_apply_apply]
      ext j; simp
    rw [he_rec, ho_rec, show (res.1, res.2) = res from Prod.eta res, Equiv.symm_apply_apply]
    ext j
    simp [uFullTail, headTailEquiv]
  right_inv q := by
    rcases q with ⟨u', eTail, oTail⟩
    dsimp only
    set ePart : Fin (2 ^ k - i) → ZMod 2 :=
      (headTailEquiv (2 ^ k - (i + 1))).symm (u_2i1 + u', eTail) ∘
        finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1)
    set oPart : Fin (2 ^ k - i) → ZMod 2 :=
      (headTailEquiv (2 ^ k - (i + 1))).symm (u', oTail) ∘
        finCongr (by omega : 2 ^ k - i = 2 ^ k - (i + 1) + 1)
    set uFullTail := (tailStepEquiv layers hi.le hnot uPref).symm (ePart, oPart)
    have hpair : tailStepEquiv layers hi.le hnot uPref uFullTail = (ePart, oPart) :=
      (tailStepEquiv layers hi.le hnot uPref).apply_symm_apply (ePart, oPart)
    have hsum := vecMul_absStepMatrix_eq_two_mul_add_succ layers hi hnot
      (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail)
    have he_hd : ePart ⟨0, by omega⟩ =
        (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail ᵥ*
          absStepMatrix layers k) ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ := by
      have hev := tailStepEquiv_evenHalf layers hi.le hnot uPref uFullTail
      rw [hpair] at hev
      have h0 := congrArg (fun f ↦ f ⟨i, hi⟩) hev
      rw [evenHalf_apply, concatVec_ge i hi.le _ _ _ le_rfl] at h0
      simpa using h0.symm
    have ho_hd : oPart ⟨0, by omega⟩ =
        (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail ᵥ*
          absStepMatrix layers k) ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ := by
      have hod := tailStepEquiv_oddHalf layers hi.le hnot uPref uFullTail
      rw [hpair] at hod
      have h0 := congrArg (fun f ↦ f ⟨i, hi⟩) hod
      rw [oddHalf_apply, concatVec_ge i hi.le _ _ _ le_rfl] at h0
      simpa using h0.symm
    have hu_hd : uFullTail ⟨0, by rw [Nat.pow_succ]; omega⟩ = u_2i1 := by
      have hc : (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail)
          ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ = uFullTail ⟨0, by rw [Nat.pow_succ]; omega⟩ := by
        rw [concatVec_ge (2 * i) (by rw [Nat.pow_succ]; omega) _ _ _ le_rfl]
        simp
      rw [← hc, ← hsum, ← he_hd, ← ho_hd]
      have he0 : ePart ⟨0, by omega⟩ = u_2i1 + u' := rfl
      have ho0 : oPart ⟨0, by omega⟩ = u' := rfl
      rw [he0, ho0]
      exact zmod2_add_cancel_right u_2i1 u'
    have hu_rec : (headTailEquiv (2 ^ (k + 1) - (2 * i + 1))).symm
        (u_2i1, (headTailEquiv (2 ^ (k + 1) - (2 * i + 1))
          (uFullTail ∘ finCongr (by rw [Nat.pow_succ]; omega :
            2 ^ (k + 1) - (2 * i + 1) + 1 = 2 ^ (k + 1) - 2 * i))).2) ∘
        finCongr (by rw [Nat.pow_succ]; omega :
          2 ^ (k + 1) - 2 * i = 2 ^ (k + 1) - (2 * i + 1) + 1) = uFullTail := by
      ext j
      by_cases hj : j.val = 0
      · have hj0 : finCongr (by rw [Nat.pow_succ]; omega :
            2 ^ (k + 1) - 2 * i = 2 ^ (k + 1) - (2 * i + 1) + 1) j = 0 :=
          Fin.ext (by simp [hj])
        rw [Function.comp_apply, hj0, headTailEquiv_symm_zero, ← hu_hd]
        exact congrArg uFullTail (Fin.ext (by simp [hj]))
      · have hsucc : finCongr (by rw [Nat.pow_succ]; omega :
            2 ^ (k + 1) - 2 * i = 2 ^ (k + 1) - (2 * i + 1) + 1) j =
            Fin.succ ⟨j.val - 1, by rw [Nat.pow_succ] at *; omega⟩ := Fin.ext (by simp; omega)
        rw [Function.comp_apply, hsucc, headTailEquiv_symm_succ]
        exact congrArg uFullTail (Fin.ext (by simp; omega))
    rw [hu_rec, hpair]
    ext <;> rfl

theorem tailStepEquivOne_evenHalf (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi : i < 2 ^ k) (hnot : 2 * i ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * i) → ZMod 2) (u_2i1 : ZMod 2)
    (uTail : Fin (2 ^ (k + 1) - (2 * i + 1)) → ZMod 2) :
    let h2i1 : 2 * i + 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let q := tailStepEquivOne layers hi hnot uPref u_2i1 uTail
    evenHalf (concatVec (2 * i + 1) h2i1 (appendBit uPref u_2i1) uTail ᵥ*
        absStepMatrix layers k) =
      concatVec (i + 1) hi (appendBit (stepEvenPrefix layers hi.le uPref) (u_2i1 + q.1))
        q.2.1 := by
  intro h2i1 q
  set uFullTail : Fin (2 ^ (k + 1) - 2 * i) → ZMod 2 :=
    (headTailEquiv (2 ^ (k + 1) - (2 * i + 1))).symm (u_2i1, uTail) ∘
      finCongr (by rw [Nat.pow_succ]; omega :
        2 ^ (k + 1) - 2 * i = 2 ^ (k + 1) - (2 * i + 1) + 1)
  have hconc : concatVec (2 * i + 1) h2i1 (appendBit uPref u_2i1) uTail =
      concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail :=
    concatVec_appendBit h2i1 uPref u_2i1 uTail
  rw [hconc, tailStepEquiv_evenHalf layers hi.le hnot uPref uFullTail]
  have hsum := vecMul_absStepMatrix_eq_two_mul_add_succ layers hi hnot
    (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail)
  have he_hd : (tailStepEquiv layers hi.le hnot uPref uFullTail).1 ⟨0, by omega⟩ =
      (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail ᵥ*
        absStepMatrix layers k) ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ := by
    have hev := tailStepEquiv_evenHalf layers hi.le hnot uPref uFullTail
    have h0 := congrArg (fun f ↦ f ⟨i, hi⟩) hev
    rw [evenHalf_apply, concatVec_ge i hi.le _ _ _ le_rfl] at h0
    simpa using h0.symm
  have ho_hd : (tailStepEquiv layers hi.le hnot uPref uFullTail).2 ⟨0, by omega⟩ =
      (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail ᵥ*
        absStepMatrix layers k) ⟨2 * i + 1, by rw [Nat.pow_succ]; omega⟩ := by
    have hod := tailStepEquiv_oddHalf layers hi.le hnot uPref uFullTail
    have h0 := congrArg (fun f ↦ f ⟨i, hi⟩) hod
    rw [oddHalf_apply, concatVec_ge i hi.le _ _ _ le_rfl] at h0
    simpa using h0.symm
  have hu_hd : (concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail)
      ⟨2 * i, by rw [Nat.pow_succ]; omega⟩ = u_2i1 := by
    rw [concatVec_ge (2 * i) (by rw [Nat.pow_succ]; omega) _ _ _ le_rfl]
    simp [uFullTail, headTailEquiv]
  rw [← he_hd, ← ho_hd, hu_hd] at hsum
  have he_hd_eq : (tailStepEquiv layers hi.le hnot uPref uFullTail).1 ⟨0, by omega⟩ =
      u_2i1 + q.1 := by
    have hq1 : q.1 = (tailStepEquiv layers hi.le hnot uPref uFullTail).2 ⟨0, by omega⟩ := rfl
    rw [hq1]
    exact (zmod2_add_eq_iff _ _ _).mp hsum
  ext j
  by_cases hj1 : j.val < i
  · rw [concatVec_lt i hi.le _ _ j hj1, concatVec_lt (i + 1) hi _ _ j (by omega),
      appendBit_lt _ _ _ hj1]
  · by_cases hj2 : j.val = i
    · rw [concatVec_lt (i + 1) hi _ _ j (by omega), concatVec_ge i hi.le _ _ j (by omega)]
      have hsub : (⟨j.val, by omega⟩ : Fin (i + 1)) = ⟨i, Nat.lt_succ_self i⟩ := Fin.ext hj2
      rw [hsub, appendBit_last, ← he_hd_eq]
      exact congrArg (tailStepEquiv layers hi.le hnot uPref uFullTail).1 (Fin.ext (by simp [hj2]))
    · rw [concatVec_ge (i + 1) hi _ _ j (by omega), concatVec_ge i hi.le _ _ j (by omega)]
      exact congrArg (tailStepEquiv layers hi.le hnot uPref uFullTail).1
        (Fin.ext (by simp; omega))

theorem tailStepEquivOne_oddHalf (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ}
    (hi : i < 2 ^ k) (hnot : 2 * i ∉ (layers (k + 1)).allSet)
    (uPref : Fin (2 * i) → ZMod 2) (u_2i1 : ZMod 2)
    (uTail : Fin (2 ^ (k + 1) - (2 * i + 1)) → ZMod 2) :
    let h2i1 : 2 * i + 1 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let q := tailStepEquivOne layers hi hnot uPref u_2i1 uTail
    oddHalf (concatVec (2 * i + 1) h2i1 (appendBit uPref u_2i1) uTail ᵥ*
        absStepMatrix layers k) =
      concatVec (i + 1) hi (appendBit (stepOddPrefix layers hi.le uPref) q.1) q.2.2 := by
  intro h2i1 q
  set uFullTail : Fin (2 ^ (k + 1) - 2 * i) → ZMod 2 :=
    (headTailEquiv (2 ^ (k + 1) - (2 * i + 1))).symm (u_2i1, uTail) ∘
      finCongr (by rw [Nat.pow_succ]; omega :
        2 ^ (k + 1) - 2 * i = 2 ^ (k + 1) - (2 * i + 1) + 1)
  have hconc : concatVec (2 * i + 1) h2i1 (appendBit uPref u_2i1) uTail =
      concatVec (2 * i) (by rw [Nat.pow_succ]; omega) uPref uFullTail :=
    concatVec_appendBit h2i1 uPref u_2i1 uTail
  rw [hconc, tailStepEquiv_oddHalf layers hi.le hnot uPref uFullTail]
  ext j
  by_cases hj1 : j.val < i
  · rw [concatVec_lt i hi.le _ _ j hj1, concatVec_lt (i + 1) hi _ _ j (by omega),
      appendBit_lt _ _ _ hj1]
  · by_cases hj2 : j.val = i
    · rw [concatVec_lt (i + 1) hi _ _ j (by omega), concatVec_ge i hi.le _ _ j (by omega)]
      have hsub : (⟨j.val, by omega⟩ : Fin (i + 1)) = ⟨i, Nat.lt_succ_self i⟩ := Fin.ext hj2
      rw [hsub, appendBit_last]
      exact congrArg (tailStepEquiv layers hi.le hnot uPref uFullTail).2 (Fin.ext (by simp [hj2]))
    · rw [concatVec_ge (i + 1) hi _ _ j (by omega), concatVec_ge i hi.le _ _ j (by omega)]
      exact congrArg (tailStepEquiv layers hi.le hnot uPref uFullTail).2
        (Fin.ext (by simp; omega))

/-! ### Max-product splitting lemmas for `absBlockProb` and `approxDBISubchannel` -/

/-- Factoring `sup'` of a product over a product type `A × B` under nonnegativity. -/
theorem sup'_prod_mul {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → ℝ) (g : B → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) :
    Finset.univ.sup' Finset.univ_nonempty (fun p : A × B ↦ f p.1 * g p.2) =
      (Finset.univ.sup' Finset.univ_nonempty f) *
        (Finset.univ.sup' Finset.univ_nonempty g) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hf_le := Finset.le_sup' f (Finset.mem_univ p.1)
    have hg_le := Finset.le_sup' g (Finset.mem_univ p.2)
    have hsup_f : 0 ≤ Finset.univ.sup' Finset.univ_nonempty f := le_trans (hf p.1) hf_le
    exact mul_le_mul hf_le hg_le (hg p.2) hsup_f
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [ha₀, hb₀]
    exact Finset.le_sup' (fun p : A × B ↦ f p.1 * g p.2) (Finset.mem_univ (a₀, b₀))

private theorem sup'_equiv_prod_mul {T A B : Type*} [Fintype T] [Fintype A] [Fintype B]
    [Nonempty T] [Nonempty A] [Nonempty B] (e : T ≃ A × B)
    (h : T → ℝ) (f : A → ℝ) (g : B → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (heq : ∀ t : T, h t = f (e t).1 * g (e t).2) :
    Finset.univ.sup' Finset.univ_nonempty h =
      (Finset.univ.sup' Finset.univ_nonempty f) *
        (Finset.univ.sup' Finset.univ_nonempty g) := by
  have hs : Finset.univ.sup' Finset.univ_nonempty h =
      Finset.univ.sup' Finset.univ_nonempty (fun p : A × B ↦ f p.1 * g p.2) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun t _ ↦ ?_
      rw [heq t]
      exact Finset.le_sup' (fun p : A × B ↦ f p.1 * g p.2) (Finset.mem_univ (e t))
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      have hback := heq (e.symm p)
      rw [e.apply_symm_apply] at hback
      rw [← hback]
      exact Finset.le_sup' h (Finset.mem_univ (e.symm p))
  rw [hs, sup'_prod_mul f g hf hg]

theorem absBlockProb_nonneg {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    0 ≤ absBlockProb layers m W y u := by
  rw [absBlockProb_def]
  exact Finset.prod_nonneg fun j _ ↦ hW _ (y j)

/-- Master cut-splitting identity for max-product over a suffix at any uncoupled cut
`2 * m_cut ∉ (layers (k + 1)).allSet`. -/
theorem sup'_absBlockProb_cut {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k m_cut : ℕ} (hm : m_cut ≤ 2 ^ k) (hcut : 2 * m_cut ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * m_cut) → ZMod 2) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun uTail : Fin (2 ^ (k + 1) - 2 * m_cut) → ZMod 2 ↦
          absBlockProb layers (k + 1) W y
            (concatVec (2 * m_cut) (by rw [Nat.pow_succ]; omega) uPref uTail)) =
      (Finset.univ.sup' Finset.univ_nonempty
        (fun eTail : Fin (2 ^ k - m_cut) → ZMod 2 ↦
          absBlockProb layers k W (evenHalf y)
            (concatVec m_cut hm (stepEvenPrefix layers hm uPref) eTail))) *
      (Finset.univ.sup' Finset.univ_nonempty
        (fun oTail : Fin (2 ^ k - m_cut) → ZMod 2 ↦
          absBlockProb layers k W (oddHalf y)
            (concatVec m_cut hm (stepOddPrefix layers hm uPref) oTail))) := by
  refine sup'_equiv_prod_mul (tailStepEquiv layers hm hcut uPref) _ _ _
    (fun _ ↦ absBlockProb_nonneg layers k hW _ _)
    (fun _ ↦ absBlockProb_nonneg layers k hW _ _) fun uTail ↦ ?_
  rw [absBlockProb_succ,
    tailStepEquiv_evenHalf layers hm hcut uPref uTail,
    tailStepEquiv_oddHalf layers hm hcut uPref uTail]

/-- Master 1-step shifted cut-splitting identity via `tailStepEquivOne` when
`2 * i ∉ (layers (k + 1)).allSet` (`i < 2 ^ k`). -/
theorem sup'_absBlockProb_cutOne {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    {k i : ℕ} (hi : i < 2 ^ k) (hnot : 2 * i ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (u_2i1 : ZMod 2) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun uTail : Fin (2 ^ (k + 1) - (2 * i + 1)) → ZMod 2 ↦
          absBlockProb layers (k + 1) W y
            (concatVec (2 * i + 1) (by rw [Nat.pow_succ]; omega)
              (appendBit uPref u_2i1) uTail)) =
      max
        ((Finset.univ.sup' Finset.univ_nonempty
          (fun eTail : Fin (2 ^ k - (i + 1)) → ZMod 2 ↦
            absBlockProb layers k W (evenHalf y)
              (concatVec (i + 1) hi (appendBit (stepEvenPrefix layers hi.le uPref) (u_2i1 + 0))
                eTail))) *
         (Finset.univ.sup' Finset.univ_nonempty
          (fun oTail : Fin (2 ^ k - (i + 1)) → ZMod 2 ↦
            absBlockProb layers k W (oddHalf y)
              (concatVec (i + 1) hi (appendBit (stepOddPrefix layers hi.le uPref) 0) oTail))))
        ((Finset.univ.sup' Finset.univ_nonempty
          (fun eTail : Fin (2 ^ k - (i + 1)) → ZMod 2 ↦
            absBlockProb layers k W (evenHalf y)
              (concatVec (i + 1) hi (appendBit (stepEvenPrefix layers hi.le uPref) (u_2i1 + 1))
                eTail))) *
         (Finset.univ.sup' Finset.univ_nonempty
          (fun oTail : Fin (2 ^ k - (i + 1)) → ZMod 2 ↦
            absBlockProb layers k W (oddHalf y)
              (concatVec (i + 1) hi (appendBit (stepOddPrefix layers hi.le uPref) 1) oTail)))) := by
  let e := tailStepEquivOne layers hi hnot uPref u_2i1
  let F : ZMod 2 → (Fin (2 ^ k - (i + 1)) → ZMod 2) → ℝ := fun u' eTail ↦
    absBlockProb layers k W (evenHalf y)
      (concatVec (i + 1) hi (appendBit (stepEvenPrefix layers hi.le uPref) (u_2i1 + u')) eTail)
  let G : ZMod 2 → (Fin (2 ^ k - (i + 1)) → ZMod 2) → ℝ := fun u' oTail ↦
    absBlockProb layers k W (oddHalf y)
      (concatVec (i + 1) hi (appendBit (stepOddPrefix layers hi.le uPref) u') oTail)
  have heq : ∀ uTail : Fin (2 ^ (k + 1) - (2 * i + 1)) → ZMod 2,
      absBlockProb layers (k + 1) W y
        (concatVec (2 * i + 1) (by rw [Nat.pow_succ]; omega) (appendBit uPref u_2i1) uTail) =
        F (e uTail).1 (e uTail).2.1 * G (e uTail).1 (e uTail).2.2 := by
    intro uTail
    rw [absBlockProb_succ, tailStepEquivOne_evenHalf layers hi hnot uPref u_2i1 uTail,
      tailStepEquivOne_oddHalf layers hi hnot uPref u_2i1 uTail]
  have hprod : ∀ b : ZMod 2,
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : (Fin (2 ^ k - (i + 1)) → ZMod 2) × (Fin (2 ^ k - (i + 1)) → ZMod 2) ↦
          F b p.1 * G b p.2) =
        (Finset.univ.sup' Finset.univ_nonempty (F b)) *
          (Finset.univ.sup' Finset.univ_nonempty (G b)) :=
    fun b ↦ sup'_prod_mul (F b) (G b) (fun _ ↦ absBlockProb_nonneg layers k hW _ _)
      (fun _ ↦ absBlockProb_nonneg layers k hW _ _)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun uTail _ ↦ ?_
    rw [heq uTail]
    rcases Fin.exists_fin_two.mp ⟨(e uTail).1, rfl⟩ with hb | hb
    · rw [hb]
      refine le_max_of_le_left ?_
      rw [← hprod 0]
      exact Finset.le_sup' (fun p ↦ F 0 p.1 * G 0 p.2) (Finset.mem_univ (e uTail).2)
    · rw [hb]
      refine le_max_of_le_right ?_
      rw [← hprod 1]
      exact Finset.le_sup' (fun p ↦ F 1 p.1 * G 1 p.2) (Finset.mem_univ (e uTail).2)
  · refine max_le ?_ ?_
    · rw [← hprod 0]
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      have hback := heq (e.symm (0, p))
      rw [e.apply_symm_apply] at hback
      rw [← hback]
      exact Finset.le_sup'
        (fun uTail ↦ absBlockProb layers (k + 1) W y
          (concatVec (2 * i + 1) (by rw [Nat.pow_succ]; omega) (appendBit uPref u_2i1) uTail))
        (Finset.mem_univ (e.symm (0, p)))
    · rw [← hprod 1]
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      have hback := heq (e.symm (1, p))
      rw [e.apply_symm_apply] at hback
      rw [← hback]
      exact Finset.le_sup'
        (fun uTail ↦ absBlockProb layers (k + 1) W y
          (concatVec (2 * i + 1) (by rw [Nat.pow_succ]; omega) (appendBit uPref u_2i1) uTail))
        (Finset.mem_univ (e.symm (1, p)))

private theorem spliceTwo_eq_concatVec_cutPrefix {n r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < n)
    (uPref : Fin (r - 1) → ZMod 2) (a b : ZMod 2) (uTail : Fin (n - (r + 1)) → ZMod 2) :
    spliceTwo hr1 hr2 uPref a b uTail =
      concatVec (r + 1) (by omega)
        (cutPrefix (r + 1) (by omega) (spliceTwo hr1 hr2 uPref a b 0)) uTail := by
  ext j
  by_cases hj1 : j.val < r - 1
  · rw [spliceTwo_lt hr1 hr2 _ _ _ _ j hj1, concatVec_lt (r + 1) (by omega) _ _ j (by omega),
      cutPrefix_apply, spliceTwo_lt hr1 hr2 _ _ _ _ ⟨j.val, by omega⟩ hj1]
  · by_cases hj2 : j.val = r - 1
    · have hjeq : j = ⟨r - 1, by omega⟩ := Fin.ext hj2
      rw [hjeq, spliceTwo_fst, concatVec_lt (r + 1) (by omega) _ _ ⟨r - 1, by omega⟩
        (by dsimp only; omega), cutPrefix_apply, spliceTwo_fst]
    · by_cases hj3 : j.val = r
      · have hjeq : j = ⟨r, hr2⟩ := Fin.ext hj3
        rw [hjeq, spliceTwo_snd, concatVec_lt (r + 1) (by omega) _ _ ⟨r, hr2⟩
          (by dsimp only; omega), cutPrefix_apply, spliceTwo_snd]
      · have hge : r + 1 ≤ j.val := by omega
        rw [spliceTwo_gt hr1 hr2 _ _ _ _ j hge, concatVec_ge (r + 1) (by omega) _ _ j hge]

private theorem concatVec_eq_spliceTwo_of_prefix {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n)
    (v : Fin (i + 1) → ZMod 2) (uTail : Fin (n - (i + 1)) → ZMod 2) :
    concatVec (i + 1) (by omega) v uTail =
      spliceTwo hi1 hi2 (fun r : Fin (i - 1) ↦ v ⟨r.val, by omega⟩)
        (v ⟨i - 1, by omega⟩) (v ⟨i, Nat.lt_succ_self i⟩) uTail := by
  ext j
  by_cases hj1 : j.val < i - 1
  · rw [concatVec_lt (i + 1) (by omega) _ _ j (by omega), spliceTwo_lt hi1 hi2 _ _ _ _ j hj1]
  · by_cases hj2 : j.val = i - 1
    · have hjeq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
      rw [hjeq, spliceTwo_fst, concatVec_lt (i + 1) (by omega) _ _ ⟨i - 1, by omega⟩
        (by dsimp only; omega)]
    · by_cases hj3 : j.val = i
      · have hjeq : j = ⟨i, hi2⟩ := Fin.ext hj3
        rw [hjeq, spliceTwo_snd, concatVec_lt (i + 1) (by omega) _ _ ⟨i, hi2⟩
          (by dsimp only; omega)]
      · have hge : i + 1 ≤ j.val := by omega
        rw [concatVec_ge (i + 1) (by omega) _ _ j hge, spliceTwo_gt hi1 hi2 _ _ _ _ j hge]

private theorem sup'_concatVec_eq_approxDBISubchannel {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (W : ZMod 2 → Y → ℝ) (yh : Fin (2 ^ k) → Y)
    (vh : Fin (2 ^ k) → ZMod 2) (b2 : ZMod 2) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun t : Fin (2 ^ k - (i + 1)) → ZMod 2 ↦
          absBlockProb layers k W yh
            (concatVec (i + 1) hi2 (appendBit (cutPrefix i hi2.le vh) b2) t)) =
      approxDBISubchannel layers k W i hi1 hi2
        (vh ⟨i - 1, by omega⟩, b2) (yh, prefixOf i (by omega) vh) := by
  rw [approxDBISubchannel_def]
  dsimp only
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun t ↦ ?_)
  rw [concatVec_eq_spliceTwo_of_prefix hi1 hi2]
  have h1 : (fun r : Fin (i - 1) ↦ appendBit (cutPrefix i hi2.le vh) b2 ⟨r.val, by omega⟩) =
      prefixOf i (by omega) vh := by
    ext r
    have hr := r.isLt
    rw [appendBit_lt _ _ _ (by dsimp only; omega), cutPrefix_apply, prefixOf_apply]
  have h2 : appendBit (cutPrefix i hi2.le vh) b2 ⟨i - 1, by omega⟩ = vh ⟨i - 1, by omega⟩ := by
    rw [appendBit_lt _ _ _ (by dsimp only; omega), cutPrefix_apply]
  have h3 : appendBit (cutPrefix i hi2.le vh) b2 ⟨i, Nat.lt_succ_self i⟩ = b2 :=
    appendBit_last _ _
  rw [h1, h2, h3]

private theorem sup'_cutPrefix_eq_max_approxDBISubchannel {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (W : ZMod 2 → Y → ℝ) (yh : Fin (2 ^ k) → Y) (vh : Fin (2 ^ k) → ZMod 2) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun t : Fin (2 ^ k - i) → ZMod 2 ↦
          absBlockProb layers k W yh (concatVec i hi2.le (cutPrefix i hi2.le vh) t)) =
      max
        (approxDBISubchannel layers k W i hi1 hi2
          (vh ⟨i - 1, by omega⟩, 0) (yh, prefixOf i (by omega) vh))
        (approxDBISubchannel layers k W i hi1 hi2
          (vh ⟨i - 1, by omega⟩, 1) (yh, prefixOf i (by omega) vh)) := by
  rw [← approxBitSubchannel_eq_max_approxDBISubchannel layers k W i hi1 hi2
    (vh ⟨i - 1, by omega⟩) (yh, prefixOf i (by omega) vh), approxBitSubchannel_def]
  have hs : ∀ t : Fin (2 ^ k - i) → ZMod 2,
      concatVec i hi2.le (cutPrefix i hi2.le vh) t =
        spliceOne hi1 hi2.le (prefixOf i (by omega) vh) (vh ⟨i - 1, by omega⟩) t := by
    intro t
    ext j
    by_cases hj1 : j.val < i - 1
    · rw [concatVec_lt i hi2.le _ _ j (by omega), spliceOne_lt hi1 hi2.le _ _ _ j hj1,
        cutPrefix_apply, prefixOf_apply]
    · by_cases hj2 : j.val = i - 1
      · have hjeq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
        rw [hjeq, spliceOne_eq, concatVec_lt i hi2.le _ _ ⟨i - 1, by omega⟩
          (by dsimp only; omega), cutPrefix_apply]
      · have hge : i ≤ j.val := by omega
        rw [concatVec_ge i hi2.le _ _ j hge, spliceOne_gt hi1 hi2.le _ _ _ j hge]
  simp_rw [hs]

private theorem sup'_spliceTwo_eq_sup'_cutPrefix {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m r c : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 ^ m)
    (hc : c = r + 1) (hc_le : c ≤ 2 ^ m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y)
    (uPref : Fin (r - 1) → ZMod 2) (a b : ZMod 2) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun uTail : Fin (2 ^ m - (r + 1)) → ZMod 2 ↦
          absBlockProb layers m W y (spliceTwo hr1 hr2 uPref a b uTail)) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun uTail' : Fin (2 ^ m - c) → ZMod 2 ↦
          absBlockProb layers m W y
            (concatVec c hc_le (cutPrefix c hc_le (spliceTwo hr1 hr2 uPref a b 0)) uTail')) := by
  subst hc
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun uTail _ ↦ ?_
    rw [spliceTwo_eq_concatVec_cutPrefix hr1 hr2]
    exact Finset.le_sup'
      (fun t ↦ absBlockProb layers m W y
        (concatVec (r + 1) hc_le (cutPrefix (r + 1) hc_le (spliceTwo hr1 hr2 uPref a b 0)) t))
      (Finset.mem_univ uTail)
  · refine Finset.sup'_le _ _ fun uTail' _ ↦ ?_
    have hb := spliceTwo_eq_concatVec_cutPrefix hr1 hr2 uPref a b uTail'
    rw [← hb]
    exact Finset.le_sup'
      (fun t ↦ absBlockProb layers m W y (spliceTwo hr1 hr2 uPref a b t))
      (Finset.mem_univ uTail')

private theorem approxDBISubchannel_eq_max_succ {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m r r' : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 ^ m)
    (hr' : r' = r + 1) (hr'2 : r' < 2 ^ m) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) (uPref : Fin (r - 1) → ZMod 2) (a b : ZMod 2) :
    let uPref' : Fin (r' - 1) → ZMod 2 :=
      appendBit uPref a ∘ finCongr (by omega : r' - 1 = (r - 1) + 1)
    approxDBISubchannel layers m W r hr1 hr2 (a, b) (y, uPref) =
      max
        (approxDBISubchannel layers m W r' (by omega) hr'2 (b, 0) (y, uPref'))
        (approxDBISubchannel layers m W r' (by omega) hr'2 (b, 1) (y, uPref')) := by
  intro uPref'
  subst hr'
  let u := spliceTwo hr1 hr2 uPref a b 0
  have huPref : prefixOf r (by omega) u = uPref := by
    ext q
    rw [prefixOf_apply]
    exact spliceTwo_lt hr1 hr2 uPref a b 0 ⟨q.val, by omega⟩ q.isLt
  have huPref' : prefixOf (r + 1) (by omega) u = uPref' := by
    ext q
    by_cases hq : q.val < r - 1
    · have h0 : (finCongr (by omega : r + 1 - 1 = (r - 1) + 1) q).val < r - 1 := by simp [hq]
      simp only [uPref', Function.comp_apply, appendBit_lt _ _ _ h0, prefixOf_apply]
      exact spliceTwo_lt hr1 hr2 uPref a b 0 ⟨q.val, by omega⟩ hq
    · have hqeq : q.val = r - 1 := by have := q.isLt; omega
      have h0 : finCongr (by omega : r + 1 - 1 = (r - 1) + 1) q =
          ⟨r - 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp [hqeq])
      simp only [uPref', Function.comp_apply, h0, appendBit_last, prefixOf_apply]
      have hqsub : (⟨q.val, by omega⟩ : Fin (2 ^ m)) = ⟨r - 1, by omega⟩ := Fin.ext hqeq
      rw [hqsub]
      exact spliceTwo_fst hr1 hr2 uPref a b 0
  have ha_eq : u ⟨r - 1, by omega⟩ = a := spliceTwo_fst hr1 hr2 uPref a b 0
  have h1 := approxBitSubchannel_succ_eq_approxDBISubchannel layers m W r hr1 hr2 u b y
  rw [huPref, ha_eq] at h1
  rw [← h1, approxBitSubchannel_eq_max_approxDBISubchannel layers m W (r + 1) (by omega) hr'2 b
    (y, prefixOf (r + 1) (by omega) u), huPref']

private theorem spliceOne_last_eq {k : ℕ} (v : Fin (2 ^ k) → ZMod 2)
    (t : Fin (2 ^ k - 2 ^ k) → ZMod 2) :
    spliceOne Nat.one_le_two_pow le_rfl (prefixOf (2 ^ k) (by omega) v)
      (v ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩) t = v := by
  ext j
  have hj_lt := j.isLt
  by_cases hj1 : j.val < 2 ^ k - 1
  · simp [hj1]
  · have hjeq : j = ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hjeq, spliceOne_eq]

/-- 0-step max-product splitting of `approxDBISubchannel` at index `2 * i + 1` when
`2 * (i + 1) ∉ (layers (k + 1)).allSet` (`1 ≤ i < 2 ^ k`). -/
theorem approxDBISubchannel_sup_split {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hcut : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i) → ZMod 2) (a b : ZMod 2) :
    let hr1 : 1 ≤ 2 * i + 1 := by omega
    let hr2 : 2 * i + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let u0 := spliceTwo hr1 hr2 uPref a b 0
    let w := u0 ᵥ* absStepMatrix layers k
    let e := evenHalf w
    let o := oddHalf w
    approxDBISubchannel layers (k + 1) W (2 * i + 1) hr1 hr2 (a, b) (y, uPref) =
      approxDBISubchannel layers k W i hi1 hi2
        (e ⟨i - 1, by omega⟩, e ⟨i, hi2⟩) (evenHalf y, prefixOf i (by omega) e) *
      approxDBISubchannel layers k W i hi1 hi2
        (o ⟨i - 1, by omega⟩, o ⟨i, hi2⟩) (oddHalf y, prefixOf i (by omega) o) := by
  intro hr1 hr2 u0 w e o
  rw [approxDBISubchannel_def, approxDBISubchannel_def, approxDBISubchannel_def]
  dsimp only
  have h2m : 2 * (i + 1) ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  rw [sup'_spliceTwo_eq_sup'_cutPrefix layers (k + 1) (2 * i + 1) (2 * (i + 1))
      hr1 hr2 (by omega) h2m W y uPref a b,
    sup'_absBlockProb_cut layers (by omega : i + 1 ≤ 2 ^ k) hcut hW y _,
    ← stepEvenPrefix_eq_of_cut layers (by omega : i + 1 ≤ 2 ^ k) hcut u0,
    ← stepOddPrefix_eq_of_cut layers (by omega : i + 1 ≤ 2 ^ k) hcut u0]
  congr 1
  · refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun eTail ↦ ?_)
    rw [concatVec_eq_spliceTwo_of_prefix hi1 hi2]
    refine congrArg (absBlockProb layers k W (evenHalf y))
      (congrFun (congrArg (fun p : Fin (i - 1) → ZMod 2 ↦
        spliceTwo hi1 hi2 p (e ⟨i - 1, by omega⟩) (e ⟨i, hi2⟩)) ?_) eTail)
    ext r; rw [cutPrefix_apply, prefixOf_apply]
  · refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun oTail ↦ ?_)
    rw [concatVec_eq_spliceTwo_of_prefix hi1 hi2]
    refine congrArg (absBlockProb layers k W (oddHalf y))
      (congrFun (congrArg (fun p : Fin (i - 1) → ZMod 2 ↦
        spliceTwo hi1 hi2 p (o ⟨i - 1, by omega⟩) (o ⟨i, hi2⟩)) ?_) oTail)
    ext r; rw [cutPrefix_apply, prefixOf_apply]

/-- 1-step max-product splitting of `approxDBISubchannel` at index `2 * i` when
`2 * (i + 1) ∉ (layers (k + 1)).allSet` (`1 ≤ i < 2 ^ k`), valid even if `2 * i ∈ allSet`. -/
theorem approxDBISubchannel_sup_split_even_of_not_next {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hcut : 2 * (i + 1) ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (a b : ZMod 2) :
    let hr1 : 1 ≤ 2 * i := by omega
    let hr2 : 2 * i < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let uPref' : Fin (2 * i) → ZMod 2 :=
      appendBit uPref a ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)
    let h21 : 2 * i + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let w0 := spliceTwo (by omega : 1 ≤ 2 * i + 1) h21 uPref' b 0 0 ᵥ* absStepMatrix layers k
    let w1 := spliceTwo (by omega : 1 ≤ 2 * i + 1) h21 uPref' b 1 0 ᵥ* absStepMatrix layers k
    approxDBISubchannel layers (k + 1) W (2 * i) hr1 hr2 (a, b) (y, uPref) =
      max
        (approxDBISubchannel layers k W i hi1 hi2
          (evenHalf w0 ⟨i - 1, by omega⟩, evenHalf w0 ⟨i, hi2⟩)
          (evenHalf y, prefixOf i (by omega) (evenHalf w0)) *
         approxDBISubchannel layers k W i hi1 hi2
          (oddHalf w0 ⟨i - 1, by omega⟩, oddHalf w0 ⟨i, hi2⟩)
          (oddHalf y, prefixOf i (by omega) (oddHalf w0)))
        (approxDBISubchannel layers k W i hi1 hi2
          (evenHalf w1 ⟨i - 1, by omega⟩, evenHalf w1 ⟨i, hi2⟩)
          (evenHalf y, prefixOf i (by omega) (evenHalf w1)) *
         approxDBISubchannel layers k W i hi1 hi2
          (oddHalf w1 ⟨i - 1, by omega⟩, oddHalf w1 ⟨i, hi2⟩)
          (oddHalf y, prefixOf i (by omega) (oddHalf w1))) := by
  intro hr1 hr2 uPref' h21 w0 w1
  rw [approxDBISubchannel_eq_max_succ layers (k + 1) (2 * i) (2 * i + 1)
      hr1 hr2 rfl h21 W y uPref a b,
    approxDBISubchannel_sup_split layers hi1 hi2 hcut hW y uPref' b 0,
    approxDBISubchannel_sup_split layers hi1 hi2 hcut hW y uPref' b 1]

/-- 1-step max-product splitting of `approxDBISubchannel` at index `2 * i` when
`2 * i ∉ (layers (k + 1)).allSet` (`1 ≤ i < 2 ^ k`), valid even if `2 * (i + 1) ∈ allSet`. -/
theorem approxDBISubchannel_sup_split_even_of_not_curr {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hnot : 2 * i ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 1) → ZMod 2) (a b : ZMod 2) :
    let hr1 : 1 ≤ 2 * i := by omega
    let hr2 : 2 * i < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let u0 := spliceTwo hr1 hr2 uPref a b 0
    let w := u0 ᵥ* absStepMatrix layers k
    let e := evenHalf w
    let o := oddHalf w
    approxDBISubchannel layers (k + 1) W (2 * i) hr1 hr2 (a, b) (y, uPref) =
      max
        (approxDBISubchannel layers k W i hi1 hi2
          (e ⟨i - 1, by omega⟩, b + 0) (evenHalf y, prefixOf i (by omega) e) *
         approxDBISubchannel layers k W i hi1 hi2
          (o ⟨i - 1, by omega⟩, 0) (oddHalf y, prefixOf i (by omega) o))
        (approxDBISubchannel layers k W i hi1 hi2
          (e ⟨i - 1, by omega⟩, b + 1) (evenHalf y, prefixOf i (by omega) e) *
         approxDBISubchannel layers k W i hi1 hi2
          (o ⟨i - 1, by omega⟩, 1) (oddHalf y, prefixOf i (by omega) o)) := by
  intro hr1 hr2 u0 w e o
  rw [approxDBISubchannel_def]
  have h2i : 2 * i ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  let uFullPref : Fin (2 * i) → ZMod 2 := cutPrefix (2 * i) h2i u0
  have hs_eq : ∀ uTail : Fin (2 ^ (k + 1) - (2 * i + 1)) → ZMod 2,
      spliceTwo hr1 hr2 uPref a b uTail =
        concatVec (2 * i + 1) (by rw [Nat.pow_succ]; omega) (appendBit uFullPref b) uTail := by
    intro uTail
    rw [spliceTwo_eq_concatVec_cutPrefix hr1 hr2]
    congr 1; ext j
    have hj_lt : j.val < 2 * i + 1 := j.isLt
    by_cases hj : j.val < 2 * i
    · simp [uFullPref, u0, hj]
    · have hjeq : j = ⟨2 * i, Nat.lt_succ_self (2 * i)⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq, appendBit_last, cutPrefix_apply]
      have hsub : (⟨(⟨2 * i, Nat.lt_succ_self (2 * i)⟩ : Fin (2 * i + 1)).val,
          by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) = ⟨2 * i, hr2⟩ := rfl
      rw [hsub, spliceTwo_snd]
  simp_rw [hs_eq]
  rw [sup'_absBlockProb_cutOne layers hi2 hnot hW y uFullPref b,
    ← stepEvenPrefix_eq_of_cut layers hi2.le hnot u0,
    ← stepOddPrefix_eq_of_cut layers hi2.le hnot u0,
    sup'_concatVec_eq_approxDBISubchannel layers k i hi1 hi2 W (evenHalf y) e (b + 0),
    sup'_concatVec_eq_approxDBISubchannel layers k i hi1 hi2 W (oddHalf y) o 0,
    sup'_concatVec_eq_approxDBISubchannel layers k i hi1 hi2 W (evenHalf y) e (b + 1),
    sup'_concatVec_eq_approxDBISubchannel layers k i hi1 hi2 W (oddHalf y) o 1]

/-- 2-step max-product splitting of `approxDBISubchannel` at index `2 * i - 1` when
`2 * i ∉ (layers (k + 1)).allSet` (`1 ≤ i < 2 ^ k`), valid even if `2 * (i + 1) ∈ allSet`. -/
theorem approxDBISubchannel_sup_split_odd_of_not_curr {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hnot : 2 * i ∉ (layers (k + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 ≤ W x a)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (a b : ZMod 2) :
    let hr1 : 1 ≤ 2 * i - 1 := by omega
    let hr2 : 2 * i - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let u0 := spliceTwo hr1 hr2 uPref a b 0
    let w := u0 ᵥ* absStepMatrix layers k
    let e := evenHalf w
    let o := oddHalf w
    approxDBISubchannel layers (k + 1) W (2 * i - 1) hr1 hr2 (a, b) (y, uPref) =
      max (approxDBISubchannel layers k W i hi1 hi2
            (e ⟨i - 1, by omega⟩, 0) (evenHalf y, prefixOf i (by omega) e))
          (approxDBISubchannel layers k W i hi1 hi2
            (e ⟨i - 1, by omega⟩, 1) (evenHalf y, prefixOf i (by omega) e)) *
      max (approxDBISubchannel layers k W i hi1 hi2
            (o ⟨i - 1, by omega⟩, 0) (oddHalf y, prefixOf i (by omega) o))
          (approxDBISubchannel layers k W i hi1 hi2
            (o ⟨i - 1, by omega⟩, 1) (oddHalf y, prefixOf i (by omega) o)) := by
  intro hr1 hr2 u0 w e o
  rw [approxDBISubchannel_def]
  have h2i : 2 * i ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  rw [sup'_spliceTwo_eq_sup'_cutPrefix layers (k + 1) (2 * i - 1) (2 * i)
      hr1 hr2 (by omega) h2i W y uPref a b,
    sup'_absBlockProb_cut layers hi2.le hnot hW y _,
    ← stepEvenPrefix_eq_of_cut layers hi2.le hnot u0,
    ← stepOddPrefix_eq_of_cut layers hi2.le hnot u0,
    sup'_cutPrefix_eq_max_approxDBISubchannel layers k i hi1 hi2 W (evenHalf y) e,
    sup'_cutPrefix_eq_max_approxDBISubchannel layers k i hi1 hi2 W (oddHalf y) o]

/-- 2-step reduction of `approxDBISubchannel` at index `2 * i - 1` (`1 ≤ i < 2 ^ k`) into the
maximum over `2 * i` (which then splits via `approxDBISubchannel_sup_split_even_of_not_next`
when `2 * (i + 1) ∉ (layers (k + 1)).allSet`). -/
theorem approxDBISubchannel_sup_split_odd_of_not_next {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * i - 2) → ZMod 2) (a b : ZMod 2) :
    let hr1 : 1 ≤ 2 * i - 1 := by omega
    let hr2 : 2 * i - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let uPref' : Fin (2 * i - 1) → ZMod 2 :=
      appendBit uPref a ∘ finCongr (by omega : 2 * i - 1 = (2 * i - 2) + 1)
    let h2i : 2 * i < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    approxDBISubchannel layers (k + 1) W (2 * i - 1) hr1 hr2 (a, b) (y, uPref) =
      max
        (approxDBISubchannel layers (k + 1) W (2 * i) (by omega) h2i (b, 0) (y, uPref'))
        (approxDBISubchannel layers (k + 1) W (2 * i) (by omega) h2i (b, 1) (y, uPref')) :=
  approxDBISubchannel_eq_max_succ layers (k + 1) (2 * i - 1) (2 * i)
    (by omega) (by rw [Nat.pow_succ]; omega) (by omega) (by rw [Nat.pow_succ]; omega)
    W y uPref a b

/-- Boundary splitting at `i = 2 ^ k` (`r = 2 * 2 ^ k - 1 = 2 ^ (k + 1) - 1`, `1 ≤ k`):
since `2 * 2 ^ k = 2 ^ (k + 1) ∉ allSet`, `approxDBISubchannel` at `2 ^ (k + 1) - 1` splits as
a single product of `approxBitSubchannel` at `2 ^ k` on `evenHalf` and `oddHalf`. -/
theorem approxDBISubchannel_sup_split_last {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {k : ℕ} (hk : 1 ≤ k)
    (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ (k + 1)) → Y) (uPref : Fin (2 * 2 ^ k - 2) → ZMod 2) (a b : ZMod 2) :
    let hr1 : 1 ≤ 2 * 2 ^ k - 1 := by
      have : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by omega)
      omega
    let hr2 : 2 * 2 ^ k - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    let u0 := spliceTwo hr1 hr2 uPref a b 0
    let w := u0 ᵥ* absStepMatrix layers k
    let e := evenHalf w
    let o := oddHalf w
    approxDBISubchannel layers (k + 1) W (2 * 2 ^ k - 1) hr1 hr2 (a, b) (y, uPref) =
      approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl
        (e ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩)
        (evenHalf y, prefixOf (2 ^ k) (by omega) e) *
      approxBitSubchannel layers k W (2 ^ k) Nat.one_le_two_pow le_rfl
        (o ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩)
        (oddHalf y, prefixOf (2 ^ k) (by omega) o) := by
  intro hr1 hr2 u0 w e o
  rw [approxDBISubchannel_def, approxBitSubchannel_def, approxBitSubchannel_def]
  dsimp only
  have heq_u0 : ∀ t : Fin (2 ^ (k + 1) - (2 * 2 ^ k - 1 + 1)) → ZMod 2,
      spliceTwo hr1 hr2 uPref a b t = u0 := by
    intro t; dsimp only [u0]; ext j
    have hpow := Nat.pow_succ 2 k
    have hj_lt := j.isLt
    by_cases hj1 : j.val < 2 * 2 ^ k - 2
    · rw [spliceTwo_lt hr1 hr2 uPref a b t j (by omega),
        spliceTwo_lt hr1 hr2 uPref a b 0 j (by omega)]
    · by_cases hj2 : j.val = 2 * 2 ^ k - 2
      · have hjeq : j = ⟨(2 * 2 ^ k - 1) - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hjeq, spliceTwo_fst, spliceTwo_fst]
      · have hjeq : j = ⟨2 * 2 ^ k - 1, hr2⟩ := Fin.ext (by simp; omega)
        rw [hjeq, spliceTwo_snd, spliceTwo_snd]
  have hsup_const : ∀ {A : Type} [Fintype A] [Nonempty A] (c : ℝ),
      (Finset.univ : Finset A).sup' Finset.univ_nonempty (fun _ ↦ c) = c := fun c ↦ by
    obtain ⟨x₀, hx₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset _).Nonempty)
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' (fun _ ↦ c) hx₀)
  simp_rw [heq_u0, spliceOne_last_eq]
  calc (Finset.univ.sup' Finset.univ_nonempty fun _ ↦ absBlockProb layers (k + 1) W y u0)
      = absBlockProb layers (k + 1) W y u0 := hsup_const _
    _ = absBlockProb layers k W (evenHalf y) e * absBlockProb layers k W (oddHalf y) o :=
        absBlockProb_succ layers k W y u0
    _ = (Finset.univ.sup' Finset.univ_nonempty fun _ ↦ absBlockProb layers k W (evenHalf y) e) *
          (Finset.univ.sup' Finset.univ_nonempty fun _ ↦ absBlockProb layers k W (oddHalf y) o) :=
        (congrArg (· * _) (hsup_const _).symm).trans (congrArg _ (hsup_const _).symm)

end Papers.arxiv_2601_10808
