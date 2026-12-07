/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06276.Defs

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fintype.BigOperators

/-!
# Appendix A: Majorization, Rearrangement, and Group PMF Convolution Helpers

This module formalizes Appendix A (Background on Majorization) of Béguinot, Liu, Rioul, Cheng,
and Guilley (`arXiv:2305.06276v1`) together with finite-group PMF convolution helpers needed for
the Mrs. Gerber's lemma proofs.

All results are proved under standard Lean axioms on top of the canonical shared carriers
`TauCeti.decSort`, `TauCeti.prefixSum`, `TauCeti.MajorizedBy`, `SchurConvex.SchurConvexOn`,
`PMF`, and Mathlib's rearrangement inequality (`Monovary.sum_mul_comp_perm_le_sum_mul`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Finset PaperLib

namespace Papers.arxiv_2305_06276

/-! ### 1. Probability Simplex and Majorization Bridges -/

section SimplexBridges

/-- The probability simplex in $\mathbb{R}^M$: nonnegative tuples summing to $1$. -/
def probSimplex (M : ℕ) : Set (Fin M → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem probSimplex_def (M : ℕ) :
    probSimplex M = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by rw [probSimplex]

@[simp] theorem mem_probSimplex_iff {M : ℕ} {p : Fin M → ℝ} :
    p ∈ probSimplex M ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  rw [probSimplex_def, Set.mem_ofPred_eq]

/-- Any PMF viewed as a real vector via an enumeration lies in `probSimplex`. -/
theorem pmfToVec_mem_probSimplex {X : Type*} [Fintype X]
    (e : Fin (Fintype.card X) ≃ X) (p : PMF X) :
    pmfToVec e p ∈ probSimplex (Fintype.card X) := by
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ by rw [pmfToVec_apply]; exact ENNReal.toReal_nonneg, ?_⟩
  simp only [pmfToVec_apply]
  rw [Equiv.sum_comp e (fun x ↦ (p x).toReal), sum_pmf_toReal]

/-- The largest entry of the decreasing rearrangement of a PMF vector equals `maxProb`. -/
theorem decSort_zero_eq_maxProb {X : Type*} [Fintype X] [Nonempty X]
    (e : Fin (Fintype.card X) ≃ X) (p : PMF X) :
    TauCeti.decSort (pmfToVec e p) ⟨0, Fintype.card_pos⟩ = maxProb p := by
  apply le_antisymm
  · rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, pmfToVec_apply]
    exact le_maxProb p _
  · obtain ⟨x, hx⟩ := exists_eq_maxProb p
    rw [← hx]
    have h := TauCeti.le_decSort_zero (pmfToVec e p) Fintype.card_pos (e.symm x)
    simpa [pmfToVec_apply] using h

/-- Majorization in terms of cumulative sums of decreasing rearrangements and equal total sum. -/
theorem majorizedBy_iff_prefixSum_decSort {M : ℕ} {p q : Fin M → ℝ} :
    TauCeti.MajorizedBy p q ↔
      (∀ k : Fin M, ∑ i ∈ Finset.Iic k, TauCeti.decSort p i ≤
        ∑ i ∈ Finset.Iic k, TauCeti.decSort q i) ∧ ∑ i, p i = ∑ i, q i := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin]

end SimplexBridges

/-! ### 2. Appendix Lemma 3: Schur-Convex Linear Combinations -/

section SchurCombination

private lemma abel_sum_eq {m : ℕ} (α u : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), α i * u i =
      α (Fin.last m) * (∑ i : Fin (m + 1), u i) +
        ∑ j : Fin m, (α j.castSucc - α j.succ) * TauCeti.prefixSum (j.val + 1) u := by
  have hu : ∀ i : Fin (m + 1),
      u i = TauCeti.prefixSum (i.val + 1) u - TauCeti.prefixSum i.val u := by
    intro i
    have hs := TauCeti.prefixSum_succ i.isLt u
    simp only [Fin.eta] at hs
    linarith
  have h1 : ∑ i : Fin (m + 1), α i * u i =
      (∑ i : Fin (m + 1), α i * TauCeti.prefixSum (i.val + 1) u) -
        ∑ i : Fin (m + 1), α i * TauCeti.prefixSum i.val u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hu i, mul_sub]
  rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_last, Fin.val_zero, TauCeti.prefixSum_zero, mul_zero, zero_add,
    Fin.val_castSucc, Fin.val_succ, TauCeti.prefixSum_of_le (le_refl (m + 1))]
  have hsub :
      (∑ j : Fin m, α j.castSucc * TauCeti.prefixSum (j.val + 1) u) -
        ∑ j : Fin m, α j.succ * TauCeti.prefixSum (j.val + 1) u =
      ∑ j : Fin m, (α j.castSucc - α j.succ) * TauCeti.prefixSum (j.val + 1) u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- **Schur-Convex Combination**: If $\alpha_1 \ge \cdots \ge \alpha_M$, then
$\mathbf{p} \mapsto \sum_{i=1}^M \alpha_i p_{(i)}$ is Schur-convex on $\mathbb{R}^M$. -/
theorem lemma3_schurConvex_linear_comb {M : ℕ} {α : Fin M → ℝ} (hα : Antitone α) :
    SchurConvex.SchurConvexOn Set.univ
      (fun p : Fin M → ℝ ↦ ∑ i : Fin M, α i * TauCeti.decSort p i) := by
  rw [SchurConvex.schurConvexOn_iff]
  intro p _ q _ hpq
  cases M with
  | zero => simp
  | succ m =>
    rw [abel_sum_eq α (TauCeti.decSort p), abel_sum_eq α (TauCeti.decSort q)]
    rw [TauCeti.sum_decSort, TauCeti.sum_decSort, hpq.sum_eq]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    have hdiff : 0 ≤ α j.castSucc - α j.succ :=
      sub_nonneg.mpr (hα (Fin.le_def.mpr (Nat.le_succ j.val)))
    have hps : TauCeti.prefixSum (j.val + 1) (TauCeti.decSort p) ≤
        TauCeti.prefixSum (j.val + 1) (TauCeti.decSort q) :=
      TauCeti.weaklySubmajorizedBy_def.mp hpq.weaklySubmajorizedBy (j.val + 1)
    exact mul_le_mul_of_nonneg_left hps hdiff

/-- Direct monotonicity form of the Schur-convex linear combination lemma. -/
theorem sum_mul_decSort_le_of_majorizedBy {M : ℕ} {α p q : Fin M → ℝ}
    (hα : Antitone α) (hpq : TauCeti.MajorizedBy p q) :
    ∑ i : Fin M, α i * TauCeti.decSort p i ≤ ∑ i : Fin M, α i * TauCeti.decSort q i :=
  (lemma3_schurConvex_linear_comb hα).le (Set.mem_univ p) (Set.mem_univ q) hpq

end SchurCombination

/-! ### 3. Appendix Lemma 4: Extremal and Flattest PMF Majorization Bounds -/

section MajorizationLemma

/-- For $p > 0$, $1 - \lfloor p^{-1} \rfloor p \ge 0$. -/
theorem one_sub_floor_inv_mul_nonneg {p : ℝ} (hp : 0 < p) :
    0 ≤ 1 - (⌊p⁻¹⌋₊ : ℝ) * p := by
  have hle : (⌊p⁻¹⌋₊ : ℝ) ≤ p⁻¹ := Nat.floor_le (inv_nonneg.mpr hp.le)
  have hmul : (⌊p⁻¹⌋₊ : ℝ) * p ≤ p⁻¹ * p := mul_le_mul_of_nonneg_right hle hp.le
  rw [inv_mul_cancel₀ hp.ne'] at hmul
  linarith

/-- For $p > 0$, $1 - \lfloor p^{-1} \rfloor p < p$. -/
theorem one_sub_floor_inv_mul_lt {p : ℝ} (hp : 0 < p) :
    1 - (⌊p⁻¹⌋₊ : ℝ) * p < p := by
  have hlt : p⁻¹ < (⌊p⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one p⁻¹
  have hmul : p⁻¹ * p < ((⌊p⁻¹⌋₊ : ℝ) + 1) * p := mul_lt_mul_of_pos_right hlt hp
  rw [inv_mul_cancel₀ hp.ne'] at hmul
  linarith

/-- If $M \ge 1$ and $M^{-1} \le p$, then $\lfloor p^{-1} \rfloor \le M$. -/
theorem floor_inv_le_of_inv_le {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hlo : (M : ℝ)⁻¹ ≤ p) :
    ⌊p⁻¹⌋₊ ≤ M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le : p⁻¹ ≤ (M : ℝ) := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hMpos) hlo) hMpos]
    exact hlo
  exact Nat.floor_le_of_le hinv_le

/-- If $M \ge 1$, $M^{-1} \le p$, and $\lfloor p^{-1} \rfloor = M$, then $M p = 1$. -/
theorem floor_inv_eq_of_eq_card {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hlo : (M : ℝ)⁻¹ ≤ p)
    (heq : ⌊p⁻¹⌋₊ = M) : (M : ℝ) * p = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < p := lt_of_lt_of_le (inv_pos.mpr hMpos) hlo
  have hle1 : (M : ℝ) * p ≤ 1 := by
    have h := one_sub_floor_inv_mul_nonneg hp
    rw [heq] at h
    linarith
  have hge1 : 1 ≤ (M : ℝ) * p := (inv_le_iff_one_le_mul₀' hMpos).mp hlo
  exact le_antisymm hle1 hge1

/-- Entries of `extremalPmfVec M p k` are nonnegative when $p \ge 0$ and $1 - kp \ge 0$. -/
theorem extremalPmfVec_nonneg {M k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (h0 : 0 ≤ 1 - (k : ℝ) * p) (i : Fin M) :
    0 ≤ extremalPmfVec M p k i := by
  simp only [extremalPmfVec_apply]
  split_ifs <;> linarith

/-- `extremalPmfVec M p k` is antitone whenever $0 \le 1 - kp \le p$. -/
theorem extremalPmfVec_antitone {M k : ℕ} {p : ℝ}
    (h0 : 0 ≤ 1 - (k : ℝ) * p) (h1 : 1 - (k : ℝ) * p ≤ p) :
    Antitone (extremalPmfVec M p k) := by
  intro i j hij
  simp only [extremalPmfVec_apply]
  have hij' : i.val ≤ j.val := hij
  split_ifs <;> first | linarith | omega

private lemma card_filter_val_lt {M k : ℕ} (hk : k ≤ M) :
    (Finset.univ.filter fun i : Fin M ↦ i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin M ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

/-- The entries of `extremalPmfVec M p k` sum to $1$ when $k < M$ or when $k = M$ and $kp = 1$. -/
theorem extremalPmfVec_sum_eq_one {M k : ℕ} {p : ℝ}
    (hk : k < M ∨ (k = M ∧ (k : ℝ) * p = 1)) :
    ∑ i : Fin M, extremalPmfVec M p k i = 1 := by
  rcases hk with hlt | ⟨rfl, hmul⟩
  · have hsplit : ∑ i : Fin M, extremalPmfVec M p k i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k), extremalPmfVec M p k i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ i.val < k), extremalPmfVec M p k i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k), extremalPmfVec M p k i =
        (k : ℝ) * p := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k), extremalPmfVec M p k i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k), p :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [extremalPmfVec_apply, (mem_filter.mp hi).2, ↓reduceIte]
      rw [hcongr, Finset.sum_const, card_filter_val_lt hlt.le, nsmul_eq_mul]
    have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ i.val < k), extremalPmfVec M p k i =
        1 - (k : ℝ) * p := by
      rw [Finset.sum_eq_single ⟨k, hlt⟩]
      · simp [extremalPmfVec_apply]
      · intro i hi hne
        have hge : k ≤ i.val := Nat.le_of_not_lt (mem_filter.mp hi).2
        have hne' : i.val ≠ k := fun h ↦ hne (Fin.ext h)
        simp only [extremalPmfVec_apply, (mem_filter.mp hi).2, ↓reduceIte, hne']
      · intro hnot
        exfalso
        exact hnot (mem_filter.mpr ⟨mem_univ _, Nat.lt_irrefl k⟩)
    rw [hA, hB]; ring
  · have hcongr : ∑ i : Fin k, extremalPmfVec k p k i = ∑ _i : Fin k, p :=
      Finset.sum_congr rfl fun i _ ↦ by simp [extremalPmfVec_apply, i.isLt]
    rw [hcongr, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hmul]

/-- For $M \ge 1$ and $M^{-1} \le p$, `extremalPmfVec M p ⌊p⁻¹⌋₊` lies in `probSimplex M`. -/
theorem extremalPmfVec_mem_probSimplex {M : ℕ} {p : ℝ}
    (hM : 1 ≤ M) (hlo : (M : ℝ)⁻¹ ≤ p) :
    extremalPmfVec M p ⌊p⁻¹⌋₊ ∈ probSimplex M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < p := lt_of_lt_of_le (inv_pos.mpr hMpos) hlo
  rw [mem_probSimplex_iff]
  refine ⟨extremalPmfVec_nonneg hp.le (one_sub_floor_inv_mul_nonneg hp), ?_⟩
  apply extremalPmfVec_sum_eq_one
  rcases (floor_inv_le_of_inv_le hM hlo).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by rw [heq]; exact floor_inv_eq_of_eq_card hM hlo heq⟩

/-- Entries of `flatPmfVec M p` are nonnegative when $0 \le p \le 1$. -/
theorem flatPmfVec_nonneg {M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin M) :
    0 ≤ flatPmfVec M p i := by
  simp only [flatPmfVec_apply]
  split_ifs
  · exact hp0
  · exact div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _)

/-- `flatPmfVec M p` is antitone when $M \ge 2$ and $M^{-1} \le p$. -/
theorem flatPmfVec_antitone {M : ℕ} {p : ℝ} (hM : 2 ≤ M) (hlo : (M : ℝ)⁻¹ ≤ p) :
    Antitone (flatPmfVec M p) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have hMp : 1 ≤ (M : ℝ) * p := (inv_le_iff_one_le_mul₀' hMpos).mp hlo
  have hfrac : (1 - p) / ((M - 1 : ℕ) : ℝ) ≤ p := by
    rw [div_le_iff₀ hM1pos]
    nlinarith
  intro i j hij
  simp only [flatPmfVec_apply]
  have hij' : i.val ≤ j.val := hij
  split_ifs <;> first | exact le_rfl | exact hfrac | omega

/-- The entries of `flatPmfVec M p` sum to $1$ whenever $M \ge 2$. -/
theorem flatPmfVec_sum_eq_one {M : ℕ} {p : ℝ} (hM : 2 ≤ M) :
    ∑ i : Fin M, flatPmfVec M p i = 1 := by
  have hM0 : 0 < M := by omega
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set z : Fin M := ⟨0, hM0⟩
  rw [← Finset.add_sum_erase Finset.univ (flatPmfVec M p) (mem_univ z)]
  have hz : flatPmfVec M p z = p := by simp [flatPmfVec_apply, z]
  have hrest : ∑ i ∈ Finset.univ.erase z, flatPmfVec M p i = 1 - p := by
    have hcongr : ∑ i ∈ Finset.univ.erase z, flatPmfVec M p i =
        ∑ _i ∈ Finset.univ.erase z, (1 - p) / ((M - 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : i.val ≠ 0 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
        simp [flatPmfVec_apply, hne]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (mem_univ z), card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hM1pos.ne']
  rw [hz, hrest]; ring

/-- For $M \ge 2$ and $M^{-1} \le p \le 1$, `flatPmfVec M p` lies in `probSimplex M`. -/
theorem flatPmfVec_mem_probSimplex {M : ℕ} {p : ℝ}
    (hM : 2 ≤ M) (hlo : (M : ℝ)⁻¹ ≤ p) (hhi : p ≤ 1) :
    flatPmfVec M p ∈ probSimplex M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := (inv_nonneg.mpr hMpos.le).trans hlo
  rw [mem_probSimplex_iff]
  exact ⟨flatPmfVec_nonneg hp0 hhi, flatPmfVec_sum_eq_one hM⟩

private lemma simplex_decSort_zero_bounds {M : ℕ} (hM : 1 ≤ M) {v : Fin M → ℝ}
    (hv : v ∈ probSimplex M) :
    (M : ℝ)⁻¹ ≤ TauCeti.decSort v ⟨0, hM⟩ ∧ TauCeti.decSort v ⟨0, hM⟩ ≤ 1 := by
  rw [mem_probSimplex_iff] at hv
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : ∀ i : Fin M, 0 ≤ TauCeti.decSort v i := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    exact hv.1 _
  constructor
  · rw [inv_le_iff_one_le_mul₀' hMpos]
    calc
      (1 : ℝ) = ∑ i : Fin M, v i := hv.2.symm
      _ = ∑ i : Fin M, TauCeti.decSort v i := (TauCeti.sum_decSort v).symm
      _ ≤ ∑ _i : Fin M, TauCeti.decSort v ⟨0, hM⟩ :=
            Finset.sum_le_sum fun i _ ↦ TauCeti.decSort_antitone v (Fin.le_def.mpr (Nat.zero_le _))
      _ = (M : ℝ) * TauCeti.decSort v ⟨0, hM⟩ := by simp
  · calc
      TauCeti.decSort v ⟨0, hM⟩
          ≤ ∑ i : Fin M, TauCeti.decSort v i :=
            Finset.single_le_sum (fun i _ ↦ hnonneg i) (mem_univ _)
      _ = ∑ i : Fin M, v i := TauCeti.sum_decSort v
      _ = 1 := hv.2

/-- **Majorization Upper Bound**: Any probability vector $v \in \Delta_M$ with maximum mass $p$
and $k = \lfloor p^{-1} \rfloor$ is majorized by $(p, \ldots, p, 1 - kp, 0, \ldots, 0)$. -/
theorem lemma4_majorization_upper {M : ℕ} (hM : 1 ≤ M) {v : Fin M → ℝ}
    (hv : v ∈ probSimplex M) :
    TauCeti.MajorizedBy v
      (extremalPmfVec M (TauCeti.decSort v ⟨0, hM⟩) ⌊(TauCeti.decSort v ⟨0, hM⟩)⁻¹⌋₊) := by
  set p : ℝ := TauCeti.decSort v ⟨0, hM⟩
  set k : ℕ := ⌊p⁻¹⌋₊
  obtain ⟨hlo, _⟩ := simplex_decSort_zero_bounds hM hv
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < p := lt_of_lt_of_le (inv_pos.mpr hMpos) hlo
  have hext_mem : extremalPmfVec M p k ∈ probSimplex M :=
    extremalPmfVec_mem_probSimplex hM hlo
  have hext_anti : Antitone (extremalPmfVec M p k) :=
    extremalPmfVec_antitone (one_sub_floor_inv_mul_nonneg hp) (one_sub_floor_inv_mul_lt hp).le
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [TauCeti.decSort_eq_self_of_antitone hext_anti]
    rcases le_or_gt m k with hmk | hkm
    · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i.val < k := lt_of_lt_of_le (mem_filter.mp hi).2 hmk
      simp only [extremalPmfVec_apply, hik, ↓reduceIte]
      exact TauCeti.decSort_antitone v (Fin.le_def.mpr (Nat.zero_le _))
    · have hps_ext : TauCeti.prefixSum m (extremalPmfVec M p k) = 1 := by
        rw [TauCeti.prefixSum_def, ← (mem_probSimplex_iff.mp hext_mem).2]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ i.val < m),
            extremalPmfVec M p k i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have him : m ≤ i.val := Nat.le_of_not_lt (mem_filter.mp hi).2
          have h1 : ¬ i.val < k := by omega
          have h2 : i.val ≠ k := by omega
          simp [extremalPmfVec_apply, h1, h2]
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
          (fun i : Fin M ↦ i.val < m) (extremalPmfVec M p k)
        linarith
      rw [hps_ext, TauCeti.prefixSum_def]
      have hnonneg : ∀ i : Fin M, 0 ≤ TauCeti.decSort v i := fun i ↦ by
        rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
        exact (mem_probSimplex_iff.mp hv).1 _
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < m), TauCeti.decSort v i
            ≤ ∑ i : Fin M, TauCeti.decSort v i :=
              Finset.sum_le_univ_sum_of_nonneg hnonneg
        _ = ∑ i : Fin M, v i := TauCeti.sum_decSort v
        _ = 1 := (mem_probSimplex_iff.mp hv).2
  · rw [(mem_probSimplex_iff.mp hv).2, (mem_probSimplex_iff.mp hext_mem).2]

private lemma prefixSum_succ_split {M : ℕ} (hM : 1 ≤ M) (r : ℕ) (w : Fin M → ℝ) :
    TauCeti.prefixSum (r + 1) w =
      w ⟨0, hM⟩ + TauCeti.prefixSum r (fun j : Fin (M - 1) ↦ w ⟨j.val + 1, by omega⟩) := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  set z : Fin M := ⟨0, hM⟩
  have hz : z ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < r + 1) :=
    mem_filter.mpr ⟨mem_univ z, Nat.zero_lt_succ r⟩
  rw [← Finset.add_sum_erase _ w hz]
  congr 1
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val - 1, by
      have hne : i.val ≠ 0 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have hlt : i.val < r + 1 := (mem_filter.mp (mem_erase.mp hi).2).2
    have hne : i.val ≠ 0 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
    exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁.val ≠ 0 := fun h ↦ (mem_erase.mp hi₁).1 (Fin.ext h)
    have h2 : i₂.val ≠ 0 := fun h ↦ (mem_erase.mp hi₂).1 (Fin.ext h)
    have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j hj
    have hjr : j.val < r := (mem_filter.mp hj).2
    refine ⟨⟨j.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
    refine mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [z] at this, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
  · intro i hi
    have hne : i.val ≠ 0 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
    congr 1
    exact Fin.ext (by dsimp; omega)

/-- **Majorization Lower Bound**: Any probability vector $v \in \Delta_M$ ($M \ge 2$) with maximum
mass $p$ majorizes the flattest vector $(p, \frac{1-p}{M-1}, \ldots, \frac{1-p}{M-1})$. -/
theorem lemma4_majorization_lower {M : ℕ} (hM : 2 ≤ M) {v : Fin M → ℝ}
    (hv : v ∈ probSimplex M) :
    TauCeti.MajorizedBy (flatPmfVec M (TauCeti.decSort v ⟨0, by omega⟩)) v := by
  have hM1 : 1 ≤ M := by omega
  set p : ℝ := TauCeti.decSort v ⟨0, hM1⟩
  obtain ⟨hlo, hhi⟩ := simplex_decSort_zero_bounds hM1 hv
  have hflat_mem : flatPmfVec M p ∈ probSimplex M := flatPmfVec_mem_probSimplex hM hlo hhi
  have hflat_anti : Antitone (flatPmfVec M p) := flatPmfVec_antitone hM hlo
  set tail : Fin (M - 1) → ℝ := fun j ↦ TauCeti.decSort v ⟨j.val + 1, by omega⟩
  have htail_anti : Antitone tail := fun i j hij ↦
    TauCeti.decSort_antitone v (Fin.le_def.mpr (Nat.add_le_add_right hij 1))
  have htail_sum : ∑ j : Fin (M - 1), tail j = 1 - p := by
    have hsplit := prefixSum_succ_split hM1 (M - 1) (TauCeti.decSort v)
    have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hM1
    rw [hMsub, TauCeti.prefixSum_of_le (le_refl M), TauCeti.sum_decSort,
      (mem_probSimplex_iff.mp hv).2, TauCeti.prefixSum_of_le (le_refl (M - 1))] at hsplit
    linarith
  have hmaj_tail :
      TauCeti.MajorizedBy (fun _ : Fin (M - 1) ↦ (1 - p) / ((M - 1 : ℕ) : ℝ)) tail := by
    simpa [htail_sum] using SchurConvex.majorizedBy_const_average (z := tail) (by omega)
  have hconst_eq :
      (fun j : Fin (M - 1) ↦ flatPmfVec M p ⟨j.val + 1, by omega⟩) =
        fun _ : Fin (M - 1) ↦ (1 - p) / ((M - 1 : ℕ) : ℝ) := by
    ext j
    simp [flatPmfVec_apply]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [TauCeti.decSort_eq_self_of_antitone hflat_anti]
    cases m with
    | zero => simp
    | succ r =>
      rw [prefixSum_succ_split hM1 r (flatPmfVec M p),
        prefixSum_succ_split hM1 r (TauCeti.decSort v), hconst_eq]
      have h0 : flatPmfVec M p ⟨0, hM1⟩ = p := by simp [flatPmfVec_apply]
      rw [h0]
      have hps := TauCeti.weaklySubmajorizedBy_def.mp hmaj_tail.weaklySubmajorizedBy r
      rw [TauCeti.decSort_eq_self_of_antitone antitone_const,
        TauCeti.decSort_eq_self_of_antitone htail_anti] at hps
      exact add_le_add_right hps p
  · rw [(mem_probSimplex_iff.mp hflat_mem).2, (mem_probSimplex_iff.mp hv).2]

end MajorizationLemma

/-! ### 4. Appendix Lemma 5: Rearrangement Inequality -/

section Rearrangement

/-- **Rearrangement Inequality**: For two antitone sequences `a, b : Fin n → ℝ` and any
permutation `σ`, $\sum a_i b_{n+1-i} \le \sum a_i b_{\sigma(i)} \le \sum a_i b_i$. -/
theorem lemma5_rearrangement {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, a i * b i.rev ≤ ∑ i : Fin n, a i * b (σ i) ∧
      ∑ i : Fin n, a i * b (σ i) ≤ ∑ i : Fin n, a i * b i := by
  have hmono : Monovary a b := fun _ _ h ↦ ha (hb.reflect_lt h).le
  have hanti : Antivary a (b ∘ Fin.rev) := fun _ _ h ↦
    ha (Fin.rev_le_rev.mp (hb.reflect_lt h).le)
  constructor
  · have hlo := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ.trans Fin.revPerm)
    simpa [Function.comp_apply, Fin.rev_rev] using hlo
  · exact hmono.sum_mul_comp_perm_le_sum_mul

/-- Inner product upper bound via decreasing rearrangements for arbitrary vectors. -/
theorem sum_mul_le_sum_decSort_mul_decSort {n : ℕ} (a b : Fin n → ℝ) :
    ∑ i : Fin n, a i * b i ≤ ∑ i : Fin n, TauCeti.decSort a i * TauCeti.decSort b i := by
  obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_decSort a
  obtain ⟨σb, hσb⟩ := TauCeti.exists_perm_decSort b
  have hrew : ∑ i : Fin n, a i * b i =
      ∑ i : Fin n, TauCeti.decSort a i * TauCeti.decSort b ((σa.trans σb.symm) i) := by
    rw [← Equiv.sum_comp σa (fun x ↦ a x * b x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hσa, hσb, Function.comp_apply]
  rw [hrew]
  exact (lemma5_rearrangement (TauCeti.decSort_antitone a)
    (TauCeti.decSort_antitone b) (σa.trans σb.symm)).2

end Rearrangement

/-! ### 5. Group PMF Convolution and Extremal Inner-Product Helpers -/

section GroupConvHelpers

/-- Each probability mass of a finite-group convolution is bounded above by the inner product of
the decreasing rearrangements of the two PMF vectors. -/
theorem pmfConv_toReal_le_sum_decSort {G : Type*} [AddCommGroup G] [Fintype G]
    (e : Fin (Fintype.card G) ≃ G) (p q : PMF G) (x : G) :
    (pmfConv p q x).toReal ≤
      ∑ i : Fin (Fintype.card G),
        TauCeti.decSort (pmfToVec e p) i * TauCeti.decSort (pmfToVec e q) i := by
  rw [pmfConv_toReal, ← Equiv.sum_comp e (fun g ↦ (p (x + g)).toReal * (q (-g)).toReal)]
  let σ₁ : Equiv.Perm (Fin (Fintype.card G)) := (e.trans (Equiv.addLeft x)).trans e.symm
  let σ₂ : Equiv.Perm (Fin (Fintype.card G)) := (e.trans (Equiv.neg G)).trans e.symm
  have h1 : ∀ i, (p (x + e i)).toReal = (pmfToVec e p ∘ σ₁) i := fun i ↦ by
    simp [σ₁, pmfToVec_apply]
  have h2 : ∀ i, (q (-e i)).toReal = (pmfToVec e q ∘ σ₂) i := fun i ↦ by
    simp [σ₂, pmfToVec_apply]
  simp_rw [h1, h2]
  calc
    ∑ i : Fin (Fintype.card G), (pmfToVec e p ∘ σ₁) i * (pmfToVec e q ∘ σ₂) i
        ≤ ∑ i : Fin (Fintype.card G),
            TauCeti.decSort (pmfToVec e p ∘ σ₁) i * TauCeti.decSort (pmfToVec e q ∘ σ₂) i :=
          sum_mul_le_sum_decSort_mul_decSort _ _
    _ = ∑ i : Fin (Fintype.card G),
          TauCeti.decSort (pmfToVec e p) i * TauCeti.decSort (pmfToVec e q) i := by
        simp [TauCeti.decSort_comp_perm]

/-- Convolution of PMFs on an additive commutative group is commutative. -/
theorem pmfConv_comm {G : Type*} [AddCommGroup G] (p q : PMF G) :
    pmfConv p q = pmfConv q p := by
  ext z
  simp only [pmfConv_def, PMF.bind_apply, PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y ↦ tsum_congr fun x ↦ ?_
  rw [add_comm x y]
  split_ifs <;> simp [mul_comm]

/-- Convolution of PMFs on an additive commutative group is associative. -/
theorem pmfConv_assoc {G : Type*} [AddCommGroup G] (p q r : PMF G) :
    pmfConv (pmfConv p q) r = pmfConv p (pmfConv q r) := by
  simp only [pmfConv_def, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  refine congrArg (p.bind ·) (funext fun x ↦ ?_)
  refine congrArg (q.bind ·) (funext fun y ↦ ?_)
  refine congrArg (r.map ·) (funext fun z ↦ ?_)
  exact add_assoc x y z

/-- Convolution cannot increase maximum probability mass (left factor). -/
theorem maxProb_pmfConv_le_left {G : Type*} [AddCommGroup G] [Fintype G] (p q : PMF G) :
    maxProb (pmfConv p q) ≤ maxProb p := by
  rw [maxProb_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  rw [pmfConv_toReal]
  calc
    ∑ i : G, (p (x + i)).toReal * (q (-i)).toReal
        ≤ ∑ i : G, maxProb p * (q (-i)).toReal :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (le_maxProb p (x + i)) ENNReal.toReal_nonneg
    _ = maxProb p * ∑ i : G, (q (-i)).toReal := (Finset.mul_sum _ _ _).symm
    _ = maxProb p * ∑ j : G, (q j).toReal := by
          congr 1
          exact Equiv.sum_comp (Equiv.neg G) (fun j ↦ (q j).toReal)
    _ = maxProb p := by rw [sum_pmf_toReal q, mul_one]

/-- Convolution cannot increase maximum probability mass (right factor). -/
theorem maxProb_pmfConv_le_right {G : Type*} [AddCommGroup G] [Fintype G] (p q : PMF G) :
    maxProb (pmfConv p q) ≤ maxProb q := by
  rw [pmfConv_comm]
  exact maxProb_pmfConv_le_left q p

/-- Convolution cannot decrease min-entropy (left factor). -/
theorem minEntropy_le_minEntropy_pmfConv_left {G : Type*} [AddCommGroup G] [Fintype G]
    (p q : PMF G) :
    minEntropy p ≤ minEntropy (pmfConv p q) := by
  rw [minEntropy_def, minEntropy_def, neg_le_neg_iff]
  exact Real.log_le_log (maxProb_pos _) (maxProb_pmfConv_le_left p q)

/-- Convolution cannot decrease min-entropy (right factor). -/
theorem minEntropy_le_minEntropy_pmfConv_right {G : Type*} [AddCommGroup G] [Fintype G]
    (p q : PMF G) :
    minEntropy q ≤ minEntropy (pmfConv p q) := by
  rw [pmfConv_comm]
  exact minEntropy_le_minEntropy_pmfConv_left q p

/-- Maximum probability mass is invariant under relabeling by an equivalence. -/
theorem maxProb_map_equiv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (p : PMF X) :
    maxProb (p.map e) = maxProb p := by
  classical
  have hval : ∀ y : Y, p.map e y = p (e.symm y) := fun y ↦ by
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp
    · intro x hx
      rw [ite_eq_right_iff]
      intro h
      exact (hx (e.injective (by simpa using h.symm))).elim
  apply le_antisymm
  · rw [maxProb_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
    rw [hval y]
    exact le_maxProb p (e.symm y)
  · rw [maxProb_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have h := le_maxProb (p.map e) (e x)
    simpa [hval (e x)] using h

/-- Maximum probability mass is translation-invariant on a finite additive group. -/
theorem maxProb_map_add {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (p : PMF G) :
    maxProb (p.map (a + ·)) = maxProb p :=
  maxProb_map_equiv (Equiv.addLeft a) p

/-- Min-entropy is translation-invariant on a finite additive group. -/
theorem minEntropy_map_add {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (p : PMF G) :
    minEntropy (p.map (a + ·)) = minEntropy p := by
  rw [minEntropy_def, minEntropy_def, maxProb_map_add]

/-- Translation commutes with convolution on the left factor. -/
theorem pmfConv_map_add_left {G : Type*} [AddCommGroup G] (a : G) (p q : PMF G) :
    pmfConv (p.map (a + ·)) q = (pmfConv p q).map (a + ·) := by
  simp only [pmfConv_def, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  refine congrArg (p.bind ·) (funext fun x ↦ ?_)
  refine congrArg (q.map ·) (funext fun y ↦ ?_)
  exact add_assoc a x y

/-- Translation commutes with convolution on the right factor. -/
theorem pmfConv_map_add_right {G : Type*} [AddCommGroup G] (a : G) (p q : PMF G) :
    pmfConv p (q.map (a + ·)) = (pmfConv p q).map (a + ·) := by
  rw [pmfConv_comm, pmfConv_map_add_left, pmfConv_comm]

private lemma sum_extremalPmfVec_mul_of_lt {M k₁ k₂ : ℕ} {p q : ℝ}
    (hlt : k₁ < k₂) (hk₂ : k₂ ≤ M) :
    ∑ i : Fin M, extremalPmfVec M p k₁ i * extremalPmfVec M q k₂ i = q := by
  have hk₁ : k₁ < M := lt_of_lt_of_le hlt hk₂
  have hcongr : ∑ i : Fin M, extremalPmfVec M p k₁ i * extremalPmfVec M q k₂ i =
      ∑ i : Fin M, extremalPmfVec M p k₁ i * q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val ≤ k₁
    · have hi2 : i.val < k₂ := lt_of_le_of_lt hi hlt
      simp [extremalPmfVec_apply, hi2]
    · have h1 : ¬ i.val < k₁ := by omega
      have h2 : i.val ≠ k₁ := by omega
      simp [extremalPmfVec_apply, h1, h2]
  rw [hcongr, ← Finset.sum_mul, extremalPmfVec_sum_eq_one (Or.inl hk₁), one_mul]

private lemma sum_extremalPmfVec_mul_of_eq {M k : ℕ} {p q : ℝ}
    (hk : k < M ∨ (k = M ∧ (k : ℝ) * p = 1 ∧ (k : ℝ) * q = 1)) :
    ∑ i : Fin M, extremalPmfVec M p k i * extremalPmfVec M q k i =
      (k : ℝ) * p * q + (1 - (k : ℝ) * p) * (1 - (k : ℝ) * q) := by
  rcases hk with hlt | ⟨rfl, hp1, hq1⟩
  · have hsplit :
        ∑ i : Fin M, extremalPmfVec M p k i * extremalPmfVec M q k i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k),
            extremalPmfVec M p k i * extremalPmfVec M q k i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ i.val < k),
            extremalPmfVec M p k i * extremalPmfVec M q k i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k),
        extremalPmfVec M p k i * extremalPmfVec M q k i = (k : ℝ) * p * q := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k),
          extremalPmfVec M p k i * extremalPmfVec M q k i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < k), p * q :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [extremalPmfVec_apply, (mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, card_filter_val_lt hlt.le, nsmul_eq_mul, mul_assoc]
    have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ i.val < k),
        extremalPmfVec M p k i * extremalPmfVec M q k i =
        (1 - (k : ℝ) * p) * (1 - (k : ℝ) * q) := by
      rw [Finset.sum_eq_single ⟨k, hlt⟩]
      · simp [extremalPmfVec_apply]
      · intro i hi hne
        have hne' : i.val ≠ k := fun h ↦ hne (Fin.ext h)
        simp [extremalPmfVec_apply, (mem_filter.mp hi).2, hne']
      · intro hnot
        exfalso
        exact hnot (mem_filter.mpr ⟨mem_univ _, Nat.lt_irrefl k⟩)
    rw [hA, hB]
  · have hcongr : ∑ i : Fin k, extremalPmfVec k p k i * extremalPmfVec k q k i =
        ∑ _i : Fin k, p * q :=
      Finset.sum_congr rfl fun i _ ↦ by simp [extremalPmfVec_apply, i.isLt]
    rw [hcongr, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hp1, hq1]
    ring

/-- Explicit evaluation of the inner product of two extremal PMF vectors as `gerberBound p q`. -/
theorem sum_extremalPmfVec_mul_extremalPmfVec {M : ℕ} {p q : ℝ}
    (hM : 1 ≤ M) (hp_lo : (M : ℝ)⁻¹ ≤ p) (hp_hi : p ≤ 1)
    (hq_lo : (M : ℝ)⁻¹ ≤ q) (hq_hi : q ≤ 1) :
    ∑ i : Fin M, extremalPmfVec M p ⌊p⁻¹⌋₊ i * extremalPmfVec M q ⌊q⁻¹⌋₊ i =
      gerberBound p q := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < p := lt_of_lt_of_le (inv_pos.mpr hMpos) hp_lo
  have hq : 0 < q := lt_of_lt_of_le (inv_pos.mpr hMpos) hq_lo
  rw [gerberBound_def]
  dsimp only
  set k₁ : ℕ := ⌊p⁻¹⌋₊
  set k₂ : ℕ := ⌊q⁻¹⌋₊
  have hk₁_pos : 0 < (k₁ : ℝ) := by
    have h1 : (1 : ℝ) ≤ p⁻¹ := (one_le_inv₀ hp).mpr hp_hi
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr h1)
  have hk₂_pos : 0 < (k₂ : ℝ) := by
    have h1 : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq).mpr hq_hi
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr h1)
  have hk₁_le : k₁ ≤ M := floor_inv_le_of_inv_le hM hp_lo
  have hk₂_le : k₂ ≤ M := floor_inv_le_of_inv_le hM hq_lo
  have hp_in : ((k₁ : ℝ) + 1)⁻¹ ≤ p ∧ p ≤ (k₁ : ℝ)⁻¹ := by
    constructor
    · exact (inv_le_comm₀ (by positivity) hp).mpr (Nat.lt_floor_add_one p⁻¹).le
    · exact (le_inv_comm₀ hp hk₁_pos).mpr (Nat.floor_le (inv_nonneg.mpr hp.le))
  have hq_in : ((k₂ : ℝ) + 1)⁻¹ ≤ q ∧ q ≤ (k₂ : ℝ)⁻¹ := by
    constructor
    · exact (inv_le_comm₀ (by positivity) hq).mpr (Nat.lt_floor_add_one q⁻¹).le
    · exact (le_inv_comm₀ hq hk₂_pos).mpr (Nat.floor_le (inv_nonneg.mpr hq.le))
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hmax : max k₁ k₂ = k₂ := max_eq_right hlt.le
    have hp_gt : (k₂ : ℝ)⁻¹ < p := by
      have hcast : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have hpinv : p⁻¹ < (k₂ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one p⁻¹) hcast
      exact (inv_lt_comm₀ hk₂_pos hp).mpr hpinv
    rw [hmax]
    split_ifs with hcond
    · exact (not_lt_of_ge hcond.2.1 hp_gt).elim
    · rw [min_eq_right (hq_in.2.trans hp_gt.le)]
      exact sum_extremalPmfVec_mul_of_lt hlt hk₂_le
  · have hmax : max k₁ k₂ = k₁ := by rw [heq, max_self]
    rw [hmax]
    split_ifs with hcond
    · rw [← heq]
      apply sum_extremalPmfVec_mul_of_eq
      rcases hk₁_le.lt_or_eq with hltM | heqM
      · exact Or.inl hltM
      · exact Or.inr ⟨heqM,
          by rw [heqM]; exact floor_inv_eq_of_eq_card hM hp_lo heqM,
          by rw [heqM]; exact floor_inv_eq_of_eq_card hM hq_lo (heq.symm.trans heqM)⟩
    · exact (hcond ⟨hp_in.1, hp_in.2, heq ▸ hq_in.1, heq ▸ hq_in.2⟩).elim
  · have hmax : max k₁ k₂ = k₁ := max_eq_left hgt.le
    have hq_gt : (k₁ : ℝ)⁻¹ < q := by
      have hcast : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have hqinv : q⁻¹ < (k₁ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one q⁻¹) hcast
      exact (inv_lt_comm₀ hk₁_pos hq).mpr hqinv
    rw [hmax]
    split_ifs with hcond
    · exact (not_lt_of_ge hcond.2.2.2 hq_gt).elim
    · rw [min_eq_left (hp_in.2.trans hq_gt.le)]
      have hcomm : ∑ i : Fin M, extremalPmfVec M p k₁ i * extremalPmfVec M q k₂ i =
          ∑ i : Fin M, extremalPmfVec M q k₂ i * extremalPmfVec M p k₁ i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      exact sum_extremalPmfVec_mul_of_lt hgt hk₁_le

end GroupConvHelpers

end Papers.arxiv_2305_06276
