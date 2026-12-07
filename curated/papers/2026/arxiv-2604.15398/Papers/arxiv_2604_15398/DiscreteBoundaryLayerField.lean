module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15398.DiscreteStokesSpaces
public import Papers.arxiv_2604_15398.DiscreteSpectralBasis
public import Papers.arxiv_2604_15398.DiscreteHardyAndLayerProfile

/-!
# Discrete Curl Operator and Base Boundary-Layer Streamfunction

This module defines the exact discrete curl operator `curlVel` in $D_h^2$, proves
`divH_curlVel_eq_zero`, and constructs the frequency-adaptive base boundary-layer streamfunction
`psiBase` and curl field `wBase c = curlVel ⟨psiBase c⟩` supporting 1D sine-series coefficients $c$
on $j = 1$.

## Main declarations

* `Papers.arxiv_2604_15398.curlVel`, `Papers.arxiv_2604_15398.divH_curlVel_eq_zero`:
  exact discrete curl operator annihilated by `diffXNeg` + `diffYNeg`.
* `Papers.arxiv_2604_15398.psiBase`, `Papers.arxiv_2604_15398.wBase`,
  `Papers.arxiv_2604_15398.traceEnergy`: base boundary-layer streamfunction, curl velocity field,
  and $H^{1/2}$ trace energy $\sum_k (k + 1) c_k^2$.

## Source correspondence

Supports Section 3 (`lem:babuska-aziz`, `lem:div-bound`, `paper.tex`,
`arXiv:2604.15398v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-- Exact discrete curl operator `curlVel ψ = (-diffYNeg N ψ, diffXNeg N ψ)` satisfying
`diffXNeg (-diffYNeg ψ) + diffYNeg (diffXNeg ψ) = 0` identically on $\Omega_h$. -/
def curlVel {N : ℕ} (ψ : Dh N) : Dh N × Dh N :=
  (-diffYNeg N ψ, diffXNeg N ψ)

lemma curlVel_fst {N : ℕ} (ψ : Dh N) : (curlVel ψ).1 = -diffYNeg N ψ := by
  dsimp only [curlVel]

lemma curlVel_snd {N : ℕ} (ψ : Dh N) : (curlVel ψ).2 = diffXNeg N ψ := by
  dsimp only [curlVel]

lemma diffXNeg_comm_diffYNeg (N : ℕ) (ψ : Dh N) :
    diffXNeg N (diffYNeg N ψ) = diffYNeg N (diffXNeg N ψ) := by
  ext ⟨i, j⟩
  simp only [diffXNeg_apply, diffYNeg_apply]
  by_cases hi : 0 < i.1 <;> by_cases hj : 0 < j.1
  · simp only [hi, hj, ↓reduceDIte]
    ring
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

theorem divH_curlVel_eq_zero {N : ℕ} (ψ : Dh N) :
    diffXNeg N (curlVel ψ).1 + diffYNeg N (curlVel ψ).2 = 0 := by
  simp only [curlVel, map_neg, diffXNeg_comm_diffYNeg, neg_add_cancel]

/-- Base boundary-layer streamfunction $\psi_{\mathrm{base}}$ on $\Omega_h$ supporting the
1D sine-series coefficients $c$ on the lower interior line $j = 1$. -/
def psiBase {N : ℕ} (c : Fin (N - 2) → ℝ) (pt : GridPoint N) : ℝ :=
  if pt.1.1 < N then
    -gridStep N * ∑ k : Fin (N - 2),
      c k * sinMode (N - 1) (k.1 + 1) pt.1.1 *
        layerProf (layerDepth (N - 1) (k.1 + 1)) pt.2.1
  else 0

/-- $H^{1/2}$ trace energy $\sum_{k=0}^{N-3} (k + 1) c_k^2$ of a 1D sine-series trace $c$. -/
def traceEnergy {N : ℕ} (c : Fin (N - 2) → ℝ) : ℝ :=
  ∑ k : Fin (N - 2), ((k.1 + 1 : ℕ) : ℝ) * c k ^ 2

lemma traceEnergy_eq {N : ℕ} (c : Fin (N - 2) → ℝ) :
    traceEnergy c = ∑ k : Fin (N - 2), ((k.1 + 1 : ℕ) : ℝ) * c k ^ 2 := by
  dsimp only [traceEnergy]

lemma traceEnergy_nonneg {N : ℕ} (c : Fin (N - 2) → ℝ) : 0 ≤ traceEnergy c :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Un-cutoff base boundary-layer curl field `wBase c = curlVel ⟨psiBase c⟩`. -/
def wBase {N : ℕ} (c : Fin (N - 2) → ℝ) : Dh N × Dh N :=
  curlVel (⟨psiBase c⟩ : Dh N)

lemma wBase_fst_eq {N : ℕ} (c : Fin (N - 2) → ℝ) :
    (wBase c).1 = -diffYNeg N (⟨psiBase c⟩ : Dh N) := by
  dsimp only [wBase, curlVel]

lemma wBase_snd_eq {N : ℕ} (c : Fin (N - 2) → ℝ) :
    (wBase c).2 = diffXNeg N (⟨psiBase c⟩ : Dh N) := by
  dsimp only [wBase, curlVel]

lemma psiBase_diff_y_eq {N : ℕ} [NeZero N] (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (hj : 0 < j.1) :
    psiBase c (i, j) - psiBase c (i, ⟨j.1 - 1, by omega⟩) =
      -(gridStep N) * (wBase c).1 (i, j) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [wBase_fst_eq, DiscreteL2Space.neg_apply, diffYNeg_apply, dite_eq_left hj]
  dsimp only [DiscreteL2Space.mk_apply]
  field_simp [hh]

lemma psiBase_diff_x_eq {N : ℕ} [NeZero N] (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (hi : 0 < i.1) :
    psiBase c (i, j) - psiBase c (⟨i.1 - 1, by omega⟩, j) =
      gridStep N * (wBase c).2 (i, j) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [wBase_snd_eq, diffXNeg_apply, dite_eq_left hi]
  dsimp only [DiscreteL2Space.mk_apply]
  field_simp [hh]

lemma psiBase_col_zero {N : ℕ} (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    psiBase c (0, j) = 0 := by
  simp [psiBase, sinMode_zero]

lemma psiBase_col_pred {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    psiBase c (⟨N - 1, by omega⟩, j) = 0 := by
  simp [psiBase, sinMode_self (by omega : N - 1 ≠ 0)]

lemma psiBase_col_last {N : ℕ} (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    psiBase c (Fin.last N, j) = 0 := by
  simp [psiBase]

lemma psiBase_row_zero {N : ℕ} (c : Fin (N - 2) → ℝ) (i : Fin (N + 1)) :
    psiBase c (i, 0) = 0 := by
  simp [psiBase]

lemma psiBase_of_ge_sub2 {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (hj : N - 2 ≤ j.1) : psiBase c (i, j) = 0 := by
  dsimp only [psiBase]
  split_ifs with hi
  · suffices h0 : ∀ k : Fin (N - 2), layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 = 0 by
      simp [h0]
    intro k
    have h2L := two_mul_layerDepth_le (by omega : 3 ≤ N - 1) (k.1 + 1)
    exact layerProf_of_ge (layerDepth_pos _ _) (by omega)
  · rfl

lemma wBase_x_eq {N : ℕ} [NeZero N] (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1)) :
    (wBase c).1 (i, j) =
      if 0 < j.1 ∧ i.1 < N then
        ∑ k : Fin (N - 2),
          c k * layerStep (layerDepth (N - 1) (k.1 + 1)) j.1 *
            sinMode (N - 1) (k.1 + 1) i.1
      else 0 := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  dsimp only [wBase, curlVel]
  rw [DiscreteL2Space.neg_apply, diffYNeg_apply]
  by_cases hj : 0 < j.1
  · rw [dite_eq_left hj]
    dsimp only [DiscreteL2Space.mk_apply, psiBase]
    by_cases hi : i.1 < N
    · simp only [hj, hi, and_self, ↓reduceIte]
      have hj_eq : j.1 - 1 + 1 = j.1 := by omega
      have hfac : ∀ A B : ℝ, -((-gridStep N * A - -gridStep N * B) / gridStep N) = A - B :=
        fun A B ↦ by field_simp [hh]; ring
      rw [hfac, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hprof : layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 -
          layerProf (layerDepth (N - 1) (k.1 + 1)) (j.1 - 1) =
          layerStep (layerDepth (N - 1) (k.1 + 1)) j.1 := by
        calc layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 -
              layerProf (layerDepth (N - 1) (k.1 + 1)) (j.1 - 1)
            = layerProf (layerDepth (N - 1) (k.1 + 1)) ((j.1 - 1) + 1) -
                layerProf (layerDepth (N - 1) (k.1 + 1)) (j.1 - 1) := by rw [hj_eq]
          _ = layerStep (layerDepth (N - 1) (k.1 + 1)) ((j.1 - 1) + 1) :=
                layerProf_succ _ (j.1 - 1)
          _ = layerStep (layerDepth (N - 1) (k.1 + 1)) j.1 := by rw [hj_eq]
      calc c k * sinMode (N - 1) (k.1 + 1) i.1 *
            layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 -
          c k * sinMode (N - 1) (k.1 + 1) i.1 *
            layerProf (layerDepth (N - 1) (k.1 + 1)) (j.1 - 1)
          = c k * sinMode (N - 1) (k.1 + 1) i.1 *
              (layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 -
                layerProf (layerDepth (N - 1) (k.1 + 1)) (j.1 - 1)) := by ring
        _ = c k * layerStep (layerDepth (N - 1) (k.1 + 1)) j.1 *
              sinMode (N - 1) (k.1 + 1) i.1 := by rw [hprof]; ring
    · simp only [hj, hi, and_false, ↓reduceIte, sub_self, zero_div, neg_zero]
  · simp [hj]

lemma wBase_x_col_zero {N : ℕ} [NeZero N] (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    (wBase c).1 (0, j) = 0 := by
  rw [wBase_x_eq]
  split_ifs <;> simp [sinMode_zero]

lemma wBase_x_col_pred {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    (wBase c).1 (⟨N - 1, by omega⟩, j) = 0 := by
  rw [wBase_x_eq]
  split_ifs <;> simp [sinMode_self (by omega : N - 1 ≠ 0)]

lemma wBase_x_col_last {N : ℕ} [NeZero N] (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    (wBase c).1 (Fin.last N, j) = 0 := by
  rw [wBase_x_eq]
  split_ifs with h
  · exfalso; simp at h
  · rfl

lemma wBase_x_row_zero {N : ℕ} [NeZero N] (c : Fin (N - 2) → ℝ) (i : Fin (N + 1)) :
    (wBase c).1 (i, 0) = 0 := by
  rw [wBase_x_eq]
  simp

lemma wBase_x_row_one {N : ℕ} [NeZero N] (c : Fin (N - 2) → ℝ) (i : Fin (N + 1)) (hi : i.1 < N) :
    (wBase c).1 (i, ⟨1, by have := NeZero.pos N; omega⟩) =
      ∑ k : Fin (N - 2), c k * sinMode (N - 1) (k.1 + 1) i.1 := by
  rw [wBase_x_eq]
  have h1 : 0 < (⟨1, by have := NeZero.pos N; omega⟩ : Fin (N + 1)).1 ∧ i.1 < N :=
    ⟨by dsimp only; omega, hi⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [layerStep_one (layerDepth_pos _ _), mul_one]

lemma wBase_x_of_ge_pred {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (hj : N - 1 ≤ j.1) : (wBase c).1 (i, j) = 0 := by
  rw [wBase_x_eq]
  split_ifs with h
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h2L := two_mul_layerDepth_le (by omega : 3 ≤ N - 1) (k.1 + 1)
    rw [layerStep_of_gt (layerDepth_pos _ _) (by omega), mul_zero, zero_mul]
  · rfl

lemma wBase_y_col_zero {N : ℕ} (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    (wBase c).2 (0, j) = 0 := by
  simp [wBase, curlVel, diffXNeg_apply]

lemma wBase_y_col_last {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    (wBase c).2 (Fin.last N, j) = 0 := by
  simp only [wBase, curlVel, diffXNeg_apply, Fin.val_last, dite_eq_left (by omega : 0 < N),
    DiscreteL2Space.mk_apply]
  have h1 : psiBase c (Fin.last N, j) = 0 := psiBase_col_last c j
  have h2 : psiBase c (⟨N - 1, by omega⟩, j) = 0 := psiBase_col_pred hN c j
  rw [h1, h2, sub_self, zero_div]

lemma wBase_y_row_zero {N : ℕ} (c : Fin (N - 2) → ℝ) (i : Fin (N + 1)) :
    (wBase c).2 (i, 0) = 0 := by
  simp only [wBase, curlVel, diffXNeg_apply, DiscreteL2Space.mk_apply]
  split_ifs with hi
  · rw [psiBase_row_zero, psiBase_row_zero, sub_self, zero_div]
  · rfl

lemma wBase_y_of_ge_sub2 {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (hj : N - 2 ≤ j.1) : (wBase c).2 (i, j) = 0 := by
  simp only [wBase, curlVel, diffXNeg_apply, DiscreteL2Space.mk_apply]
  split_ifs with hi
  · rw [psiBase_of_ge_sub2 hN c i j hj, psiBase_of_ge_sub2 hN c _ j hj, sub_self, zero_div]
  · rfl

lemma wBase_y_eq {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1)) :
    (wBase c).2 (i, j) =
      if 1 ≤ i.1 ∧ i.1 ≤ N - 1 then
        -∑ k : Fin (N - 2),
          c k * layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 *
            sinHalfFreq (N - 1) (k.1 + 1) * cosMode (N - 1) (k.1 + 1) (i.1 - 1)
      else 0 := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ N - 1
  · simp only [hi, and_self, ↓reduceIte]
    have hi_pos : 0 < i.1 := hi.1
    have hi_lt : i.1 < N := by omega
    have hi1_lt : i.1 - 1 < N := by omega
    simp only [wBase, curlVel, diffXNeg_apply, dite_eq_left hi_pos, DiscreteL2Space.mk_apply,
      psiBase, hi_lt, hi1_lt, ↓reduceIte]
    have hfac : ∀ x : ℝ, -gridStep N * x / gridStep N = -x := fun x ↦ by
      field_simp [hh]
    rw [← mul_sub, hfac, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff := sinMode_succ_sub (by omega : N - 1 ≠ 0) (k.1 + 1) (i.1 - 1)
    have hieq : (i.1 - 1) + 1 = i.1 := by omega
    rw [hieq] at hdiff
    have hsub : sinMode (N - 1) (k.1 + 1) i.1 - sinMode (N - 1) (k.1 + 1) (i.1 - 1) =
        sinHalfFreq (N - 1) (k.1 + 1) * cosMode (N - 1) (k.1 + 1) (i.1 - 1) := hdiff
    calc c k * sinMode (N - 1) (k.1 + 1) i.1 *
            layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 -
          c k * sinMode (N - 1) (k.1 + 1) (i.1 - 1) *
            layerProf (layerDepth (N - 1) (k.1 + 1)) j.1
        = c k * (sinMode (N - 1) (k.1 + 1) i.1 - sinMode (N - 1) (k.1 + 1) (i.1 - 1)) *
            layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 := by ring
      _ = c k * layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 *
            sinHalfFreq (N - 1) (k.1 + 1) * cosMode (N - 1) (k.1 + 1) (i.1 - 1) := by
          rw [hsub]; ring
  · have hi_edge : i.1 = 0 ∨ i.1 = N := by omega
    simp only [hi, ↓reduceIte]
    rcases hi_edge with h0 | hN_eq
    · have hieq : i = 0 := Fin.ext h0
      rw [hieq]
      exact wBase_y_col_zero c j
    · have hieq : i = Fin.last N := Fin.ext hN_eq
      rw [hieq]
      exact wBase_y_col_last hN c j

lemma sum_cosMode_succ_expansion_sq {m : ℕ} (hm : 2 ≤ m) (g : Fin (m - 1) → ℝ) :
    ∑ a : Fin m, (∑ k : Fin (m - 1), g k * cosMode m (k.1 + 1) a.1) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (m - 1), g k ^ 2 := by
  let G : Fin m → ℝ := fun k ↦ if h : k.1 = 0 then 0 else g ⟨k.1 - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have h1 : ∀ a : Fin m,
      ∑ k : Fin (m - 1), g k * cosMode m (k.1 + 1) a.1 =
        ∑ k : Fin m, G k * cosMode m k.1 a.1 := by
    intro a
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero]
    have h0 : G 0 * cosMode (m' + 1) 0 a.1 = 0 := by simp [G]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [G]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel]
  simp_rw [h1]
  rw [sum_cosMode_expansion_sq hm_pos G]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have h0 : G 0 ^ 2 / dctWeight (m' + 1) 0 = 0 := by simp [G]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hw : dctWeight (m' + 1) k.succ = 2 / ((m' + 1 : ℕ) : ℝ) :=
    dctWeight_of_ne_zero (by simp)
  have hG : G k.succ = g k := by
    dsimp only [G]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta]
  rw [hw, hG]
  have hm_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm_ne]

lemma sum_layerStep_sq_le_two_mul_layerDepth {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    ∑ j ∈ Finset.range n, layerStep L j ^ 2 ≤ 2 * (L : ℝ) := by
  have hsub : Finset.range n =
      (Finset.range n ∩ Finset.Ico 1 (2 * L + 1)) ∪
        (Finset.range n \ Finset.Ico 1 (2 * L + 1)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (Finset.range n ∩ Finset.Ico 1 (2 * L + 1))
      (Finset.range n \ Finset.Ico 1 (2 * L + 1)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [hsub, Finset.sum_union hdisj]
  have hzero : ∑ j ∈ Finset.range n \ Finset.Ico 1 (2 * L + 1), layerStep L j ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_sdiff.mp hj
    simp only [Finset.mem_Ico, not_and, not_lt] at hj'
    by_cases hj0 : j = 0
    · simp [hj0]
    · have hgt : 2 * L < j := by have := hj'.2 (by omega); omega
      simp [layerStep_of_gt hL hgt]
  rw [hzero, add_zero]
  calc ∑ j ∈ Finset.range n ∩ Finset.Ico 1 (2 * L + 1), layerStep L j ^ 2
      ≤ ∑ _j ∈ Finset.range n ∩ Finset.Ico 1 (2 * L + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq_abs]
        have hab := abs_layerStep_le hL j
        nlinarith [abs_nonneg (layerStep L j)]
    _ = ((Finset.range n ∩ Finset.Ico 1 (2 * L + 1)).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((Finset.Ico 1 (2 * L + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    _ = 2 * (L : ℝ) := by
        simp only [Nat.card_Ico, Nat.add_sub_cancel]
        push_cast; ring

end Papers.arxiv_2604_15398
