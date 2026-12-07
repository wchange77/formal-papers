module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myna Vajha, Vinayak Ramkumar, Mayank
   Jhamtani, P. Vijay Kumar, "On the Performance Analysis of Streaming Codes over the
   Gilbert-Elliott Channel", arXiv:2005.06921 (v1), https://arxiv.org/abs/2005.06921v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06921.StateCounts

import Mathlib.Data.Fin.VecNotation

/-!
# Gilbert–Elliott Window-Weight Factorization Lemma (`arXiv:2005.06921v1`)

Formalization of Lemma 3.1 in Section 3.2 (`sec:comp_prob`,
lines 366–439) of Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, and P. Vijay Kumar,
*On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel*
(`arXiv:2005.06921v1`, `GE_rev_v11_full.tex`):

- `windowErasureCountMat`: $2 \times 2$ window erasure-count transition matrix $Q(m, k)$,
  together with `windowErasureCountMat_eq_sum_stepProd`, `windowErasureCountMat_zero`,
  `windowErasureCountMat_one`, and `windowErasureCountMat_zero_erasure`.
- `prob_forall_windowWeight_mem_eq_prod` and `prob_forall_windowWeight_eq_prod`: partitioned
  window-weight factorization formulas for any monotone partition
  `0 = b 0 ≤ b 1 ≤ ... ≤ b ℓ = n`.
- `prob_singleton_from_window_lemma`: unit-window specialization recovering
  `ch.erasurePatternProb ch.stationaryGoodProb e`.

## Source correspondence

In `GE_rev_v11_full.tex` (Section 3.2, lines 366–439):
- : `windowErasureCountMat`, `prob_forall_windowWeight_eq_prod`,
  `prob_forall_windowWeight_mem_eq_prod`, and `prob_singleton_from_window_lemma`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators ENNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

section WindowLemma

/-- `2 × 2` window erasure-count transition matrix
$$Q(m, k) = \begin{pmatrix} g(m, k, 1) & g(m, k, 0) \\ b(m, k, 1) & b(m, k, 0) \end{pmatrix}$$
whose `(s', s)` entry equals the probability of seeing `k` erasures over `m` steps and ending in
state `s'`, starting from state `s`. -/
def windowErasureCountMat (ch : GilbertElliottChannel) (m k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![goodErasureCountProb ch 1 m k, goodErasureCountProb ch 0 m k],
      ![badErasureCountProb ch 1 m k, badErasureCountProb ch 0 m k]]

/-- Definitional unfolding of `windowErasureCountMat`. -/
lemma windowErasureCountMat_def (ch : GilbertElliottChannel) (m k : ℕ) :
    windowErasureCountMat ch m k =
      Matrix.of
        ![![goodErasureCountProb ch 1 m k, goodErasureCountProb ch 0 m k],
          ![badErasureCountProb ch 1 m k, badErasureCountProb ch 0 m k]] := by rfl

/-- `windowErasureCountMat ch m k` equals the sum of `ch.stepProd e` over all length-`m`
erasure patterns `e` of weight `k`. -/
theorem windowErasureCountMat_eq_sum_stepProd (ch : GilbertElliottChannel) (m k : ℕ) :
    windowErasureCountMat ch m k =
      ∑ e : Fin m → Fin 2, if patternWeight e = k then ch.stepProd e else 0 := by
  ext s' s
  rw [Matrix.sum_apply]
  rcases fin2_cases s' with rfl | rfl <;> rcases fin2_cases s with rfl | rfl
  · rw [windowErasureCountMat_def, Matrix.of_apply]
    dsimp only [Matrix.cons_val_zero]
    rw [goodErasureCountProb_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [windowErasureCountMat_def, Matrix.of_apply]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [goodErasureCountProb_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [windowErasureCountMat_def, Matrix.of_apply]
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [badErasureCountProb_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [windowErasureCountMat_def, Matrix.of_apply]
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [badErasureCountProb_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Empty-window specialization: `windowErasureCountMat ch 0 k` equals `1` when `k = 0` and `0`
otherwise. -/
@[simp]
theorem windowErasureCountMat_zero (ch : GilbertElliottChannel) (k : ℕ) :
    windowErasureCountMat ch 0 k = if k = 0 then 1 else 0 := by
  rw [windowErasureCountMat_eq_sum_stepProd,
    Finset.sum_eq_single (fun i : Fin 0 ↦ Fin.elim0 i)]
  · have hpw : patternWeight (fun i : Fin 0 ↦ (Fin.elim0 i : Fin 2)) = 0 := by
      rw [patternWeight_eq_stateWeight, stateWeight_zero]
    simp [hpw, GilbertElliottChannel.stepProd_zero, eq_comm]
  · intro e _ he
    exact absurd (funext fun i ↦ Fin.elim0 i) he
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Unit-window specialization: `windowErasureCountMat ch 1 e₀.1 = ch.stepMatrix e₀`. -/
@[simp]
theorem windowErasureCountMat_one (ch : GilbertElliottChannel) (e₀ : Fin 2) :
    windowErasureCountMat ch 1 e₀.1 = ch.stepMatrix e₀ := by
  rw [windowErasureCountMat_eq_sum_stepProd, Finset.sum_eq_single (fun _ : Fin 1 ↦ e₀)]
  · have hpw : patternWeight (fun _ : Fin 1 ↦ e₀) = e₀.1 := by
      rw [patternWeight_eq_stateWeight, stateWeight_eq_sum, Fin.sum_univ_one]
      rcases fin2_cases e₀ with rfl | rfl <;> rfl
    simp [hpw, GilbertElliottChannel.stepProd_def, Fin.foldl_succ_last]
  · intro e _ he
    have he0 : e 0 ≠ e₀ := fun h ↦ he (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h])
    have hpw : patternWeight e ≠ e₀.1 := by
      rw [patternWeight_eq_stateWeight, stateWeight_eq_sum, Fin.sum_univ_one]
      rcases fin2_cases (e 0) with h1 | h1 <;> rcases fin2_cases e₀ with h2 | h2 <;> simp_all
    simp [hpw]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma stepProd_zero_pattern (ch : GilbertElliottChannel) (m : ℕ) :
    ch.stepProd (0 : Fin m → Fin 2) = ch.stepMatrix 0 ^ m := by
  induction m with
  | zero =>
    rw [GilbertElliottChannel.stepProd_zero, pow_zero]
  | succ m ih =>
    rw [GilbertElliottChannel.stepProd_succ_last, Pi.zero_apply, show Fin.init (0 : Fin (m + 1) →
      Fin 2) = (0 : Fin m → Fin 2) from rfl, ih, pow_succ']

/-- Zero-erasure specialization: `windowErasureCountMat ch m 0 = ch.stepMatrix 0 ^ m`. -/
theorem windowErasureCountMat_zero_erasure (ch : GilbertElliottChannel) (m : ℕ) :
    windowErasureCountMat ch m 0 = ch.stepMatrix 0 ^ m := by
  rw [windowErasureCountMat_eq_sum_stepProd, Finset.sum_eq_single (0 : Fin m → Fin 2)]
  · simp [patternWeight_zero, stepProd_zero_pattern]
  · intro e _ he
    have hne : patternWeight e ≠ 0 := mt (patternWeight_eq_zero_iff e).mp he
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma windowWeight_append_left {m n : ℕ} (e₁ : Fin m → Fin 2) (e₂ : Fin n → Fin 2)
    {l r : ℕ} (hr : r ≤ m) :
    windowWeight (Fin.append e₁ e₂) l r = windowWeight e₁ l r := by
  rw [windowWeight_def, windowWeight_def]
  refine Finset.card_bij
    (fun i hi ↦ ⟨i.1, by have hmem := (mem_windowErasureFinset_iff _ l r i).mp hi; omega⟩)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
  · simp only [mem_windowErasureFinset_iff] at hi ⊢
    have hi_cast : i = Fin.castAdd n ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [hi_cast, Fin.append_left] at hi
    exact hi
  · simp only [mem_windowErasureFinset_iff] at hj
    exact ⟨Fin.castAdd n j, by simp [mem_windowErasureFinset_iff, hj], Fin.ext rfl⟩

private lemma windowWeight_append_right {m n : ℕ} (e₁ : Fin m → Fin 2) (e₂ : Fin n → Fin 2) :
    windowWeight (Fin.append e₁ e₂) m (m + n) = patternWeight e₂ := by
  rw [windowWeight_def, patternWeight_def, windowWeight_def]
  refine Finset.card_bij
    (fun i hi ↦ ⟨i.1 - m, by
      have hmem := (mem_windowErasureFinset_iff _ m (m + n) i).mp hi; omega⟩)
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [mem_windowErasureFinset_iff] at hi ⊢
    have hi_nat : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi_nat, Fin.append_right] at hi
    exact ⟨Nat.zero_le _, by omega, hi.2.2⟩
  · rw [mem_windowErasureFinset_iff] at hi₁ hi₂
    have hval := Fin.mk.inj h
    exact Fin.ext (by omega)
  · simp only [mem_windowErasureFinset_iff] at hj
    refine ⟨Fin.natAdd m j, ?_, Fin.ext (by simp)⟩
    simp only [mem_windowErasureFinset_iff, Fin.val_natAdd, Fin.append_right]
    exact ⟨Nat.le_add_right m j.1, by omega, hj.2.2⟩

private lemma windowWeight_comp_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (e : Fin n₁ → Fin 2) (l r : ℕ) :
    windowWeight (e ∘ Fin.cast hn.symm) l r = windowWeight e l r := by
  subst hn
  rfl

private lemma sum_stepProd_congr_len (ch : GilbertElliottChannel) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (P₁ : (Fin n₁ → Fin 2) → Prop) [DecidablePred P₁]
    (P₂ : (Fin n₂ → Fin 2) → Prop) [DecidablePred P₂]
    (hP : ∀ e : Fin n₁ → Fin 2, P₁ e ↔ P₂ (e ∘ Fin.cast hn.symm)) :
    (∑ e : Fin n₁ → Fin 2, if P₁ e then ch.stepProd e else 0) =
      ∑ e : Fin n₂ → Fin 2, if P₂ e then ch.stepProd e else 0 := by
  subst hn
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he : P₁ e ↔ P₂ e := hP e
  simp only [he]

private lemma sum_windowErasureCountMat_eq (ch : GilbertElliottChannel) (m : ℕ) (S : Finset ℕ) :
    (∑ k ∈ S, windowErasureCountMat ch m k) =
      ∑ e : Fin m → Fin 2, if patternWeight e ∈ S then ch.stepProd e else 0 := by
  simp_rw [windowErasureCountMat_eq_sum_stepProd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : patternWeight e ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h), Finset.sum_eq_single (patternWeight e)]
    · simp
    · intro k _ hk
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm hk
    · exact fun h ↦ absurd he h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he)]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hc ↦ absurd (hc ▸ hk) he

/-- Matrix-sum factorization for prescribed window-weight sets `W : Fin ℓ → Finset ℕ` along any
monotone partition `0 = b 0 ≤ b 1 ≤ ... ≤ b ℓ = n`. -/
theorem sum_stepProd_forall_windowWeight_mem (ch : GilbertElliottChannel) :
    ∀ {ℓ n : ℕ} (b : Fin (ℓ + 1) → ℕ),
      Monotone b → b 0 = 0 → b (Fin.last ℓ) = n → ∀ (W : Fin ℓ → Finset ℕ),
        (∑ e : Fin n → Fin 2,
          if ∀ j : Fin ℓ, windowWeight e (b j.castSucc) (b j.succ) ∈ W j then
            ch.stepProd e
          else 0) =
        Fin.foldl ℓ
          (fun acc j ↦
            (∑ k ∈ W j, windowErasureCountMat ch (b j.succ - b j.castSucc) k) * acc) 1
  | 0, n, b, _, hb0, hbn, W => by
    have hn0 : n = 0 := by
      have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [← hbn, h0, hb0]
    subst hn0
    rw [Fin.foldl_zero, Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
    · simp [GilbertElliottChannel.stepProd_zero]
    · intro e _ he
      exact absurd (funext fun i ↦ Fin.elim0 i) he
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | ℓ + 1, n, b, hb_mono, hb0, hbn, W => by
    let b' : Fin (ℓ + 1) → ℕ := fun j ↦ b j.castSucc
    have hb'_mono : Monotone b' := hb_mono.comp fun _ _ hij ↦ hij
    have hb'0 : b' 0 = 0 := hb0
    let n' := b' (Fin.last ℓ)
    let m := n - n'
    have hle : n' ≤ n := hbn ▸ hb_mono (Fin.le_last _)
    have heq : n = n' + m := (Nat.add_sub_cancel' hle).symm
    rw [sum_stepProd_congr_len ch heq _
      (fun e ↦ ∀ j : Fin (ℓ + 1), windowWeight e (b j.castSucc) (b j.succ) ∈ W j)
      (fun e ↦ forall_congr' fun j ↦ by rw [windowWeight_comp_cast heq])]
    have hbij :
        (∑ e : Fin (n' + m) → Fin 2,
          if ∀ j : Fin (ℓ + 1), windowWeight e (b j.castSucc) (b j.succ) ∈ W j then
            ch.stepProd e
          else 0) =
        ∑ p : (Fin n' → Fin 2) × (Fin m → Fin 2),
          if (∀ k : Fin ℓ, windowWeight p.1 (b' k.castSucc) (b' k.succ) ∈ W k.castSucc) ∧
              patternWeight p.2 ∈ W (Fin.last ℓ) then
            ch.stepProd p.2 * ch.stepProd p.1
          else 0 := by
      refine (Fintype.sum_bijective
        (fun p : (Fin n' → Fin 2) × (Fin m → Fin 2) ↦ Fin.append p.1 p.2)
        ⟨fun p q h ↦ Prod.ext
          (funext fun i ↦ by simpa [Fin.append_left] using congrFun h (Fin.castAdd m i))
          (funext fun j ↦ by simpa [Fin.append_right] using congrFun h (Fin.natAdd n' j)),
          fun e ↦ ⟨(fun i ↦ e (Fin.castAdd m i), fun j ↦ e (Fin.natAdd n' j)), by
            funext i; cases i using Fin.addCases <;> simp⟩⟩
        _ _ (fun p ↦ ?_)).symm
      have hcond :
          (∀ j : Fin (ℓ + 1),
              windowWeight (Fin.append p.1 p.2) (b j.castSucc) (b j.succ) ∈ W j) ↔
            ((∀ k : Fin ℓ, windowWeight p.1 (b' k.castSucc) (b' k.succ) ∈ W k.castSucc) ∧
              patternWeight p.2 ∈ W (Fin.last ℓ)) := by
        rw [Fin.forall_iff_castSucc]
        have h1 : b (Fin.last ℓ).castSucc = n' := rfl
        have h2 : b (Fin.last ℓ).succ = n' + m := by rw [Fin.succ_last, hbn, heq]
        refine ⟨fun ⟨hl, hk⟩ ↦ ⟨fun k ↦ ?_, ?_⟩, fun ⟨hk, hl⟩ ↦ ⟨?_, fun k ↦ ?_⟩⟩
        · have hk_le : b k.castSucc.succ ≤ n' := hb'_mono (Fin.le_last k.succ)
          change windowWeight p.1 (b k.castSucc.castSucc) (b k.castSucc.succ) ∈ W k.castSucc
          rw [← windowWeight_append_left p.1 p.2 hk_le]
          exact hk k
        · rw [h1, h2, windowWeight_append_right] at hl
          exact hl
        · rw [h1, h2, windowWeight_append_right]
          exact hl
        · have hk_le : b k.castSucc.succ ≤ n' := hb'_mono (Fin.le_last k.succ)
          rw [windowWeight_append_left p.1 p.2 hk_le]
          exact hk k
      rw [GilbertElliottChannel.stepProd_append]
      simp only [hcond]
    rw [hbij, Fintype.sum_prod_type]
    have hfac :
        (∑ e₁ : Fin n' → Fin 2, ∑ e₂ : Fin m → Fin 2,
          if (∀ k : Fin ℓ, windowWeight e₁ (b' k.castSucc) (b' k.succ) ∈ W k.castSucc) ∧
              patternWeight e₂ ∈ W (Fin.last ℓ) then
            ch.stepProd e₂ * ch.stepProd e₁
          else 0) =
        (∑ e₂ : Fin m → Fin 2,
            if patternWeight e₂ ∈ W (Fin.last ℓ) then ch.stepProd e₂ else 0) *
          (∑ e₁ : Fin n' → Fin 2,
            if ∀ k : Fin ℓ, windowWeight e₁ (b' k.castSucc) (b' k.succ) ∈ W k.castSucc then
              ch.stepProd e₁
            else 0) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e₂ _ ↦ by split_ifs with h1 h2 h3 <;> simp_all
    rw [hfac, ← sum_windowErasureCountMat_eq,
      sum_stepProd_forall_windowWeight_mem ch b' hb'_mono hb'0 rfl (fun k ↦ W k.castSucc),
      Fin.foldl_succ_last]
    have hlast_diff : b (Fin.last ℓ).succ - b (Fin.last ℓ).castSucc = m := by
      rw [Fin.succ_last, hbn]
    rw [hlast_diff]
    rfl

/-- Matrix-sum factorization for prescribed exact window weights `w : Fin ℓ → ℕ` along any
monotone partition `0 = b 0 ≤ b 1 ≤ ... ≤ b ℓ = n`. -/
theorem sum_stepProd_forall_windowWeight (ch : GilbertElliottChannel) {ℓ n : ℕ}
    (b : Fin (ℓ + 1) → ℕ) (hb_mono : Monotone b) (hb0 : b 0 = 0)
    (hbn : b (Fin.last ℓ) = n) (w : Fin ℓ → ℕ) :
    (∑ e : Fin n → Fin 2,
      if ∀ j : Fin ℓ, windowWeight e (b j.castSucc) (b j.succ) = w j then
        ch.stepProd e
      else 0) =
    Fin.foldl ℓ
      (fun acc j ↦ windowErasureCountMat ch (b j.succ - b j.castSucc) (w j) * acc) 1 := by
  simpa using sum_stepProd_forall_windowWeight_mem ch b hb_mono hb0 hbn (fun j ↦ {w j})

/-- **Partitioned window-weight set probability factorization**: for any
monotone partition `0 = b 0 ≤ b 1 ≤ ... ≤ b ℓ = n` and prescribed window-weight sets
`W : Fin ℓ → Finset ℕ`, the stationary probability of observing
`windowWeight e (b j.castSucc) (b j.succ) ∈ W j` for all `j` equals
`![1, 1] ⬝ᵥ (M_ℓ ⋯ M_1 *ᵥ ch.stationaryVec)`, where
`M_j = ∑ k ∈ W j, windowErasureCountMat ch (b j.succ - b j.castSucc) k`. -/
theorem prob_forall_windowWeight_mem_eq_prod (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n ℓ : ℕ} (b : Fin (ℓ + 1) → ℕ)
    (hb_mono : Monotone b) (hb_zero : b 0 = 0) (hb_last : b (Fin.last ℓ) = n)
    (W : Fin ℓ → Finset ℕ) :
    (ch.stationaryErasureWindowMeasure hαβ n).real
        {e : Fin n → Fin 2 |
          ∀ j : Fin ℓ, windowWeight e (b j.castSucc) (b j.succ) ∈ W j} =
      dotProduct ![1, 1]
        ((Fin.foldl ℓ (fun acc j ↦
          (∑ k ∈ W j, windowErasureCountMat ch (b j.succ - b j.castSucc) k) * acc) 1) *ᵥ
          ch.stationaryVec) := by
  rw [GilbertElliottChannel.stationaryErasureWindowMeasure_def,
    ch.erasureWindowMeasure_real_eq_sum ch.stationaryGoodProb
      (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ)]
  have hsum :
      (∑ e : Fin n → Fin 2,
        {e | ∀ j : Fin ℓ, windowWeight e (b j.castSucc) (b j.succ) ∈ W j}.indicator
          (ch.erasurePatternProb ch.stationaryGoodProb) e) =
      dotProduct ![1, 1]
        ((∑ e : Fin n → Fin 2,
          if ∀ j : Fin ℓ, windowWeight e (b j.castSucc) (b j.succ) ∈ W j then
            ch.stepProd e
          else 0) *ᵥ ch.stationaryVec) := by
    simp only [Set.indicator, Set.mem_ofPred_eq, GilbertElliottChannel.erasurePatternProb_def,
      ← GilbertElliottChannel.stationaryVec_def]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [hsum, sum_stepProd_forall_windowWeight_mem ch b hb_mono hb_zero hb_last W]

/-- **Partitioned window-weight probability factorization**: for any
monotone partition `0 = b 0 ≤ b 1 ≤ ... ≤ b ℓ = n` and prescribed window weights `w : Fin ℓ → ℕ`,
the stationary probability of observing `windowWeight e (b j.castSucc) (b j.succ) = w j` for all
`j` equals `![1, 1] ⬝ᵥ (Q_ℓ ⋯ Q_1 *ᵥ ch.stationaryVec)`, where
`Q_j = windowErasureCountMat ch (b j.succ - b j.castSucc) (w j)`. -/
theorem prob_forall_windowWeight_eq_prod (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n ℓ : ℕ} (b : Fin (ℓ + 1) → ℕ)
    (hb_mono : Monotone b) (hb_zero : b 0 = 0) (hb_last : b (Fin.last ℓ) = n)
    (w : Fin ℓ → ℕ) :
    (ch.stationaryErasureWindowMeasure hαβ n).real
        {e : Fin n → Fin 2 | ∀ j : Fin ℓ, windowWeight e (b j.castSucc) (b j.succ) = w j} =
      dotProduct ![1, 1]
        ((Fin.foldl ℓ (fun acc j ↦
          windowErasureCountMat ch (b j.succ - b j.castSucc) (w j) * acc) 1) *ᵥ
          ch.stationaryVec) := by
  simpa using prob_forall_windowWeight_mem_eq_prod ch hαβ b hb_mono hb_zero hb_last
    (fun j ↦ {w j})

/-- Unit-window specialization of `prob_forall_windowWeight_eq_prod` recovering the matrix-product
erasure pattern probability `ch.erasurePatternProb ch.stationaryGoodProb e`. -/
theorem prob_singleton_from_window_lemma (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n : ℕ} (e : Fin n → Fin 2) :
    (ch.stationaryErasureWindowMeasure hαβ n).real {e} =
      ch.erasurePatternProb ch.stationaryGoodProb e := by
  let b : Fin (n + 1) → ℕ := fun j ↦ j.1
  let w : Fin n → ℕ := fun j ↦ (e j).1
  have hb_mono : Monotone b := fun _ _ hij ↦ hij
  have hb_zero : b 0 = 0 := rfl
  have hb_last : b (Fin.last n) = n := Fin.val_last n
  have hset :
      {e' : Fin n → Fin 2 | ∀ j : Fin n, windowWeight e' (b j.castSucc) (b j.succ) = w j} =
        {e} := by
    ext e'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    have hw1 : windowWeight e' j.1 (j.1 + 1) = (e' j).1 := by
      have hj0 : j.1 ≤ j.1 := le_rfl
      rw [windowWeight_succ_right e' hj0 j.2, windowWeight_zero_of_ge e' hj0, zero_add]
      have hfin : (⟨j.1, j.2⟩ : Fin n) = j := Fin.eta j j.2
      rw [hfin]
      rcases fin2_cases (e' j) with h | h <;> simp [h]
    change windowWeight e' j.1 (j.1 + 1) = (e j).1 ↔ e' j = e j
    rw [hw1]
    exact Fin.ext_iff.symm
  have hfold :
      Fin.foldl n (fun acc j ↦ windowErasureCountMat ch (b j.succ - b j.castSucc) (w j) * acc) 1 =
        ch.stepProd e := by
    rw [GilbertElliottChannel.stepProd_def]
    congr 1
    funext acc j
    have hdiff : b j.succ - b j.castSucc = 1 := by
      change (j.1 + 1) - j.1 = 1
      omega
    rw [hdiff, show w j = (e j).1 from rfl, windowErasureCountMat_one]
  have hwin := prob_forall_windowWeight_eq_prod ch hαβ b hb_mono hb_zero hb_last w
  rw [hset, hfold] at hwin
  simpa [GilbertElliottChannel.erasurePatternProb_def, GilbertElliottChannel.stationaryVec_def]
    using hwin

end WindowLemma

end Papers.arxiv_2005_06921
