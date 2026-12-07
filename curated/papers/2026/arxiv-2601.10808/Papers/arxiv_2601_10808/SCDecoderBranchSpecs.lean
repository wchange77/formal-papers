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

public import Papers.arxiv_2601_10808.SCDecoder

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Left-Branch LLR Specification and Preservation Lemmas for the SC Decoder

This module proves the generic `foldl` and layer-preservation invariants, rightmost-phase
boundary LLR identities, and the LLR specification for Algorithm 3 (`calcLLRsLeftBranch`) of
Section 3.4 in Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar
Codes"* (`arXiv:2601.10808v2`):

1. **Preservation lemmas**: `foldl_range'_spec`, `foldl_range'_preserves`,
   `calcLLRsLeftBranch_preserves`, `calcLLRsMiddleBranch_preserves`,
   `calcLLRsRightBranch_preserves`, and `decodeNodeAt_preserves_lt_and_llr`.
2. **Boundary and general rightmost-phase identities**: `dbiRightLLR_two_pow_sub_one_eq` and
   `approxBitLLR_two_pow_eq_general` covering the rightmost node $(\lambda + 1, 2^{\lambda+1})$
   even when $2(2^\lambda - 1) \in \mathcal{I}^{(\lambda+1)}$.
3. **Left-branch LLR specification**: `calcLLRsLeftBranch_spec` (Algorithm 3).

## Main declarations

* `Papers.arxiv_2601_10808.foldl_range'_spec`,
  `Papers.arxiv_2601_10808.foldl_range'_preserves`
* `Papers.arxiv_2601_10808.decodeNodeAt_preserves_lt_and_llr`
* `Papers.arxiv_2601_10808.approxBitLLR_two_pow_eq_general`
* `Papers.arxiv_2601_10808.calcLLRsLeftBranch_spec`

## Source correspondence

* Section 3.4, Algorithm 3: `calcLLRsLeftBranch_spec` (formalizing
  the repaired $2i \in \mathcal{I}_A^{(\lambda+1)}$ branch at lines 633–635; see `SCDecoder.lean`
  and `Papers/arxiv_2601_10808/README.md`, `## Formalization Notes`).
* Section 3.3 (`\label{subsect:unused-llrs}`, boundary $i = 2^\lambda$):
  `approxBitLLR_two_pow_eq_general`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Generic `foldl` preservation and `nodeLayerVec` coordinate helpers -/

theorem foldl_range'_spec {step : SCState → ℕ → SCState}
    (Inv : SCState → Prop) (hInv : ∀ st b, Inv st → Inv (step st b))
    (P : ℕ → SCState → Prop)
    (hP_step : ∀ st b, Inv st → P b (step st b))
    (hP_other : ∀ st b a, a ≠ b → Inv st → P a st → P a (step st b))
    (s n : ℕ) (st : SCState) (h0 : Inv st) :
    Inv ((List.range' s n).foldl step st) ∧
      ∀ a, s ≤ a → a < s + n → P a ((List.range' s n).foldl step st) := by
  have hP_keep : ∀ k t a (x : SCState), a < t → Inv x → P a x →
      P a ((List.range' t k).foldl step x) := by
    intro k
    induction k with
    | zero => intro t a x _ _ hxP; exact hxP
    | succ k ihk =>
        intro t a x hat hxInv hxP
        rw [List.range'_succ, List.foldl_cons]
        exact ihk (t + 1) a (step x t) (by omega) (hInv x t hxInv)
          (hP_other x t a (by omega) hxInv hxP)
  induction n generalizing s st with
  | zero =>
      refine ⟨h0, fun a hs hlt ↦ by omega⟩
  | succ n ih =>
      rw [List.range'_succ, List.foldl_cons]
      have h1 : Inv (step st s) := hInv st s h0
      have hrec := ih (s + 1) (step st s) h1
      refine ⟨hrec.1, fun a hs hlt ↦ ?_⟩
      by_cases has : a = s
      · subst has
        exact hP_keep n (a + 1) a (step st a) (Nat.lt_succ_self _) h1 (hP_step st a h0)
      · exact hrec.2 a (by omega) (by omega)

theorem foldl_range'_preserves {step : SCState → ℕ → SCState}
    (P : SCState → SCState → Prop)
    (hrefl : ∀ st, P st st)
    (htrans : ∀ a b c, P a b → P b c → P a c)
    (hstep : ∀ st b, P st (step st b))
    (s n : ℕ) (st : SCState) :
    P st ((List.range' s n).foldl step st) := by
  induction n generalizing s st with
  | zero => exact hrefl st
  | succ n ih =>
      rw [List.range'_succ, List.foldl_cons]
      exact htrans st (step st s) _ (hstep st s) (ih (s + 1) (step st s))

theorem nodeLayerVec_coord {layers : (lam : ℕ) → ABSLayerSpec lam} {m lam beta k : ℕ}
    (_hlam : lam ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ lam)
    (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam)) (u : Fin (2 ^ m) → ZMod 2) :
    nodeLayerVec layers m lam beta u ⟨k - 1, by omega⟩ =
      layerVec layers m (m - lam) k u ⟨beta - 1, by omega⟩ := by
  have hb_lt : beta - 1 < 2 ^ (m - lam) := by omega
  rw [nodeLayerVec_apply layers hb_lt]
  have hk_eq : (⟨k - 1, by omega⟩ : Fin (2 ^ lam)).val + 1 = k := by simp; omega
  rw [hk_eq]

theorem nodeBoundaryInv_step_succ {Y : Type*} {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m : ℕ} {W : ZMod 2 → Y → ℝ} {y : Fin (2 ^ m) → Y} {u : Fin (2 ^ m) → ZMod 2}
    {l j : ℕ} {st st' : SCState} (hinv : NodeBoundaryInv layers m W y u l j st)
    (hf : ∀ b, st'.hlp l b = st.hlp l b)
    (hr : ∀ b, st'.res (l + 1) b = st.res (l + 1) b)
    (hrll : ∀ b c, st'.rightLLR (l + 1) b c = st.rightLLR (l + 1) b c) :
    NodeBoundaryInv layers m W y u l j st' := by
  rw [NodeBoundaryInv_def] at hinv ⊢
  intro hl hj1 hj2 hpow_eq
  obtain ⟨h1, h2, h3⟩ := hinv hl hj1 hj2 hpow_eq
  refine ⟨fun hall beta hb1 hb2 ↦ by rw [hf beta]; exact h1 hall beta hb1 hb2,
    fun hnot hrs beta hb1 hb2 ↦ ?_,
    fun hall hrs beta hb1 hb2 ↦ ?_⟩
  · obtain ⟨hres, hright⟩ := h2 hnot hrs beta hb1 hb2
    exact ⟨by rw [hr beta]; exact hres, fun h2j2 b ↦ by rw [hrll beta b]; exact hright h2j2 b⟩
  · obtain ⟨hres, hright⟩ := h3 hall hrs beta hb1 hb2
    exact ⟨by rw [hr beta]; exact hres, fun h2j1 b ↦ by rw [hrll beta b]; exact hright h2j1 b⟩

theorem leftBoundaryInv_of_agree {Y : Type*} {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m : ℕ} {W : ZMod 2 → Y → ℝ} {y : Fin (2 ^ m) → Y} {u : Fin (2 ^ m) → ZMod 2}
    {lam i : ℕ} {st st' : SCState} (hinv : LeftBoundaryInv layers m W y u lam i st)
    (hf : ∀ l, lam ≤ l → l < m → ∀ b, st'.hlp l b = st.hlp l b)
    (hr : ∀ l, lam ≤ l → l < m → ∀ b, st'.res (l + 1) b = st.res (l + 1) b)
    (hrll : ∀ l, lam ≤ l → l < m → ∀ b c, st'.rightLLR (l + 1) b c = st.rightLLR (l + 1) b c) :
    LeftBoundaryInv layers m W y u lam i st' := by
  rw [LeftBoundaryInv_def] at hinv ⊢
  intro t ht
  by_cases hlt : lam + t < m
  · exact nodeBoundaryInv_step_succ (hinv t ht)
      (hf (lam + t) (by omega) hlt)
      (hr (lam + t) (by omega) hlt)
      (hrll (lam + t) (by omega) hlt)
  · rw [NodeBoundaryInv_def]
    intro hl
    exact False.elim (hlt hl)

/-! ### Layer-by-layer preservation of branch and node updates -/

private theorem set2D_ne {α : Type*} (arr : ℕ → ℕ → α) {lam beta l b : ℕ} (v : α)
    (hne : l ≠ lam ∨ b ≠ beta) :
    set2D arr lam beta v l b = arr l b := by
  simp only [set2D_apply]
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl⟩
    tauto
  · rfl

private theorem set3D_ne {α : Type*} (arr : ℕ → ℕ → ZMod 2 → α) {lam beta l b : ℕ}
    (x c : ZMod 2) (v : α) (hne : l ≠ lam ∨ b ≠ beta ∨ c ≠ x) :
    set3D arr lam beta x v l b c = arr l b c := by
  simp only [set3D_apply]
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl, rfl⟩
    tauto
  · rfl

private theorem set4D_ne {α : Type*} (arr : ℕ → ℕ → ZMod 2 → ZMod 2 → α) {lam beta l b : ℕ}
    (x y c d : ZMod 2) (v : α) (hne : l ≠ lam ∨ b ≠ beta ∨ c ≠ x ∨ d ≠ y) :
    set4D arr lam beta x y v l b c d = arr l b c d := by
  simp only [set4D_apply]
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    tauto
  · rfl

theorem calcLLRsLeftBranchBit_preserves {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i beta : ℕ} (b : ZMod 2) (st : SCState) :
    let st' := calcLLRsLeftBranchBit layers m lam i beta b st
    (∀ l beta', st'.res l beta' = st.res l beta') ∧
    (∀ l beta', st'.hlp l beta' = st.hlp l beta') ∧
    (∀ l beta', st'.leftLLR l beta' = st.leftLLR l beta') ∧
    (∀ l beta' c, l ≠ lam + 1 ∨ beta' ≠ beta ∨ c ≠ b →
      st'.rightLLR l beta' c = st.rightLLR l beta' c) ∧
    (∀ l beta' x y', l ≠ lam ∨ beta' ≠ beta ∨ x ≠ b →
      st'.mem l beta' x y' = st.mem l beta' x y') := by
  intro st'
  dsimp only [st']
  rw [calcLLRsLeftBranchBit_def]
  by_cases ha : 2 * i ∉ (layers (lam + 1)).allSet
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ c hne ↦ set3D_ne st.rightLLR b c _ hne, fun _ _ _ _ _ ↦ rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
    by_cases hs : 2 * i ∈ (layers (lam + 1)).swapSet
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ _ c hne ↦ set3D_ne st.rightLLR b c _ hne, fun l b' x y' hne ↦ ?_⟩
      dsimp only
      rw [set4D_ne _ b 1 x y' _ (by tauto), set4D_ne _ b 0 x y' _ (by tauto)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ _ c hne ↦ set3D_ne st.rightLLR b c _ hne, fun l b' x y' hne ↦ ?_⟩
      dsimp only
      rw [set4D_ne _ b 1 x y' _ (by tauto), set4D_ne _ b 0 x y' _ (by tauto)]

theorem calcLLRsLeftBranch_preserves {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i beta : ℕ} (st : SCState) :
    let st' := calcLLRsLeftBranch layers m lam i st beta
    (∀ l beta', st'.res l beta' = st.res l beta') ∧
    (∀ l beta', st'.hlp l beta' = st.hlp l beta') ∧
    (∀ l beta', l ≠ lam + 1 ∨ beta' ≠ beta → st'.leftLLR l beta' = st.leftLLR l beta') ∧
    (∀ l beta' c, l ≠ lam + 1 ∨ beta' ≠ beta → st'.rightLLR l beta' c = st.rightLLR l beta' c) ∧
    (∀ l beta' x y', l ≠ lam ∨ beta' ≠ beta → st'.mem l beta' x y' = st.mem l beta' x y') := by
  intro st'
  dsimp only [st']
  rw [calcLLRsLeftBranch_def]
  set lVal : ℝ :=
    if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
      st.rightLLR (lam + 1) beta (st.res (lam + 1) beta)
    else
      llrMinSum (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1)))
  let st1 : SCState := { st with leftLLR := set2D st.leftLLR (lam + 1) beta lVal }
  have h0 := calcLLRsLeftBranchBit_preserves (layers := layers) (m := m) (lam := lam)
    (i := i) (beta := beta) 0 st1
  have h1 := calcLLRsLeftBranchBit_preserves (layers := layers) (m := m) (lam := lam)
    (i := i) (beta := beta) 1 (calcLLRsLeftBranchBit layers m lam i beta 0 st1)
  by_cases hrs : ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrs)]
    refine ⟨fun l b ↦ by dsimp only; rw [h1.1, h0.1],
      fun l b ↦ by dsimp only; rw [h1.2.1, h0.2.1], ?_, ?_, ?_⟩
    · intro l b hne; dsimp only
      rw [h1.2.2.1, h0.2.2.1]
      exact set2D_ne st.leftLLR _ hne
    · intro l b c hne; dsimp only
      rw [h1.2.2.2.1 l b c (by tauto), h0.2.2.2.1 l b c (by tauto)]
    · intro l b x y' hne; dsimp only
      rw [h1.2.2.2.2 l b x y' (by tauto), h0.2.2.2.2 l b x y' (by tauto)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs)]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hne ↦ set2D_ne st.leftLLR _ hne,
      fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

theorem calcLLRsMiddleBranch_preserves {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i beta : ℕ} (st : SCState) :
    let st' := calcLLRsMiddleBranch layers m lam i st beta
    (∀ l beta', st'.res l beta' = st.res l beta') ∧
    (∀ l beta', st'.hlp l beta' = st.hlp l beta') ∧
    (∀ l beta', l ≠ lam + 1 ∨ beta' ≠ beta → st'.leftLLR l beta' = st.leftLLR l beta') ∧
    (∀ l beta' c, l ≠ lam + 1 ∨ beta' ≠ beta → st'.rightLLR l beta' c = st.rightLLR l beta' c) ∧
    (∀ l beta' x y', l ≠ lam ∨ beta' ≠ beta → st'.mem l beta' x y' = st.mem l beta' x y') := by
  intro st'
  dsimp only [st']
  rw [calcLLRsMiddleBranch_def]
  set r1 := st.res lam beta
  set st1 : SCState :=
    if IsRightSeparated layers m (lam + 1) (2 * i - 1) ∧ 2 * i ∈ (layers (lam + 1)).allSet then
      if 2 * i ∈ (layers (lam + 1)).swapSet then
        { st with
          mem := set4D (set4D st.mem lam beta r1 0
              (llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1))) r1 +
                min 0 (llrMinSum (st.rightLLR lam beta r1)
                  (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 0)) -
                min 0 (llrMinSum (st.rightLLR lam beta (r1 + 1))
                  (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 1))))
            lam beta r1 1
            (llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1))) r1 -
              max 0 (llrMinSum (st.rightLLR lam beta r1)
                (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 0)) +
              max 0 (llrMinSum (st.rightLLR lam beta (r1 + 1))
                (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 1))) }
      else
        { st with
          mem := set4D (set4D st.mem lam beta r1 0
              (llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1))) r1 +
                min 0 (llrMinSum (st.rightLLR lam beta r1)
                  (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 0)) +
                max 0 (llrMinSum (st.rightLLR lam beta (r1 + 1))
                  (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 1))))
            lam beta r1 1
            (-llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1))) r1 +
              max 0 (llrMinSum (st.rightLLR lam beta r1)
                (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 0)) +
              min 0 (llrMinSum (st.rightLLR lam beta (r1 + 1))
                (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 1))) }
    else
      st
  have hst1_res : ∀ l b', st1.res l b' = st.res l b' := fun l b' ↦ by
    dsimp only [st1]; split_ifs <;> rfl
  have hst1_hlp : ∀ l b', st1.hlp l b' = st.hlp l b' := fun l b' ↦ by
    dsimp only [st1]; split_ifs <;> rfl
  have hst1_left : ∀ l b', st1.leftLLR l b' = st.leftLLR l b' := fun l b' ↦ by
    dsimp only [st1]; split_ifs <;> rfl
  have hst1_right : ∀ l b' c, st1.rightLLR l b' c = st.rightLLR l b' c := fun l b' c ↦ by
    dsimp only [st1]; split_ifs <;> rfl
  have hst1_mem : ∀ l b' x y', l ≠ lam ∨ b' ≠ beta → st1.mem l b' x y' = st.mem l b' x y' :=
    fun l b' x y' hne ↦ by
      dsimp only [st1]
      by_cases h1 : IsRightSeparated layers m (lam + 1) (2 * i - 1) ∧
          2 * i ∈ (layers (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        by_cases h2 : 2 * i ∈ (layers (lam + 1)).swapSet
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
          dsimp only
          rw [set4D_ne _ r1 1 x y' _ (by tauto), set4D_ne _ r1 0 x y' _ (by tauto)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
          dsimp only
          rw [set4D_ne _ r1 1 x y' _ (by tauto), set4D_ne _ r1 0 x y' _ (by tauto)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l b'; dsimp only
    by_cases h1 : ¬ IsRightSeparated layers m (lam + 1) (2 * i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      by_cases h2 : 2 * i ∉ (layers (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact hst1_res l b'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; exact hst1_res l b'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact hst1_res l b'
  · intro l b'; dsimp only
    by_cases h1 : ¬ IsRightSeparated layers m (lam + 1) (2 * i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      by_cases h2 : 2 * i ∉ (layers (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact hst1_hlp l b'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; exact hst1_hlp l b'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact hst1_hlp l b'
  · intro l b' hne; dsimp only
    by_cases h1 : ¬ IsRightSeparated layers m (lam + 1) (2 * i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      by_cases h2 : 2 * i ∉ (layers (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        exact (set2D_ne st1.leftLLR _ hne).trans (hst1_left l b')
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        exact (set2D_ne st1.leftLLR _ hne).trans (hst1_left l b')
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact (set2D_ne st1.leftLLR _ hne).trans (hst1_left l b')
  · intro l b' c hne; dsimp only
    by_cases h1 : ¬ IsRightSeparated layers m (lam + 1) (2 * i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      by_cases h2 : 2 * i ∉ (layers (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        dsimp only
        rw [set3D_ne _ 1 c _ (by tauto), set3D_ne _ 0 c _ (by tauto)]
        exact hst1_right l b' c
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        dsimp only
        rw [set3D_ne _ 1 c _ (by tauto), set3D_ne _ 0 c _ (by tauto)]
        exact hst1_right l b' c
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact hst1_right l b' c
  · intro l b' x y' hne; dsimp only
    by_cases h1 : ¬ IsRightSeparated layers m (lam + 1) (2 * i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      by_cases h2 : 2 * i ∉ (layers (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact hst1_mem l b' x y' hne
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; exact hst1_mem l b' x y' hne
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact hst1_mem l b' x y' hne

theorem calcLLRsRightBranch_preserves {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i beta : ℕ} (st : SCState) :
    let st' := calcLLRsRightBranch layers m lam i st beta
    (∀ l beta', st'.res l beta' = st.res l beta') ∧
    (∀ l beta', st'.hlp l beta' = st.hlp l beta') ∧
    (∀ l beta', l ≠ lam + 1 ∨ beta' ≠ beta → st'.leftLLR l beta' = st.leftLLR l beta') ∧
    (∀ l beta' c, l ≠ lam + 1 ∨ beta' ≠ beta → st'.rightLLR l beta' c = st.rightLLR l beta' c) ∧
    (∀ l beta' x y', st'.mem l beta' x y' = st.mem l beta' x y') := by
  intro st'
  dsimp only [st']
  rw [calcLLRsRightBranch_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l b'; dsimp only; split_ifs <;> rfl
  · intro l b'; dsimp only; split_ifs <;> rfl
  · intro l b' hne; dsimp only
    split_ifs <;> exact set2D_ne st.leftLLR _ hne
  · intro l b' c hne; dsimp only
    by_cases h : ¬ IsRightSeparated layers m (lam + 1) (2 * i + 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      dsimp only
      rw [set3D_ne _ 1 c _ (by tauto), set3D_ne _ 0 c _ (by tauto)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  · intro l b' x y'; dsimp only; split_ifs <;> rfl

theorem decodeNodeAt_preserves_lt_and_llr {m : ℕ} (spec : ABSCodeSpec m) :
    ∀ (d i : ℕ) (st : SCState),
      let st' := decodeNodeAt spec d i st
      (∀ l < m - d, ∀ beta,
        st'.res l beta = st.res l beta ∧
        st'.hlp l beta = st.hlp l beta ∧
        st'.leftLLR l beta = st.leftLLR l beta ∧
        (∀ b, st'.rightLLR l beta b = st.rightLLR l beta b) ∧
        (∀ a b, st'.mem l beta a b = st.mem l beta a b)) ∧
      (∀ l ≤ m - d, ∀ beta b, st'.rightLLR l beta b = st.rightLLR l beta b) ∧
      (∀ l ≤ m - d, ∀ beta, st'.leftLLR l beta = st.leftLLR l beta) := by
  intro d
  induction d with
  | zero =>
      intro i st
      dsimp only
      rw [decodeNodeAt_zero]
      refine ⟨fun l hl beta ↦ ⟨?_, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
        fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      exact set2D_ne st.res _ (Or.inl (by omega))
  | succ d ih =>
      intro i st
      set lam := m - (d + 1)
      let Pres (s₀ s₁ : SCState) : Prop :=
        (∀ l < lam, ∀ b', s₁.res l b' = s₀.res l b' ∧ s₁.hlp l b' = s₀.hlp l b' ∧
          s₁.leftLLR l b' = s₀.leftLLR l b' ∧ (∀ c, s₁.rightLLR l b' c = s₀.rightLLR l b' c) ∧
          (∀ x y', s₁.mem l b' x y' = s₀.mem l b' x y')) ∧
        (∀ l ≤ lam, ∀ b' c, s₁.rightLLR l b' c = s₀.rightLLR l b' c) ∧
        (∀ l ≤ lam, ∀ b', s₁.leftLLR l b' = s₀.leftLLR l b')
      have hcomp : ∀ (s₀ s₁ s₂ : SCState), Pres s₀ s₁ → Pres s₁ s₂ → Pres s₀ s₂ := by
        intro s₀ s₁ s₂ p q
        exact ⟨fun l hl b' ↦
          ⟨(q.1 l hl b').1.trans (p.1 l hl b').1,
           (q.1 l hl b').2.1.trans (p.1 l hl b').2.1,
           (q.1 l hl b').2.2.1.trans (p.1 l hl b').2.2.1,
           fun c ↦ ((q.1 l hl b').2.2.2.1 c).trans ((p.1 l hl b').2.2.2.1 c),
           fun x y' ↦ ((q.1 l hl b').2.2.2.2 x y').trans ((p.1 l hl b').2.2.2.2 x y')⟩,
          fun l hl b' c ↦ (q.2.1 l hl b' c).trans (p.2.1 l hl b' c),
          fun l hl b' ↦ (q.2.2 l hl b').trans (p.2.2 l hl b')⟩
      have hbranch_pres : ∀ (step : SCState → ℕ → SCState),
          (∀ s b, Pres s (step s b)) →
          ∀ s n s₀, Pres s₀ ((List.range' s n).foldl step s₀) := by
        intro step hstep s n s₀
        exact foldl_range'_preserves Pres
          (fun a ↦ ⟨fun _ _ _ ↦ ⟨rfl, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
            fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩)
          hcomp hstep s n s₀
      have hleft_step : ∀ s b, Pres s (calcLLRsLeftBranch spec.layer m lam i s b) := by
        intro s b
        have hp := calcLLRsLeftBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
          (i := i) (beta := b) s
        exact ⟨fun l hl b' ↦ ⟨hp.1 l b', hp.2.1 l b',
          hp.2.2.1 l b' (Or.inl (by omega)),
          fun c ↦ hp.2.2.2.1 l b' c (Or.inl (by omega)),
          fun x y' ↦ hp.2.2.2.2 l b' x y' (Or.inl (by omega))⟩,
          fun l hl b' c ↦ hp.2.2.2.1 l b' c (Or.inl (by omega)),
          fun l hl b' ↦ hp.2.2.1 l b' (Or.inl (by omega))⟩
      have hmid_step : ∀ s b, Pres s (calcLLRsMiddleBranch spec.layer m lam i s b) := by
        intro s b
        have hp := calcLLRsMiddleBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
          (i := i) (beta := b) s
        exact ⟨fun l hl b' ↦ ⟨hp.1 l b', hp.2.1 l b',
          hp.2.2.1 l b' (Or.inl (by omega)),
          fun c ↦ hp.2.2.2.1 l b' c (Or.inl (by omega)),
          fun x y' ↦ hp.2.2.2.2 l b' x y' (Or.inl (by omega))⟩,
          fun l hl b' c ↦ hp.2.2.2.1 l b' c (Or.inl (by omega)),
          fun l hl b' ↦ hp.2.2.1 l b' (Or.inl (by omega))⟩
      have hright_step : ∀ s b, Pres s (calcLLRsRightBranch spec.layer m lam i s b) := by
        intro s b
        have hp := calcLLRsRightBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
          (i := i) (beta := b) s
        exact ⟨fun l hl b' ↦ ⟨hp.1 l b', hp.2.1 l b',
          hp.2.2.1 l b' (Or.inl (by omega)),
          fun c ↦ hp.2.2.2.1 l b' c (Or.inl (by omega)),
          fun x y' ↦ hp.2.2.2.2 l b' x y'⟩,
          fun l hl b' c ↦ hp.2.2.2.1 l b' c (Or.inl (by omega)),
          fun l hl b' ↦ hp.2.2.1 l b' (Or.inl (by omega))⟩
      have hres1_step : ∀ (f : SCState → ℕ → SCState),
          (∀ s b l b', (f s b).hlp l b' = s.hlp l b' ∧ (f s b).leftLLR l b' = s.leftLLR l b' ∧
            (∀ c, (f s b).rightLLR l b' c = s.rightLLR l b' c) ∧
            (∀ x y', (f s b).mem l b' x y' = s.mem l b' x y') ∧
            (l ≠ lam → (f s b).res l b' = s.res l b')) →
          ∀ s b, Pres s (f s b) := fun f hres s b ↦
        ⟨fun l hl b' ↦ ⟨(hres s b l b').2.2.2.2 (by omega), (hres s b l b').1,
          (hres s b l b').2.1, fun c ↦ (hres s b l b').2.2.1 c,
          fun x y' ↦ (hres s b l b').2.2.2.1 x y'⟩,
         fun l _ b' c ↦ (hres s b l b').2.2.1 c,
         fun l _ b' ↦ (hres s b l b').2.1⟩
      have hchild_lift : ∀ j s, Pres s (decodeNodeAt spec d j s) := by
        intro j s
        have hc := ih j s
        exact ⟨fun l hl b' ↦ hc.1 l (by omega) b',
          fun l hl b' c ↦ hc.2.1 l (by omega) b' c,
          fun l hl b' ↦ hc.2.2 l (by omega) b'⟩
      dsimp only
      rw [decodeNodeAt_succ]
      set half := 2 ^ (m - lam - 1)
      set betas := List.range' 1 half
      set L_lay := spec.layer (lam + 1)
      have hcp1 := hbranch_pres (fun s beta ↦
        { s with res := set2D s.res lam beta (s.res (lam + 1) beta) })
        (hres1_step _ fun s b l b' ↦ ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun hl ↦
          set2D_ne s.res _ (Or.inl hl)⟩)
      have hcp2 := hbranch_pres (fun s beta ↦
        { s with res := set2D s.res lam beta (s.hlp lam beta) })
        (hres1_step _ fun s b l b' ↦ ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun hl ↦
          set2D_ne s.res _ (Or.inl hl)⟩)
      have hcpM := hbranch_pres (fun s beta ↦
        { s with res := set2D s.res lam (beta + half) (s.res (lam + 1) beta) })
        (hres1_step _ fun s b l b' ↦ ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun hl ↦
          set2D_ne s.res _ (Or.inl hl)⟩)
      have hori_post := hbranch_pres (fun s beta ↦
        let beta' := beta + half
        let r1 := s.res lam beta
        let r2 := s.res (lam + 1) beta
        { s with res := set2D (set2D s.res lam beta (r1 + r2)) lam beta' r2 })
        (hres1_step _ fun s b l b' ↦ ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun hl ↦ by
          change set2D (set2D s.res lam b (s.res lam b + s.res (lam + 1) b)) lam (b + half)
            (s.res (lam + 1) b) l b' = s.res l b'
          rw [set2D_ne _ _ (Or.inl hl), set2D_ne _ _ (Or.inl hl)]⟩)
      have hlast_post := hbranch_pres (fun s beta ↦
        let beta' := beta + half
        let r1 := s.res lam beta
        let r2 := s.res lam beta'
        let r3 := s.res (lam + 1) beta
        if 2 * i ∈ L_lay.swapSet then
          { s with res := set2D (set2D s.res lam beta (r1 + r3)) lam beta' r3
                   hlp := set2D s.hlp lam beta r2 }
        else
          { s with res := set2D (set2D s.res lam beta (r1 + r2 + r3)) lam beta' (r2 + r3)
                   hlp := set2D s.hlp lam beta r3 })
        (fun s b ↦ ⟨fun l hl b' ↦ by
          dsimp only
          by_cases hsw : 2 * i ∈ L_lay.swapSet
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hsw)]
            refine ⟨?_, set2D_ne s.hlp _ (Or.inl (by omega)), rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
            dsimp only
            rw [set2D_ne _ _ (Or.inl (by omega)), set2D_ne _ _ (Or.inl (by omega))]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hsw)]
            refine ⟨?_, set2D_ne s.hlp _ (Or.inl (by omega)), rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
            dsimp only
            rw [set2D_ne _ _ (Or.inl (by omega)), set2D_ne _ _ (Or.inl (by omega))],
          fun l _ b' c ↦ by dsimp only; split_ifs <;> rfl,
          fun l _ b' ↦ by dsimp only; split_ifs <;> rfl⟩)
      have hAfterL : ∀ s₀, Pres s₀ (if 2 * (i - 1) ∉ L_lay.allSet then
          betas.foldl (fun s beta ↦ { s with res := set2D s.res lam beta (s.res (lam + 1) beta) })
            (decodeNodeAt spec d (2 * i - 1)
              (betas.foldl (calcLLRsLeftBranch spec.layer m lam i) s₀))
        else
          betas.foldl (fun s beta ↦
            { s with res := set2D s.res lam beta (s.hlp lam beta) }) s₀) := by
        intro s₀
        by_cases hnot : 2 * (i - 1) ∉ L_lay.allSet
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hnot)]
          exact hcomp _ _ _ (hcomp _ _ _ (hbranch_pres _ hleft_step 1 half s₀) (hchild_lift _ _))
            (hcp1 1 half _)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          exact hcp2 1 half s₀
      have hBeforeM := hcomp _ _ _ (hcomp _ _ _ (hAfterL st)
        (hbranch_pres _ hmid_step 1 half _)) (hchild_lift (2 * i) _)
      by_cases h2i : 2 * i ∉ L_lay.allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2i)]
        exact hcomp _ _ _ hBeforeM (hori_post 1 half _)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2i)]
        exact hcomp _ _ _ (hcomp _ _ _ (hcomp _ _ _ (hcomp _ _ _ hBeforeM
          (hcpM 1 half _)) (hbranch_pres _ hright_step 1 half _)) (hchild_lift (2 * i + 1) _))
          (hlast_post 1 half _)

/-! ### Rightmost-phase boundary LLRs (`i = 2 ^ lam`) -/

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem dbiRightLLR_two_pow_sub_one_eq {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {lam : ℕ}
    (hprev : 2 * (2 ^ lam - 1) ∉ (layers (lam + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ (lam + 1)) → Y) (uPref : Fin (2 * 2 ^ lam - 2) → ZMod 2) (b : ZMod 2) :
    let hi1 : 1 ≤ 2 * 2 ^ lam - 1 := by
      have := Nat.one_le_two_pow (n := lam); omega
    let hi2 : 2 * 2 ^ lam - 1 < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
    let uPrefCut : Fin (2 * (2 ^ lam - 1)) → ZMod 2 :=
      uPref ∘ finCongr (by omega : 2 * (2 ^ lam - 1) = 2 * 2 ^ lam - 2)
    dbiRightLLR (approxDBISubchannel layers (lam + 1) W (2 * 2 ^ lam - 1) hi1 hi2)
        (y, uPref) b =
      llrCheckNode
        (approxBitLLR layers lam W (2 ^ lam) Nat.one_le_two_pow le_rfl
          (evenHalf y, stepEvenPrefix layers (by omega : 2 ^ lam - 1 ≤ 2 ^ lam) uPrefCut))
        (approxBitLLR layers lam W (2 ^ lam) Nat.one_le_two_pow le_rfl
          (oddHalf y, stepOddPrefix layers (by omega : 2 ^ lam - 1 ≤ 2 ^ lam) uPrefCut))
        b := by
  intro hi1 hi2 uPrefCut
  rcases Nat.eq_zero_or_pos lam with rfl | hlam_pos
  · have hV_congr :
        approxDBISubchannel layers 1 W (2 * 2 ^ 0 - 1) hi1 hi2 =
          approxDBISubchannel layers 1 W 1 le_rfl (by decide) := rfl
    have hev_congr : evenHalf y = fun _ ↦ y 0 := by
      ext j; fin_cases j; simp [evenHalf_apply]
    have hodd_congr : oddHalf y = fun _ ↦ y 1 := by
      ext j; fin_cases j; simp [oddHalf_apply]
    have hpref_ev :
        stepEvenPrefix layers (by omega : 2 ^ 0 - 1 ≤ 2 ^ 0) uPrefCut = fun _ ↦ 0 := by
      ext j; exfalso; have := j.isLt; simp at this
    have hpref_od :
        stepOddPrefix layers (by omega : 2 ^ 0 - 1 ≤ 2 ^ 0) uPrefCut = fun _ ↦ 0 := by
      ext j; exfalso; have := j.isLt; simp at this
    have hbit0 :
        approxBitLLR layers 0 W (2 ^ 0) Nat.one_le_two_pow le_rfl
          (evenHalf y, stepEvenPrefix layers (by omega : 2 ^ 0 - 1 ≤ 2 ^ 0) uPrefCut) =
        Real.log (W 0 (y 0) / W 1 (y 0)) := by
      rw [hev_congr, hpref_ev]
      exact approxBitLLR_zero layers W _ _
    have hbit1 :
        approxBitLLR layers 0 W (2 ^ 0) Nat.one_le_two_pow le_rfl
          (oddHalf y, stepOddPrefix layers (by omega : 2 ^ 0 - 1 ≤ 2 ^ 0) uPrefCut) =
        Real.log (W 0 (y 1) / W 1 (y 1)) := by
      rw [hodd_congr, hpref_od]
      exact approxBitLLR_zero layers W _ _
    rw [hV_congr, dbiRightLLR_def, approxDBISubchannel_one, approxDBISubchannel_one,
      hbit0, hbit1, llrCheckNode_log_div (hW _ _) (hW _ _) (hW _ _) (hW _ _) b]
    have h0eq0 : (0 : ZMod 2) + 0 = 0 := by decide
    have h0eq1 : (0 : ZMod 2) + 1 = 1 := by decide
    have h1eq0 : (1 : ZMod 2) + 0 = 1 := by decide
    have h1eq1 : (1 : ZMod 2) + 1 = 0 := by decide
    have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · rw [h0eq0, h0eq1, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [h1eq0, h1eq1, ite_eq_right_of_eq_false _ _ (eq_false h1ne0),
        ite_eq_right_of_eq_false _ _ (eq_false h1ne0)]
  · have hpos := approxBitSubchannel_pos layers lam hW (2 ^ lam) Nat.one_le_two_pow le_rfl
    rw [dbiRightLLR_def, approxBitLLR_def, approxBitLLR_def,
      llrCheckNode_log_div (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _) b,
      approxDBISubchannel_last_eq layers hlam_pos hprev W y uPref b 0,
      approxDBISubchannel_last_eq layers hlam_pos hprev W y uPref b 1]
    have h0eq0 : (0 : ZMod 2) + 0 = 0 := by decide
    have h0eq1 : (0 : ZMod 2) + 1 = 1 := by decide
    have h1eq0 : (1 : ZMod 2) + 0 = 1 := by decide
    have h1eq1 : (1 : ZMod 2) + 1 = 0 := by decide
    have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · rw [h0eq0, h0eq1, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [h1eq0, h1eq1, ite_eq_right_of_eq_false _ _ (eq_false h1ne0),
        ite_eq_right_of_eq_false _ _ (eq_false h1ne0)]

private theorem spliceOne_last_eq_local {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → ZMod 2) (b : ZMod 2) (t : Fin (n - n) → ZMod 2)
    (hpref : ∀ j : Fin n, ∀ hj : j.val < n - 1,
      prefixOf n (Nat.le_succ n) v ⟨j.val, hj⟩ = v j)
    (hlast : v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = b) :
    spliceOne hn le_rfl (prefixOf n (Nat.le_succ n) v) b t = v := by
  ext j
  by_cases hj : j.val < n - 1
  · rw [spliceOne_lt _ _ _ _ _ j hj]
    exact hpref j hj
  · have hjeq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_sub_one_of_lt j.isLt) (Nat.le_of_not_lt hj))
    rw [hjeq, spliceOne_eq, hlast]

private theorem approxBitSubchannel_two_pow_eq_general {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam beta : ℕ}
    (hlam : lam < m) (hlam_pos : 1 ≤ lam) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1))
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) (b : ZMod 2) :
    let v := nodeLayerVec layers m (lam + 1) beta u
    let r1' : ZMod 2 :=
      if 2 * (2 ^ lam - 1) ∈ (layers (lam + 1)).swapSet then
        v ⟨2 ^ (lam + 1) - 3, by
          have : 2 ≤ 2 ^ lam :=
            le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hlam_pos)
          rw [Nat.pow_succ]; omega⟩
      else
        v ⟨2 ^ (lam + 1) - 2, by
          have : 2 ≤ 2 ^ (lam + 1) :=
            le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
          omega⟩
    approxBitSubchannel layers (lam + 1) W (2 ^ (lam + 1)) Nat.one_le_two_pow le_rfl b
        (nodeObsY m (lam + 1) beta y, prefixOf (2 ^ (lam + 1)) (by omega) v) =
      approxBitSubchannel layers lam W (2 ^ lam) Nat.one_le_two_pow le_rfl (r1' + b)
        (nodeObsY m lam beta y,
         prefixOf (2 ^ lam) (by omega) (nodeLayerVec layers m lam beta u)) *
      approxBitSubchannel layers lam W (2 ^ lam) Nat.one_le_two_pow le_rfl b
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf (2 ^ lam) (by omega)
           (nodeLayerVec layers m lam (beta + 2 ^ (m - lam - 1)) u)) := by
  intro v r1'
  have hpow2 : 2 ≤ 2 ^ lam :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hlam_pos)
  have hpow2' : 4 ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
  rw [approxBitSubchannel_def, approxBitSubchannel_def, approxBitSubchannel_def]
  have hsup_const : ∀ {A : Type} [Fintype A] [Nonempty A] (c : ℝ),
      (Finset.univ : Finset A).sup' Finset.univ_nonempty (fun _ ↦ c) = c := fun c ↦ by
    obtain ⟨x₀, hx₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset _).Nonempty)
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' (fun _ ↦ c) hx₀)
  let u0 : Fin (2 ^ (lam + 1)) → ZMod 2 :=
    spliceOne (n := 2 ^ (lam + 1)) (i := 2 ^ (lam + 1))
      Nat.one_le_two_pow le_rfl (prefixOf (2 ^ (lam + 1)) (by omega) v) b 0
  have hu0_eq : ∀ t : Fin (2 ^ (lam + 1) - 2 ^ (lam + 1)) → ZMod 2,
      spliceOne Nat.one_le_two_pow le_rfl (prefixOf (2 ^ (lam + 1)) (by omega) v) b t = u0 := by
    intro t
    dsimp only [u0]
    ext j
    have hj_lt := j.isLt
    by_cases hj : j.val < 2 ^ (lam + 1) - 1
    · rw [spliceOne_lt _ _ _ _ _ j hj, spliceOne_lt _ _ _ _ _ j hj]
    · have hjeq : j = ⟨2 ^ (lam + 1) - 1, Nat.sub_lt Nat.one_le_two_pow Nat.one_pos⟩ := by
        have hj_le : j.val ≤ 2 ^ (lam + 1) - 1 := Nat.le_sub_one_of_lt hj_lt
        have hj_ge : 2 ^ (lam + 1) - 1 ≤ j.val := Nat.le_of_not_lt hj
        exact Fin.ext (Nat.le_antisymm hj_le hj_ge)
      rw [hjeq, spliceOne_eq, spliceOne_eq]
  have hu0_prefix : ∀ j : Fin (2 ^ (lam + 1)), j.val < 2 ^ (lam + 1) - 1 → u0 j = v j := by
    intro j hj
    dsimp only [u0]
    rw [spliceOne_lt _ _ _ _ _ j hj, prefixOf_apply]
  have hu0_last : u0 ⟨2 ^ (lam + 1) - 1, by omega⟩ = b := by
    dsimp only [u0]; exact spliceOne_eq _ _ _ _ _
  have hev := evenHalf_nodeLayerVec_vecMul layers hlam hb1 hb2 u
  have hodd := oddHalf_nodeLayerVec_vecMul layers hlam hb1 hb2 u
  have he_pref : prefixOf (2 ^ lam) (by omega) (evenHalf (u0 ᵥ* absStepMatrix layers lam)) =
      prefixOf (2 ^ lam) (by omega) (nodeLayerVec layers m lam beta u) := by
    rw [← hev]
    ext r
    rw [prefixOf_apply, prefixOf_apply]
    have hr_lt : r.val < 2 ^ lam - 1 := r.isLt
    have hr_sub : (⟨r.val, by omega⟩ : Fin (2 ^ lam)) = ⟨(r.val + 1) - 1, by omega⟩ := rfl
    rw [hr_sub, evenHalf_absStepMatrix_apply layers lam u0 (r.val + 1) (by omega) (by omega),
      evenHalf_absStepMatrix_apply layers lam v (r.val + 1) (by omega) (by omega)]
    have h2r : 2 * (r.val + 1) < 2 ^ (lam + 1) - 1 := by rw [Nat.pow_succ]; omega
    split_ifs with hs ha hsp
    · rw [hu0_prefix _ (by dsimp only; omega), hu0_prefix _ (by dsimp only; omega)]
    · rw [hu0_prefix _ (by dsimp only; omega), hu0_prefix _ (by dsimp only; omega),
        hu0_prefix _ (by dsimp only; omega)]
    · rw [hu0_prefix _ (by dsimp only; omega), hu0_prefix _ (by dsimp only; omega)]
    · rw [hu0_prefix _ (by dsimp only; omega), hu0_prefix _ (by dsimp only; omega)]
  have ho_pref : prefixOf (2 ^ lam) (by omega) (oddHalf (u0 ᵥ* absStepMatrix layers lam)) =
      prefixOf (2 ^ lam) (by omega) (nodeLayerVec layers m lam (beta + 2 ^ (m - lam - 1)) u) := by
    rw [← hodd]
    ext r
    rw [prefixOf_apply, prefixOf_apply]
    have hr_lt : r.val < 2 ^ lam - 1 := r.isLt
    have hr_sub : (⟨r.val, by omega⟩ : Fin (2 ^ lam)) = ⟨(r.val + 1) - 1, by omega⟩ := rfl
    rw [hr_sub, oddHalf_absStepMatrix_apply layers lam u0 (r.val + 1) (by omega) (by omega),
      oddHalf_absStepMatrix_apply layers lam v (r.val + 1) (by omega) (by omega)]
    have h2r : 2 * (r.val + 1) < 2 ^ (lam + 1) - 1 := by rw [Nat.pow_succ]; omega
    split_ifs with hs ha
    · rw [hu0_prefix _ (by dsimp only; omega)]
    · rw [hu0_prefix _ (by dsimp only; omega), hu0_prefix _ (by dsimp only; omega)]
    · rw [hu0_prefix _ (by dsimp only; omega)]
  have hnot_top : 2 * 2 ^ lam ∉ (layers (lam + 1)).allSet := by
    intro hall
    obtain ⟨_, hlt, _⟩ := (layers (lam + 1)).allSet_bounds_even hall
    rw [Nat.pow_succ] at hlt
    omega
  have hnot_swap_top : 2 * 2 ^ lam ∉ (layers (lam + 1)).swapSet := fun h ↦
    hnot_top ((layers (lam + 1)).mem_allSet.mpr (Or.inl h))
  have hnot_add_top : 2 * 2 ^ lam ∉ (layers (lam + 1)).addSet := fun h ↦
    hnot_top ((layers (lam + 1)).mem_allSet.mpr (Or.inr h))
  have he_last : evenHalf (u0 ᵥ* absStepMatrix layers lam) ⟨2 ^ lam - 1, by omega⟩ = r1' + b := by
    rw [evenHalf_absStepMatrix_apply layers lam u0 (2 ^ lam) Nat.one_le_two_pow le_rfl]
    simp only [hnot_swap_top, hnot_add_top, ↓reduceDIte]
    have hidx1 : (⟨2 * (2 ^ lam - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (lam + 1))) =
        ⟨2 ^ (lam + 1) - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [Nat.pow_succ]; omega)
    rw [hidx1, hu0_last]
    by_cases hsp : 2 * (2 ^ lam - 1) ∈ (layers (lam + 1)).swapSet
    · have hb := (layers (lam + 1)).swap_mem_bounds (2 * (2 ^ lam - 1)) hsp
      have hidx_sw : (⟨2 * (2 ^ lam - 1) - 1, by omega⟩ : Fin (2 ^ (lam + 1))) =
          ⟨2 ^ (lam + 1) - 3, by rw [Nat.pow_succ]; omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.pow_succ]; omega)
      simp only [r1', hsp, ↓reduceDIte, ↓reduceIte]
      rw [hidx_sw, hu0_prefix _ (by dsimp only; omega)]
    · have hidx_ns : (⟨2 * (2 ^ lam - 1), by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (lam + 1))) =
          ⟨2 ^ (lam + 1) - 2, by rw [Nat.pow_succ]; omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.pow_succ]; omega)
      simp only [r1', hsp, ↓reduceDIte, ↓reduceIte]
      rw [hidx_ns, hu0_prefix _ (by dsimp only; omega)]
  have ho_last : oddHalf (u0 ᵥ* absStepMatrix layers lam) ⟨2 ^ lam - 1, by omega⟩ = b := by
    rw [oddHalf_absStepMatrix_apply layers lam u0 (2 ^ lam) Nat.one_le_two_pow le_rfl]
    simp only [hnot_swap_top, hnot_add_top, ↓reduceDIte]
    have hidx1 : (⟨2 * (2 ^ lam - 1) + 1, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (lam + 1))) =
        ⟨2 ^ (lam + 1) - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [Nat.pow_succ]; omega)
    rw [hidx1, hu0_last]
  have hs_e : ∀ t : Fin (2 ^ lam - 2 ^ lam) → ZMod 2,
      spliceOne Nat.one_le_two_pow le_rfl
        (prefixOf (2 ^ lam) (by omega) (nodeLayerVec layers m lam beta u)) (r1' + b) t =
      evenHalf (u0 ᵥ* absStepMatrix layers lam) := by
    intro t
    rw [← he_pref]
    exact spliceOne_last_eq_local Nat.one_le_two_pow _ (r1' + b) t
      (fun j hj ↦ by rw [prefixOf_apply]) he_last
  have hs_o : ∀ t : Fin (2 ^ lam - 2 ^ lam) → ZMod 2,
      spliceOne Nat.one_le_two_pow le_rfl
        (prefixOf (2 ^ lam) (by omega) (nodeLayerVec layers m lam (beta + 2 ^ (m - lam - 1)) u))
        b t =
      oddHalf (u0 ᵥ* absStepMatrix layers lam) := by
    intro t
    rw [← ho_pref]
    exact spliceOne_last_eq_local Nat.one_le_two_pow _ b t
      (fun j hj ↦ by rw [prefixOf_apply]) ho_last
  simp_rw [hu0_eq, hs_e, hs_o]
  rw [hsup_const, hsup_const, hsup_const, absBlockProb_succ, evenHalf_nodeObsY, oddHalf_nodeObsY]

theorem approxBitLLR_two_pow_eq_general {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam beta : ℕ}
    (hlam : lam < m) (hlam_pos : 1 ≤ lam) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1))
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    let r1 : ZMod 2 :=
      if 2 * (2 ^ lam - 1) ∈ (layers (lam + 1)).swapSet then
        nodeLayerVec layers m (lam + 1) beta u
          ⟨2 ^ (lam + 1) - 3, by
            have : 2 ≤ 2 ^ lam :=
              le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hlam_pos)
            rw [Nat.pow_succ]; omega⟩
      else
        nodeLayerVec layers m (lam + 1) beta u
          ⟨2 ^ (lam + 1) - 2, by
            have : 2 ≤ 2 ^ (lam + 1) :=
              le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
            omega⟩
    approxBitLLR layers (lam + 1) W (2 ^ (lam + 1)) Nat.one_le_two_pow le_rfl
        (nodeObsY m (lam + 1) beta y,
         prefixOf (2 ^ (lam + 1)) (by omega) (nodeLayerVec layers m (lam + 1) beta u)) =
      llrCheckNode
        (approxBitLLR layers lam W (2 ^ lam) Nat.one_le_two_pow le_rfl
          (nodeObsY m lam beta y,
           prefixOf (2 ^ lam) (by omega) (nodeLayerVec layers m lam beta u)))
        (approxBitLLR layers lam W (2 ^ lam) Nat.one_le_two_pow le_rfl
          (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
           prefixOf (2 ^ lam) (by omega)
             (nodeLayerVec layers m lam (beta + 2 ^ (m - lam - 1)) u)))
        r1 := by
  intro r1
  have hpos := approxBitSubchannel_pos layers lam hW (2 ^ lam) Nat.one_le_two_pow le_rfl
  rw [approxBitLLR_def, approxBitLLR_def, approxBitLLR_def,
    llrCheckNode_log_div (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _) r1,
    approxBitSubchannel_two_pow_eq_general layers hlam hlam_pos hb1 hb2 W y u 0,
    approxBitSubchannel_two_pow_eq_general layers hlam hlam_pos hb1 hb2 W y u 1]
  have h0eq0 : (0 : ZMod 2) + 0 = 0 := by decide
  have h0eq1 : (0 : ZMod 2) + 1 = 1 := by decide
  have h1eq0 : (1 : ZMod 2) + 0 = 1 := by decide
  have h1eq1 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one r1 with hr | hr
  · change Real.log (_ * _ / (_ * _)) = Real.log ((if r1 = 0 then _ else _) * _ /
      ((if r1 = 0 then _ else _) * _))
    rw [ite_eq_left_of_eq_true _ _ (eq_true hr),
      ite_eq_left_of_eq_true _ _ (eq_true hr),
      show (if 2 * (2 ^ lam - 1) ∈ (layers (lam + 1)).swapSet then _ else _) = r1 from rfl,
      hr, h0eq0, h0eq1]
  · change Real.log (_ * _ / (_ * _)) = Real.log ((if r1 = 0 then _ else _) * _ /
      ((if r1 = 0 then _ else _) * _))
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h1ne0 (hr.symm.trans h))),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h1ne0 (hr.symm.trans h))),
      show (if 2 * (2 ^ lam - 1) ∈ (layers (lam + 1)).swapSet then _ else _) = r1 from rfl,
      hr, h1eq0, h1eq1]

/-! ### Prefix alignment and LeftBranch LLR specification (Algorithm 3) -/

theorem prefixOf_nodeLayerVec_coord {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam beta t k : ℕ} (ht : t ≤ 2 ^ lam + 1) (hk1 : 1 ≤ k) (hk2 : k < t)
    (hlam : lam ≤ m) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam)) (u : Fin (2 ^ m) → ZMod 2) :
    prefixOf t ht (nodeLayerVec layers m lam beta u) ⟨k - 1, by omega⟩ =
      layerVec layers m (m - lam) k u ⟨beta - 1, by omega⟩ := by
  rw [prefixOf_apply]
  have hco : (⟨(⟨k - 1, by omega⟩ : Fin (t - 1)).val, by omega⟩ : Fin (2 ^ lam)) =
      ⟨k - 1, by omega⟩ := rfl
  rw [hco]
  exact nodeLayerVec_coord hlam hk1 (by omega) hb1 hb2 u

theorem prefixOf_eq_appendBit_prefixOf {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (v : Fin n → ZMod 2) :
    prefixOf (k + 1) (by omega) v =
      appendBit (prefixOf k (by omega) v) (v ⟨k - 1, by omega⟩) ∘
        finCongr (by omega : (k + 1) - 1 = (k - 1) + 1) := by
  ext j
  simp only [prefixOf_apply, Function.comp_apply, finCongr_apply]
  by_cases hj : j.val < k - 1
  · rw [appendBit_lt _ _ _ hj, prefixOf_apply]
    rfl
  · have hjeq : (Fin.cast (by omega : (k + 1) - 1 = (k - 1) + 1) j) =
        ⟨k - 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
    rw [hjeq, appendBit_last]
    exact congrArg v (Fin.ext (by simp; omega))

private theorem layer_branch_cases_local {lam : ℕ} (L : ABSLayerSpec (lam + 1)) (i : ℕ) :
    (2 * (i - 1) ∈ L.allSet ∧ 2 * i ∉ L.allSet) ∨
    (2 * (i - 1) ∉ L.allSet ∧ 2 * i ∈ L.allSet ∧ 2 * i + 1 ≤ 2 ^ (lam + 1)) ∨
    (2 * (i - 1) ∉ L.allSet ∧ 2 * i ∉ L.allSet) := by
  by_cases hprev : 2 * (i - 1) ∈ L.allSet
  · exact Or.inl ⟨hprev, not_two_mul_mem_of_two_mul_pred_mem L hprev⟩
  · by_cases hcurr : 2 * i ∈ L.allSet
    · exact Or.inr (Or.inl ⟨hprev, hcurr, (two_mul_add_one_lt_of_mem_allSet L hcurr).le⟩)
    · exact Or.inr (Or.inr ⟨hprev, hcurr⟩)

/-- Specification of Algorithm 3 (`calcLLRsLeftBranch`):
for $2(i - 1) \notin \mathcal{I}^{(\lambda+1)}$ and $1 \le \beta \le 2^{m-\lambda-1}$, computes
$\LeftLLR[\lambda+1, \beta]$, $\RightLLR[\lambda+1, \beta][0..1]$ (when $(\lambda+1, 2i-1)$ is
not right-separated), and $\Mem[\lambda, \beta][b, 0..1]$ (when $2i \in \mathcal{I}^{(\lambda+1)}$),
agreeing with the recursive Lemma 1 + Lemma 2 identities while preserving all other coordinates. -/
theorem calcLLRsLeftBranch_spec {Y : Type*} {m lam i : ℕ} (spec : ABSCodeSpec m)
    (hlam : lam < m) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ lam)
    (hcut : 2 * (i - 1) ∉ (spec.layer (lam + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (st : SCState)
    (hleft : ∀ beta, 1 ≤ beta → beta ≤ 2 ^ (m - lam) →
      st.leftLLR lam beta =
        approxBitLLR spec.layer lam W i hi1 hi2
          (nodeObsY m lam beta y,
           prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)))
    (hright : ¬ IsRightSeparated spec.layer m lam i →
      ∀ (hil : i < 2 ^ lam) (beta : ℕ), 1 ≤ beta → beta ≤ 2 ^ (m - lam) → ∀ b : ZMod 2,
        st.rightLLR lam beta b =
          dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil)
            (nodeObsY m lam beta y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) b)
    (hbnd : NodeBoundaryInv spec.layer m W y u lam i st)
    (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1)) :
    let st' := calcLLRsLeftBranch spec.layer m lam i st beta
    have hi2' : 2 * i - 1 ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
    st'.leftLLR (lam + 1) beta =
      approxBitLLR spec.layer (lam + 1) W (2 * i - 1) (by omega) hi2'
        (nodeObsY m (lam + 1) beta y,
         prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) ∧
    (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
      ∀ (hil : 2 * i - 1 < 2 ^ (lam + 1)) (b : ZMod 2),
        st'.rightLLR (lam + 1) beta b =
          dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i - 1) (by omega) hil)
            (nodeObsY m (lam + 1) beta y,
             prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b) ∧
    (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
      2 * i ∈ (spec.layer (lam + 1)).allSet →
      ∀ (hil_lam : i < 2 ^ lam) (b c : ZMod 2),
        let V := approxDBISubchannel spec.layer lam W i hi1 hil_lam
        let p := stepObsPair spec.layer (by omega : i - 1 ≤ 2 ^ lam) (nodeObsY m (lam + 1) beta y)
          (prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))
        st'.mem lam beta b c =
          if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
            dbiRightLLR (dbiSwpB V) (p.1, p.2, b) c
          else
            dbiRightLLR (dbiAddB V) (p.1, p.2, b) c) := by
  intro st'
  have hi2' : 2 * i - 1 ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
  have hpow_m : 2 ^ (m - (lam + 1)) = 2 ^ (m - lam - 1) := by
    rw [show m - (lam + 1) = m - lam - 1 by omega]
  have hbeta' : beta ≤ 2 ^ (m - (lam + 1)) := by rw [hpow_m]; exact hb2
  have hpow2 : 2 ^ (m - lam - 1) + 2 ^ (m - lam - 1) = 2 ^ (m - lam) := by
    have hs : m - lam = (m - lam - 1) + 1 := by omega
    calc 2 ^ (m - lam - 1) + 2 ^ (m - lam - 1)
        = 2 * 2 ^ (m - lam - 1) := by ring
      _ = 2 ^ ((m - lam - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = 2 ^ (m - lam) := by rw [← hs]
  have hbeta1_le : beta ≤ 2 ^ (m - lam) := by omega
  have hbeta'_1 : 1 ≤ beta + 2 ^ (m - lam - 1) := by omega
  have hbeta'_le : beta + 2 ^ (m - lam - 1) ≤ 2 ^ (m - lam) := by omega
  have hobs := stepObsPair_nodeObs spec.layer hlam hi1 hi2 hcut hb1 hb2 y u
  have hLL : st.leftLLR lam beta =
      approxBitLLR spec.layer lam W i hi1 hi2
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) :=
    hleft beta hb1 hbeta1_le
  have hLR : st.leftLLR lam (beta + 2 ^ (m - lam - 1)) =
      approxBitLLR spec.layer lam W i hi1 hi2
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) :=
    hleft _ hbeta'_1 hbeta'_le
  let lVal : ℝ :=
    if 1 < i ∧ ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 2) then
      st.rightLLR (lam + 1) beta (st.res (lam + 1) beta)
    else
      llrMinSum (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1)))
  let stMid : SCState := { st with leftLLR := set2D st.leftLLR (lam + 1) beta lVal }
  have hstMid_eq :
      let lV :=
        if 1 < i ∧ ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 2) then
          st.rightLLR (lam + 1) beta (st.res (lam + 1) beta)
        else
          llrMinSum (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1)))
      ({ st with leftLLR := set2D st.leftLLR (lam + 1) beta lV } : SCState) = stMid := rfl
  have hlVal_eq :
      lVal =
      approxBitLLR spec.layer (lam + 1) W (2 * i - 1) (by omega) hi2'
        (nodeObsY m (lam + 1) beta y,
         prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) := by
    dsimp only [lVal]
    by_cases hcond : 1 < i ∧ ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 2)
    · rcases hcond with ⟨hi_gt1, hnot_rs⟩
      have hnot_rs' : ¬ IsRightSeparated spec.layer m (lam + 1) (2 * (i - 1)) := by
        rwa [show 2 * (i - 1) = 2 * i - 2 by omega]
      have h2i2_lt : 2 * (i - 1) < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
      rw [NodeBoundaryInv_def] at hbnd
      obtain ⟨_, h2, _⟩ := hbnd hlam hi_gt1 hi2 hpow_m
      obtain ⟨hres, hright_prev⟩ := h2 hcut hnot_rs' beta hb1 hb2
      have hprev_eq : (if 1 < i ∧ ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 2) then
            st.rightLLR (lam + 1) beta (st.res (lam + 1) beta)
          else llrMinSum (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1)))) =
          st.rightLLR (lam + 1) beta (st.res (lam + 1) beta) :=
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hi_gt1, hnot_rs⟩)
      rw [hprev_eq, hres, hright_prev h2i2_lt]
      have hprev_succ := approxBitLLR_succ_eq_dbiRightLLR spec.layer (lam + 1) W (2 * (i - 1))
        (by omega) h2i2_lt (nodeObsY m (lam + 1) beta y)
        (nodeLayerVec spec.layer m (lam + 1) beta u)
      have hcoord : nodeLayerVec spec.layer m (lam + 1) beta u ⟨2 * (i - 1) - 1, by omega⟩ =
          layerVec spec.layer m (m - (lam + 1)) (2 * i - 2) u
            ⟨beta - 1, hpow_m ▸ (by omega : beta - 1 < 2 ^ (m - lam - 1))⟩ := by
        have hk_sub : (⟨2 * (i - 1) - 1, by omega⟩ : Fin (2 ^ (lam + 1))) =
            ⟨(2 * i - 2) - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hk_sub]
        exact nodeLayerVec_coord (by omega) (by omega) (by omega) hb1 hbeta' u
      rw [← hcoord]
      have hidx_eq : 2 * (i - 1) + 1 = 2 * i - 1 := by omega
      have hcongr_llr :
          approxBitLLR spec.layer (lam + 1) W (2 * (i - 1) + 1) (by omega) (by omega)
            (nodeObsY m (lam + 1) beta y,
             prefixOf (2 * (i - 1) + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) =
          approxBitLLR spec.layer (lam + 1) W (2 * i - 1) (by omega) hi2'
            (nodeObsY m (lam + 1) beta y,
             prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) := by
        have h1 : ∀ {a b : ℕ} (_hab : a = b)
            (ha1 : 1 ≤ a) (ha2 : a ≤ 2 ^ (lam + 1)) (hb1' : 1 ≤ b) (hb2' : b ≤ 2 ^ (lam + 1)),
              approxBitLLR spec.layer (lam + 1) W a ha1 ha2
                (nodeObsY m (lam + 1) beta y,
                 prefixOf a (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) =
              approxBitLLR spec.layer (lam + 1) W b hb1' hb2'
                (nodeObsY m (lam + 1) beta y,
                 prefixOf b (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) := by
          intro a b hab; subst hab; intro _ _ _ _; rfl
        exact h1 hidx_eq _ _ _ _
      rw [← hcongr_llr, hprev_succ]
    · have hprev_eq : (if 1 < i ∧ ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 2) then
            st.rightLLR (lam + 1) beta (st.res (lam + 1) beta)
          else llrMinSum (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1)))) =
          llrMinSum (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1))) :=
        ite_eq_right_of_eq_false _ _ (eq_false hcond)
      rw [hprev_eq, hLL, hLR]
      by_cases hil : i < 2 ^ lam
      · have hi2_lt : 2 * i - 1 < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
        have hcongr_s :
            approxBitLLR spec.layer (lam + 1) W (2 * i - 1) (by omega) hi2'
              (nodeObsY m (lam + 1) beta y,
               prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) =
            dbiLeftLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i - 1) (by omega) hi2_lt)
              (nodeObsY m (lam + 1) beta y,
               prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) :=
          approxBitLLR_eq_dbiLeftLLR spec.layer (lam + 1) W (2 * i - 1) (by omega) hi2_lt _
        have hL_p1 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil
          (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        have hL_p2 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil
          (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
           prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
        rw [hcongr_s, hL_p1, hL_p2]
        rcases layer_branch_cases_local (spec.layer (lam + 1)) i with
            ⟨hmem_prev, _⟩ | ⟨_, hmem_curr, _⟩ | ⟨_, hnot_curr⟩
        · exact False.elim (hcut hmem_prev)
        · rcases (spec.layer (lam + 1)).mem_allSet.mp hmem_curr with hs | ha
          · have hdbi := (dbiLLR_two_mul_sub_one_of_swap spec.layer hi1 hil hs hW
              (nodeObsY m (lam + 1) beta y)
              (prefixOf (2 * i - 1) (by omega)
                (nodeLayerVec spec.layer m (lam + 1) beta u)) 0).1
            rw [hobs] at hdbi
            exact hdbi.symm
          · have hdbi := (dbiLLR_two_mul_sub_one_of_add spec.layer hi1 hil ha hW
              (nodeObsY m (lam + 1) beta y)
              (prefixOf (2 * i - 1) (by omega)
                (nodeLayerVec spec.layer m (lam + 1) beta u)) 0).1
            rw [hobs] at hdbi
            exact hdbi.symm
        · have hdbi := (dbiLLR_two_mul_sub_one_of_ori spec.layer hi1 hil hcut hnot_curr hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) 0).1
          rw [hobs] at hdbi
          exact hdbi.symm
      · have hi_eq : i = 2 ^ lam := by omega
        subst hi_eq
        rcases Nat.eq_zero_or_pos lam with rfl | hlam_pos
        · have heq_y0 : nodeObsY m (0 + 1) beta y 0 = nodeObsY m 0 beta y 0 := by
            simpa [evenHalf_apply] using congrFun (evenHalf_nodeObsY m 0 beta y) 0
          have heq_y1 : nodeObsY m (0 + 1) beta y 1 =
              nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0 := by
            simpa [oddHalf_apply] using congrFun (oddHalf_nodeObsY m 0 beta y) 0
          have hpos_0 := hW 0 (nodeObsY m 0 beta y 0)
          have hpos_1 := hW 1 (nodeObsY m 0 beta y 0)
          have hpos_2 := hW 0 (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0)
          have hpos_3 := hW 1 (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0)
          have hL0 :
              approxBitLLR spec.layer 0 W (2 ^ 0) hi1 hi2
                (nodeObsY m 0 beta y,
                 prefixOf (2 ^ 0) (by omega) (nodeLayerVec spec.layer m 0 beta u)) =
              Real.log (W 0 (nodeObsY m 0 beta y 0) / W 1 (nodeObsY m 0 beta y 0)) :=
            approxBitLLR_zero spec.layer W _ _
          have hL1 :
              approxBitLLR spec.layer 0 W (2 ^ 0) hi1 hi2
                (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y,
                 prefixOf (2 ^ 0) (by omega)
                   (nodeLayerVec spec.layer m 0 (beta + 2 ^ (m - 0 - 1)) u)) =
              Real.log (W 0 (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0) /
                W 1 (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0)) :=
            approxBitLLR_zero spec.layer W _ _
          have hV1 : ∀ a : ZMod 2,
              approxBitSubchannel spec.layer 1 W 1 le_rfl (by decide) a
                (nodeObsY m 1 beta y,
                 prefixOf (2 * 2 ^ 0 - 1) (by omega) (nodeLayerVec spec.layer m 1 beta u)) =
              max (W (a + 0) (nodeObsY m 1 beta y 0) * W 0 (nodeObsY m 1 beta y 1))
                  (W (a + 1) (nodeObsY m 1 beta y 0) * W 1 (nodeObsY m 1 beta y 1)) := by
            intro a
            rw [approxBitSubchannel_eq_max_approxDBISubchannel spec.layer 1 W 1 le_rfl
                (by decide) a _,
              approxDBISubchannel_one, approxDBISubchannel_one]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          change llrMinSum _ _ = approxBitLLR spec.layer 1 W 1 le_rfl (by decide) _
          rw [hL0, hL1, approxBitLLR_def, hV1 0, hV1 1, heq_y0, heq_y1,
            llrMinSum_log_div hpos_0 hpos_1 hpos_2 hpos_3]
          simp only [zero_add, add_zero, h11]
        · have hlast := approxBitLLR_two_pow_sub_one_eq spec.layer hlam_pos hcut hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * 2 ^ lam - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u) ∘
              finCongr (by rw [Nat.pow_succ]; omega))
          have hstep_congr :
              (prefixOf (2 * 2 ^ lam - 1) (by omega)
                (nodeLayerVec spec.layer m (lam + 1) beta u) ∘
                  finCongr (by rw [Nat.pow_succ]; omega :
                    2 ^ (lam + 1) - 1 - 1 = 2 * 2 ^ lam - 1 - 1)) ∘
                finCongr (by rw [Nat.pow_succ]; omega :
                  2 * (2 ^ lam - 1) = 2 ^ (lam + 1) - 1 - 1) =
              prefixOf (2 * 2 ^ lam - 1) (by omega)
                (nodeLayerVec spec.layer m (lam + 1) beta u) ∘
                  finCongr (by omega : 2 * (2 ^ lam - 1) = 2 * 2 ^ lam - 2) := by
            ext j; rfl
          rw [stepObsPair_def, ← hstep_congr] at hobs
          have hcongr_s :
              approxBitLLR spec.layer (lam + 1) W (2 * 2 ^ lam - 1) (by omega) hi2'
                (nodeObsY m (lam + 1) beta y,
                 prefixOf (2 * 2 ^ lam - 1) (by omega)
                   (nodeLayerVec spec.layer m (lam + 1) beta u)) =
              approxBitLLR spec.layer (lam + 1) W (2 ^ (lam + 1) - 1)
                (by have : 1 < 2 ^ (lam + 1) := Nat.one_lt_pow (by omega) (by omega); omega)
                (Nat.sub_le _ _)
                (nodeObsY m (lam + 1) beta y,
                 prefixOf (2 * 2 ^ lam - 1) (by omega)
                     (nodeLayerVec spec.layer m (lam + 1) beta u) ∘
                   finCongr (by rw [Nat.pow_succ]; omega)) := by
            have hpow_s : 2 * 2 ^ lam - 1 = 2 ^ (lam + 1) - 1 := by rw [Nat.pow_succ]; omega
            have h1 : ∀ {a b : ℕ} (hab : a = b)
                (ha1 : 1 ≤ a) (ha2 : a ≤ 2 ^ (lam + 1)) (hb1' : 1 ≤ b) (hb2' : b ≤ 2 ^ (lam + 1)),
                  approxBitLLR spec.layer (lam + 1) W a ha1 ha2
                    (nodeObsY m (lam + 1) beta y,
                     prefixOf a (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) =
                  approxBitLLR spec.layer (lam + 1) W b hb1' hb2'
                    (nodeObsY m (lam + 1) beta y,
                     prefixOf a (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u) ∘
                       finCongr (by rw [hab])) := by
              intro a b hab; subst hab; intro _ _ _ _; rfl
            exact h1 hpow_s _ _ _ _
          rw [hcongr_s, hlast]
          dsimp only at hlast
          have hobs_p1 := Prod.ext_iff.mp hobs
          dsimp only at hobs_p1
          rw [← hobs_p1.1, ← hobs_p1.2]
  refine ⟨?_, ?_, ?_⟩
  · change (calcLLRsLeftBranch spec.layer m lam i st beta).leftLLR (lam + 1) beta = _
    rw [calcLLRsLeftBranch_def]
    dsimp only
    by_cases hrs : ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrs), hstMid_eq]
      have hb0 := (calcLLRsLeftBranchBit_preserves (layers := spec.layer) (m := m)
        (lam := lam) (i := i) (beta := beta) 0 stMid).2.2.1 (lam + 1) beta
      have hb1' := (calcLLRsLeftBranchBit_preserves (layers := spec.layer) (m := m)
        (lam := lam) (i := i) (beta := beta) 1
        (calcLLRsLeftBranchBit spec.layer m lam i beta 0 stMid)).2.2.1 (lam + 1) beta
      rw [hb1', hb0]
      dsimp only [stMid]
      simp only [set2D_apply, and_self, ↓reduceIte]
      exact hlVal_eq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs), hstMid_eq]
      dsimp only [stMid]
      simp only [set2D_apply, and_self, ↓reduceIte]
      exact hlVal_eq
  · intro hnot_rs hil b
    have hbit_eq : ∀ (s : SCState),
        (∀ k, s.leftLLR lam k = st.leftLLR lam k) →
        (∀ k c, s.rightLLR lam k c = st.rightLLR lam k c) →
        ∀ b₀ : ZMod 2,
          (calcLLRsLeftBranchBit spec.layer m lam i beta b₀ s).rightLLR (lam + 1) beta b₀ =
            dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i - 1) (by omega) hil)
              (nodeObsY m (lam + 1) beta y,
               prefixOf (2 * i - 1) (by omega)
                 (nodeLayerVec spec.layer m (lam + 1) beta u)) b₀ := by
      intro s hsL hsR b₀
      rw [calcLLRsLeftBranchBit_def]
      dsimp only
      have hstL_1 : s.leftLLR lam beta = st.leftLLR lam beta := hsL beta
      have hstL_2 : s.leftLLR lam (beta + 2 ^ (m - lam - 1)) =
          st.leftLLR lam (beta + 2 ^ (m - lam - 1)) := hsL _
      have hstR_1 : ∀ c, s.rightLLR lam beta c = st.rightLLR lam beta c := fun c ↦ hsR beta c
      have hstR_2 : ∀ c, s.rightLLR lam (beta + 2 ^ (m - lam - 1)) c =
          st.rightLLR lam (beta + 2 ^ (m - lam - 1)) c := fun c ↦ hsR _ c
      by_cases ha2i : 2 * i ∉ (spec.layer (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha2i)]
        dsimp only
        rw [set3D_apply]
        simp only [and_self, ↓reduceIte, hstL_1, hstL_2, hLL, hLR]
        by_cases hil_lam : i < 2 ^ lam
        · have hL1 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil_lam
            (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
          have hL2 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil_lam
            (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
             prefixOf i (by omega)
               (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
          rw [hL1, hL2]
          have hdbi := (dbiLLR_two_mul_sub_one_of_ori spec.layer hi1 hil_lam hcut ha2i hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b₀).2
          rw [hobs] at hdbi
          exact hdbi.symm
        · have hi_eq : i = 2 ^ lam := by omega
          subst hi_eq
          have hlastR := dbiRightLLR_two_pow_sub_one_eq spec.layer hcut hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * 2 ^ lam - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))
            b₀
          rw [stepObsPair_def] at hobs
          have hobs_p := Prod.ext_iff.mp hobs
          dsimp only at hobs_p
          dsimp only at hlastR
          have hpref_sub :
              prefixOf (2 * 2 ^ lam - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u) ∘
                finCongr (by omega : 2 * (2 ^ lam - 1) = 2 * 2 ^ lam - 2) =
              prefixOf (2 * 2 ^ lam - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u) ∘
                finCongr (by omega : 2 * (2 ^ lam - 1) = 2 * 2 ^ lam - 1 - 1) := by
            ext j; rfl
          rw [hpref_sub, hobs_p.1, hobs_p.2] at hlastR
          exact hlastR.symm
      · have hall2i : 2 * i ∈ (spec.layer (lam + 1)).allSet := not_not.mp ha2i
        have hil_lam : i < 2 ^ lam := by
          obtain ⟨_, hlt, _⟩ := (spec.layer (lam + 1)).allSet_bounds_even hall2i
          rw [Nat.pow_succ] at hlt
          omega
        have hnot_rs_lam : ¬ IsRightSeparated spec.layer m lam i := by
          intro hrs_lam
          exact (isRightSeparated_of_lt spec.layer hlam i).mp hrs_lam |>.1 hall2i
        have hRL1 := hright hnot_rs_lam hil_lam beta hb1 hbeta1_le
        have hRL2 := hright hnot_rs_lam hil_lam (beta + 2 ^ (m - lam - 1)) hbeta'_1 hbeta'_le
        have hL1 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil_lam
          (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        have hL2 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil_lam
          (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
           prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
        have hposV := approxDBISubchannel_pos spec.layer lam hW i hi1 hil_lam
        rw [ite_eq_right_of_eq_false _ _ (eq_false ha2i)]
        have horL := llr_dbiOriB hposV
          (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
          (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
           prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) b₀
        have horR0 := rightLLR_dbiOriB hposV
          (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
          (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
           prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
          b₀ 0
        have horR1 := rightLLR_dbiOriB hposV
          (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
          (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
           prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
          b₀ 1
        rw [add_zero] at horR0
        by_cases hs : 2 * i ∈ (spec.layer (lam + 1)).swapSet
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
          dsimp only
          rw [set3D_apply]
          simp only [and_self, ↓reduceIte, hstL_1, hstL_2, hstR_1, hstR_2,
            hLL, hLR, hRL1, hRL2, hL1, hL2]
          have hdbi := (dbiLLR_two_mul_sub_one_of_swap spec.layer hi1 hil_lam hs hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b₀).2
          have hsw0 := rightLLR_dbiSwpB_zero hposV
            (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
            (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
            b₀
          have hsw1 := rightLLR_dbiSwpB_one hposV
            (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
            (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
            b₀
          rw [hobs] at hdbi
          dsimp only at hdbi
          rw [hdbi, hsw0, hsw1, horL, horR0, horR1]
        · have ha : 2 * i ∈ (spec.layer (lam + 1)).addSet := by
            rcases (spec.layer (lam + 1)).mem_allSet.mp hall2i with hs' | ha'
            · exact False.elim (hs hs')
            · exact ha'
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
          dsimp only
          rw [set3D_apply]
          simp only [and_self, ↓reduceIte, hstL_1, hstL_2, hstR_1, hstR_2,
            hLL, hLR, hRL1, hRL2, hL1, hL2]
          have hdbi := (dbiLLR_two_mul_sub_one_of_add spec.layer hi1 hil_lam ha hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b₀).2
          have had0 := rightLLR_dbiAddB_zero hposV
            (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
            (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
            b₀
          have had1 := rightLLR_dbiAddB_one hposV
            (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
            (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
            b₀
          rw [hobs] at hdbi
          dsimp only at hdbi
          rw [hdbi, had0, had1, horL, horR0, horR1]
    have hmidL : ∀ k, stMid.leftLLR lam k = st.leftLLR lam k := fun k ↦ by
      dsimp only [stMid]; exact set2D_ne st.leftLLR _ (Or.inl (by omega))
    have hmidR : ∀ k c, stMid.rightLLR lam k c = st.rightLLR lam k c := fun _ _ ↦ rfl
    change (calcLLRsLeftBranch spec.layer m lam i st beta).rightLLR (lam + 1) beta b = _
    rw [calcLLRsLeftBranch_def]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hnot_rs), hstMid_eq]
    have hp0 := calcLLRsLeftBranchBit_preserves (layers := spec.layer) (m := m) (lam := lam)
      (i := i) (beta := beta) 0 stMid
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · have hkeep := (calcLLRsLeftBranchBit_preserves (layers := spec.layer) (m := m) (lam := lam)
        (i := i) (beta := beta) 1 (calcLLRsLeftBranchBit spec.layer m lam i beta 0 stMid)).2.2.2.1
          (lam + 1) beta 0 (Or.inr (Or.inr (by decide)))
      rw [hkeep]
      exact hbit_eq stMid hmidL hmidR 0
    · exact hbit_eq (calcLLRsLeftBranchBit spec.layer m lam i beta 0 stMid)
        (fun k ↦ (hp0.2.2.1 lam k).trans (hmidL k))
        (fun k c ↦ (hp0.2.2.2.1 lam k c (Or.inl (by omega))).trans (hmidR k c)) 1
  · intro hnot_rs hall2i hil_lam b c
    have hnot_rs_lam : ¬ IsRightSeparated spec.layer m lam i := by
      intro hrs_lam
      exact (isRightSeparated_of_lt spec.layer hlam i).mp hrs_lam |>.1 hall2i
    have hRL1 := hright hnot_rs_lam hil_lam beta hb1 hbeta1_le
    have hRL2 := hright hnot_rs_lam hil_lam (beta + 2 ^ (m - lam - 1)) hbeta'_1 hbeta'_le
    have hL1 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil_lam
      (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
    have hL2 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil_lam
      (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
       prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
    have hposV := approxDBISubchannel_pos spec.layer lam hW i hi1 hil_lam
    have hbit_mem : ∀ (s : SCState),
        (∀ k, s.leftLLR lam k = st.leftLLR lam k) →
        (∀ k d, s.rightLLR lam k d = st.rightLLR lam k d) →
        ∀ b₀ : ZMod 2,
          (calcLLRsLeftBranchBit spec.layer m lam i beta b₀ s).mem lam beta b₀ c =
            if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
              dbiRightLLR (dbiSwpB (approxDBISubchannel spec.layer lam W i hi1 hil_lam))
                ((stepObsPair spec.layer (by omega : i - 1 ≤ 2 ^ lam) (nodeObsY m (lam + 1) beta y)
                  (prefixOf (2 * i - 1) (by rw [Nat.pow_succ]; omega)
                    (nodeLayerVec spec.layer m (lam + 1) beta u))).1,
                 (stepObsPair spec.layer (by omega : i - 1 ≤ 2 ^ lam) (nodeObsY m (lam + 1) beta y)
                  (prefixOf (2 * i - 1) (by rw [Nat.pow_succ]; omega)
                    (nodeLayerVec spec.layer m (lam + 1) beta u))).2, b₀) c
            else
              dbiRightLLR (dbiAddB (approxDBISubchannel spec.layer lam W i hi1 hil_lam))
                ((stepObsPair spec.layer (by omega : i - 1 ≤ 2 ^ lam) (nodeObsY m (lam + 1) beta y)
                  (prefixOf (2 * i - 1) (by rw [Nat.pow_succ]; omega)
                    (nodeLayerVec spec.layer m (lam + 1) beta u))).1,
                 (stepObsPair spec.layer (by omega : i - 1 ≤ 2 ^ lam) (nodeObsY m (lam + 1) beta y)
                  (prefixOf (2 * i - 1) (by rw [Nat.pow_succ]; omega)
                    (nodeLayerVec spec.layer m (lam + 1) beta u))).2, b₀) c := by
      intro s hsL hsR b₀
      rw [calcLLRsLeftBranchBit_def]
      dsimp only
      have hha : ¬ (2 * i ∉ (spec.layer (lam + 1)).allSet) := not_not.mpr hall2i
      rw [ite_eq_right_of_eq_false _ _ (eq_false hha)]
      have hstL_1 : s.leftLLR lam beta = st.leftLLR lam beta := hsL beta
      have hstL_2 : s.leftLLR lam (beta + 2 ^ (m - lam - 1)) =
          st.leftLLR lam (beta + 2 ^ (m - lam - 1)) := hsL _
      have hstR_1 : ∀ d, s.rightLLR lam beta d = st.rightLLR lam beta d := fun d ↦ hsR beta d
      have hstR_2 : ∀ d, s.rightLLR lam (beta + 2 ^ (m - lam - 1)) d =
          st.rightLLR lam (beta + 2 ^ (m - lam - 1)) d := fun d ↦ hsR _ d
      have horL := llr_dbiOriB hposV
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) b₀
      have horR0 := rightLLR_dbiOriB hposV
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
        b₀ 0
      have horR1 := rightLLR_dbiOriB hposV
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
        b₀ 1
      rw [add_zero] at horR0
      have hsw0 := rightLLR_dbiSwpB_zero hposV
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) b₀
      have hsw1 := rightLLR_dbiSwpB_one hposV
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) b₀
      have had0 := rightLLR_dbiAddB_zero hposV
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) b₀
      have had1 := rightLLR_dbiAddB_one hposV
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) b₀
      rw [hobs]
      by_cases hswp : 2 * i ∈ (spec.layer (lam + 1)).swapSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hswp), ite_eq_left_of_eq_true _ _ (eq_true hswp)]
        dsimp only
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [set4D_apply, and_self, ↓reduceIte,
            hstL_1, hstL_2, hstR_1, hstR_2, hLL, hLR, hRL1, hRL2, hL1, hL2]
          have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2.2)),
            hsw0, horL, horR0, horR1]
        · simp only [set4D_apply, and_self, ↓reduceIte,
            hstL_1, hstL_2, hstR_1, hstR_2, hLL, hLR, hRL1, hRL2, hL1, hL2]
          rw [hsw1, horL, horR0, horR1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hswp),
          ite_eq_right_of_eq_false _ _ (eq_false hswp)]
        dsimp only
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [set4D_apply, and_self, ↓reduceIte,
            hstL_1, hstL_2, hstR_1, hstR_2, hLL, hLR, hRL1, hRL2, hL1, hL2]
          have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2.2)),
            had0, horL, horR0, horR1]
        · simp only [set4D_apply, and_self, ↓reduceIte,
            hstL_1, hstL_2, hstR_1, hstR_2, hLL, hLR, hRL1, hRL2, hL1, hL2]
          rw [had1, horL, horR0, horR1]
    have hmidL : ∀ k, stMid.leftLLR lam k = st.leftLLR lam k := fun k ↦ by
      dsimp only [stMid]; exact set2D_ne st.leftLLR _ (Or.inl (by omega))
    have hmidR : ∀ k d, stMid.rightLLR lam k d = st.rightLLR lam k d := fun _ _ ↦ rfl
    change (calcLLRsLeftBranch spec.layer m lam i st beta).mem lam beta b c = _
    rw [calcLLRsLeftBranch_def]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hnot_rs), hstMid_eq]
    have hp0 := calcLLRsLeftBranchBit_preserves (layers := spec.layer) (m := m) (lam := lam)
      (i := i) (beta := beta) 0 stMid
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · have hkeep := (calcLLRsLeftBranchBit_preserves (layers := spec.layer) (m := m) (lam := lam)
        (i := i) (beta := beta) 1 (calcLLRsLeftBranchBit spec.layer m lam i beta 0 stMid)).2.2.2.2
          lam beta 0 c (Or.inr (Or.inr (by decide)))
      rw [hkeep]
      exact hbit_mem stMid hmidL hmidR 0
    · exact hbit_mem (calcLLRsLeftBranchBit spec.layer m lam i beta 0 stMid)
        (fun k ↦ (hp0.2.2.1 lam k).trans (hmidL k))
        (fun k d ↦ (hp0.2.2.2.1 lam k d (Or.inl (by omega))).trans (hmidR k d)) 1

end Papers.arxiv_2601_10808
