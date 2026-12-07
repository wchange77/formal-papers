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

public import Papers.arxiv_2601_10808.SCDecoderBranchSpecs

import Mathlib.Tactic.Ring

/-!
# Clean-State, Boundary, and Fold Helpers for Recursive SC Decoder Soundness

This module collects the loop-invariant, boundary-handoff, and clean-state congruence lemmas used
to prove recursive soundness (`decodeNodeAt_spec`) for the LLR-domain SC decoder of Section 3.4
(Algorithms 2–5) in Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+
Polar Codes"* (`arXiv:2601.10808v2`).

## Main declarations

* `Papers.arxiv_2601_10808.pow_half_add_half`
* `Papers.arxiv_2601_10808.nodeBoundaryInv_of_child`,
  `Papers.arxiv_2601_10808.leftBoundaryInv_succ_from_child`,
  `Papers.arxiv_2601_10808.nodeBoundaryInv_splice_rightLLR_step`
* `Papers.arxiv_2601_10808.foldl_range'_fresh_spec`,
  `Papers.arxiv_2601_10808.foldl_range'_copy_lam_res`,
  `Papers.arxiv_2601_10808.foldl_range'_ori_post`,
  `Papers.arxiv_2601_10808.foldl_range'_abs_last_post`
* `Papers.arxiv_2601_10808.calcLLRsLeftBranch_clean_eq`,
  `Papers.arxiv_2601_10808.calcLLRsMiddleBranch_clean_eq`,
  `Papers.arxiv_2601_10808.calcLLRsRightBranch_clean_eq`

## Source correspondence

* Section 3.4, Algorithm 2: array copy, combination, and
  leftmost-boundary handoff lemmas for `decodeNodeAt`.
* Section 3.4, Algorithms 3–5 (`\label{alg:calc-llrs-left}`--`\label{alg:calc-llrs-right}`):
  clean-state invariance lemmas across `List.range'` LLR updates (see `SCDecoder.lean` and
  `Papers/arxiv_2601_10808/README.md`, `## Formalization Notes`, for the repaired Algorithms 3–4).
-/

public section

namespace Papers.arxiv_2601_10808

/-- Power-of-two halving identity $2^{a - 1} + 2^{a - 1} = 2^a$ for $a \ge 1$. -/
theorem pow_half_add_half (a : ℕ) (ha : 1 ≤ a) :
    2 ^ (a - 1) + 2 ^ (a - 1) = 2 ^ a := by
  have hs : a = (a - 1) + 1 := by omega
  calc 2 ^ (a - 1) + 2 ^ (a - 1)
      = 2 * 2 ^ (a - 1) := by ring
    _ = 2 ^ ((a - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ a := by rw [← hs]

/-- Construct `NodeBoundaryInv` at `(lam, i + 1)` from the helper array `hlp lam` and the
rightmost child's output bits and `rightLLR` at layer `lam + 1`. -/
theorem nodeBoundaryInv_of_child {Y : Type*}
    {layers : (lam : ℕ) → ABSLayerSpec lam} {m lam i : ℕ} (hi1 : 1 ≤ i)
    {W : ZMod 2 → Y → ℝ} {y : Fin (2 ^ m) → Y} {u : Fin (2 ^ m) → ZMod 2}
    {st : SCState}
    (hhlp : 2 * i ∈ (layers (lam + 1)).allSet →
      ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1)),
        st.hlp lam beta =
          if 2 * i ∈ (layers (lam + 1)).swapSet then
            layerVec layers m (m - (lam + 1)) (2 * i) u
              ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩
          else
            layerVec layers m (m - (lam + 1)) (2 * i + 1) u
              ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩)
    (hchild_not_all : 2 * i ∉ (layers (lam + 1)).allSet →
      ¬ IsRightSeparated layers m (lam + 1) (2 * i) →
      ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1)),
        st.res (lam + 1) beta =
          layerVec layers m (m - (lam + 1)) (2 * i) u
            ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩ ∧
        ∀ (h2i : 2 * i < 2 ^ (lam + 1)) (b : ZMod 2),
          st.rightLLR (lam + 1) beta b =
            dbiRightLLR (approxDBISubchannel layers (lam + 1) W (2 * i) (by omega) h2i)
              (nodeObsY m (lam + 1) beta y,
               prefixOf (2 * i) (by omega) (nodeLayerVec layers m (lam + 1) beta u)) b)
    (hchild_all : 2 * i ∈ (layers (lam + 1)).allSet →
      ¬ IsRightSeparated layers m (lam + 1) (2 * i + 1) →
      ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1)),
        st.res (lam + 1) beta =
          layerVec layers m (m - (lam + 1)) (2 * i + 1) u
            ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩ ∧
        ∀ (h2i1 : 2 * i + 1 < 2 ^ (lam + 1)) (b : ZMod 2),
          st.rightLLR (lam + 1) beta b =
            dbiRightLLR (approxDBISubchannel layers (lam + 1) W (2 * i + 1) (by omega) h2i1)
              (nodeObsY m (lam + 1) beta y,
               prefixOf (2 * i + 1) (by omega)
                 (nodeLayerVec layers m (lam + 1) beta u)) b) :
    NodeBoundaryInv layers m W y u lam (i + 1) st := by
  rw [NodeBoundaryInv_def]
  intro _ _ _ hpow_eq
  have hi1_sub : 2 * ((i + 1) - 1) = 2 * i := by omega
  have hj1_sub : 2 * (i + 1) - 2 = 2 * i := by omega
  have hj2_sub : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  simp only [hi1_sub, hj1_sub, hj2_sub]
  refine ⟨fun hall beta hb1 hb2 ↦ ?_, fun hnot hrs beta hb1 hb2 ↦ ?_,
    fun hall hrs beta hb1 hb2 ↦ ?_⟩
  · simpa [hpow_eq] using hhlp hall beta hb1 hb2
  · obtain ⟨hr, hright⟩ := hchild_not_all hnot hrs beta hb1 hb2
    exact ⟨by simpa [hpow_eq] using hr, fun h2i b ↦ hright h2i b⟩
  · obtain ⟨hr, hright⟩ := hchild_all hall hrs beta hb1 hb2
    exact ⟨by simpa [hpow_eq] using hr, fun h2i1 b ↦ hright h2i1 b⟩

/-- Lift `LeftBoundaryInv` from the leftmost child of `(lam, i + 1)` together with
`NodeBoundaryInv` at `(lam, i + 1)` to `LeftBoundaryInv` at `(lam, i + 1)`. -/
theorem leftBoundaryInv_succ_from_child {Y : Type*}
    {layers : (lam : ℕ) → ABSLayerSpec lam} {m lam i : ℕ}
    {W : ZMod 2 → Y → ℝ} {y : Fin (2 ^ m) → Y} {u : Fin (2 ^ m) → ZMod 2}
    {st : SCState}
    (hnode : NodeBoundaryInv layers m W y u lam (i + 1) st)
    (hbelow : LeftBoundaryInv layers m W y u (lam + 1)
      (if 2 * i ∈ (layers (lam + 1)).allSet then 2 * i + 2 else 2 * i + 1) st) :
    LeftBoundaryInv layers m W y u lam (i + 1) st := by
  rw [LeftBoundaryInv_def] at hbelow ⊢
  intro t ht
  rcases t with _ | t'
  · rw [Nat.add_zero, leftmostNodeAt_zero]
    exact hnode
  · have hleft_eq : leftmostNodeAt layers lam (i + 1) (t' + 1) =
        leftmostNodeAt layers (lam + 1)
          (if 2 * i ∈ (layers (lam + 1)).allSet then 2 * i + 2 else 2 * i + 1) t' := by
      have hs := leftmostNodeAt_succ_start layers lam (i + 1) t'
      simpa [Nat.add_sub_cancel, show 2 * (i + 1) = 2 * i + 2 by omega,
        show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using hs
    rw [hleft_eq, show lam + (t' + 1) = (lam + 1) + t' by omega]
    exact hbelow t' (by omega)

/-- Sequential `foldl` invariant along `List.range' s n` where the loop invariant `Inv cur s` is
indexed by the current cursor `cur` and the per-coordinate property `P a s` depends only on
updates up to cursor `a`. -/
theorem foldl_range'_fresh_spec {step : SCState → ℕ → SCState}
    (Inv : ℕ → SCState → Prop)
    (hInv : ∀ s b, Inv s b → Inv (s + 1) (step b s))
    (P : ℕ → SCState → Prop)
    (hP_step : ∀ s st, Inv s st → P s (step st s))
    (hP_other : ∀ s st a, a < s → Inv s st → P a st → P a (step st s))
    (s n : ℕ) (st : SCState) (h0 : Inv s st) :
    Inv (s + n) ((List.range' s n).foldl step st) ∧
      ∀ a, s ≤ a → a < s + n → P a ((List.range' s n).foldl step st) := by
  have hP_keep : ∀ k t a (x : SCState), a < t → Inv t x → P a x →
      P a ((List.range' t k).foldl step x) := by
    intro k
    induction k with
    | zero => intro t a x _ _ hxP; exact hxP
    | succ k ihk =>
        intro t a x hat hxInv hxP
        rw [List.range'_succ, List.foldl_cons]
        exact ihk (t + 1) a (step x t) (by omega) (hInv t x hxInv)
          (hP_other t x a (by omega) hxInv hxP)
  induction n generalizing s st with
  | zero =>
      rw [Nat.add_zero]
      refine ⟨h0, fun a hs hlt ↦ False.elim (by omega)⟩
  | succ n ih =>
      rw [List.range'_succ, List.foldl_cons]
      have h1 : Inv (s + 1) (step st s) := hInv s st h0
      have hrec := ih (s + 1) (step st s) h1
      have hadd : s + 1 + n = s + (n + 1) := by omega
      rw [hadd] at hrec
      refine ⟨hrec.1, fun a hs hlt ↦ ?_⟩
      by_cases has : a = s
      · subst has
        exact hP_keep n (a + 1) a (step st a) (Nat.lt_succ_self _) h1 (hP_step a st h0)
      · exact hrec.2 a (by omega) (by omega)

/-- Splice unvisited entries `b ≠ beta` of `st.rightLLR (lam + 1)` into `s` so `NodeBoundaryInv`
holds globally on the spliced state while preserving all coordinates read at `beta`. -/
theorem nodeBoundaryInv_splice_rightLLR_step {Y : Type*}
    {layers : (lam : ℕ) → ABSLayerSpec lam} {m lam i beta : ℕ}
    {W : ZMod 2 → Y → ℝ} {y : Fin (2 ^ m) → Y} {u : Fin (2 ^ m) → ZMod 2}
    {st s : SCState}
    (hnode : NodeBoundaryInv layers m W y u lam i st)
    (hhlp : ∀ b, s.hlp lam b = st.hlp lam b)
    (hres : ∀ b, s.res (lam + 1) b = st.res (lam + 1) b)
    (hright_b : ∀ c, s.rightLLR (lam + 1) beta c = st.rightLLR (lam + 1) beta c) :
    let s_clean : SCState :=
      { s with rightLLR := fun l b c ↦ if l = lam + 1 ∧ b ≠ beta then st.rightLLR l b c
          else s.rightLLR l b c }
    NodeBoundaryInv layers m W y u lam i s_clean ∧
    s_clean.res (lam + 1) beta = s.res (lam + 1) beta ∧
    (∀ k, s_clean.leftLLR lam k = s.leftLLR lam k) ∧
    (∀ k c, s_clean.rightLLR lam k c = s.rightLLR lam k c) ∧
    (∀ c, s_clean.rightLLR (lam + 1) beta c = s.rightLLR (lam + 1) beta c) ∧
    (∀ b c, s_clean.mem lam beta b c = s.mem lam beta b c) := by
  intro s_clean
  refine ⟨nodeBoundaryInv_step_succ hnode hhlp hres fun b c ↦ ?_,
    rfl, fun _ ↦ rfl, fun k c ↦ ?_, fun c ↦ ?_, fun _ _ ↦ rfl⟩
  · dsimp only [s_clean]
    by_cases hbe : b = beta
    · subst hbe; simp [hright_b c]
    · simp [hbe]
  · dsimp only [s_clean]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
  · dsimp only [s_clean]; simp

/-- Clean-state congruence for `calcLLRsLeftBranch`: replacing `rightLLR (lam + 1) b` for `b ≠ beta`
with `st.rightLLR` does not change the outputs written at `(lam + 1, beta)` or `mem lam beta`. -/
theorem calcLLRsLeftBranch_clean_eq {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i beta : ℕ} (s st : SCState) :
    let s_clean : SCState :=
      { s with rightLLR := fun l b c ↦ if l = lam + 1 ∧ b ≠ beta then st.rightLLR l b c
          else s.rightLLR l b c }
    let a := calcLLRsLeftBranch layers m lam i s beta
    let a_c := calcLLRsLeftBranch layers m lam i s_clean beta
    a.leftLLR (lam + 1) beta = a_c.leftLLR (lam + 1) beta ∧
    (∀ c, a.rightLLR (lam + 1) beta c = a_c.rightLLR (lam + 1) beta c) ∧
    (∀ b c, a.mem lam beta b c = a_c.mem lam beta b c) := by
  intro s_clean a a_c
  dsimp only [a, a_c]
  rw [calcLLRsLeftBranch_def, calcLLRsLeftBranch_def]
  have hr_b : ∀ c, s.rightLLR (lam + 1) beta c = s_clean.rightLLR (lam + 1) beta c := fun c ↦ by
    dsimp only [s_clean]; simp
  have hl_lam : ∀ k, s.leftLLR lam k = s_clean.leftLLR lam k := fun _ ↦ rfl
  have hr_lam : ∀ k c, s.rightLLR lam k c = s_clean.rightLLR lam k c := fun k c ↦ by
    dsimp only [s_clean]; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
  have hres_eq : s.res (lam + 1) beta = s_clean.res (lam + 1) beta := rfl
  have hmem_eq : ∀ b c, s.mem lam beta b c = s_clean.mem lam beta b c := fun _ _ ↦ rfl
  have hlval :
      (if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
        let r0 := s.res (lam + 1) beta
        s.rightLLR (lam + 1) beta r0
      else llrMinSum (s.leftLLR lam beta) (s.leftLLR lam (beta + 2 ^ (m - lam - 1)))) =
      (if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
        let r0 := s_clean.res (lam + 1) beta
        s_clean.rightLLR (lam + 1) beta r0
      else llrMinSum (s_clean.leftLLR lam beta)
        (s_clean.leftLLR lam (beta + 2 ^ (m - lam - 1)))) := by
    split_ifs <;> [exact hr_b _; rw [hl_lam, hl_lam]]
  dsimp only
  set beta' := beta + 2 ^ (m - lam - 1)
  have hlval' :
      (if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
        s.rightLLR (lam + 1) beta (s.res (lam + 1) beta)
      else llrMinSum (s.leftLLR lam beta) (s.leftLLR lam beta')) =
      (if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
        s_clean.rightLLR (lam + 1) beta (s_clean.res (lam + 1) beta)
      else llrMinSum (s_clean.leftLLR lam beta) (s_clean.leftLLR lam beta')) := hlval
  rw [hlval']
  set v :=
    if 1 < i ∧ ¬ IsRightSeparated layers m (lam + 1) (2 * i - 2) then
      s_clean.rightLLR (lam + 1) beta (s_clean.res (lam + 1) beta)
    else llrMinSum (s_clean.leftLLR lam beta) (s_clean.leftLLR lam beta')
  set m1 : SCState := { s with leftLLR := set2D s.leftLLR (lam + 1) beta v }
  set m2 : SCState := { s_clean with leftLLR := set2D s_clean.leftLLR (lam + 1) beta v }
  have hbit : ∀ (x₁ x₂ : SCState) (b : ZMod 2),
      (∀ k, x₁.leftLLR lam k = x₂.leftLLR lam k) →
      (∀ k c, x₁.rightLLR lam k c = x₂.rightLLR lam k c) →
      x₁.leftLLR (lam + 1) beta = x₂.leftLLR (lam + 1) beta →
      (∀ c, x₁.rightLLR (lam + 1) beta c = x₂.rightLLR (lam + 1) beta c) →
      (∀ d e, x₁.mem lam beta d e = x₂.mem lam beta d e) →
      let y₁ := calcLLRsLeftBranchBit layers m lam i beta b x₁
      let y₂ := calcLLRsLeftBranchBit layers m lam i beta b x₂
      y₁.leftLLR (lam + 1) beta = y₂.leftLLR (lam + 1) beta ∧
      (∀ k, y₁.leftLLR lam k = y₂.leftLLR lam k) ∧
      (∀ k c, y₁.rightLLR lam k c = y₂.rightLLR lam k c) ∧
      (∀ c, y₁.rightLLR (lam + 1) beta c = y₂.rightLLR (lam + 1) beta c) ∧
      (∀ d e, y₁.mem lam beta d e = y₂.mem lam beta d e) := by
    intro x₁ x₂ b hxL hxR hxLb hxRr hxM
    dsimp only
    rw [calcLLRsLeftBranchBit_def, calcLLRsLeftBranchBit_def]
    by_cases ha : 2 * i ∉ (layers (lam + 1)).allSet
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true ha)]
      dsimp only
      refine ⟨hxLb, hxL, fun k c ↦ ?_, fun c ↦ ?_, hxM⟩
      · simp only [set3D_apply, hxL]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
        exact hxR k c
      · simp only [set3D_apply, hxL]
        split_ifs <;> [rfl; exact hxRr c]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false ha)]
      by_cases hs : 2 * i ∈ (layers (lam + 1)).swapSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
        dsimp only
        refine ⟨hxLb, hxL, fun k c ↦ ?_, fun c ↦ ?_, fun d e ↦ ?_⟩
        · simp only [set3D_apply, hxL, hxR]
        · simp only [set3D_apply, hxL, hxR]
          split_ifs <;> [rfl; exact hxRr c]
        · simp only [set4D_apply, hxL, hxR]
          split_ifs <;> [rfl; rfl; exact hxM d e]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs),
          ite_eq_right_of_eq_false _ _ (eq_false hs)]
        dsimp only
        refine ⟨hxLb, hxL, fun k c ↦ ?_, fun c ↦ ?_, fun d e ↦ ?_⟩
        · simp only [set3D_apply, hxL, hxR]
        · simp only [set3D_apply, hxL, hxR]
          split_ifs <;> [rfl; exact hxRr c]
        · simp only [set4D_apply, hxL, hxR]
          split_ifs <;> [rfl; rfl; exact hxM d e]
  have hmL : ∀ k, m1.leftLLR lam k = m2.leftLLR lam k := fun _ ↦ rfl
  have hmLb : m1.leftLLR (lam + 1) beta = m2.leftLLR (lam + 1) beta := rfl
  by_cases hrs : ¬ IsRightSeparated layers m (lam + 1) (2 * i - 1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrs), ite_eq_left_of_eq_true _ _ (eq_true hrs)]
    have hb0 := hbit m1 m2 0 hmL hr_lam hmLb hr_b hmem_eq
    have hb1 := hbit _ _ 1 hb0.2.1 hb0.2.2.1 hb0.1 hb0.2.2.2.1 hb0.2.2.2.2
    exact ⟨hb1.1, hb1.2.2.2.1, hb1.2.2.2.2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs), ite_eq_right_of_eq_false _ _ (eq_false hrs)]
    exact ⟨hmLb, hr_b, hmem_eq⟩

/-- Clean-state congruence for `calcLLRsMiddleBranch`: replacing `rightLLR (lam + 1) b` for
`b ≠ beta` with `st.rightLLR` preserves the values written at `(lam + 1, beta)` and `mem lam`. -/
theorem calcLLRsMiddleBranch_clean_eq {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i beta : ℕ} (s st : SCState) :
    let s_clean : SCState :=
      { s with rightLLR := fun l b c ↦ if l = lam + 1 ∧ b ≠ beta then st.rightLLR l b c
          else s.rightLLR l b c }
    let a := calcLLRsMiddleBranch layers m lam i s beta
    let a_c := calcLLRsMiddleBranch layers m lam i s_clean beta
    a.leftLLR (lam + 1) beta = a_c.leftLLR (lam + 1) beta ∧
    (∀ c, a.rightLLR (lam + 1) beta c = a_c.rightLLR (lam + 1) beta c) ∧
    (∀ b c, a.mem lam beta b c = a_c.mem lam beta b c) := by
  intro s_clean a a_c
  dsimp only [a, a_c]
  rw [calcLLRsMiddleBranch_def, calcLLRsMiddleBranch_def]
  have hr_b : ∀ c, s.rightLLR (lam + 1) beta c = s_clean.rightLLR (lam + 1) beta c := fun c ↦ by
    dsimp only [s_clean]; simp
  have hl_lam : ∀ k, s.leftLLR lam k = s_clean.leftLLR lam k := fun _ ↦ rfl
  have hr_lam : ∀ k c, s.rightLLR lam k c = s_clean.rightLLR lam k c := fun k c ↦ by
    dsimp only [s_clean]; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
  have hres0 : s.res lam beta = s_clean.res lam beta := rfl
  have hres1 : s.res (lam + 1) beta = s_clean.res (lam + 1) beta := rfl
  have hmem0 : ∀ b c, s.mem lam beta b c = s_clean.mem lam beta b c := fun _ _ ↦ rfl
  simp only [hres0, hres1, hl_lam, hr_lam]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> simp only [set2D_apply, and_self, ↓reduceIte, hr_b, hmem0, set4D_apply]
  · intro c
    split_ifs <;> simp only [set3D_apply, set4D_apply, hr_b, hmem0]
  · intro b c
    split_ifs <;> simp only [set4D_apply, hmem0]

/-- Clean-state congruence for `calcLLRsRightBranch`: replacing `rightLLR (lam + 1) b` for
`b ≠ beta` with `st.rightLLR` preserves the values written at `(lam + 1, beta)`. -/
theorem calcLLRsRightBranch_clean_eq {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i beta : ℕ} (s st : SCState) :
    let s_clean : SCState :=
      { s with rightLLR := fun l b c ↦ if l = lam + 1 ∧ b ≠ beta then st.rightLLR l b c
          else s.rightLLR l b c }
    let a := calcLLRsRightBranch layers m lam i s beta
    let a_c := calcLLRsRightBranch layers m lam i s_clean beta
    a.leftLLR (lam + 1) beta = a_c.leftLLR (lam + 1) beta ∧
    (∀ c, a.rightLLR (lam + 1) beta c = a_c.rightLLR (lam + 1) beta c) := by
  intro s_clean a a_c
  dsimp only [a, a_c]
  rw [calcLLRsRightBranch_def, calcLLRsRightBranch_def]
  have hr_b : ∀ c, s.rightLLR (lam + 1) beta c = s_clean.rightLLR (lam + 1) beta c := fun c ↦ by
    dsimp only [s_clean]; simp
  have hr_lam : ∀ k c, s.rightLLR lam k c = s_clean.rightLLR lam k c := fun k c ↦ by
    dsimp only [s_clean]; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
  have hres1 : s.res lam beta = s_clean.res lam beta := rfl
  have hres2 : s.res lam (beta + 2 ^ (m - lam - 1)) =
      s_clean.res lam (beta + 2 ^ (m - lam - 1)) := rfl
  have hmem0 : s.mem lam beta (s.res lam beta) (s.res lam (beta + 2 ^ (m - lam - 1))) =
      s_clean.mem lam beta (s_clean.res lam beta)
        (s_clean.res lam (beta + 2 ^ (m - lam - 1))) := rfl
  refine ⟨?_, ?_⟩
  · split_ifs <;> simp only [set2D_apply, and_self, ↓reduceIte, hmem0]
  · intro c
    split_ifs <;> simp only [set3D_apply, hr_lam, hres1, hres2, hr_b]

/-- Postcondition for copying `src` into `res lam (beta + off)` across `List.range' s n`,
preserving all other layers, arrays, and unvisited coordinates of `res lam`. -/
theorem foldl_range'_copy_lam_res (lam : ℕ) (src : SCState → ℕ → ZMod 2)
    (hsrc_pres : ∀ b c (s : SCState), src { s with res := set2D s.res lam b c } = src s) :
    ∀ (off s n : ℕ) (st : SCState),
      let step : SCState → ℕ → SCState :=
        fun acc beta ↦ { acc with res := set2D acc.res lam (beta + off) (src acc beta) }
      let st' := (List.range' s n).foldl step st
      (∀ l beta, l ≠ lam → st'.res l beta = st.res l beta) ∧
      (∀ l beta, st'.hlp l beta = st.hlp l beta) ∧
      (∀ l beta, st'.leftLLR l beta = st.leftLLR l beta) ∧
      (∀ l beta c, st'.rightLLR l beta c = st.rightLLR l beta c) ∧
      (∀ l beta x y', st'.mem l beta x y' = st.mem l beta x y') ∧
      (∀ a, s ≤ a → a < s + n → st'.res lam (a + off) = src st a) ∧
      (∀ b, b < s + off ∨ s + n + off ≤ b → st'.res lam b = st.res lam b) := by
  intro off s n
  induction n generalizing s with
  | zero =>
      intro st
      refine ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun _ _ _ _ ↦ rfl, fun _ hs hlt ↦ False.elim (by omega), fun _ _ ↦ rfl⟩
  | succ n ih =>
      intro st
      dsimp only
      rw [List.range'_succ, List.foldl_cons]
      set st1 : SCState := { st with res := set2D st.res lam (s + off) (src st s) }
      have hsrc1 : src st1 = src st := hsrc_pres (s + off) (src st s) st
      have hrec := ih (s + 1) st1
      refine ⟨fun l b hl ↦ (hrec.1 l b hl).trans ?_,
        fun l b ↦ (hrec.2.1 l b).trans rfl,
        fun l b ↦ (hrec.2.2.1 l b).trans rfl,
        fun l b c ↦ (hrec.2.2.2.1 l b c).trans rfl,
        fun l b x y' ↦ (hrec.2.2.2.2.1 l b x y').trans rfl,
        fun a hsa hlt ↦ ?_,
        fun b hb ↦ ?_⟩
      · simp only [st1, set2D_apply]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hl h.1))]
      · by_cases has : a = s
        · subst has
          have hkeep := hrec.2.2.2.2.2.2 (a + off) (Or.inl (by omega))
          rw [hkeep]
          simp [st1, set2D_apply]
        · have hres := hrec.2.2.2.2.2.1 a (by omega) (by omega)
          rwa [hsrc1] at hres
      · have hkeep := hrec.2.2.2.2.2.2 b (by omega)
        rw [hkeep]
        simp only [st1, set2D_apply]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]

/-- Postcondition for the standard butterfly post-combine loop of `decodeNodeAt` when
$2i \notin \mathcal{I}^{(\lambda+1)}$. -/
theorem foldl_range'_ori_post (half : ℕ) :
    ∀ (lam s n : ℕ) (st : SCState),
      1 ≤ s → s + n ≤ half + 1 →
      let step : SCState → ℕ → SCState := fun acc beta ↦
        let beta' := beta + half
        let r1 := acc.res lam beta
        let r2 := acc.res (lam + 1) beta
        { acc with res := set2D (set2D acc.res lam beta (r1 + r2)) lam beta' r2 }
      let st' := (List.range' s n).foldl step st
      (∀ l beta, l ≠ lam → st'.res l beta = st.res l beta) ∧
      (∀ l beta, st'.hlp l beta = st.hlp l beta) ∧
      (∀ l beta, st'.leftLLR l beta = st.leftLLR l beta) ∧
      (∀ l beta c, st'.rightLLR l beta c = st.rightLLR l beta c) ∧
      (∀ l beta x y', st'.mem l beta x y' = st.mem l beta x y') ∧
      (∀ a, s ≤ a → a < s + n →
        st'.res lam a = st.res lam a + st.res (lam + 1) a ∧
        st'.res lam (a + half) = st.res (lam + 1) a) := by
  intro lam s n
  have hstep_other : ∀ (a : ℕ) (st0 : SCState) (k m' : ℕ),
      1 ≤ a → a < k → k + m' ≤ half + 1 →
      let st'' := (List.range' k m').foldl
        (fun acc beta ↦ { acc with
          res := set2D (set2D acc.res lam beta (acc.res lam beta + acc.res (lam + 1) beta))
            lam (beta + half) (acc.res (lam + 1) beta) }) st0
      st''.res lam a = st0.res lam a ∧ st''.res lam (a + half) = st0.res lam (a + half) := by
    intro a st0 k m'
    induction m' generalizing k st0 with
    | zero => intro _ _ _; exact ⟨rfl, rfl⟩
    | succ m' ihm' =>
        intro ha1 hak hm'
        dsimp only
        rw [List.range'_succ, List.foldl_cons]
        set st0' : SCState :=
          { st0 with
            res := set2D (set2D st0.res lam k (st0.res lam k + st0.res (lam + 1) k))
              lam (k + half) (st0.res (lam + 1) k) }
        have hk := ihm' st0' (k + 1) ha1 (by omega) (by omega)
        have ha1' : st0'.res lam a = st0.res lam a := by
          simp only [st0', set2D_apply]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega)),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
        have ha2' : st0'.res lam (a + half) = st0.res lam (a + half) := by
          simp only [st0', set2D_apply]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega)),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
        exact ⟨hk.1.trans ha1', hk.2.trans ha2'⟩
  induction n generalizing s with
  | zero =>
      intro st _ _
      refine ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun _ _ _ _ ↦ rfl, fun _ hs hlt ↦ False.elim (by omega)⟩
  | succ n ih =>
      intro st hs1 hsn
      dsimp only
      rw [List.range'_succ, List.foldl_cons]
      set st1 : SCState :=
        { st with
          res := set2D (set2D st.res lam s (st.res lam s + st.res (lam + 1) s))
            lam (s + half) (st.res (lam + 1) s) }
      have hst1_l : ∀ l b, l ≠ lam → st1.res l b = st.res l b := fun l b hl ↦ by
        simp only [st1, set2D_apply]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hl h.1)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hl h.1))]
      have hst1_lam : ∀ b, b ≠ s → b ≠ s + half → st1.res lam b = st.res lam b := by
        intro b h1 h2
        simp only [st1, set2D_apply]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h2 h.2)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h1 h.2))]
      have hrec := ih (s + 1) st1 (by omega) (by omega)
      refine ⟨fun l b hl ↦ (hrec.1 l b hl).trans (hst1_l l b hl),
        fun l b ↦ (hrec.2.1 l b).trans rfl,
        fun l b ↦ (hrec.2.2.1 l b).trans rfl,
        fun l b c ↦ (hrec.2.2.2.1 l b c).trans rfl,
        fun l b x y' ↦ (hrec.2.2.2.2.1 l b x y').trans rfl,
        fun a hsa hlt ↦ ?_⟩
      by_cases has : a = s
      · subst has
        have hkeep := hstep_other a st1 (a + 1) n hs1 (Nat.lt_succ_self _) (by omega)
        rw [hkeep.1, hkeep.2]
        have hne : a ≠ a + half := by omega
        simp only [st1, set2D_apply, hne, ite_false, ite_true, and_self, and_false]
      · have hr := hrec.2.2.2.2.2 a (by omega) (by omega)
        have ha_st1 := hst1_lam a (by omega) (by omega)
        have hah_st1 := hst1_lam (a + half) (by omega) (by omega)
        have hlam1_st1 : st1.res (lam + 1) a = st.res (lam + 1) a :=
          hst1_l (lam + 1) a (by omega)
        exact ⟨hr.1.trans (by rw [ha_st1, hlam1_st1]), hr.2.trans hlam1_st1⟩

/-- Postcondition for the ABS+ three-child post-combine and helper-store loop of `decodeNodeAt`
when $2i \in \mathcal{I}^{(\lambda+1)}$. -/
theorem foldl_range'_abs_last_post {lam i half : ℕ} (L_lay : ABSLayerSpec (lam + 1)) :
    ∀ (s n : ℕ) (st : SCState),
      1 ≤ s → s + n ≤ half + 1 →
      let step : SCState → ℕ → SCState := fun acc beta ↦
        let beta' := beta + half
        let r1 := acc.res lam beta
        let r2 := acc.res lam beta'
        let r3 := acc.res (lam + 1) beta
        if 2 * i ∈ L_lay.swapSet then
          { acc with
            res := set2D (set2D acc.res lam beta (r1 + r3)) lam beta' r3
            hlp := set2D acc.hlp lam beta r2 }
        else
          { acc with
            res := set2D (set2D acc.res lam beta (r1 + r2 + r3)) lam beta' (r2 + r3)
            hlp := set2D acc.hlp lam beta r3 }
      let st' := (List.range' s n).foldl step st
      (∀ l beta, l ≠ lam → st'.res l beta = st.res l beta) ∧
      (∀ l beta, l ≠ lam → st'.hlp l beta = st.hlp l beta) ∧
      (∀ l beta, st'.leftLLR l beta = st.leftLLR l beta) ∧
      (∀ l beta c, st'.rightLLR l beta c = st.rightLLR l beta c) ∧
      (∀ l beta x y', st'.mem l beta x y' = st.mem l beta x y') ∧
      (∀ a, s ≤ a → a < s + n →
        if 2 * i ∈ L_lay.swapSet then
          st'.res lam a = st.res lam a + st.res (lam + 1) a ∧
          st'.res lam (a + half) = st.res (lam + 1) a ∧
          st'.hlp lam a = st.res lam (a + half)
        else
          st'.res lam a = st.res lam a + st.res lam (a + half) + st.res (lam + 1) a ∧
          st'.res lam (a + half) = st.res lam (a + half) + st.res (lam + 1) a ∧
          st'.hlp lam a = st.res (lam + 1) a) := by
  intro s n
  let step : SCState → ℕ → SCState := fun acc beta ↦
    let beta' := beta + half
    let r1 := acc.res lam beta
    let r2 := acc.res lam beta'
    let r3 := acc.res (lam + 1) beta
    if 2 * i ∈ L_lay.swapSet then
      { acc with
        res := set2D (set2D acc.res lam beta (r1 + r3)) lam beta' r3
        hlp := set2D acc.hlp lam beta r2 }
    else
      { acc with
        res := set2D (set2D acc.res lam beta (r1 + r2 + r3)) lam beta' (r2 + r3)
        hlp := set2D acc.hlp lam beta r3 }
  have hkeep_lt : ∀ (a : ℕ) (st0 : SCState) (k m' : ℕ),
      1 ≤ a → a < k → k + m' ≤ half + 1 →
      let st'' := (List.range' k m').foldl step st0
      st''.res lam a = st0.res lam a ∧ st''.res lam (a + half) = st0.res lam (a + half) ∧
        st''.hlp lam a = st0.hlp lam a := by
    intro a st0 k m'
    induction m' generalizing k st0 with
    | zero => intro _ _ _; exact ⟨rfl, rfl, rfl⟩
    | succ m' ihm' =>
        intro ha1 hak hm'
        dsimp only
        rw [List.range'_succ, List.foldl_cons]
        have hk := ihm' (step st0 k) (k + 1) ha1 (by omega) (by omega)
        have h1 : (step st0 k).res lam a = st0.res lam a := by
          dsimp only [step]
          split_ifs <;>
          · simp only [set2D_apply]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega)),
              ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
        have h2 : (step st0 k).res lam (a + half) = st0.res lam (a + half) := by
          dsimp only [step]
          split_ifs <;>
          · simp only [set2D_apply]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega)),
              ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
        have h3 : (step st0 k).hlp lam a = st0.hlp lam a := by
          dsimp only [step]
          split_ifs <;>
          · simp only [set2D_apply]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega))]
        exact ⟨hk.1.trans h1, hk.2.1.trans h2, hk.2.2.trans h3⟩
  induction n generalizing s with
  | zero =>
      intro st _ _
      refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun _ _ _ _ ↦ rfl, fun _ hs hlt ↦ False.elim (by omega)⟩
  | succ n ih =>
      intro st hs1 hsn
      dsimp only
      rw [List.range'_succ, List.foldl_cons]
      set st1 := step st s
      have hst1_l : ∀ l b, l ≠ lam → st1.res l b = st.res l b := fun l b hl ↦ by
        dsimp only [st1, step]
        split_ifs <;>
        · simp only [set2D_apply]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hl h.1)),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hl h.1))]
      have hst1_hlp_l : ∀ l b, l ≠ lam → st1.hlp l b = st.hlp l b := fun l b hl ↦ by
        dsimp only [st1, step]
        split_ifs <;>
        · simp only [set2D_apply]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hl h.1))]
      have hst1_left : ∀ l b, st1.leftLLR l b = st.leftLLR l b := fun l b ↦ by
        dsimp only [st1, step]; split_ifs <;> rfl
      have hst1_right : ∀ l b c, st1.rightLLR l b c = st.rightLLR l b c := fun l b c ↦ by
        dsimp only [st1, step]; split_ifs <;> rfl
      have hst1_mem : ∀ l b x y', st1.mem l b x y' = st.mem l b x y' := fun l b x y' ↦ by
        dsimp only [st1, step]; split_ifs <;> rfl
      have hst1_lam : ∀ b, b ≠ s → b ≠ s + half → st1.res lam b = st.res lam b := fun b h1 h2 ↦ by
        dsimp only [st1, step]
        split_ifs <;>
        · simp only [set2D_apply]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h2 h.2)),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h1 h.2))]
      have hrec := ih (s + 1) st1 (by omega) (by omega)
      refine ⟨fun l b hl ↦ (hrec.1 l b hl).trans (hst1_l l b hl),
        fun l b hl ↦ (hrec.2.1 l b hl).trans (hst1_hlp_l l b hl),
        fun l b ↦ (hrec.2.2.1 l b).trans (hst1_left l b),
        fun l b c ↦ (hrec.2.2.2.1 l b c).trans (hst1_right l b c),
        fun l b x y' ↦ (hrec.2.2.2.2.1 l b x y').trans (hst1_mem l b x y'),
        fun a hsa hlt ↦ ?_⟩
      by_cases has : a = s
      · subst has
        have hkeep := hkeep_lt a st1 (a + 1) n hs1 (Nat.lt_succ_self _) (by omega)
        rw [hkeep.1, hkeep.2.1, hkeep.2.2]
        have hne : a ≠ a + half := by omega
        by_cases hsw : 2 * i ∈ L_lay.swapSet
        · simp only [st1, step, hsw, ↓reduceIte, set2D_apply, hne, and_self, and_false]
        · simp only [st1, step, hsw, ↓reduceIte, set2D_apply, hne, and_self, and_false]
      · have hr := hrec.2.2.2.2.2 a (by omega) (by omega)
        have ha_st1 := hst1_lam a (by omega) (by omega)
        have hah_st1 := hst1_lam (a + half) (by omega) (by omega)
        have hlam1_st1 : st1.res (lam + 1) a = st.res (lam + 1) a :=
          hst1_l (lam + 1) a (by omega)
        by_cases hsw : 2 * i ∈ L_lay.swapSet
        · simp only [st1, step, hsw, ↓reduceIte] at hr ha_st1 hah_st1 hlam1_st1 ⊢
          exact ⟨hr.1.trans (by rw [ha_st1, hlam1_st1]), hr.2.1.trans hlam1_st1,
            hr.2.2.trans hah_st1⟩
        · simp only [st1, step, hsw, ↓reduceIte] at hr ha_st1 hah_st1 hlam1_st1 ⊢
          exact ⟨hr.1.trans (by rw [ha_st1, hah_st1, hlam1_st1]),
            hr.2.1.trans (by rw [hah_st1, hlam1_st1]), hr.2.2.trans hlam1_st1⟩

end Papers.arxiv_2601_10808
