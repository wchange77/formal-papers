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

public import Papers.arxiv_2601_10808.SCDecoderLoopLemmas
public import Papers.arxiv_2601_10808.SCDecoderMiddleRightSpecs

import Mathlib.Tactic.Linarith

/-!
# Recursive Node Invariant Preservation for the LLR-Domain SC Decoder

This module proves the recursive node invariant theorem `decodeNodeAt_spec` for Algorithm 2
(`decodeNodeAt`) in Section 3.4 of Mikhail Chernikov and Peter
Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`):

* **Inductive invariant preservation (`decodeNodeAt_spec`)**: `NodePreInv` implies `NodePostInv`
  for `decodeNodeAt spec d i st` by induction on tree height `d`, chaining
  `calcLLRsLeftBranch_spec`, `calcLLRsMiddleBranch_spec`, `calcLLRsRightBranch_spec`, the
  four-branch layer-vector recurrence `layerVec_succ_eq`, and the rightmost-to-leftmost boundary
  handoff via `Hlp` and `RightLLR`.

See `SCDecoderSoundness.lean` for channel initialization `initSCState_leftLLR_spec`,
top-level equivalence `scDecodeCodeword_eq_seqSCDecodeCodeword`, and non-vacuity on `fig2CodeSpec`.

## Main declarations

* `Papers.arxiv_2601_10808.decodeNodeAt_spec`

## Source correspondence

* Section 3.4, Algorithm 2: `decodeNodeAt_spec` (using the repaired
  Algorithms 3 and 4 at lines 633–635 and 668; see `SCDecoder.lean` and
  `Papers/arxiv_2601_10808/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Recursive node invariant preservation (`decodeNodeAt_spec`, Algorithm 2) -/

private theorem layerVec_congr_idx (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (i : ℕ) (u : Fin (2 ^ m) → ZMod 2)
    (b₁ : Fin (2 ^ d₁)) (b₂ : Fin (2 ^ d₂)) (hb : b₁.val = b₂.val) :
    layerVec layers m d₁ i u b₁ = layerVec layers m d₂ i u b₂ := by
  subst hd
  have hbeq : b₁ = b₂ := Fin.ext hb
  rw [hbeq]

private theorem sub_one_lt_of_eq {beta a b : ℕ} (hb1 : 1 ≤ beta) (hb2 : beta ≤ a)
    (hab : b = a) : beta - 1 < b := by
  rw [hab]
  exact Nat.lt_of_lt_of_le (Nat.sub_lt hb1 Nat.one_pos) hb2

/-- Recursive soundness invariant for `decodeNodeAt` (Algorithm 2):
when `st` satisfies `NodePreInv` at `(m - d, i)` for `u := seqSCDecodeMsg spec W y`, executing
`decodeNodeAt spec d i st` produces `st'` satisfying `NodePostInv`, correctly computing
`res (m - d) beta`, updating the right-boundary handoff `LeftBoundaryInv` at `(m - d, i + 1)`,
and preserving all layers strictly above `m - d`. -/
theorem decodeNodeAt_spec {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ m) → Y) :
    ∀ (d : ℕ) (_hd : d ≤ m) (i : ℕ) (_hi1 : 1 ≤ i) (_hi2 : i ≤ 2 ^ (m - d)) (st : SCState),
      NodePreInv spec W y (seqSCDecodeMsg spec W y) (m - d) i st →
      NodePostInv spec W y (seqSCDecodeMsg spec W y) (m - d) i st (decodeNodeAt spec d i st) := by
  intro d
  induction d with
  | zero =>
      intro _ i hi1 hi2 st hpre
      rw [Nat.sub_zero] at hi2 hpre ⊢
      rw [NodePreInv_def] at hpre
      rcases hpre with ⟨hllr, _⟩
      have hleft1 := (hllr hi1 hi2 1 le_rfl (by simp)).1
      rw [nodeObsY_self, nodeLayerVec_self] at hleft1
      have hi_lt : i - 1 < 2 ^ m := by omega
      have hidx_eq : (⟨i - 1, hi_lt⟩ : Fin (2 ^ m)).val + 1 = i := by simp; omega
      have hpref_congr :
          approxBitLLR spec.layer m W i hi1 hi2 (y, prefixOf i (by omega)
            (seqSCDecodeMsg spec W y)) =
          approxBitLLR spec.layer m W (⟨i - 1, hi_lt⟩ : Fin (2 ^ m)).val.succ
            (by omega) (⟨i - 1, hi_lt⟩ : Fin (2 ^ m)).isLt
            (y, prefixOf (⟨i - 1, hi_lt⟩ : Fin (2 ^ m)).val.succ
              (by omega) (seqSCDecodeMsg spec W y)) := by
        have h1 : ∀ {a b : ℕ} (_hab : a = b) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 ^ m)
            (hb1 : 1 ≤ b) (hb2 : b ≤ 2 ^ m),
            approxBitLLR spec.layer m W a ha1 ha2
              (y, prefixOf a (by omega) (seqSCDecodeMsg spec W y)) =
            approxBitLLR spec.layer m W b hb1 hb2
              (y, prefixOf b (by omega) (seqSCDecodeMsg spec W y)) := by
          intro a b hab; subst hab; intro _ _ _ _; rfl
        exact h1 hidx_eq.symm _ _ _ _
      rw [hpref_congr] at hleft1
      have hdec := seqSCDecodeMsg_apply spec W y ⟨i - 1, hi_lt⟩
      rw [← hleft1] at hdec
      have hbit :
          decodeNodeAt spec 0 i st =
            { st with
              res := set2D st.res m 1 (seqSCDecodeMsg spec W y ⟨i - 1, hi_lt⟩) } := by
        rw [decodeNodeAt_zero]
        simp only [hi_lt, ↓reduceDIte, ← hdec]
      rw [NodePostInv_def, hbit]
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ beta hb1 hb2
        have hbeta1 : beta = 1 := by simp only [Nat.sub_self, pow_zero] at hb2; omega
        subst hbeta1
        simp only [set2D_apply, and_self, ↓reduceIte, layerVec_def, Nat.sub_self, layerState_zero]
        have hlt_m : (i - 1) * 2 ^ 0 + (⟨1 - 1, by simp⟩ : Fin (2 ^ 0)).val < 2 ^ m := by
          simp; omega
        simp only [hlt_m, ↓reduceDIte]
        exact congrArg (seqSCDecodeMsg spec W y) (Fin.ext (by simp))
      · rw [LeftBoundaryInv_def]
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        rw [Nat.add_zero, NodeBoundaryInv_def]
        intro hm
        exact False.elim (Nat.lt_irrefl m hm)
      · intro l hl beta
        refine ⟨?_, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
        simp only [set2D_apply]
        split_ifs with heq
        · exact False.elim (by omega)
        · rfl
  | succ d ih =>
      intro hd i hi1 hi2 st hpre
      set lam := m - (d + 1)
      set half := 2 ^ (m - lam - 1)
      set betas := List.range' 1 half
      set L_lay := spec.layer (lam + 1)
      set u := seqSCDecodeMsg spec W y
      have hlam_lt : lam < m := by dsimp only [lam]; omega
      have hmd : m - d = lam + 1 := by dsimp only [lam]; omega
      have hmd_d : m - (lam + 1) = d := by dsimp only [lam]; omega
      have hmlam_d1 : m - lam = d + 1 := by dsimp only [lam]; omega
      have hpow_m : 2 ^ (m - (lam + 1)) = half := by
        dsimp only [half]; rw [show m - (lam + 1) = m - lam - 1 by omega]
      have hpow_d : 2 ^ d = half := by
        dsimp only [half]; rw [show m - lam - 1 = d by dsimp only [lam]; omega]
      have hpow2 : half + half = 2 ^ (m - lam) := by
        dsimp only [half]; exact pow_half_add_half (m - lam) (by omega)
      rw [NodePreInv_def] at hpre
      rcases hpre with ⟨hpre_llr, hpre_bnd⟩
      have hleft_lam : ∀ beta, 1 ≤ beta → beta ≤ 2 ^ (m - lam) →
          st.leftLLR lam beta =
            approxBitLLR spec.layer lam W i hi1 hi2
              (nodeObsY m lam beta y,
               prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) :=
        fun beta hb1 hb2 ↦ (hpre_llr hi1 hi2 beta hb1 hb2).1
      have hright_lam : ¬ IsRightSeparated spec.layer m lam i →
          ∀ (hil : i < 2 ^ lam) (beta : ℕ), 1 ≤ beta → beta ≤ 2 ^ (m - lam) → ∀ b : ZMod 2,
            st.rightLLR lam beta b =
              dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil)
                (nodeObsY m lam beta y,
                 prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) b :=
        fun hrs hil beta hb1 hb2 b ↦ (hpre_llr hi1 hi2 beta hb1 hb2).2 hrs hil b
      have hnode_bnd : NodeBoundaryInv spec.layer m W y u lam i st := by
        rw [LeftBoundaryInv_def] at hpre_bnd
        have h0 := hpre_bnd 0 (Nat.zero_le _)
        rwa [Nat.add_zero, leftmostNodeAt_zero] at h0
      have hchild_bnd : LeftBoundaryInv spec.layer m W y u (lam + 1)
          (if 2 * (i - 1) ∈ L_lay.allSet then 2 * i else 2 * i - 1) st := by
        rw [LeftBoundaryInv_def] at hpre_bnd ⊢
        intro t ht
        have hs := leftmostNodeAt_succ_start spec.layer lam i t
        rw [← hs, show (lam + 1) + t = lam + (t + 1) by omega]
        exact hpre_bnd (t + 1) (by omega)
      -- Phase 1: Left branch `(lam + 1, 2 * i - 1)` or restore from `st.hlp lam`.
      let stAfterLeft :=
        if 2 * (i - 1) ∉ L_lay.allSet then
          let stL := betas.foldl (calcLLRsLeftBranch spec.layer m lam i) st
          let stChildL := decodeNodeAt spec d (2 * i - 1) stL
          betas.foldl (fun s beta ↦
            { s with res := set2D s.res lam beta (s.res (lam + 1) beta) }) stChildL
        else
          betas.foldl (fun s beta ↦
            { s with res := set2D s.res lam beta (s.hlp lam beta) }) st
      have hPhase1 :
          (∀ l < lam, ∀ beta,
            stAfterLeft.res l beta = st.res l beta ∧
            stAfterLeft.hlp l beta = st.hlp l beta ∧
            stAfterLeft.leftLLR l beta = st.leftLLR l beta ∧
            (∀ b, stAfterLeft.rightLLR l beta b = st.rightLLR l beta b) ∧
            (∀ a b, stAfterLeft.mem l beta a b = st.mem l beta a b)) ∧
          (∀ l ≤ lam, ∀ beta, stAfterLeft.leftLLR l beta = st.leftLLR l beta) ∧
          (∀ l ≤ lam, ∀ beta b, stAfterLeft.rightLLR l beta b = st.rightLLR l beta b) ∧
          (∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
            stAfterLeft.res lam beta =
              if 2 * (i - 1) ∈ L_lay.swapSet then
                layerVec spec.layer m (m - (lam + 1)) (2 * i - 2) u
                  ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩
              else
                layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                  ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩) ∧
          (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
            ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
            stAfterLeft.res (lam + 1) beta =
              layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩ ∧
            ∀ (h2i1 : 2 * i - 1 < 2 ^ (lam + 1)) (b : ZMod 2),
              stAfterLeft.rightLLR (lam + 1) beta b =
                dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i - 1)
                  (by omega) h2i1)
                  (nodeObsY m (lam + 1) beta y,
                   prefixOf (2 * i - 1) (by omega)
                     (nodeLayerVec spec.layer m (lam + 1) beta u)) b) ∧
          (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
            2 * i ∈ L_lay.allSet →
            ∀ beta, 1 ≤ beta → beta ≤ half →
            ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
              let V := approxDBISubchannel spec.layer lam W i hi1 hil
              let p1 := (nodeObsY m lam beta y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
              let p2 := (nodeObsY m lam (beta + half) y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + half) u))
              stAfterLeft.mem lam beta (stAfterLeft.res lam beta) c =
                if 2 * i ∈ L_lay.swapSet then
                  dbiRightLLR (dbiSwpB V) (p1, p2, stAfterLeft.res lam beta) c
                else
                  dbiRightLLR (dbiAddB V) (p1, p2, stAfterLeft.res lam beta) c) ∧
          LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i) stAfterLeft := by
        by_cases hcut : 2 * (i - 1) ∉ L_lay.allSet
        · have hnot_swap : 2 * (i - 1) ∉ L_lay.swapSet := fun h ↦
            hcut (L_lay.mem_allSet.mpr (Or.inl h))
          have hstAL_eq : stAfterLeft =
              betas.foldl (fun s beta ↦
                { s with res := set2D s.res lam beta (s.res (lam + 1) beta) })
                (decodeNodeAt spec d (2 * i - 1)
                  (betas.foldl (calcLLRsLeftBranch spec.layer m lam i) st)) := by
            dsimp only [stAfterLeft]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcut)]
          set stL := betas.foldl (calcLLRsLeftBranch spec.layer m lam i) st
          set stChildL := decodeNodeAt spec d (2 * i - 1) stL
          let InvL (cur : ℕ) (s : SCState) : Prop :=
            (∀ l < lam, ∀ beta, s.res l beta = st.res l beta ∧ s.hlp l beta = st.hlp l beta ∧
              s.leftLLR l beta = st.leftLLR l beta ∧
              (∀ b, s.rightLLR l beta b = st.rightLLR l beta b) ∧
              (∀ a b, s.mem l beta a b = st.mem l beta a b)) ∧
            (∀ l ≤ lam, ∀ beta, s.leftLLR l beta = st.leftLLR l beta) ∧
            (∀ l ≤ lam, ∀ beta b, s.rightLLR l beta b = st.rightLLR l beta b) ∧
            (∀ l beta, s.hlp l beta = st.hlp l beta) ∧
            (∀ beta, s.res (lam + 1) beta = st.res (lam + 1) beta) ∧
            (∀ l, lam + 1 ≤ l → l < m → ∀ b, s.res (l + 1) b = st.res (l + 1) b) ∧
            (∀ l, lam + 1 ≤ l → l < m → ∀ b c,
              s.rightLLR (l + 1) b c = st.rightLLR (l + 1) b c) ∧
            (∀ a c, cur ≤ a → s.rightLLR (lam + 1) a c = st.rightLLR (lam + 1) a c)
          let PL (beta : ℕ) (s : SCState) : Prop :=
            1 ≤ beta → beta ≤ half →
            let hi2' : 2 * i - 1 ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
            s.leftLLR (lam + 1) beta =
              approxBitLLR spec.layer (lam + 1) W (2 * i - 1) (by omega) hi2'
                (nodeObsY m (lam + 1) beta y,
                 prefixOf (2 * i - 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) ∧
            (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
              ∀ (hil : 2 * i - 1 < 2 ^ (lam + 1)) (b : ZMod 2),
                s.rightLLR (lam + 1) beta b =
                  dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i - 1)
                    (by omega) hil)
                    (nodeObsY m (lam + 1) beta y,
                     prefixOf (2 * i - 1) (by omega)
                       (nodeLayerVec spec.layer m (lam + 1) beta u)) b) ∧
            (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
              2 * i ∈ L_lay.allSet →
              ∀ (hil : i < 2 ^ lam) (b c : ZMod 2),
                let V := approxDBISubchannel spec.layer lam W i hi1 hil
                let p := stepObsPair spec.layer (by omega : i - 1 ≤ 2 ^ lam)
                  (nodeObsY m (lam + 1) beta y)
                  (prefixOf (2 * i - 1) (by omega)
                    (nodeLayerVec spec.layer m (lam + 1) beta u))
                s.mem lam beta b c =
                  if 2 * i ∈ L_lay.swapSet then
                    dbiRightLLR (dbiSwpB V) (p.1, p.2, b) c
                  else
                    dbiRightLLR (dbiAddB V) (p.1, p.2, b) c)
          have hInvL0 : InvL 1 st :=
            ⟨fun _ _ _ ↦ ⟨rfl, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
             fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
             fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
             fun _ _ _ ↦ rfl⟩
          have hInvL_step : ∀ cur s,
              InvL cur s → InvL (cur + 1) (calcLLRsLeftBranch spec.layer m lam i s cur) := by
            intro cur s ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
            have hp := calcLLRsLeftBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
              (i := i) (beta := cur) s
            refine ⟨fun l hl beta ↦ ?_, fun l hl beta ↦ ?_, fun l hl beta c ↦ ?_,
              fun l beta ↦ (hp.2.1 l beta).trans (h4 l beta),
              fun beta ↦ (hp.1 (lam + 1) beta).trans (h5 beta),
              fun l hl1 hlm beta ↦ (hp.1 (l + 1) beta).trans (h6 l hl1 hlm beta),
              fun l hl1 hlm beta c ↦
                (hp.2.2.2.1 (l + 1) beta c (Or.inl (by omega))).trans (h7 l hl1 hlm beta c),
              fun a c hac ↦ ?_⟩
            · obtain ⟨r0, h0, l0, ri0, m0⟩ := h1 l hl beta
              exact ⟨(hp.1 l beta).trans r0, (hp.2.1 l beta).trans h0,
                (hp.2.2.1 l beta (Or.inl (by omega))).trans l0,
                fun c ↦ (hp.2.2.2.1 l beta c (Or.inl (by omega))).trans (ri0 c),
                fun x y' ↦ (hp.2.2.2.2 l beta x y' (Or.inl (by omega))).trans (m0 x y')⟩
            · exact (hp.2.2.1 l beta (Or.inl (by omega))).trans (h2 l hl beta)
            · exact (hp.2.2.2.1 l beta c (Or.inl (by omega))).trans (h3 l hl beta c)
            · exact (hp.2.2.2.1 (lam + 1) a c (Or.inr (by omega))).trans (h8 a c (by omega))
          have hPL_step : ∀ b s, InvL b s → PL b (calcLLRsLeftBranch spec.layer m lam i s b) := by
            intro b s ⟨_, h2, h3, h4, h5, _, _, h8⟩ hb1 hb2
            obtain ⟨hnb_clean, _, _, _, _, _⟩ :=
              nodeBoundaryInv_splice_rightLLR_step hnode_bnd (fun x ↦ h4 lam x) h5
                (fun c ↦ h8 b c le_rfl)
            have hleft_c : ∀ beta, 1 ≤ beta → beta ≤ 2 ^ (m - lam) →
                ({ s with rightLLR := fun l b' c ↦
                  if l = lam + 1 ∧ b' ≠ b then st.rightLLR l b' c
                  else s.rightLLR l b' c } : SCState).leftLLR lam beta =
                  approxBitLLR spec.layer lam W i hi1 hi2
                    (nodeObsY m lam beta y,
                     prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) :=
              fun beta hb1' hb2' ↦ (h2 lam le_rfl beta).trans (hleft_lam beta hb1' hb2')
            have hright_c : ¬ IsRightSeparated spec.layer m lam i →
                ∀ (hil : i < 2 ^ lam) (beta : ℕ), 1 ≤ beta → beta ≤ 2 ^ (m - lam) → ∀ c,
                  ({ s with rightLLR := fun l b' c ↦
                    if l = lam + 1 ∧ b' ≠ b then st.rightLLR l b' c
                    else s.rightLLR l b' c } : SCState).rightLLR lam beta c =
                    dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil)
                      (nodeObsY m lam beta y,
                       prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) c := by
              intro hrs hil beta hb1' hb2' c
              have hne : ¬ (lam = lam + 1 ∧ beta ≠ b) := fun h ↦ by omega
              dsimp only
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
              exact (h3 lam le_rfl beta c).trans (hright_lam hrs hil beta hb1' hb2' c)
            have hspec := calcLLRsLeftBranch_spec spec hlam_lt hi1 hi2 hcut hW y u _
              hleft_c hright_c hnb_clean b hb1 hb2
            have hcongr := calcLLRsLeftBranch_clean_eq (layers := spec.layer) (m := m) (lam := lam)
              (i := i) (beta := b) s st
            exact ⟨hcongr.1.trans hspec.1,
              fun hrs hil c ↦ (hcongr.2.1 c).trans (hspec.2.1 hrs hil c),
              fun hrs hall hil b₀ c ↦ (hcongr.2.2 b₀ c).trans (hspec.2.2 hrs hall hil b₀ c)⟩
          have hPL_other : ∀ b s a, a < b → InvL b s → PL a s →
              PL a (calcLLRsLeftBranch spec.layer m lam i s b) := by
            intro b s a hab _ hPa ha1 ha2
            have hp := calcLLRsLeftBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
              (i := i) (beta := b) s
            have ha := hPa ha1 ha2
            refine ⟨(hp.2.2.1 (lam + 1) a (Or.inr (by omega))).trans ha.1,
              fun hrs hil c ↦ (hp.2.2.2.1 (lam + 1) a c (Or.inr (by omega))).trans
                (ha.2.1 hrs hil c),
              fun hrs hall hil b₀ c ↦ (hp.2.2.2.2 lam a b₀ c (Or.inr (by omega))).trans
                (ha.2.2 hrs hall hil b₀ c)⟩
          have hL_fold := foldl_range'_fresh_spec InvL hInvL_step PL hPL_step hPL_other
            1 half st hInvL0
          have hstL_pre : NodePreInv spec W y u (lam + 1) (2 * i - 1) stL := by
            rw [NodePreInv_def]
            refine ⟨fun hi1' hi2' beta hb1 hb2 ↦ ?_, ?_⟩
            · have hb_lt : beta < 1 + half := by rw [hpow_m] at hb2; omega
              have hP := hL_fold.2 beta hb1 hb_lt hb1 (by rw [← hpow_m]; exact hb2)
              exact ⟨hP.1, fun hrs hil b ↦ hP.2.1 hrs hil b⟩
            · have hcb : LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i - 1) st := by
                simpa [hcut] using hchild_bnd
              obtain ⟨_, _, _, hL_hlp, _, hL_res, hL_right_gt, _⟩ := hL_fold.1
              exact leftBoundaryInv_of_agree hcb
                (fun l _ _ beta ↦ hL_hlp l beta)
                (fun l hl hlm beta ↦ hL_res l hl hlm beta)
                (fun l hl hlm beta c ↦ hL_right_gt l hl hlm beta c)
          have hhi2_L : 2 * i - 1 ≤ 2 ^ (m - d) := by rw [hmd, Nat.pow_succ]; omega
          have hchildL := ih (by omega) (2 * i - 1) (by omega) hhi2_L stL
            (by simpa [hmd] using hstL_pre)
          have hchildL_pres := decodeNodeAt_preserves_lt_and_llr spec d (2 * i - 1) stL
          rw [NodePostInv_def, hmd] at hchildL
          obtain ⟨hL_lt, hL_left, hL_right, _, _, _, _, _⟩ := hL_fold.1
          have hcopy := foldl_range'_copy_lam_res lam (fun acc beta ↦ acc.res (lam + 1) beta)
            (fun b c s ↦ funext fun beta ↦ by
              dsimp only
              simp only [set2D_apply]
              exact ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega)))
            0 1 half stChildL
          dsimp only at hcopy
          simp only [Nat.add_zero] at hcopy
          have hstAL_eq' : stAfterLeft =
              (List.range' 1 half).foldl (fun acc beta ↦
                { acc with res := set2D acc.res lam beta (acc.res (lam + 1) beta) })
                stChildL := by
            dsimp only [stAfterLeft, betas]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcut)]
          have hstAL_res_lt : ∀ l < lam, ∀ beta, stAfterLeft.res l beta = st.res l beta :=
            fun l hl beta ↦ by
              rw [hstAL_eq', hcopy.1 l beta (by omega), (hchildL.2.2 l (by omega) beta).1,
                (hL_lt l hl beta).1]
          have hstAL_hlp_lt : ∀ l < lam, ∀ beta, stAfterLeft.hlp l beta = st.hlp l beta :=
            fun l hl beta ↦ by
              rw [hstAL_eq', hcopy.2.1 l beta, (hchildL.2.2 l (by omega) beta).2.1,
                (hL_lt l hl beta).2.1]
          have hstAL_left_le : ∀ l ≤ lam, ∀ beta, stAfterLeft.leftLLR l beta = st.leftLLR l beta :=
            fun l hl beta ↦ by
              rw [hstAL_eq', hcopy.2.2.1 l beta, (hchildL.2.2 l (by omega) beta).2.2.1,
                hL_left l hl beta]
          have hstAL_right_le : ∀ l ≤ lam, ∀ beta b,
              stAfterLeft.rightLLR l beta b = st.rightLLR l beta b := fun l hl beta b ↦ by
            rw [hstAL_eq', hcopy.2.2.2.1 l beta b, (hchildL.2.2 l (by omega) beta).2.2.2.1 b,
              hL_right l hl beta b]
          have hstAL_mem_lt : ∀ l < lam, ∀ beta a b,
              stAfterLeft.mem l beta a b = st.mem l beta a b := fun l hl beta a b ↦ by
            rw [hstAL_eq', hcopy.2.2.2.2.1 l beta a b,
              (hchildL.2.2 l (by omega) beta).2.2.2.2 a b, (hL_lt l hl beta).2.2.2.2 a b]
          have hstAL_res_lam : ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
              stAfterLeft.res lam beta =
                if 2 * (i - 1) ∈ L_lay.swapSet then
                  layerVec spec.layer m (m - (lam + 1)) (2 * i - 2) u
                    ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩
                else
                  layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                    ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩ := fun beta hb1 hb2 ↦ by
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_swap), hstAL_eq',
              hcopy.2.2.2.2.2.1 beta hb1 (by omega)]
            exact hchildL.1 (by omega) (by rw [← hmd]; exact hhi2_L) beta hb1
              (by rw [hpow_m]; exact hb2)
          refine ⟨fun l hl beta ↦ ⟨hstAL_res_lt l hl beta, hstAL_hlp_lt l hl beta,
              hstAL_left_le l (by omega) beta, fun b ↦ hstAL_right_le l (by omega) beta b,
              fun a b ↦ hstAL_mem_lt l hl beta a b⟩,
            hstAL_left_le, hstAL_right_le, hstAL_res_lam, ?_, ?_, ?_⟩
          · intro hrs beta hb1 hb2
            refine ⟨?_, fun h2i1 b ↦ ?_⟩
            · rw [hstAL_eq', hcopy.1 (lam + 1) beta (by omega)]
              exact hchildL.1 (by omega) (by rw [← hmd]; exact hhi2_L) beta hb1
                (by rw [hpow_m]; exact hb2)
            · rw [hstAL_eq', hcopy.2.2.2.1 (lam + 1) beta b,
                hchildL_pres.2.1 (lam + 1) (by omega) beta b]
              have hP := hL_fold.2 beta hb1 (by omega) hb1 (by rw [← hpow_m]; exact hb2)
              exact hP.2.1 hrs h2i1 b
          · intro hrs hall2i beta hb1 hb2 hil c
            have hmem_pres : ∀ x y', stAfterLeft.mem lam beta x y' = stL.mem lam beta x y' :=
              fun x y' ↦ by
                rw [hstAL_eq', hcopy.2.2.2.2.1 lam beta x y',
                  (hchildL.2.2 lam (by omega) beta).2.2.2.2 x y']
            rw [hmem_pres (stAfterLeft.res lam beta) c]
            have hP := hL_fold.2 beta hb1 (by omega) hb1 (by rw [← hpow_m]; exact hb2)
            have hPmem := hP.2.2 hrs hall2i hil (stAfterLeft.res lam beta) c
            have hobs_p := Prod.ext_iff.mp
              (stepObsPair_nodeObs spec.layer hlam_lt hi1 hi2 hcut hb1 hb2 y u)
            dsimp only at hobs_p
            rw [hPmem, ← hobs_p.1, ← hobs_p.2]
          · have hlb_al : LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i) stAfterLeft := by
              have hlb_child : LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i) stChildL := by
                have h2i_eq : (2 * i - 1) + 1 = 2 * i := by omega
                simpa [h2i_eq] using hchildL.2.1
              exact leftBoundaryInv_of_agree hlb_child
                (fun l _ _ b ↦ by rw [hstAL_eq', hcopy.2.1 l b])
                (fun l hl _ b ↦ by rw [hstAL_eq', hcopy.1 (l + 1) b (by omega)])
                (fun l _ _ b c ↦ by rw [hstAL_eq', hcopy.2.2.2.1 (l + 1) b c])
            exact hlb_al
        · have hall_prev : 2 * (i - 1) ∈ L_lay.allSet := not_not.mp hcut
          have hi_gt1 : 1 < i := by
            obtain ⟨hpos, _⟩ := L_lay.allSet_bounds_even hall_prev
            omega
          have hstAL_eq' : stAfterLeft =
              (List.range' 1 half).foldl (fun acc beta ↦
                { acc with res := set2D acc.res lam beta (acc.hlp lam beta) }) st := by
            dsimp only [stAfterLeft, betas]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
          have hcopy := foldl_range'_copy_lam_res lam (fun acc beta ↦ acc.hlp lam beta)
            (fun _ _ _ ↦ rfl) 0 1 half st
          dsimp only at hcopy
          simp only [Nat.add_zero] at hcopy
          rw [NodeBoundaryInv_def] at hnode_bnd
          obtain ⟨h_hlp_bnd, _, h_right_bnd⟩ := hnode_bnd hlam_lt hi_gt1 hi2 hpow_m
          have hstAL_res_lam : ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
              stAfterLeft.res lam beta =
                if 2 * (i - 1) ∈ L_lay.swapSet then
                  layerVec spec.layer m (m - (lam + 1)) (2 * i - 2) u
                    ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩
                else
                  layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                    ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩ := fun beta hb1 hb2 ↦ by
            rw [hstAL_eq', hcopy.2.2.2.2.2.1 beta hb1 (by omega)]
            exact h_hlp_bnd hall_prev beta hb1 hb2
          refine ⟨fun l hl beta ↦ ⟨by rw [hstAL_eq', hcopy.1 l beta (by omega)],
              by rw [hstAL_eq', hcopy.2.1 l beta],
              by rw [hstAL_eq', hcopy.2.2.1 l beta],
              fun b ↦ by rw [hstAL_eq', hcopy.2.2.2.1 l beta b],
              fun a b ↦ by rw [hstAL_eq', hcopy.2.2.2.2.1 l beta a b]⟩,
            fun l _ beta ↦ by rw [hstAL_eq', hcopy.2.2.1 l beta],
            fun l _ beta b ↦ by rw [hstAL_eq', hcopy.2.2.2.1 l beta b],
            hstAL_res_lam, ?_, ?_, ?_⟩
          · intro hrs beta hb1 hb2
            obtain ⟨hres_b, hright_b⟩ := h_right_bnd hall_prev hrs beta hb1 hb2
            refine ⟨?_, fun h2i1 b ↦ ?_⟩
            · rw [hstAL_eq', hcopy.1 (lam + 1) beta (by omega)]
              exact hres_b
            · rw [hstAL_eq', hcopy.2.2.2.1 (lam + 1) beta b]
              exact hright_b h2i1 b
          · intro _ hall2i
            exfalso
            have hsep := L_lay.sep_four hall2i hall_prev (by omega)
            omega
          · have hcb : LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i) st := by
              simpa [hall_prev] using hchild_bnd
            exact leftBoundaryInv_of_agree hcb
              (fun l _ _ b ↦ by rw [hstAL_eq', hcopy.2.1 l b])
              (fun l hl _ b ↦ by rw [hstAL_eq', hcopy.1 (l + 1) b (by omega)])
              (fun l _ _ b c ↦ by rw [hstAL_eq', hcopy.2.2.2.1 (l + 1) b c])
      -- Phase 2: Middle branch `(lam + 1, 2 * i)`.
      obtain ⟨hAL_lt, hAL_left, hAL_right, hAL_res, hAL_prev, hAL_mem, hAL_bnd⟩ := hPhase1
      set stM := betas.foldl (calcLLRsMiddleBranch spec.layer m lam i) stAfterLeft
      set stChildM := decodeNodeAt spec d (2 * i) stM
      have hPhase2 :
          (∀ l < lam, ∀ beta,
            stChildM.res l beta = st.res l beta ∧
            stChildM.hlp l beta = st.hlp l beta ∧
            stChildM.leftLLR l beta = st.leftLLR l beta ∧
            (∀ b, stChildM.rightLLR l beta b = st.rightLLR l beta b) ∧
            (∀ a b, stChildM.mem l beta a b = st.mem l beta a b)) ∧
          (∀ l ≤ lam, ∀ beta, stChildM.leftLLR l beta = st.leftLLR l beta) ∧
          (∀ l ≤ lam, ∀ beta b, stChildM.rightLLR l beta b = st.rightLLR l beta b) ∧
          (∀ beta, 1 ≤ beta → beta ≤ half →
            stChildM.res lam beta = stAfterLeft.res lam beta) ∧
          (∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
            stChildM.res (lam + 1) beta =
              layerVec spec.layer m (m - (lam + 1)) (2 * i) u
                ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩) ∧
          (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i) →
            ∀ beta, 1 ≤ beta → beta ≤ half →
            ∀ (hil : 2 * i < 2 ^ (lam + 1)) (b : ZMod 2),
              stChildM.rightLLR (lam + 1) beta b =
                dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i)
                  (by omega) hil)
                  (nodeObsY m (lam + 1) beta y,
                   prefixOf (2 * i) (by omega)
                     (nodeLayerVec spec.layer m (lam + 1) beta u)) b) ∧
          (2 * i ∈ L_lay.allSet →
            ∀ beta, 1 ≤ beta → beta ≤ half →
            ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
              let V := approxDBISubchannel spec.layer lam W i hi1 hil
              let p1 := (nodeObsY m lam beta y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
              let p2 := (nodeObsY m lam (beta + half) y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + half) u))
              stChildM.mem lam beta (stChildM.res lam beta) c =
                if 2 * i ∈ L_lay.swapSet then
                  dbiRightLLR (dbiSwpB V) (p1, p2, stChildM.res lam beta) c
                else
                  dbiRightLLR (dbiAddB V) (p1, p2, stChildM.res lam beta) c) ∧
          LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i + 1) stChildM := by
        let InvM (cur : ℕ) (s : SCState) : Prop :=
          (∀ l < lam, ∀ beta, s.res l beta = stAfterLeft.res l beta ∧
            s.hlp l beta = stAfterLeft.hlp l beta ∧ s.leftLLR l beta = stAfterLeft.leftLLR l beta ∧
            (∀ b, s.rightLLR l beta b = stAfterLeft.rightLLR l beta b) ∧
            (∀ a b, s.mem l beta a b = stAfterLeft.mem l beta a b)) ∧
          (∀ l ≤ lam, ∀ beta, s.leftLLR l beta = stAfterLeft.leftLLR l beta) ∧
          (∀ l ≤ lam, ∀ beta b, s.rightLLR l beta b = stAfterLeft.rightLLR l beta b) ∧
          (∀ l beta, s.res l beta = stAfterLeft.res l beta) ∧
          (∀ l beta, s.hlp l beta = stAfterLeft.hlp l beta) ∧
          (∀ l, lam + 1 ≤ l → l < m → ∀ b c,
            s.rightLLR (l + 1) b c = stAfterLeft.rightLLR (l + 1) b c) ∧
          (∀ a c, cur ≤ a → s.rightLLR (lam + 1) a c = stAfterLeft.rightLLR (lam + 1) a c) ∧
          (∀ a x y', cur ≤ a → s.mem lam a x y' = stAfterLeft.mem lam a x y')
        let PM (beta : ℕ) (s : SCState) : Prop :=
          1 ≤ beta → beta ≤ half →
          let hi2' : 2 * i ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
          s.leftLLR (lam + 1) beta =
            approxBitLLR spec.layer (lam + 1) W (2 * i) (by omega) hi2'
              (nodeObsY m (lam + 1) beta y,
               prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) ∧
          (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i) →
            ∀ (hil : 2 * i < 2 ^ (lam + 1)) (b : ZMod 2),
              s.rightLLR (lam + 1) beta b =
                dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i) (by omega) hil)
                  (nodeObsY m (lam + 1) beta y,
                   prefixOf (2 * i) (by omega)
                     (nodeLayerVec spec.layer m (lam + 1) beta u)) b) ∧
          (2 * i ∈ L_lay.allSet →
            ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
              let V := approxDBISubchannel spec.layer lam W i hi1 hil
              let p1 := (nodeObsY m lam beta y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
              let p2 := (nodeObsY m lam (beta + half) y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + half) u))
              s.mem lam beta (stAfterLeft.res lam beta) c =
                if 2 * i ∈ L_lay.swapSet then
                  dbiRightLLR (dbiSwpB V) (p1, p2, stAfterLeft.res lam beta) c
                else
                  dbiRightLLR (dbiAddB V) (p1, p2, stAfterLeft.res lam beta) c)
        have hInvM0 : InvM 1 stAfterLeft :=
          ⟨fun _ _ _ ↦ ⟨rfl, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
           fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
           fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
        have hInvM_step : ∀ cur s,
            InvM cur s → InvM (cur + 1) (calcLLRsMiddleBranch spec.layer m lam i s cur) := by
          intro cur s ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
          have hp := calcLLRsMiddleBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
            (i := i) (beta := cur) s
          refine ⟨fun l hl beta ↦ ?_, fun l hl beta ↦ ?_, fun l hl beta c ↦ ?_,
            fun l beta ↦ (hp.1 l beta).trans (h4 l beta),
            fun l beta ↦ (hp.2.1 l beta).trans (h5 l beta),
            fun l hl1 hlm b c ↦
              (hp.2.2.2.1 (l + 1) b c (Or.inl (by omega))).trans (h6 l hl1 hlm b c),
            fun a c hac ↦ (hp.2.2.2.1 (lam + 1) a c (Or.inr (by omega))).trans (h7 a c (by omega)),
            fun a x y' ha ↦ (hp.2.2.2.2 lam a x y' (Or.inr (by omega))).trans
              (h8 a x y' (by omega))⟩
          · obtain ⟨r0, h0, l0, ri0, m0⟩ := h1 l hl beta
            exact ⟨(hp.1 l beta).trans r0, (hp.2.1 l beta).trans h0,
              (hp.2.2.1 l beta (Or.inl (by omega))).trans l0,
              fun c ↦ (hp.2.2.2.1 l beta c (Or.inl (by omega))).trans (ri0 c),
              fun x y' ↦ (hp.2.2.2.2 l beta x y' (Or.inl (by omega))).trans (m0 x y')⟩
          · exact (hp.2.2.1 l beta (Or.inl (by omega))).trans (h2 l hl beta)
          · exact (hp.2.2.2.1 l beta c (Or.inl (by omega))).trans (h3 l hl beta c)
        have hPM_step : ∀ b s, InvM b s → PM b (calcLLRsMiddleBranch spec.layer m lam i s b) := by
          intro b s ⟨_, h2, h3, h4, _, _, h7, h8⟩ hb1 hb2
          let s_clean : SCState :=
            { s with rightLLR := fun l b' c ↦
                if l = lam + 1 ∧ b' ≠ b then stAfterLeft.rightLLR l b' c else s.rightLLR l b' c }
          have hleft_c : ∀ beta, 1 ≤ beta → beta ≤ 2 ^ (m - lam) →
              s_clean.leftLLR lam beta =
                approxBitLLR spec.layer lam W i hi1 hi2
                  (nodeObsY m lam beta y,
                   prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) :=
            fun beta hb1' hb2' ↦ (h2 lam le_rfl beta).trans
              ((hAL_left lam le_rfl beta).trans (hleft_lam beta hb1' hb2'))
          have hright_c : ¬ IsRightSeparated spec.layer m lam i →
              ∀ (hil : i < 2 ^ lam) (beta : ℕ), 1 ≤ beta → beta ≤ 2 ^ (m - lam) → ∀ c,
                s_clean.rightLLR lam beta c =
                  dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil)
                    (nodeObsY m lam beta y,
                     prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) c := by
            intro hrs hil beta hb1' hb2' c
            have hne : ¬ (lam = lam + 1 ∧ beta ≠ b) := fun h ↦ by omega
            dsimp only [s_clean]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
            exact (h3 lam le_rfl beta c).trans
              ((hAL_right lam le_rfl beta c).trans (hright_lam hrs hil beta hb1' hb2' c))
          have hres_lam_c : s_clean.res lam b =
              if 2 * (i - 1) ∈ L_lay.swapSet then
                layerVec spec.layer m (m - (lam + 1)) (2 * i - 2) u
                  ⟨b - 1, by rw [hpow_m]; omega⟩
              else
                layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                  ⟨b - 1, by rw [hpow_m]; omega⟩ := by
            change s.res lam b = _
            rw [h4 lam b]
            exact hAL_res b hb1 hb2
          have hprev_c : ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
              s_clean.res (lam + 1) b =
                layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                  ⟨b - 1, by rw [hpow_m]; omega⟩ ∧
              ∀ (h2i1 : 2 * i - 1 < 2 ^ (lam + 1)) (c : ZMod 2),
                s_clean.rightLLR (lam + 1) b c =
                  dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i - 1)
                    (by omega) h2i1)
                    (nodeObsY m (lam + 1) b y,
                     prefixOf (2 * i - 1) (by omega)
                       (nodeLayerVec spec.layer m (lam + 1) b u)) c := by
            intro hrs
            obtain ⟨hrp, hrip⟩ := hAL_prev hrs b hb1 hb2
            refine ⟨(h4 (lam + 1) b).trans hrp, fun h2i1 c ↦ ?_⟩
            dsimp only [s_clean]
            simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
            exact (h7 b c le_rfl).trans (hrip h2i1 c)
          have hmem_c : ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
              2 * i ∈ L_lay.allSet →
              ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
                let V := approxDBISubchannel spec.layer lam W i hi1 hil
                let p1 := (nodeObsY m lam b y,
                  prefixOf i (by omega) (nodeLayerVec spec.layer m lam b u))
                let p2 := (nodeObsY m lam (b + half) y,
                  prefixOf i (by omega) (nodeLayerVec spec.layer m lam (b + half) u))
                s_clean.mem lam b (s_clean.res lam b) c =
                  if 2 * i ∈ L_lay.swapSet then
                    dbiRightLLR (dbiSwpB V) (p1, p2, s_clean.res lam b) c
                  else
                    dbiRightLLR (dbiAddB V) (p1, p2, s_clean.res lam b) c := by
            intro hrs hall2i hil c
            change s.mem lam b (s.res lam b) c = _
            rw [h4 lam b, h8 b _ c le_rfl]
            exact hAL_mem hrs hall2i b hb1 hb2 hil c
          have hspec := calcLLRsMiddleBranch_spec spec hlam_lt hi1 hi2 hW y u s_clean
            hleft_c hright_c b hb1 hb2 hres_lam_c hprev_c hmem_c
          have hcongr := calcLLRsMiddleBranch_clean_eq (layers := spec.layer) (m := m) (lam := lam)
            (i := i) (beta := b) s stAfterLeft
          have hs_res_b : s.res lam b = stAfterLeft.res lam b := h4 lam b
          refine ⟨hcongr.1.trans hspec.1,
            fun hrs hil c ↦ (hcongr.2.1 c).trans (hspec.2.1 hrs hil c),
            fun hall2i hil c ↦ ?_⟩
          refine (hcongr.2.2 (stAfterLeft.res lam b) c).trans ?_
          have hsp := hspec.2.2 hall2i hil c
          rwa [hs_res_b] at hsp
        have hPM_other : ∀ b s a, a < b → InvM b s → PM a s →
            PM a (calcLLRsMiddleBranch spec.layer m lam i s b) := by
          intro b s a hab _ hPa ha1 ha2
          have hp := calcLLRsMiddleBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
            (i := i) (beta := b) s
          have ha := hPa ha1 ha2
          refine ⟨(hp.2.2.1 (lam + 1) a (Or.inr (by omega))).trans ha.1,
            fun hrs hil c ↦ (hp.2.2.2.1 (lam + 1) a c (Or.inr (by omega))).trans
              (ha.2.1 hrs hil c),
            fun hall2i hil c ↦
              (hp.2.2.2.2 lam a (stAfterLeft.res lam a) c (Or.inr (by omega))).trans
                (ha.2.2 hall2i hil c)⟩
        have hM_fold := foldl_range'_fresh_spec InvM hInvM_step PM hPM_step hPM_other
          1 half stAfterLeft hInvM0
        obtain ⟨hM_lt', hM_left', hM_right', hM_res', hM_hlp', hM_right_gt', _, _⟩ := hM_fold.1
        have hstM_pre : NodePreInv spec W y u (lam + 1) (2 * i) stM := by
          rw [NodePreInv_def]
          refine ⟨fun hi1' hi2' beta hb1 hb2 ↦ ?_, ?_⟩
          · have hb_lt : beta < 1 + half := by rw [hpow_m] at hb2; omega
            have hP := hM_fold.2 beta hb1 hb_lt hb1 (by rw [← hpow_m]; exact hb2)
            exact ⟨hP.1, fun hrs hil b ↦ hP.2.1 hrs hil b⟩
          · exact leftBoundaryInv_of_agree hAL_bnd
              (fun l _ _ b ↦ hM_hlp' l b)
              (fun l _ _ b ↦ hM_res' (l + 1) b)
              (fun l hl hlm b c ↦ hM_right_gt' l hl hlm b c)
        have hhi2_M : 2 * i ≤ 2 ^ (m - d) := by rw [hmd, Nat.pow_succ]; omega
        have hchildM := ih (by omega) (2 * i) (by omega) hhi2_M stM (by simpa [hmd] using hstM_pre)
        have hchildM_pres := decodeNodeAt_preserves_lt_and_llr spec d (2 * i) stM
        rw [NodePostInv_def, hmd] at hchildM
        refine ⟨fun l hl beta ↦ ?_, fun l hl beta ↦ ?_, fun l hl beta b ↦ ?_,
          fun beta _ _ ↦ ?_, fun beta hb1 hb2 ↦ ?_, fun hrs beta hb1 hb2 hil b ↦ ?_,
          fun hall2i beta hb1 hb2 hil c ↦ ?_, ?_⟩
        · obtain ⟨r0, h0, l0, ri0, m0⟩ := hchildM.2.2 l (by omega) beta
          obtain ⟨r1, h1, l1, ri1, m1⟩ := hM_lt' l hl beta
          obtain ⟨r2, h2, l2, ri2, m2⟩ := hAL_lt l hl beta
          exact ⟨r0.trans (r1.trans r2), h0.trans (h1.trans h2), l0.trans (l1.trans l2),
            fun b ↦ (ri0 b).trans ((ri1 b).trans (ri2 b)),
            fun a b ↦ (m0 a b).trans ((m1 a b).trans (m2 a b))⟩
        · exact (hchildM.2.2 l (by omega) beta).2.2.1.trans
            ((hM_left' l hl beta).trans (hAL_left l hl beta))
        · exact ((hchildM.2.2 l (by omega) beta).2.2.2.1 b).trans
            ((hM_right' l hl beta b).trans (hAL_right l hl beta b))
        · exact (hchildM.2.2 lam (by omega) beta).1.trans (hM_res' lam beta)
        · exact hchildM.1 (by omega) (by rw [← hmd]; exact hhi2_M) beta hb1
            (by rw [hpow_m]; exact hb2)
        · exact (hchildM_pres.2.1 (lam + 1) (by omega) beta b).trans
            ((hM_fold.2 beta hb1 (by omega) hb1 hb2).2.1 hrs hil b)
        · rw [(hchildM.2.2 lam (by omega) beta).1, hM_res' lam beta,
            (hchildM.2.2 lam (by omega) beta).2.2.2.2 _ c]
          exact (hM_fold.2 beta hb1 (by omega) hb1 hb2).2.2 hall2i hil c
        · exact hchildM.2.1
      -- Phase 3: combine results at layer `lam`, or run right branch `(lam + 1, 2 * i + 1)`.
      obtain ⟨hM_lt, hM_left, hM_right, hM_res_lam, hM_res_child, hM_right_child,
        hM_mem, hM_bnd⟩ := hPhase2
      have hd_lt_m : d < m := by omega
      by_cases h2i : 2 * i ∉ L_lay.allSet
      · have hnot_sw : 2 * i ∉ L_lay.swapSet := fun h ↦ h2i (L_lay.mem_allSet.mpr (Or.inl h))
        have hnot_ad : 2 * i ∉ L_lay.addSet := fun h ↦ h2i (L_lay.mem_allSet.mpr (Or.inr h))
        let stepOri : SCState → ℕ → SCState := fun acc beta ↦
          { acc with
            res := set2D (set2D acc.res lam beta (acc.res lam beta + acc.res (lam + 1) beta))
              lam (beta + half) (acc.res (lam + 1) beta) }
        have hfinal_eq : decodeNodeAt spec (d + 1) i st =
            (List.range' 1 half).foldl stepOri stChildM := by
          rw [decodeNodeAt_succ]
          dsimp only
          change (if 2 * i ∉ L_lay.allSet then _ else _) = _
          rw [ite_eq_left_of_eq_true _ _ (eq_true h2i)]
        have hori := foldl_range'_ori_post half lam 1 half stChildM (by omega) (by omega)
        rw [NodePostInv_def, hfinal_eq]
        refine ⟨fun _ _ beta hb1 hb2 ↦ ?_, ?_, fun l hl beta ↦ ?_⟩
        · by_cases hble : beta ≤ half
          · have hstep := (hori.2.2.2.2.2 beta hb1 (by omega)).1
            rw [hstep, hM_res_lam beta hb1 hble, hAL_res beta hb1 hble,
              hM_res_child beta hb1 hble]
            let idx : Fin (2 ^ d) := ⟨beta - 1, by rw [hpow_d]; omega⟩
            have hlv := (layerVec_succ_eq spec.layer m d i hd_lt_m hi1 hi2 u idx).1
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_sw),
              ite_eq_right_of_eq_false _ _ (eq_false hnot_ad)] at hlv
            have hrhs : layerVec spec.layer m (m - lam) i u ⟨beta - 1, by omega⟩ =
                layerVec spec.layer m (d + 1) i u
                  ⟨idx.val, by
                    have := idx.isLt
                    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : d ≤ d + 1)
                    omega⟩ :=
              layerVec_congr_idx spec.layer m hmlam_d1 i u _ _ rfl
            rw [hrhs]
            by_cases hswp : 2 * (i - 1) ∈ L_lay.swapSet
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hswp)] at hlv ⊢
              rw [layerVec_congr_idx spec.layer m hmd_d (2 * i - 2) u _ idx rfl,
                layerVec_congr_idx spec.layer m hmd_d (2 * i) u _ idx rfl]
              exact hlv.symm
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hswp)] at hlv ⊢
              rw [layerVec_congr_idx spec.layer m hmd_d (2 * i - 1) u _ idx rfl,
                layerVec_congr_idx spec.layer m hmd_d (2 * i) u _ idx rfl]
              exact hlv.symm
          · have hb_ge : half + 1 ≤ beta := by omega
            have hle_sum : beta ≤ half + half := hpow2 ▸ hb2
            set a := beta - half
            have ha1 : 1 ≤ a := by omega
            have ha2 : a ≤ half := by omega
            have hah : a + half = beta := by omega
            have hstep := (hori.2.2.2.2.2 a ha1 (by omega)).2
            rw [hah] at hstep
            rw [hstep, hM_res_child a ha1 ha2]
            let idx : Fin (2 ^ d) := ⟨a - 1, by rw [hpow_d]; omega⟩
            have hlv := (layerVec_succ_eq spec.layer m d i hd_lt_m hi1 hi2 u idx).2
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_sw),
              ite_eq_right_of_eq_false _ _ (eq_false hnot_ad)] at hlv
            have hrhs : layerVec spec.layer m (m - lam) i u ⟨beta - 1, by omega⟩ =
                layerVec spec.layer m (d + 1) i u
                  ⟨idx.val + 2 ^ d, by have := idx.isLt; rw [Nat.pow_succ]; omega⟩ :=
              layerVec_congr_idx spec.layer m hmlam_d1 i u _ _
                (by dsimp only [idx]; rw [hpow_d]; omega)
            rw [hrhs, layerVec_congr_idx spec.layer m hmd_d (2 * i) u _ idx rfl]
            exact hlv.symm
        · have hlb_post : LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i + 1)
              ((List.range' 1 half).foldl stepOri stChildM) :=
            leftBoundaryInv_of_agree hM_bnd
              (fun l _ _ b ↦ hori.2.1 l b)
              (fun l hl _ b ↦ hori.1 (l + 1) b (by omega))
              (fun l _ _ b c ↦ hori.2.2.2.1 (l + 1) b c)
          have hnode_i1 : NodeBoundaryInv spec.layer m W y u lam (i + 1)
              ((List.range' 1 half).foldl stepOri stChildM) := by
            refine nodeBoundaryInv_of_child hi1
              (fun hall ↦ False.elim (h2i hall))
              (fun _ hrs beta hb1 hb2 ↦ ⟨?_, fun h2i_lt b ↦ ?_⟩)
              (fun hall ↦ False.elim (h2i hall))
            · rw [hori.1 (lam + 1) beta (by omega)]
              exact hM_res_child beta hb1 hb2
            · rw [hori.2.2.2.1 (lam + 1) beta b]
              exact hM_right_child hrs beta hb1 hb2 h2i_lt b
          exact leftBoundaryInv_succ_from_child hnode_i1
            (by rwa [ite_eq_right_of_eq_false _ _ (eq_false h2i)])
        · exact ⟨(hori.1 l beta (by omega)).trans (hM_lt l hl beta).1,
            (hori.2.1 l beta).trans (hM_lt l hl beta).2.1,
            (hori.2.2.1 l beta).trans (hM_lt l hl beta).2.2.1,
            fun b ↦ (hori.2.2.2.1 l beta b).trans ((hM_lt l hl beta).2.2.2.1 b),
            fun a b ↦ (hori.2.2.2.2.1 l beta a b).trans ((hM_lt l hl beta).2.2.2.2 a b)⟩
      · have hall2i : 2 * i ∈ L_lay.allSet := not_not.mp h2i
        have hil : i < 2 ^ lam := by
          obtain ⟨_, hlt, _⟩ := L_lay.allSet_bounds_even hall2i
          rw [Nat.pow_succ] at hlt; omega
        have h2i1_lt : 2 * i + 1 < 2 ^ (lam + 1) := two_mul_add_one_lt_of_mem_allSet L_lay hall2i
        have hnot_prev : 2 * (i - 1) ∉ L_lay.allSet := by
          intro hprev
          have hsep := L_lay.sep_four hall2i hprev (by omega)
          omega
        have hnot_prev_sw : 2 * (i - 1) ∉ L_lay.swapSet := fun h ↦
          hnot_prev (L_lay.mem_allSet.mpr (Or.inl h))
        have hM_res1 : ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
            stChildM.res lam beta =
              layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩ := by
          intro beta hb1 hb2
          rw [hM_res_lam beta hb1 hb2, hAL_res beta hb1 hb2,
            ite_eq_right_of_eq_false _ _ (eq_false hnot_prev_sw)]
        set stCopyM := betas.foldl (fun s beta ↦
          { s with res := set2D s.res lam (beta + half) (s.res (lam + 1) beta) }) stChildM
        set stR := betas.foldl (calcLLRsRightBranch spec.layer m lam i) stCopyM
        set stChildR := decodeNodeAt spec d (2 * i + 1) stR
        let stepLast : SCState → ℕ → SCState := fun acc beta ↦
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
        have hfinal_eq : decodeNodeAt spec (d + 1) i st =
            (List.range' 1 half).foldl stepLast stChildR := by
          rw [decodeNodeAt_succ]
          dsimp only
          change (if 2 * i ∉ L_lay.allSet then _ else _) = _
          rw [ite_eq_right_of_eq_false _ _ (eq_false h2i)]
        have hcopyM := foldl_range'_copy_lam_res lam (fun acc beta ↦ acc.res (lam + 1) beta)
          (fun b c s ↦ funext fun beta ↦ by
            dsimp only
            simp only [set2D_apply]
            exact ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by omega)))
          half 1 half stChildM
        dsimp only at hcopyM
        have hcopyM_res1 : ∀ beta, 1 ≤ beta → beta ≤ half →
            stCopyM.res lam beta = stChildM.res lam beta := fun beta hb1 _ ↦
          hcopyM.2.2.2.2.2.2 beta (Or.inl (by omega))
        have hcopyM_res2 : ∀ beta, 1 ≤ beta → beta ≤ half →
            stCopyM.res lam (beta + half) = stChildM.res (lam + 1) beta := fun beta hb1 hb2 ↦
          hcopyM.2.2.2.2.2.1 beta hb1 (by omega)
        let InvR (s : SCState) : Prop :=
          (∀ l < lam, ∀ beta,
            s.res l beta = st.res l beta ∧
            s.hlp l beta = st.hlp l beta ∧
            s.leftLLR l beta = st.leftLLR l beta ∧
            (∀ b, s.rightLLR l beta b = st.rightLLR l beta b) ∧
            (∀ a b, s.mem l beta a b = st.mem l beta a b)) ∧
          (∀ l ≤ lam, ∀ beta, s.leftLLR l beta = st.leftLLR l beta) ∧
          (∀ l ≤ lam, ∀ beta b, s.rightLLR l beta b = st.rightLLR l beta b) ∧
          (∀ l beta, s.res l beta = stCopyM.res l beta) ∧
          (∀ l beta, s.hlp l beta = stCopyM.hlp l beta) ∧
          (∀ l, lam + 1 ≤ l → l < m → ∀ b c,
            s.rightLLR (l + 1) b c = stCopyM.rightLLR (l + 1) b c) ∧
          (∀ l beta x y', s.mem l beta x y' = stCopyM.mem l beta x y')
        let PR (beta : ℕ) (s : SCState) : Prop :=
          1 ≤ beta → beta ≤ half →
          s.leftLLR (lam + 1) beta =
            approxBitLLR spec.layer (lam + 1) W (2 * i + 1) (by omega) h2i1_lt.le
              (nodeObsY m (lam + 1) beta y,
               prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) ∧
          (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i + 1) →
            ∀ b : ZMod 2,
              s.rightLLR (lam + 1) beta b =
                dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i + 1)
                  (by omega) h2i1_lt)
                  (nodeObsY m (lam + 1) beta y,
                   prefixOf (2 * i + 1) (by omega)
                     (nodeLayerVec spec.layer m (lam + 1) beta u)) b)
        have hInvR0 : InvR stCopyM := by
          refine ⟨fun l hl beta ↦ ?_, fun l hl beta ↦ ?_, fun l hl beta b ↦ ?_,
            fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
          · obtain ⟨r0, h0, l0, ri0, m0⟩ := hM_lt l hl beta
            exact ⟨(hcopyM.1 l beta (by omega)).trans r0, (hcopyM.2.1 l beta).trans h0,
              (hcopyM.2.2.1 l beta).trans l0,
              fun b ↦ (hcopyM.2.2.2.1 l beta b).trans (ri0 b),
              fun a b ↦ (hcopyM.2.2.2.2.1 l beta a b).trans (m0 a b)⟩
          · exact (hcopyM.2.2.1 l beta).trans (hM_left l hl beta)
          · exact (hcopyM.2.2.2.1 l beta b).trans (hM_right l hl beta b)
        have hInvR_step : ∀ s cur,
            InvR s → InvR (calcLLRsRightBranch spec.layer m lam i s cur) := by
          intro s cur ⟨h1, h2, h3, h4, h5, h6, h7⟩
          have hp := calcLLRsRightBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
            (i := i) (beta := cur) s
          refine ⟨fun l hl beta ↦ ?_, fun l hl beta ↦ ?_, fun l hl beta b ↦ ?_,
            fun l beta ↦ (hp.1 l beta).trans (h4 l beta),
            fun l beta ↦ (hp.2.1 l beta).trans (h5 l beta),
            fun l hl1 hlm b c ↦
              (hp.2.2.2.1 (l + 1) b c (Or.inl (by omega))).trans (h6 l hl1 hlm b c),
            fun l beta x y' ↦ (hp.2.2.2.2 l beta x y').trans (h7 l beta x y')⟩
          · obtain ⟨r0, h0, l0, ri0, m0⟩ := h1 l hl beta
            exact ⟨(hp.1 l beta).trans r0, (hp.2.1 l beta).trans h0,
              (hp.2.2.1 l beta (Or.inl (by omega))).trans l0,
              fun b ↦ (hp.2.2.2.1 l beta b (Or.inl (by omega))).trans (ri0 b),
              fun a b ↦ (hp.2.2.2.2 l beta a b).trans (m0 a b)⟩
          · exact (hp.2.2.1 l beta (Or.inl (by omega))).trans (h2 l hl beta)
          · exact (hp.2.2.2.1 l beta b (Or.inl (by omega))).trans (h3 l hl beta b)
        have hPR_step : ∀ s b, InvR s → PR b (calcLLRsRightBranch spec.layer m lam i s b) := by
          intro s b ⟨_, _, h3, h4, _, _, h7⟩ hb1 hb2
          have hright_c : ¬ IsRightSeparated spec.layer m lam i →
              ∀ (hil' : i < 2 ^ lam) (beta : ℕ), 1 ≤ beta → beta ≤ 2 ^ (m - lam) → ∀ c : ZMod 2,
                s.rightLLR lam beta c =
                  dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil')
                    (nodeObsY m lam beta y,
                     prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) c :=
            fun hrs hil' beta hb1' hb2' c ↦
              (h3 lam le_rfl beta c).trans (hright_lam hrs hil' beta hb1' hb2' c)
          have hres1_c : s.res lam b =
              layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                ⟨b - 1, by rw [hpow_m]; omega⟩ :=
            (h4 lam b).trans ((hcopyM_res1 b hb1 hb2).trans (hM_res1 b hb1 hb2))
          have hres2_c : s.res lam (b + half) =
              layerVec spec.layer m (m - (lam + 1)) (2 * i) u
                ⟨b - 1, by rw [hpow_m]; omega⟩ :=
            (h4 lam (b + half)).trans ((hcopyM_res2 b hb1 hb2).trans (hM_res_child b hb1 hb2))
          have hmem_c : ∀ (hil' : i < 2 ^ lam) (c : ZMod 2),
              let V := approxDBISubchannel spec.layer lam W i hi1 hil'
              let p1 := (nodeObsY m lam b y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam b u))
              let p2 := (nodeObsY m lam (b + half) y,
                prefixOf i (by omega) (nodeLayerVec spec.layer m lam (b + half) u))
              s.mem lam b (s.res lam b) c =
                if 2 * i ∈ L_lay.swapSet then
                  dbiRightLLR (dbiSwpB V) (p1, p2, s.res lam b) c
                else
                  dbiRightLLR (dbiAddB V) (p1, p2, s.res lam b) c := by
            intro hil' c
            have hs_res : s.res lam b = stChildM.res lam b :=
              (h4 lam b).trans (hcopyM_res1 b hb1 hb2)
            rw [hs_res, h7 lam b (stChildM.res lam b) c,
              hcopyM.2.2.2.2.1 lam b (stChildM.res lam b) c]
            exact hM_mem hall2i b hb1 hb2 hil' c
          exact calcLLRsRightBranch_spec spec hlam_lt hi1 hall2i hW y u s
            hright_c b hb1 hb2 hres1_c hres2_c hmem_c
        have hPR_other : ∀ s b a, a ≠ b → InvR s → PR a s →
            PR a (calcLLRsRightBranch spec.layer m lam i s b) := by
          intro s b a hab _ hPa ha1 ha2
          have hp := calcLLRsRightBranch_preserves (layers := spec.layer) (m := m) (lam := lam)
            (i := i) (beta := b) s
          have ha := hPa ha1 ha2
          exact ⟨(hp.2.2.1 (lam + 1) a (Or.inr hab)).trans ha.1,
            fun hrs c ↦ (hp.2.2.2.1 (lam + 1) a c (Or.inr hab)).trans (ha.2 hrs c)⟩
        have hR_fold := foldl_range'_spec InvR hInvR_step PR hPR_step hPR_other
          1 half stCopyM hInvR0
        obtain ⟨hR_lt, hR_left, hR_right, hR_res, hR_hlp, hR_right_gt, hR_mem⟩ := hR_fold.1
        have hstR_pre : NodePreInv spec W y u (lam + 1) (2 * i + 1) stR := by
          rw [NodePreInv_def]
          refine ⟨fun _ _ beta hb1 hb2 ↦ ?_, ?_⟩
          · have hb_lt : beta < 1 + half := by rw [hpow_m] at hb2; omega
            have hP := hR_fold.2 beta hb1 hb_lt hb1 (by rw [← hpow_m]; exact hb2)
            exact ⟨hP.1, fun hrs _ b ↦ hP.2 hrs b⟩
          · exact leftBoundaryInv_of_agree hM_bnd
              (fun l _ _ b ↦ (hR_hlp l b).trans (hcopyM.2.1 l b))
              (fun l _ _ b ↦ (hR_res (l + 1) b).trans (hcopyM.1 (l + 1) b (by omega)))
              (fun l hl hlm b c ↦ (hR_right_gt l hl hlm b c).trans (hcopyM.2.2.2.1 (l + 1) b c))
        have hhi2_R : 2 * i + 1 ≤ 2 ^ (m - d) := by rw [hmd]; exact h2i1_lt.le
        have hchildR := ih (by omega) (2 * i + 1) (by omega) hhi2_R stR
          (by simpa [hmd] using hstR_pre)
        have hchildR_pres := decodeNodeAt_preserves_lt_and_llr spec d (2 * i + 1) stR
        rw [NodePostInv_def, hmd] at hchildR
        have hchildR_res1 : ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
            stChildR.res lam beta =
              layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
                ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩ := by
          intro beta hb1 hb2
          rw [(hchildR.2.2 lam (by omega) beta).1, hR_res lam beta,
            hcopyM_res1 beta hb1 hb2, hM_res1 beta hb1 hb2]
        have hchildR_res2 : ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
            stChildR.res lam (beta + half) =
              layerVec spec.layer m (m - (lam + 1)) (2 * i) u
                ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩ := by
          intro beta hb1 hb2
          rw [(hchildR.2.2 lam (by omega) (beta + half)).1, hR_res lam (beta + half),
            hcopyM_res2 beta hb1 hb2, hM_res_child beta hb1 hb2]
        have hchildR_res3 : ∀ (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ half),
            stChildR.res (lam + 1) beta =
              layerVec spec.layer m (m - (lam + 1)) (2 * i + 1) u
                ⟨beta - 1, sub_one_lt_of_eq hb1 hb2 hpow_m⟩ := by
          intro beta hb1 hb2
          exact hchildR.1 (by omega) (by rw [← hmd]; exact hhi2_R) beta hb1
            (by rw [hpow_m]; exact hb2)
        have hlast := foldl_range'_abs_last_post (lam := lam) (i := i) (half := half)
          L_lay 1 half stChildR (by omega) (by omega)
        rw [NodePostInv_def, hfinal_eq]
        refine ⟨fun _ _ beta hb1 hb2 ↦ ?_, ?_, fun l hl beta ↦ ?_⟩
        · by_cases hble : beta ≤ half
          · have hstep := hlast.2.2.2.2.2 beta hb1 (by omega)
            let idx : Fin (2 ^ d) := ⟨beta - 1, by rw [hpow_d]; omega⟩
            have hlv := (layerVec_succ_eq spec.layer m d i hd_lt_m hi1 hi2 u idx).1
            have hrhs : layerVec spec.layer m (m - lam) i u ⟨beta - 1, by omega⟩ =
                layerVec spec.layer m (d + 1) i u
                  ⟨idx.val, by
                    have := idx.isLt
                    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : d ≤ d + 1)
                    omega⟩ :=
              layerVec_congr_idx spec.layer m hmlam_d1 i u _ _ rfl
            rw [hrhs]
            by_cases hsw : 2 * i ∈ L_lay.swapSet
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hsw)] at hstep hlv
              rw [hstep.1, hchildR_res1 beta hb1 hble, hchildR_res3 beta hb1 hble,
                layerVec_congr_idx spec.layer m hmd_d (2 * i - 1) u _ idx rfl,
                layerVec_congr_idx spec.layer m hmd_d (2 * i + 1) u _ idx rfl]
              exact hlv.symm
            · have ha : 2 * i ∈ L_lay.addSet := by
                rcases L_lay.mem_allSet.mp hall2i with h | h
                · exact False.elim (hsw h)
                · exact h
              rw [ite_eq_right_of_eq_false _ _ (eq_false hsw)] at hstep hlv
              rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hlv
              rw [hstep.1, hchildR_res1 beta hb1 hble, hchildR_res2 beta hb1 hble,
                hchildR_res3 beta hb1 hble,
                layerVec_congr_idx spec.layer m hmd_d (2 * i - 1) u _ idx rfl,
                layerVec_congr_idx spec.layer m hmd_d (2 * i) u _ idx rfl,
                layerVec_congr_idx spec.layer m hmd_d (2 * i + 1) u _ idx rfl]
              exact hlv.symm
          · have hb_ge : half + 1 ≤ beta := by omega
            have hle_sum : beta ≤ half + half := hpow2 ▸ hb2
            set a := beta - half
            have ha1 : 1 ≤ a := by omega
            have ha2 : a ≤ half := by omega
            have hah : a + half = beta := by omega
            have hstep := hlast.2.2.2.2.2 a ha1 (by omega)
            let idx : Fin (2 ^ d) := ⟨a - 1, by rw [hpow_d]; omega⟩
            have hlv := (layerVec_succ_eq spec.layer m d i hd_lt_m hi1 hi2 u idx).2
            have hrhs : layerVec spec.layer m (m - lam) i u ⟨beta - 1, by omega⟩ =
                layerVec spec.layer m (d + 1) i u
                  ⟨idx.val + 2 ^ d, by have := idx.isLt; rw [Nat.pow_succ]; omega⟩ :=
              layerVec_congr_idx spec.layer m hmlam_d1 i u _ _
                (by dsimp only [idx]; rw [hpow_d]; omega)
            rw [hrhs]
            by_cases hsw : 2 * i ∈ L_lay.swapSet
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hsw)] at hstep hlv
              have hres_eq := hstep.2.1
              rw [hah] at hres_eq
              rw [hres_eq, hchildR_res3 a ha1 ha2,
                layerVec_congr_idx spec.layer m hmd_d (2 * i + 1) u _ idx rfl]
              exact hlv.symm
            · have ha : 2 * i ∈ L_lay.addSet := by
                rcases L_lay.mem_allSet.mp hall2i with h | h
                · exact False.elim (hsw h)
                · exact h
              rw [ite_eq_right_of_eq_false _ _ (eq_false hsw)] at hstep hlv
              rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hlv
              have hres_eq : (List.foldl stepLast stChildR (List.range' 1 half)).res lam beta =
                  layerVec spec.layer m (m - (lam + 1)) (2 * i) u
                    ⟨a - 1, sub_one_lt_of_eq ha1 ha2 hpow_m⟩ +
                  layerVec spec.layer m (m - (lam + 1)) (2 * i + 1) u
                    ⟨a - 1, sub_one_lt_of_eq ha1 ha2 hpow_m⟩ := by
                rw [← hah, hstep.2.1, hchildR_res2 a ha1 ha2, hchildR_res3 a ha1 ha2]
              rw [hres_eq, layerVec_congr_idx spec.layer m hmd_d (2 * i) u _ idx rfl,
                layerVec_congr_idx spec.layer m hmd_d (2 * i + 1) u _ idx rfl]
              exact hlv.symm
        · have hlb_childR : LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i + 2) stChildR := by
            have h2i2_eq : (2 * i + 1) + 1 = 2 * i + 2 := by omega
            simpa [h2i2_eq] using hchildR.2.1
          have hlb_post : LeftBoundaryInv spec.layer m W y u (lam + 1) (2 * i + 2)
              ((List.range' 1 half).foldl stepLast stChildR) :=
            leftBoundaryInv_of_agree hlb_childR
              (fun l hl _ b ↦ hlast.2.1 l b (by omega))
              (fun l _ _ b ↦ hlast.1 (l + 1) b (by omega))
              (fun l _ _ b c ↦ hlast.2.2.2.1 (l + 1) b c)
          have hnode_i1 : NodeBoundaryInv spec.layer m W y u lam (i + 1)
              ((List.range' 1 half).foldl stepLast stChildR) := by
            refine nodeBoundaryInv_of_child hi1 (fun _ beta hb1 hb2 ↦ ?_)
              (fun hnot ↦ False.elim (hnot hall2i))
              (fun _ hrs beta hb1 hb2 ↦ ⟨?_, fun _ b ↦ ?_⟩)
            · have hstep := hlast.2.2.2.2.2 beta hb1 (by omega)
              by_cases hsw : 2 * i ∈ L_lay.swapSet
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hsw)] at hstep ⊢
                exact hstep.2.2.trans (hchildR_res2 beta hb1 hb2)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hsw)] at hstep ⊢
                exact hstep.2.2.trans (hchildR_res3 beta hb1 hb2)
            · rw [hlast.1 (lam + 1) beta (by omega)]
              exact hchildR_res3 beta hb1 hb2
            · rw [hlast.2.2.2.1 (lam + 1) beta b,
                hchildR_pres.2.1 (lam + 1) (by omega) beta b]
              exact (hR_fold.2 beta hb1 (by omega) hb1 hb2).2 hrs b
          exact leftBoundaryInv_succ_from_child hnode_i1
            (by rwa [ite_eq_left_of_eq_true _ _ (eq_true hall2i)])
        · obtain ⟨r0, h0, l0, ri0, m0⟩ := hchildR.2.2 l (by omega) beta
          obtain ⟨r1, h1, l1, ri1, m1⟩ := hR_lt l hl beta
          exact ⟨(hlast.1 l beta (by omega)).trans (r0.trans r1),
            (hlast.2.1 l beta (by omega)).trans (h0.trans h1),
            (hlast.2.2.1 l beta).trans (l0.trans l1),
            fun b ↦ (hlast.2.2.2.1 l beta b).trans ((ri0 b).trans (ri1 b)),
            fun a b ↦ (hlast.2.2.2.2.1 l beta a b).trans ((m0 a b).trans (m1 a b))⟩

end Papers.arxiv_2601_10808
