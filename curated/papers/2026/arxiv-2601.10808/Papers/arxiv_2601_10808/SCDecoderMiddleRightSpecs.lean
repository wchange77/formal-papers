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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Middle- and Right-Branch LLR Specifications for the Recursive SC Decoder

This module completes the branch LLR specifications of Section 3.4 in Mikhail Chernikov and
Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`)
for Algorithms 4 and 5:

1. **Middle-branch specification**: `calcLLRsMiddleBranch_spec` (Algorithm 4), establishing
$\LeftLLR[\lambda+1, \beta]$,
   $\RightLLR[\lambda+1, \beta][0..1]$ (when $(\lambda+1, 2i)$ is not right-separated), and
   $\Mem[\lambda, \beta][r_1, 0..1]$ (when $2i \in \mathcal{I}^{(\lambda+1)}$), including the
   rightmost phase $i = 2^\lambda$.
2. **Right-branch specification**: `calcLLRsRightBranch_spec` (Algorithm 5), establishing
$\LeftLLR[\lambda+1, \beta]$ and
   $\RightLLR[\lambda+1, \beta][0..1]$ (when $(\lambda+1, 2i+1)$ is not right-separated) for
   $2i \in \mathcal{I}^{(\lambda+1)}$.

## Main declarations

* `Papers.arxiv_2601_10808.calcLLRsMiddleBranch_spec`
* `Papers.arxiv_2601_10808.calcLLRsRightBranch_spec`

## Source correspondence

* Section 3.4, Algorithm 4: `calcLLRsMiddleBranch_spec`
  (formalizing the repaired line 668 reuse read using `Res[\lambda+1, \beta]`; see
  `SCDecoder.lean` and `Papers/arxiv_2601_10808/README.md`, `## Formalization Notes`).
* Section 3.4, Algorithm 5: `calcLLRsRightBranch_spec`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem approxBitLLR_congr_idx {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1₁ : 1 ≤ i₁) (h2₁ : i₁ ≤ 2 ^ m)
    (h1₂ : 1 ≤ i₂) (h2₂ : i₂ ≤ 2 ^ m)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    approxBitLLR layers m W i₁ h1₁ h2₁ (y, prefixOf i₁ (by omega) u) =
      approxBitLLR layers m W i₂ h1₂ h2₂ (y, prefixOf i₂ (by omega) u) := by
  subst hi
  rfl

private theorem approxBitLLR_lam0_two {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) {W : ZMod 2 → Y → ℝ}
    (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ 1) → Y) (v : Fin (2 ^ 1) → ZMod 2) :
    approxBitLLR layers 1 W 2 (by omega) (by decide)
        (y, prefixOf 2 (by decide) v) =
      llrCheckNode
        (Real.log (W 0 (y 0) / W 1 (y 0)))
        (Real.log (W 0 (y 1) / W 1 (y 1)))
        (v 0) := by
  have hpos0 := hW 0 (y 0)
  have hpos1 := hW 1 (y 0)
  have hpos2 := hW 0 (y 1)
  have hpos3 := hW 1 (y 1)
  have hsub : ∀ b : ZMod 2,
      approxBitSubchannel layers 1 W 2 (by omega) (by decide) b
          (y, prefixOf 2 (by decide) v) =
        W (v 0 + b) (y 0) * W b (y 1) := by
    intro b
    have hv0 : v ⟨1 - 1, by omega⟩ = v 0 := rfl
    rw [approxBitSubchannel_succ_eq_approxDBISubchannel layers 1 W 1 le_rfl (by decide) v b y,
      approxDBISubchannel_one, hv0]
  rw [approxBitLLR_def, hsub 0, hsub 1,
    llrCheckNode_log_div hpos0 hpos1 hpos2 hpos3 (v 0)]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (v 0) with hv | hv
  · simp [hv]
  · simp [hv, h11]

private theorem cutPrefix_prefixOf_succ {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k + 1 ≤ n)
    (v : Fin n → ZMod 2) :
    cutPrefix (2 * k - 1) (by omega) (prefixOf (2 * k + 1) (by omega) v) =
      prefixOf (2 * k) (by omega) v := by
  ext j
  rw [cutPrefix_apply, prefixOf_apply, prefixOf_apply]

/-! ### Middle-Branch LLR Specification (Algorithm 4) -/

/-- Specification of Algorithm 4 (`calcLLRsMiddleBranch`):
for $1 \le i \le 2^\lambda$ and $1 \le \beta \le 2^{m-\lambda-1}$, computes
$\LeftLLR[\lambda+1, \beta]$, $\RightLLR[\lambda+1, \beta][0..1]$ (when $(\lambda+1, 2i)$ is
not right-separated), and $\Mem[\lambda, \beta][\Res[\lambda,\beta], 0..1]$ (when
$2i \in \mathcal{I}^{(\lambda+1)}$). -/
theorem calcLLRsMiddleBranch_spec {Y : Type*} {m lam i : ℕ} (spec : ABSCodeSpec m)
    (hlam : lam < m) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ lam)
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
    (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1))
    (hres_lam :
      st.res lam beta =
        if 2 * (i - 1) ∈ (spec.layer (lam + 1)).swapSet then
          layerVec spec.layer m (m - (lam + 1)) (2 * i - 2) u
            ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩
        else
          layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
            ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩)
    (hprev_node :
      ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
      st.res (lam + 1) beta =
        layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
          ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩ ∧
      ∀ (h2i1 : 2 * i - 1 < 2 ^ (lam + 1)) (b : ZMod 2),
        st.rightLLR (lam + 1) beta b =
          dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i - 1) (by omega) h2i1)
            (nodeObsY m (lam + 1) beta y,
             prefixOf (2 * i - 1) (by omega)
               (nodeLayerVec spec.layer m (lam + 1) beta u)) b)
    (hmem_prev :
      ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) →
      2 * i ∈ (spec.layer (lam + 1)).allSet →
      ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
        let V := approxDBISubchannel spec.layer lam W i hi1 hil
        let p1 := (nodeObsY m lam beta y,
          prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        let p2 := (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
          prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
        st.mem lam beta (st.res lam beta) c =
          if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
            dbiRightLLR (dbiSwpB V) (p1, p2, st.res lam beta) c
          else
            dbiRightLLR (dbiAddB V) (p1, p2, st.res lam beta) c) :
    let st' := calcLLRsMiddleBranch spec.layer m lam i st beta
    have hi2' : 2 * i ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
    st'.leftLLR (lam + 1) beta =
      approxBitLLR spec.layer (lam + 1) W (2 * i) (by omega) hi2'
        (nodeObsY m (lam + 1) beta y,
         prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) ∧
    (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i) →
      ∀ (hil : 2 * i < 2 ^ (lam + 1)) (b : ZMod 2),
        st'.rightLLR (lam + 1) beta b =
          dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i) (by omega) hil)
            (nodeObsY m (lam + 1) beta y,
             prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b) ∧
    (2 * i ∈ (spec.layer (lam + 1)).allSet →
      ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
        let V := approxDBISubchannel spec.layer lam W i hi1 hil
        let p1 := (nodeObsY m lam beta y,
          prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        let p2 := (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
          prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
        st'.mem lam beta (st.res lam beta) c =
          if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
            dbiRightLLR (dbiSwpB V) (p1, p2, st.res lam beta) c
          else
            dbiRightLLR (dbiAddB V) (p1, p2, st.res lam beta) c) := by
  intro st' hi2'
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
  have hobs := stepObsOddPair_nodeObs spec.layer hlam hi1 hi2 hb1 hb2 y u
  have hLL : st.leftLLR lam beta =
      approxBitLLR spec.layer lam W i hi1 hi2
        (nodeObsY m lam beta y, prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) :=
    hleft beta hb1 hbeta1_le
  have hLR : st.leftLLR lam (beta + 2 ^ (m - lam - 1)) =
      approxBitLLR spec.layer lam W i hi1 hi2
        (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
         prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u)) :=
    hleft _ hbeta'_1 hbeta'_le
  let p1 := (nodeObsY m lam beta y,
    prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
  let p2 := (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
    prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
  let r1 := st.res lam beta
  let L_val := llrCheckNode (st.leftLLR lam beta) (st.leftLLR lam (beta + 2 ^ (m - lam - 1))) r1
  let R0_val := llrMinSum (st.rightLLR lam beta r1) (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 0)
  let R1_val :=
    llrMinSum (st.rightLLR lam beta (r1 + 1)) (st.rightLLR lam (beta + 2 ^ (m - lam - 1)) 1)
  let st1 : SCState :=
    if IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) ∧
        2 * i ∈ (spec.layer (lam + 1)).allSet then
      if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
        let m0 := L_val + min 0 R0_val - min 0 R1_val
        let m1 := L_val - max 0 R0_val + max 0 R1_val
        { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
      else
        let m0 := L_val + min 0 R0_val + max 0 R1_val
        let m1 := -L_val + max 0 R0_val + min 0 R1_val
        { st with mem := set4D (set4D st.mem lam beta r1 0 m0) lam beta r1 1 m1 }
    else
      st
  have hst1_right : ∀ l b c, st1.rightLLR l b c = st.rightLLR l b c := fun l b c ↦ by
    dsimp only [st1]; split_ifs <;> rfl
  have hmem_st1 :
      2 * i ∈ (spec.layer (lam + 1)).allSet →
      ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
        st1.mem lam beta r1 c =
          if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
            dbiRightLLR (dbiSwpB (approxDBISubchannel spec.layer lam W i hi1 hil))
              (p1, p2, r1) c
          else
            dbiRightLLR (dbiAddB (approxDBISubchannel spec.layer lam W i hi1 hil))
              (p1, p2, r1) c := by
    intro hall2i hil c
    by_cases hrs : IsRightSeparated spec.layer m (lam + 1) (2 * i - 1)
    · have hnot_rs_lam : ¬ IsRightSeparated spec.layer m lam i := fun hrs_lam ↦
        (isRightSeparated_of_lt spec.layer hlam i).mp hrs_lam |>.1 hall2i
      have hRL1 := hright hnot_rs_lam hil beta hb1 hbeta1_le
      have hRL2 := hright hnot_rs_lam hil (beta + 2 ^ (m - lam - 1)) hbeta'_1 hbeta'_le
      have hL1 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil p1
      have hL2 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil p2
      have hposV := approxDBISubchannel_pos spec.layer lam hW i hi1 hil
      have horL := llr_dbiOriB hposV p1 p2 r1
      have horR0 := rightLLR_dbiOriB hposV p1 p2 r1 0
      have horR1 := rightLLR_dbiOriB hposV p1 p2 r1 1
      rw [add_zero] at horR0
      have hL_eq : L_val = dbiLeftLLR (dbiOriB (approxDBISubchannel spec.layer lam W i hi1 hil))
          (p1, p2, r1) := by
        dsimp only [L_val]; rw [hLL, hLR, hL1, hL2, horL]
      have hR0_eq : R0_val = dbiRightLLR
          (dbiOriB (approxDBISubchannel spec.layer lam W i hi1 hil)) (p1, p2, r1) 0 := by
        dsimp only [R0_val]; rw [hRL1, hRL2, horR0]
      have hR1_eq : R1_val = dbiRightLLR
          (dbiOriB (approxDBISubchannel spec.layer lam W i hi1 hil)) (p1, p2, r1) 1 := by
        dsimp only [R1_val]; rw [hRL1, hRL2, horR1]
      dsimp only [st1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hrs, hall2i⟩)]
      by_cases hs : 2 * i ∈ (spec.layer (lam + 1)).swapSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
        dsimp only
        rcases zmod2_cases c with rfl | rfl
        · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [set4D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2.2)),
            set4D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl, rfl⟩),
            hL_eq, hR0_eq, hR1_eq, ← rightLLR_dbiSwpB_zero hposV p1 p2 r1]
        · rw [set4D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl, rfl⟩),
            hL_eq, hR0_eq, hR1_eq, ← rightLLR_dbiSwpB_one hposV p1 p2 r1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs),
          ite_eq_right_of_eq_false _ _ (eq_false hs)]
        dsimp only
        rcases zmod2_cases c with rfl | rfl
        · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [set4D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2.2)),
            set4D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl, rfl⟩),
            hL_eq, hR0_eq, hR1_eq, ← rightLLR_dbiAddB_zero hposV p1 p2 r1]
        · rw [set4D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl, rfl⟩),
            hL_eq, hR0_eq, hR1_eq, ← rightLLR_dbiAddB_one hposV p1 p2 r1]
    · dsimp only [st1]
      have hcond_f : ¬ (IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) ∧
          2 * i ∈ (spec.layer (lam + 1)).allSet) := fun h ↦ hrs h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_f)]
      exact hmem_prev hrs hall2i hil c
  have hmem_st' :
      2 * i ∈ (spec.layer (lam + 1)).allSet →
      ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
        st'.mem lam beta r1 c =
          if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
            dbiRightLLR (dbiSwpB (approxDBISubchannel spec.layer lam W i hi1 hil))
              (p1, p2, r1) c
          else
            dbiRightLLR (dbiAddB (approxDBISubchannel spec.layer lam W i hi1 hil))
              (p1, p2, r1) c := by
    intro hall2i hil c
    have hmem_pres : st'.mem lam beta r1 c = st1.mem lam beta r1 c := by
      dsimp only [st']
      rw [calcLLRsMiddleBranch_def]
      dsimp only
      have hst1_mem :
          (if IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) ∧
              2 * i ∈ (spec.layer (lam + 1)).allSet then
            if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
              { st with mem := (set4D (set4D st.mem lam beta r1 0
                  (L_val + min 0 R0_val - min 0 R1_val))
                  lam beta r1 1 (L_val - max 0 R0_val + max 0 R1_val)) }
            else
              { st with mem := (set4D (set4D st.mem lam beta r1 0
                  (L_val + min 0 R0_val + max 0 R1_val))
                  lam beta r1 1 (-L_val + max 0 R0_val + min 0 R1_val)) }
          else st) = st1 := rfl
      by_cases h1 : ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        by_cases h2 : 2 * i ∉ (spec.layer (lam + 1)).allSet
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact hmem_pres.trans (hmem_st1 hall2i hil c)
  have hr1_not_swap : 2 * (i - 1) ∉ (spec.layer (lam + 1)).swapSet →
      r1 = nodeLayerVec spec.layer m (lam + 1) beta u ⟨2 * i - 2, by rw [Nat.pow_succ]; omega⟩ :=
    fun hnot ↦ by
      dsimp only [r1]
      rw [hres_lam, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      have hle : 2 * i - 1 ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
      exact (nodeLayerVec_coord (by omega) (by omega) hle hb1 hbeta' u).symm
  have hr1_swap : ∀ (hsp : 2 * (i - 1) ∈ (spec.layer (lam + 1)).swapSet),
      r1 = nodeLayerVec spec.layer m (lam + 1) beta u
        ⟨2 * i - 3, by
          have := ((spec.layer (lam + 1)).swap_mem_bounds _ hsp).1
          rw [Nat.pow_succ]; omega⟩ :=
    fun hsp ↦ by
      dsimp only [r1]
      rw [hres_lam, ite_eq_left_of_eq_true _ _ (eq_true hsp)]
      have hi_ge2 : 2 ≤ i := by
        obtain ⟨hpos, _⟩ := (spec.layer (lam + 1)).swap_mem_bounds _ hsp
        omega
      have hle : 2 * i - 2 ≤ 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
      have hk_eq : (⟨2 * i - 3, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (lam + 1))) =
          ⟨(2 * i - 2) - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk_eq]
      exact (nodeLayerVec_coord (by omega) (by omega) hle hb1 hbeta' u).symm
  refine ⟨?_, ?_, hmem_st'⟩
  · change (calcLLRsMiddleBranch spec.layer m lam i st beta).leftLLR (lam + 1) beta = _
    rw [calcLLRsMiddleBranch_def]
    let lVal_term : ℝ :=
      if ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1) then
        st1.rightLLR (lam + 1) beta (st.res (lam + 1) beta)
      else if 2 * i ∉ (spec.layer (lam + 1)).allSet then
        L_val
      else if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
        R1_val + max 0 (st1.mem lam beta r1 0) - max 0 (st1.mem lam beta r1 1)
      else
        -R1_val + max 0 (st1.mem lam beta r1 0) + min 0 (st1.mem lam beta r1 1)
    let st2 : SCState := { st1 with leftLLR := set2D st1.leftLLR (lam + 1) beta lVal_term }
    have hleft_pres :
        SCState.leftLLR
          (if ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i) then
            if 2 * i ∉ (spec.layer (lam + 1)).allSet then
              { st2 with
                rightLLR := (set3D (set3D st2.rightLLR (lam + 1) beta 0 R0_val)
                  (lam + 1) beta 1 R1_val) }
            else
              { st2 with
                rightLLR := (set3D (set3D st2.rightLLR (lam + 1) beta 0 (st2.mem lam beta r1 0))
                  (lam + 1) beta 1 (st2.mem lam beta r1 1)) }
          else
            st2)
          (lam + 1) beta = lVal_term := by
      split_ifs <;> simp only [st2, set2D_apply, and_self, ↓reduceIte]
    rw [hleft_pres]
    dsimp only [lVal_term]
    by_cases hrs_prev : ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i - 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrs_prev), hst1_right]
      obtain ⟨hres_prev, hright_prev⟩ := hprev_node hrs_prev
      have h2i1_lt : 2 * i - 1 < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
      rw [hres_prev, hright_prev h2i1_lt]
      have hcoord : nodeLayerVec spec.layer m (lam + 1) beta u ⟨(2 * i - 1) - 1, by omega⟩ =
          layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
            ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩ :=
        nodeLayerVec_coord (by omega) (by omega) (by rw [Nat.pow_succ]; omega) hb1 hbeta' u
      rw [← hcoord, ← approxBitLLR_succ_eq_dbiRightLLR spec.layer (lam + 1) W (2 * i - 1)
        (by omega) h2i1_lt (nodeObsY m (lam + 1) beta y)
        (nodeLayerVec spec.layer m (lam + 1) beta u)]
      exact approxBitLLR_congr_idx spec.layer (lam + 1) W (by omega : 2 * i - 1 + 1 = 2 * i)
        (by omega) h2i1_lt (by omega) hi2' _ _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs_prev)]
      by_cases hnot2i : 2 * i ∉ (spec.layer (lam + 1)).allSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnot2i)]
        by_cases hil : i < 2 ^ lam
        · have h2i_lt : 2 * i < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
          rw [approxBitLLR_eq_dbiLeftLLR spec.layer (lam + 1) W (2 * i) (by omega) h2i_lt]
          have hL1 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil p1
          have hL2 := approxBitLLR_eq_dbiLeftLLR spec.layer lam W i hi1 hil p2
          dsimp only [L_val]
          rw [hLL, hLR, hL1, hL2]
          by_cases hsp_prev : 2 * (i - 1) ∈ (spec.layer (lam + 1)).swapSet
          · have hdbi := (dbiLLR_two_mul_of_ori_prev_swap spec.layer hi1 hil hsp_prev hW
              (nodeObsY m (lam + 1) beta y)
              (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) 0).1
            have hprefix_eq : (prefixOf (2 * i) (by omega)
                (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 3, by
                  have := ((spec.layer (lam + 1)).swap_mem_bounds _ hsp_prev).1; omega⟩ = r1 := by
              rw [prefixOf_apply, ← hr1_swap hsp_prev]
            rw [hobs] at hdbi
            rw [hdbi, hprefix_eq]
          · have hdbi := (dbiLLR_two_mul_of_ori_not_prev_swap spec.layer hi1 hil hsp_prev hnot2i hW
              (nodeObsY m (lam + 1) beta y)
              (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) 0).1
            have hprefix_eq : (prefixOf (2 * i) (by omega)
                (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 2, by omega⟩ = r1 := by
              rw [prefixOf_apply, ← hr1_not_swap hsp_prev]
            rw [hobs] at hdbi
            rw [hdbi, hprefix_eq]
        · have hi_eq : i = 2 ^ lam := by omega
          subst hi_eq
          rcases Nat.eq_zero_or_pos lam with rfl | hlam_pos
          · have hny0 : nodeObsY m (0 + 1) beta y 0 = nodeObsY m 0 beta y 0 := by
              simpa [evenHalf_apply] using congrFun (evenHalf_nodeObsY m 0 beta y) 0
            have hny1 : nodeObsY m (0 + 1) beta y 1 =
                nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0 := by
              simpa [oddHalf_apply] using congrFun (oddHalf_nodeObsY m 0 beta y) 0
            have hnot_swap0 : 2 * (2 ^ 0 - 1) ∉ (spec.layer (0 + 1)).swapSet := by
              intro h; obtain ⟨hpos, _⟩ := (spec.layer 1).swap_mem_bounds _ h; omega
            have hr1_0 : r1 = nodeLayerVec spec.layer m 1 beta u 0 := hr1_not_swap hnot_swap0
            have hL0 : approxBitLLR spec.layer 0 W (2 ^ 0) hi1 hi2
                (nodeObsY m 0 beta y,
                 prefixOf (2 ^ 0) (by omega) (nodeLayerVec spec.layer m 0 beta u)) =
                Real.log (W 0 (nodeObsY m 0 beta y 0) / W 1 (nodeObsY m 0 beta y 0)) :=
              approxBitLLR_zero spec.layer W _ _
            have hL1 : approxBitLLR spec.layer 0 W (2 ^ 0) hi1 hi2
                (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y,
                 prefixOf (2 ^ 0) (by omega)
                   (nodeLayerVec spec.layer m 0 (beta + 2 ^ (m - 0 - 1)) u)) =
                Real.log (W 0 (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0) /
                  W 1 (nodeObsY m 0 (beta + 2 ^ (m - 0 - 1)) y 0)) :=
              approxBitLLR_zero spec.layer W _ _
            have hcongr_2 :
                approxBitLLR spec.layer (0 + 1) W (2 * 2 ^ 0) (by omega) hi2'
                  (nodeObsY m (0 + 1) beta y,
                   prefixOf (2 * 2 ^ 0) (by omega) (nodeLayerVec spec.layer m (0 + 1) beta u)) =
                approxBitLLR spec.layer 1 W 2 (by omega) (by decide)
                  (nodeObsY m 1 beta y,
                   prefixOf 2 (by decide) (nodeLayerVec spec.layer m 1 beta u)) := rfl
            dsimp only [L_val]
            rw [hcongr_2, approxBitLLR_lam0_two spec.layer hW, hLL, hLR, hL0, hL1,
              hr1_0, hny0, hny1]
          · have hgen := approxBitLLR_two_pow_eq_general spec.layer hlam hlam_pos hb1 hb2 hW y u
            have hr1_gen : r1 =
                if 2 * (2 ^ lam - 1) ∈ (spec.layer (lam + 1)).swapSet then
                  nodeLayerVec spec.layer m (lam + 1) beta u
                    ⟨2 ^ (lam + 1) - 3, by
                      have : 2 ≤ 2 ^ lam := le_trans (by decide : 2 ≤ 2 ^ 1)
                        (Nat.pow_le_pow_right (by omega) hlam_pos)
                      rw [Nat.pow_succ]; omega⟩
                else
                  nodeLayerVec spec.layer m (lam + 1) beta u
                    ⟨2 ^ (lam + 1) - 2, by
                      have : 2 ≤ 2 ^ (lam + 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
                        (Nat.pow_le_pow_right (by omega) (by omega))
                      omega⟩ := by
              by_cases hsp : 2 * (2 ^ lam - 1) ∈ (spec.layer (lam + 1)).swapSet
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hsp), hr1_swap hsp]
                congr 1; ext; dsimp only; rw [Nat.pow_succ]; omega
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hsp), hr1_not_swap hsp]
                congr 1; ext; dsimp only; rw [Nat.pow_succ]; omega
            have hcongr_2pow :
                approxBitLLR spec.layer (lam + 1) W (2 * 2 ^ lam) (by omega) hi2'
                  (nodeObsY m (lam + 1) beta y,
                   prefixOf (2 * 2 ^ lam) (by omega)
                     (nodeLayerVec spec.layer m (lam + 1) beta u)) =
                approxBitLLR spec.layer (lam + 1) W (2 ^ (lam + 1)) Nat.one_le_two_pow le_rfl
                  (nodeObsY m (lam + 1) beta y,
                   prefixOf (2 ^ (lam + 1)) (by omega)
                     (nodeLayerVec spec.layer m (lam + 1) beta u)) :=
              approxBitLLR_congr_idx spec.layer (lam + 1) W
                (show 2 * 2 ^ lam = 2 ^ (lam + 1) by rw [Nat.pow_succ, Nat.mul_comm])
                (by omega) hi2' Nat.one_le_two_pow le_rfl _ _
            dsimp only [L_val]
            rw [hcongr_2pow, hgen, hLL, hLR, ← hr1_gen]
      · have hall2i : 2 * i ∈ (spec.layer (lam + 1)).allSet := not_not.mp hnot2i
        have hil : i < 2 ^ lam := by
          obtain ⟨_, hlt, _⟩ := (spec.layer (lam + 1)).allSet_bounds_even hall2i
          rw [Nat.pow_succ] at hlt; omega
        have h2i_lt : 2 * i < 2 ^ (lam + 1) := by rw [Nat.pow_succ]; omega
        have hnot_rs_lam : ¬ IsRightSeparated spec.layer m lam i := fun hrs_lam ↦
          (isRightSeparated_of_lt spec.layer hlam i).mp hrs_lam |>.1 hall2i
        have hnot_prev : 2 * (i - 1) ∉ (spec.layer (lam + 1)).allSet :=
          not_two_mul_mem_of_two_mul_pred_mem_right (spec.layer (lam + 1)) hall2i
        have hnot_prev_sw : 2 * (i - 1) ∉ (spec.layer (lam + 1)).swapSet := fun h ↦
          hnot_prev ((spec.layer (lam + 1)).mem_allSet.mpr (Or.inl h))
        have hr1_eq := hr1_not_swap hnot_prev_sw
        have hRL1 := hright hnot_rs_lam hil beta hb1 hbeta1_le
        have hRL2 := hright hnot_rs_lam hil (beta + 2 ^ (m - lam - 1)) hbeta'_1 hbeta'_le
        have hposV := approxDBISubchannel_pos spec.layer lam hW i hi1 hil
        have horR1 := rightLLR_dbiOriB hposV p1 p2 r1 1
        have hR1_eq : R1_val = dbiRightLLR
            (dbiOriB (approxDBISubchannel spec.layer lam W i hi1 hil)) (p1, p2, r1) 1 := by
          dsimp only [R1_val]; rw [hRL1, hRL2, horR1]
        have hmem0 := hmem_st1 hall2i hil 0
        have hmem1 := hmem_st1 hall2i hil 1
        rw [approxBitLLR_eq_dbiLeftLLR spec.layer (lam + 1) W (2 * i) (by omega) h2i_lt]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot2i)]
        by_cases hs : 2 * i ∈ (spec.layer (lam + 1)).swapSet
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hmem0 hmem1
          have hdbi := (dbiLLR_two_mul_of_swap spec.layer hi1 hil hs hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))).1
          have hpref_u1 : (prefixOf (2 * i) (by omega)
              (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 2, by omega⟩ = r1 := by
            rw [prefixOf_apply, ← hr1_eq]
          rw [hobs] at hdbi
          rw [hdbi, hpref_u1, hR1_eq, hmem0, hmem1]
        · have ha : 2 * i ∈ (spec.layer (lam + 1)).addSet := by
            rcases (spec.layer (lam + 1)).mem_allSet.mp hall2i with h | h
            · exact False.elim (hs h)
            · exact h
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hmem0 hmem1
          have hdbi := (dbiLLR_two_mul_of_add spec.layer hi1 hil ha hW
            (nodeObsY m (lam + 1) beta y)
            (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))).1
          have hpref_u1 : (prefixOf (2 * i) (by omega)
              (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 2, by omega⟩ = r1 := by
            rw [prefixOf_apply, ← hr1_eq]
          rw [hobs] at hdbi
          rw [hdbi, hpref_u1, hR1_eq, hmem0, hmem1]
  · intro hnot_rs hil2i b
    have hil : i < 2 ^ lam := by rw [Nat.pow_succ] at hil2i; omega
    have hnot_rs_lam : ¬ IsRightSeparated spec.layer m lam i := by
      intro hrs_lam
      exact hnot_rs ((isRightSeparated_of_lt spec.layer hlam i).mp hrs_lam).2
    change (calcLLRsMiddleBranch spec.layer m lam i st beta).rightLLR (lam + 1) beta b = _
    rw [calcLLRsMiddleBranch_def]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hnot_rs)]
    by_cases hnot2i : 2 * i ∉ (spec.layer (lam + 1)).allSet
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnot2i)]
      dsimp only
      have hRL1 := hright hnot_rs_lam hil beta hb1 hbeta1_le
      have hRL2 := hright hnot_rs_lam hil (beta + 2 ^ (m - lam - 1)) hbeta'_1 hbeta'_le
      by_cases hsp_prev : 2 * (i - 1) ∈ (spec.layer (lam + 1)).swapSet
      · have hdbi := (dbiLLR_two_mul_of_ori_prev_swap spec.layer hi1 hil hsp_prev hW
          (nodeObsY m (lam + 1) beta y)
          (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b).2
        have hpref_u1 : (prefixOf (2 * i) (by omega)
            (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 3, by
              have := ((spec.layer (lam + 1)).swap_mem_bounds _ hsp_prev).1; omega⟩ = r1 := by
          rw [prefixOf_apply, ← hr1_swap hsp_prev]
        rw [hobs] at hdbi
        rw [hdbi, hpref_u1]
        rcases zmod2_cases b with rfl | rfl
        · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [set3D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2)),
            set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
            add_zero, hRL1, hRL2]
        · rw [set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
            hRL1, hRL2]
      · have hdbi := (dbiLLR_two_mul_of_ori_not_prev_swap spec.layer hi1 hil hsp_prev hnot2i hW
          (nodeObsY m (lam + 1) beta y)
          (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b).2
        have hpref_u1 : (prefixOf (2 * i) (by omega)
            (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 2, by omega⟩ = r1 := by
          rw [prefixOf_apply, ← hr1_not_swap hsp_prev]
        rw [hobs] at hdbi
        rw [hdbi, hpref_u1]
        rcases zmod2_cases b with rfl | rfl
        · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [set3D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2)),
            set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
            add_zero, hRL1, hRL2]
        · rw [set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
            hRL1, hRL2]
    · have hall2i : 2 * i ∈ (spec.layer (lam + 1)).allSet := not_not.mp hnot2i
      have hnot_prev : 2 * (i - 1) ∉ (spec.layer (lam + 1)).allSet :=
        not_two_mul_mem_of_two_mul_pred_mem_right (spec.layer (lam + 1)) hall2i
      have hnot_prev_sw : 2 * (i - 1) ∉ (spec.layer (lam + 1)).swapSet := fun h ↦
        hnot_prev ((spec.layer (lam + 1)).mem_allSet.mpr (Or.inl h))
      have hr1_eq := hr1_not_swap hnot_prev_sw
      have hposV := approxDBISubchannel_pos spec.layer lam hW i hi1 hil
      have hmem0 := hmem_st1 hall2i hil 0
      have hmem1 := hmem_st1 hall2i hil 1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot2i)]
      dsimp only
      have hpref_u1 : (prefixOf (2 * i) (by omega)
          (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 2, by omega⟩ = r1 := by
        rw [prefixOf_apply, ← hr1_eq]
      by_cases hs : 2 * i ∈ (spec.layer (lam + 1)).swapSet
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hmem0 hmem1
        have hdbi := (dbiLLR_two_mul_of_swap spec.layer hi1 hil hs hW
          (nodeObsY m (lam + 1) beta y)
          (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))).2
        rw [hobs] at hdbi
        rcases zmod2_cases b with rfl | rfl
        · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [set3D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2)),
            set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩)]
          change st1.mem lam beta r1 0 = _
          rw [hmem0, hdbi.1, hpref_u1, ← rightLLR_dbiSwpB_zero hposV p1 p2 r1]
        · rw [set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩)]
          change st1.mem lam beta r1 1 = _
          rw [hmem1, hdbi.2, hpref_u1, ← rightLLR_dbiSwpB_one hposV p1 p2 r1]
      · have ha : 2 * i ∈ (spec.layer (lam + 1)).addSet := by
          rcases (spec.layer (lam + 1)).mem_allSet.mp hall2i with h | h
          · exact False.elim (hs h)
          · exact h
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hmem0 hmem1
        have hdbi := (dbiLLR_two_mul_of_add spec.layer hi1 hil ha hW
          (nodeObsY m (lam + 1) beta y)
          (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))).2
        rw [hobs] at hdbi
        rcases zmod2_cases b with rfl | rfl
        · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [set3D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2)),
            set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩)]
          change st1.mem lam beta r1 0 = _
          rw [hmem0, hdbi.1, hpref_u1, ← rightLLR_dbiAddB_zero hposV p1 p2 r1]
        · rw [set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩)]
          change st1.mem lam beta r1 1 = _
          rw [hmem1, hdbi.2, hpref_u1, ← rightLLR_dbiAddB_one hposV p1 p2 r1]
where
  not_two_mul_mem_of_two_mul_pred_mem_right {k : ℕ} (L : ABSLayerSpec (k + 1)) {i : ℕ}
      (hall : 2 * i ∈ L.allSet) : 2 * (i - 1) ∉ L.allSet := by
    intro hprev
    obtain ⟨hpos, _, _⟩ := L.allSet_bounds_even hall
    have hsep := L.sep_four hall hprev (by omega)
    omega

/-! ### Right-Branch LLR Specification (Algorithm 5) -/

/-- Specification of Algorithm 5 (`calcLLRsRightBranch`):
when $2i \in \mathcal{I}^{(\lambda+1)}$ and $1 \le \beta \le 2^{m-\lambda-1}$, computes
$\LeftLLR[\lambda+1, \beta]$ from $\Mem[\lambda, \beta][r_1, r_2]$ and
$\RightLLR[\lambda+1, \beta][0..1]$ (when $(\lambda+1, 2i+1)$ is not right-separated),
agreeing with the Lemma 1 + Lemma 2 identities for $\tilde{V}_{2i+1}^{(\lambda+1)}$. -/
theorem calcLLRsRightBranch_spec {Y : Type*} {m lam i : ℕ} (spec : ABSCodeSpec m)
    (hlam : lam < m) (hi1 : 1 ≤ i)
    (hall2i : 2 * i ∈ (spec.layer (lam + 1)).allSet)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (st : SCState)
    (hright : ¬ IsRightSeparated spec.layer m lam i →
      ∀ (hil : i < 2 ^ lam) (beta : ℕ), 1 ≤ beta → beta ≤ 2 ^ (m - lam) → ∀ b : ZMod 2,
        st.rightLLR lam beta b =
          dbiRightLLR (approxDBISubchannel spec.layer lam W i hi1 hil)
            (nodeObsY m lam beta y,
             prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u)) b)
    (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - lam - 1))
    (hres1 :
      st.res lam beta =
        layerVec spec.layer m (m - (lam + 1)) (2 * i - 1) u
          ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩)
    (hres2 :
      st.res lam (beta + 2 ^ (m - lam - 1)) =
        layerVec spec.layer m (m - (lam + 1)) (2 * i) u
          ⟨beta - 1, by rw [show m - (lam + 1) = m - lam - 1 by omega]; omega⟩)
    (hmem :
      ∀ (hil : i < 2 ^ lam) (c : ZMod 2),
        let V := approxDBISubchannel spec.layer lam W i hi1 hil
        let p1 := (nodeObsY m lam beta y,
          prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
        let p2 := (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
          prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
        st.mem lam beta (st.res lam beta) c =
          if 2 * i ∈ (spec.layer (lam + 1)).swapSet then
            dbiRightLLR (dbiSwpB V) (p1, p2, st.res lam beta) c
          else
            dbiRightLLR (dbiAddB V) (p1, p2, st.res lam beta) c) :
    let st' := calcLLRsRightBranch spec.layer m lam i st beta
    have hil2i1 : 2 * i + 1 < 2 ^ (lam + 1) :=
      two_mul_add_one_lt_of_mem_allSet (spec.layer (lam + 1)) hall2i
    st'.leftLLR (lam + 1) beta =
      approxBitLLR spec.layer (lam + 1) W (2 * i + 1) (by omega) hil2i1.le
        (nodeObsY m (lam + 1) beta y,
         prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) ∧
    (¬ IsRightSeparated spec.layer m (lam + 1) (2 * i + 1) →
      ∀ b : ZMod 2,
        st'.rightLLR (lam + 1) beta b =
          dbiRightLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i + 1) (by omega) hil2i1)
            (nodeObsY m (lam + 1) beta y,
             prefixOf (2 * i + 1) (by omega)
               (nodeLayerVec spec.layer m (lam + 1) beta u)) b) := by
  intro st' hil2i1
  have hil : i < 2 ^ lam := by
    obtain ⟨_, hlt, _⟩ := (spec.layer (lam + 1)).allSet_bounds_even hall2i
    rw [Nat.pow_succ] at hlt; omega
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
  have hnot_rs_lam : ¬ IsRightSeparated spec.layer m lam i := fun hrs_lam ↦
    (isRightSeparated_of_lt spec.layer hlam i).mp hrs_lam |>.1 hall2i
  have hposV := approxDBISubchannel_pos spec.layer lam hW i hi1 hil
  let p1 := (nodeObsY m lam beta y,
    prefixOf i (by omega) (nodeLayerVec spec.layer m lam beta u))
  let p2 := (nodeObsY m lam (beta + 2 ^ (m - lam - 1)) y,
    prefixOf i (by omega) (nodeLayerVec spec.layer m lam (beta + 2 ^ (m - lam - 1)) u))
  let r1 := st.res lam beta
  let r2 := st.res lam (beta + 2 ^ (m - lam - 1))
  have hr1_coord : r1 = nodeLayerVec spec.layer m (lam + 1) beta u
      ⟨2 * i - 2, by rw [Nat.pow_succ]; omega⟩ := by
    dsimp only [r1]; rw [hres1]
    exact (nodeLayerVec_coord (by omega) (by omega) (by rw [Nat.pow_succ]; omega) hb1 hbeta' u).symm
  have hr2_coord : r2 = nodeLayerVec spec.layer m (lam + 1) beta u
      ⟨2 * i - 1, by rw [Nat.pow_succ]; omega⟩ := by
    dsimp only [r2]; rw [hres2]
    exact (nodeLayerVec_coord (by omega) (by omega) (by rw [Nat.pow_succ]; omega) hb1 hbeta' u).symm
  have hobs := stepObsOddPair_nodeObs spec.layer hlam hi1 hil.le hb1 hb2 y u
  have hcut_p : cutPrefix (2 * i - 1) (by omega)
      (prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) =
      prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u) :=
    cutPrefix_prefixOf_succ hi1 (by rw [Nat.pow_succ]; omega) _
  have hfull_r1 : (prefixOf (2 * i + 1) (by omega)
      (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 2, by omega⟩ = r1 := by
    rw [prefixOf_apply, ← hr1_coord]
  have hfull_r2 : (prefixOf (2 * i + 1) (by omega)
      (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 1, by omega⟩ = r2 := by
    rw [prefixOf_apply, ← hr2_coord]
  have hpref_u1 : (prefixOf (2 * i) (by omega)
      (nodeLayerVec spec.layer m (lam + 1) beta u)) ⟨2 * i - 2, by omega⟩ = r1 := by
    rw [prefixOf_apply, ← hr1_coord]
  refine ⟨?_, ?_⟩
  · have hleft_eq : st'.leftLLR (lam + 1) beta = st.mem lam beta r1 r2 := by
      dsimp only [st']
      rw [calcLLRsRightBranch_def]
      change SCState.leftLLR
        (if ¬ IsRightSeparated spec.layer m (lam + 1) (2 * i + 1) then
          { res := st.res, hlp := st.hlp,
            leftLLR := set2D st.leftLLR (lam + 1) beta (st.mem lam beta r1 r2),
            rightLLR := set3D (set3D st.rightLLR (lam + 1) beta 0 _) (lam + 1) beta 1 _,
            mem := st.mem }
        else
          { res := st.res, hlp := st.hlp,
            leftLLR := set2D st.leftLLR (lam + 1) beta (st.mem lam beta r1 r2),
            rightLLR := st.rightLLR, mem := st.mem }) (lam + 1) beta = _
      split_ifs <;> simp only [set2D_apply, and_self, ↓reduceIte]
    rw [hleft_eq, hmem hil r2,
      approxBitLLR_eq_dbiLeftLLR spec.layer (lam + 1) W (2 * i + 1) (by omega) hil2i1]
    have hcongr_v : dbiLeftLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i + 1)
          (by omega) hil2i1)
        (nodeObsY m (lam + 1) beta y,
         prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) =
        dbiLeftLLR (approxDBISubchannel spec.layer (lam + 1) W (2 * i + 1) (by omega) hil2i1)
        (nodeObsY m (lam + 1) beta y,
         appendBit (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))
           r2 ∘ finCongr (by omega : 2 * i = (2 * i - 1) + 1)) := by
      congr 2
      ext j
      rw [prefixOf_apply]
      simp only [Function.comp_apply, finCongr_apply]
      by_cases hj' : j.val < 2 * i - 1
      · rw [appendBit_lt _ _ _ hj', prefixOf_apply]; rfl
      · have hjeq : (⟨j.val, by omega⟩ : Fin ((2 * i - 1) + 1)) =
            ⟨2 * i - 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; have := j.isLt; omega)
        rw [show Fin.cast (by omega : 2 * i = (2 * i - 1) + 1) j = ⟨2 * i - 1, Nat.lt_succ_self _⟩
          from hjeq, appendBit_last, hr2_coord]
        congr 1; exact Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hcongr_v]
    by_cases hs : 2 * i ∈ (spec.layer (lam + 1)).swapSet
    · have hdbi := dbiLLR_two_mul_add_one_of_swap spec.layer hi1 hil hs hW
        (nodeObsY m (lam + 1) beta y)
        (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))
        (prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) 0
      rw [hobs] at hdbi
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      rcases zmod2_cases r2 with hr2 | hr2
      · rw [hr2, hdbi.1, hpref_u1, ← rightLLR_dbiSwpB_zero hposV p1 p2 r1]
      · rw [hr2, hdbi.2.1, hpref_u1, ← rightLLR_dbiSwpB_one hposV p1 p2 r1]
    · have ha : 2 * i ∈ (spec.layer (lam + 1)).addSet := by
        rcases (spec.layer (lam + 1)).mem_allSet.mp hall2i with h | h
        · exact False.elim (hs h)
        · exact h
      have hdbi := dbiLLR_two_mul_add_one_of_add spec.layer hi1 hil ha hW
        (nodeObsY m (lam + 1) beta y)
        (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))
        (prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) 0
      rw [hobs] at hdbi
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      rcases zmod2_cases r2 with hr2 | hr2
      · rw [hr2, hdbi.1, hpref_u1, ← rightLLR_dbiAddB_zero hposV p1 p2 r1]
      · rw [hr2, hdbi.2.1, hpref_u1, ← rightLLR_dbiAddB_one hposV p1 p2 r1]
  · intro hnot_rs b
    have hRL1 := hright hnot_rs_lam hil beta hb1 hbeta1_le
    have hRL2 := hright hnot_rs_lam hil (beta + 2 ^ (m - lam - 1)) hbeta'_1 hbeta'_le
    have hobs_p := Prod.ext_iff.mp hobs
    rw [stepObsOddPair_def] at hobs_p
    dsimp only at hobs_p
    change (calcLLRsRightBranch spec.layer m lam i st beta).rightLLR (lam + 1) beta b = _
    rw [calcLLRsRightBranch_def]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hnot_rs)]
    dsimp only
    by_cases hs : 2 * i ∈ (spec.layer (lam + 1)).swapSet
    · have hdbi := (dbiLLR_two_mul_add_one_of_swap spec.layer hi1 hil hs hW
        (nodeObsY m (lam + 1) beta y)
        (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))
        (prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b).2.2
      rw [hcut_p, hobs_p.1, hobs_p.2, hfull_r1, hfull_r2] at hdbi
      rw [hdbi]
      rcases zmod2_cases b with rfl | rfl
      · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
        rw [set3D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2)),
          set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hs), hRL1, hRL2]
      · rw [set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hs), hRL1, hRL2]
    · have ha : 2 * i ∈ (spec.layer (lam + 1)).addSet := by
        rcases (spec.layer (lam + 1)).mem_allSet.mp hall2i with h | h
        · exact False.elim (hs h)
        · exact h
      have hdbi := (dbiLLR_two_mul_add_one_of_add spec.layer hi1 hil ha hW
        (nodeObsY m (lam + 1) beta y)
        (prefixOf (2 * i) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u))
        (prefixOf (2 * i + 1) (by omega) (nodeLayerVec spec.layer m (lam + 1) beta u)) b).2.2
      rw [hcut_p, hobs_p.1, hobs_p.2, hfull_r1, hfull_r2] at hdbi
      rw [hdbi]
      rcases zmod2_cases b with rfl | rfl
      · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
        rw [set3D_apply, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h01 h.2.2)),
          set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
          ite_eq_right_of_eq_false _ _ (eq_false hs), hRL1, hRL2]
      · rw [set3D_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
          ite_eq_right_of_eq_false _ _ (eq_false hs), hRL1, hRL2]

end Papers.arxiv_2601_10808
