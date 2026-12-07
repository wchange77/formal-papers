module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v1), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Continuity
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# System Model and Capacity Formulation for Covert Multi-bit LLM Watermarking

Formalization of the system model, block-autoregressive multi-block LLM law, single-block
watermarking block codes, error and total-variation covertness metrics, operational achievable
rate pairs, and the single-letter covert watermarking capacity optimization problem from
`Twocolumn.tex` (Section II, `fig:system`, and Section III). All results in this module are
proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

/-! ### 1. Block-autoregressive multi-block LLM model -/

section BlockAutoregressive

/-- Prefix of length `b * n` extracted from a `B`-block sequence when `b ≤ B`. -/
def extractPrefix {X : Type*} {n B : ℕ} (x : Fin (B * n) → X) (b : ℕ) (hb : b ≤ B) :
    Fin (b * n) → X :=
  fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right n hb)⟩

/-- Definitional unfolding of `extractPrefix`. -/
lemma extractPrefix_def {X : Type*} {n B : ℕ} (x : Fin (B * n) → X) (b : ℕ) (hb : b ≤ B) :
    extractPrefix x b hb =
      fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right n hb)⟩ := by rfl

/-- Pointwise evaluation of `extractPrefix`. -/
@[simp, grind =]
theorem extractPrefix_apply {X : Type*} {n B : ℕ} (x : Fin (B * n) → X) (b : ℕ) (hb : b ≤ B)
    (i : Fin (b * n)) :
    extractPrefix x b hb i = x ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_le_mul_right n hb)⟩ := by rfl

/-- Length-`n` block at index `b : Fin B` extracted from `x : Fin (B * n) → X`. -/
def extractBlock {X : Type*} {n B : ℕ} (x : Fin (B * n) → X) (b : Fin B) : Fin n → X :=
  fun i ↦ x ⟨b.1 * n + i.1,
    (Nat.add_lt_add_left i.2 (b.1 * n)).trans_le
      ((Nat.succ_mul b.1 n).symm ▸ Nat.mul_le_mul_right n b.2)⟩

/-- Definitional unfolding of `extractBlock`. -/
lemma extractBlock_def {X : Type*} {n B : ℕ} (x : Fin (B * n) → X) (b : Fin B) :
    extractBlock x b = fun i ↦ x ⟨b.1 * n + i.1,
      (Nat.add_lt_add_left i.2 (b.1 * n)).trans_le
        ((Nat.succ_mul b.1 n).symm ▸ Nat.mul_le_mul_right n b.2)⟩ := by rfl

/-- Pointwise evaluation of `extractBlock`. -/
@[simp, grind =]
theorem extractBlock_apply {X : Type*} {n B : ℕ} (x : Fin (B * n) → X) (b : Fin B)
    (i : Fin n) :
    extractBlock x b i = x ⟨b.1 * n + i.1,
      (Nat.add_lt_add_left i.2 (b.1 * n)).trans_le
        ((Nat.succ_mul b.1 n).symm ▸ Nat.mul_le_mul_right n b.2)⟩ := by rfl

/-- Concatenation of a `b`-block prefix and a length-`n` block into `(b + 1)` blocks. -/
def concatBlock {X : Type*} {n b : ℕ} (pref : Fin (b * n) → X) (blk : Fin n → X) :
    Fin ((b + 1) * n) → X :=
  fun i ↦ if hi : i.1 < b * n then pref ⟨i.1, hi⟩
    else blk ⟨i.1 - b * n,
      Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) (by simpa [Nat.succ_mul] using i.2)⟩

/-- Definitional unfolding of `concatBlock`. -/
lemma concatBlock_def {X : Type*} {n b : ℕ} (pref : Fin (b * n) → X) (blk : Fin n → X) :
    concatBlock pref blk = fun i ↦ if hi : i.1 < b * n then pref ⟨i.1, hi⟩
      else blk ⟨i.1 - b * n,
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) (by simpa [Nat.succ_mul] using i.2)⟩ := by
  rfl

/-- Evaluation of `concatBlock` inside the prefix. -/
@[simp]
theorem concatBlock_apply_lt {X : Type*} {n b : ℕ} (pref : Fin (b * n) → X) (blk : Fin n → X)
    {i : Fin ((b + 1) * n)} (hi : i.1 < b * n) :
    concatBlock pref blk i = pref ⟨i.1, hi⟩ := by
  rw [concatBlock_def]; dsimp only; simp [hi]

/-- Evaluation of `concatBlock` inside the appended block. -/
@[simp]
theorem concatBlock_apply_ge {X : Type*} {n b : ℕ} (pref : Fin (b * n) → X) (blk : Fin n → X)
    {i : Fin ((b + 1) * n)} (hi : b * n ≤ i.1) :
    concatBlock pref blk i = blk ⟨i.1 - b * n,
      Nat.sub_lt_left_of_lt_add hi (by simpa [Nat.succ_mul] using i.2)⟩ := by
  rw [concatBlock_def]; dsimp only; simp [Nat.not_lt.mpr hi]

/-- Extracting the `b`-block prefix from `concatBlock pref blk` recovers `pref`. -/
@[simp]
theorem extractPrefix_concatBlock {X : Type*} {n b : ℕ} (pref : Fin (b * n) → X)
    (blk : Fin n → X) :
    extractPrefix (concatBlock pref blk) b (Nat.le_succ b) = pref := by
  ext i; exact concatBlock_apply_lt pref blk i.2

/-- Extracting the last block from `concatBlock pref blk` recovers `blk`. -/
@[simp]
theorem extractBlock_concatBlock_last {X : Type*} {n b : ℕ} (pref : Fin (b * n) → X)
    (blk : Fin n → X) :
    extractBlock (concatBlock pref blk) (Fin.last b) = blk := by
  ext i; rw [extractBlock_apply, concatBlock_apply_ge pref blk (Nat.le_add_right _ _)]; simp

private lemma concatBlock_extractPrefix_extractBlock {X : Type*} {n b : ℕ}
    (x : Fin ((b + 1) * n) → X) :
    concatBlock (extractPrefix x b (Nat.le_succ b)) (extractBlock x (Fin.last b)) = x := by
  ext i; by_cases hi : i.1 < b * n
  · rw [concatBlock_apply_lt _ _ hi, extractPrefix_apply]
  · have hge := Nat.not_lt.mp hi
    rw [concatBlock_apply_ge _ _ hge, extractBlock_apply]
    congr 1; ext; simp [Nat.add_sub_cancel' hge]

/-- Block-autoregressive multi-block joint distribution over `B` blocks of length `n`. -/
def blockAutoregressivePMF {X : Type*} (n : ℕ)
    (cond : ∀ b : ℕ, (Fin (b * n) → X) → PMF (Fin n → X)) :
    ∀ B : ℕ, PMF (Fin (B * n) → X)
  | 0 => PMF.pure (fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul n) i))
  | b + 1 => (blockAutoregressivePMF n cond b).bind fun pref ↦
      (cond b pref).map fun blk ↦ concatBlock pref blk

/-- Base-case unfolding of `blockAutoregressivePMF` at `B = 0`. -/
@[simp]
lemma blockAutoregressivePMF_zero {X : Type*} (n : ℕ)
    (cond : ∀ b : ℕ, (Fin (b * n) → X) → PMF (Fin n → X)) :
    blockAutoregressivePMF n cond 0 =
      PMF.pure (fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul n) i)) := by rfl

/-- Recursive unfolding of `blockAutoregressivePMF` at `B = b + 1`. -/
lemma blockAutoregressivePMF_succ {X : Type*} (n : ℕ)
    (cond : ∀ b : ℕ, (Fin (b * n) → X) → PMF (Fin n → X)) (b : ℕ) :
    blockAutoregressivePMF n cond (b + 1) =
      (blockAutoregressivePMF n cond b).bind fun pref ↦
        (cond b pref).map fun blk ↦ concatBlock pref blk := by rfl

/-- Product formula `P(x^{Bn}) = ∏ b, cond b (extractPrefix x b) (extractBlock x b)`. -/
@[simp, grind =]
theorem blockAutoregressivePMF_apply {X : Type*} (n : ℕ)
    (cond : ∀ b : ℕ, (Fin (b * n) → X) → PMF (Fin n → X)) (B : ℕ)
    (x : Fin (B * n) → X) :
    blockAutoregressivePMF n cond B x =
      ∏ b : Fin B, cond b.1 (extractPrefix x b.1 b.2.le) (extractBlock x b) := by
  classical
  induction B with
  | zero =>
    rw [blockAutoregressivePMF_zero, Fin.prod_univ_zero, PMF.pure_apply]
    simp [show x = fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul n) i) from
      funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul n) i)]
  | succ b ih =>
    rw [blockAutoregressivePMF_succ, PMF.bind_apply]
    let pref₀ := extractPrefix x b (Nat.le_succ b)
    let blk₀ := extractBlock x (Fin.last b)
    have hconcat : x = concatBlock pref₀ blk₀ := (concatBlock_extractPrefix_extractBlock x).symm
    rw [tsum_eq_single pref₀]
    · rw [PMF.map_apply, tsum_eq_single blk₀]
      · simp only [← hconcat, ↓reduceIte, ih pref₀, Fin.prod_univ_castSucc]
        rfl
      · intro blk hblk
        have hne : x ≠ concatBlock pref₀ blk := fun h ↦ hblk <| by
          simpa [blk₀] using congrArg (fun y ↦ extractBlock y (Fin.last b)) h.symm
        simp [hne]
    · intro pref hpref
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun blk ↦ ?_, mul_zero]
      have hne : x ≠ concatBlock pref blk := fun h ↦ hpref <| by
        simpa [pref₀] using congrArg (fun y ↦ extractPrefix y b (Nat.le_succ b)) h.symm
      simp [hne]

end BlockAutoregressive

/-! ### 2. State sequence and base memoryless token law -/

section BaseDistribution

/-- I.i.d. state sequence distribution `P_S^{\otimes n}` over `Fin n → S`. -/
def stateSeqPMF {S : Type*} (pS : PMF S) (n : ℕ) : PMF (Fin n → S) :=
  PMF.pi fun _ : Fin n ↦ pS

/-- Definitional unfolding of `stateSeqPMF`. -/
lemma stateSeqPMF_def {S : Type*} (pS : PMF S) (n : ℕ) :
    stateSeqPMF pS n = PMF.pi fun _ : Fin n ↦ pS := by rfl

/-- Pointwise product formula for `stateSeqPMF`. -/
@[simp, grind =]
theorem stateSeqPMF_apply {S : Type*} (pS : PMF S) (n : ℕ) (sSeq : Fin n → S) :
    stateSeqPMF pS n sSeq = ∏ i : Fin n, pS (sSeq i) := by
  rw [stateSeqPMF_def, PMF.pi_apply]

/-- Base joint distribution `P_{S^n} P_{X|S}^{\otimes n}` of states and tokens in a block. -/
def baseJointPMF {X S : Type*} (pS : PMF S) (pXGivenS : DiscreteChannel S X) (n : ℕ) :
    PMF ((Fin n → S) × (Fin n → X)) :=
  channelJointPMF (stateSeqPMF pS n) (dmcExtend n pXGivenS)

/-- Definitional unfolding of `baseJointPMF`. -/
lemma baseJointPMF_def {X S : Type*} (pS : PMF S) (pXGivenS : DiscreteChannel S X) (n : ℕ) :
    baseJointPMF pS pXGivenS n =
      channelJointPMF (stateSeqPMF pS n) (dmcExtend n pXGivenS) := by rfl

/-- Pointwise product factorization of `baseJointPMF`. -/
@[simp, grind =]
theorem baseJointPMF_apply {X S : Type*} (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (n : ℕ) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    baseJointPMF pS pXGivenS n (sSeq, xSeq) =
      ∏ i : Fin n, pS (sSeq i) * pXGivenS (sSeq i) (xSeq i) := by
  rw [baseJointPMF_def, channelJointPMF_apply, stateSeqPMF_apply, dmcExtend_apply, PMF.pi_apply,
    ← Finset.prod_mul_distrib]

/-- First coordinate marginal of `baseJointPMF` recovers `stateSeqPMF pS n`. -/
@[simp, grind =]
theorem map_fst_baseJointPMF {X S : Type*} (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (n : ℕ) : (baseJointPMF pS pXGivenS n).map Prod.fst = stateSeqPMF pS n := by
  rw [baseJointPMF_def, map_fst_channelJointPMF]

/-- Equivalence between pairs of length-`n` sequences and length-`n` sequences of pairs. -/
def seqProdEquiv (S X : Type*) (n : ℕ) : ((Fin n → S) × (Fin n → X)) ≃ (Fin n → S × X) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl

/-- Definitional unfolding of `seqProdEquiv`. -/
lemma seqProdEquiv_def (S X : Type*) (n : ℕ) :
    seqProdEquiv S X n =
      { toFun := fun p i ↦ (p.1 i, p.2 i)
        invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

/-- Pointwise evaluation of `seqProdEquiv`. -/
@[simp]
theorem seqProdEquiv_apply {S X : Type*} {n : ℕ} (p : (Fin n → S) × (Fin n → X)) (i : Fin n) :
    seqProdEquiv S X n p i = (p.1 i, p.2 i) := by rfl

/-- Pointwise evaluation of `(seqProdEquiv S X n).symm`. -/
@[simp]
theorem seqProdEquiv_symm_apply {S X : Type*} {n : ℕ} (f : Fin n → S × X) :
    (seqProdEquiv S X n).symm f = (fun i ↦ (f i).1, fun i ↦ (f i).2) := by rfl

/-- Reordering `baseJointPMF` via `seqProdEquiv` yields `PMF.pi` of `channelJointPMF`. -/
theorem baseJointPMF_map_seqProdEquiv {X S : Type*} (pS : PMF S)
    (pXGivenS : DiscreteChannel S X) (n : ℕ) :
    (baseJointPMF pS pXGivenS n).map (seqProdEquiv S X n) =
      PMF.pi fun _ : Fin n ↦ channelJointPMF pS pXGivenS := by
  classical
  ext f; rw [PMF.map_apply, tsum_eq_single ((seqProdEquiv S X n).symm f)]
  · have happ : seqProdEquiv S X n ((seqProdEquiv S X n).symm f) = f :=
      (seqProdEquiv S X n).apply_symm_apply f
    rw [happ]
    simp only [↓reduceIte, seqProdEquiv_symm_apply, baseJointPMF_apply, PMF.pi_apply]
    exact Finset.prod_congr rfl fun i _ ↦ (channelJointPMF_apply _ _ _ _).symm
  · intro p hp
    have hne : f ≠ seqProdEquiv S X n p :=
      fun h ↦ hp ((seqProdEquiv S X n).eq_symm_apply.mpr h.symm)
    simp [hne]

/-- Pushing `PMF.pi (fun _ ↦ channelJointPMF pS pXGivenS)` back by `(seqProdEquiv S X n).symm`
recovers `baseJointPMF pS pXGivenS n`. -/
theorem pi_channelJointPMF_map_symm {X S : Type*} (pS : PMF S)
    (pXGivenS : DiscreteChannel S X) (n : ℕ) :
    (PMF.pi fun _ : Fin n ↦ channelJointPMF pS pXGivenS).map (seqProdEquiv S X n).symm =
      baseJointPMF pS pXGivenS n := by
  rw [← baseJointPMF_map_seqProdEquiv, PMF.map_comp,
    show (seqProdEquiv S X n).symm ∘ seqProdEquiv S X n = id from
      funext (seqProdEquiv S X n).symm_apply_apply,
    PMF.map_id]

end BaseDistribution

/-! ### 3. Watermarking block codes, error probability, covertness TV, and capacity -/

section WatermarkCodes

/-- Single-block watermarking code with non-causal encoder `f`, biased token generation channel
`W_{X^n | U^n, S^n}`, and shared-key decoder `g`. -/
@[ext]
structure WatermarkBlockCode (X S U : Type*) (n ℓ r : ℕ) where
  /-- Non-causal encoder mapping `(s^n, m, k)` to an auxiliary sequence `u^n`. -/
  encoder : (Fin n → S) → (Fin ℓ → Bool) → (Fin r → Bool) → (Fin n → U)
  /-- Biased conditional token generation law `W_{X^n | U^n, S^n}`. -/
  channel : DiscreteChannel ((Fin n → U) × (Fin n → S)) (Fin n → X)
  /-- Decoder mapping `(x^n, k)` to a message estimate `m̂`. -/
  decoder : (Fin n → X) → (Fin r → Bool) → (Fin ℓ → Bool)

section CodeLaws

variable {X S U : Type*} {n ℓ r : ℕ}

/-- Induced conditional token law `\widetilde{P}^m_{X^n | S^n}` averaged over keys. -/
def inducedChannel (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) :
    DiscreteChannel (Fin n → S) (Fin n → X) :=
  fun sSeq ↦ (PMF.uniformFintype (Fin r → Bool)).bind fun k ↦ C.channel (C.encoder sSeq m k, sSeq)

/-- Definitional unfolding of `inducedChannel`. -/
lemma inducedChannel_def (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) :
    inducedChannel C m = fun sSeq ↦
      (PMF.uniformFintype (Fin r → Bool)).bind fun k ↦ C.channel (C.encoder sSeq m k, sSeq) := by
  rfl

/-- Pointwise formula for `inducedChannel` averaged over `2^r` keys. -/
@[simp, grind =]
theorem inducedChannel_apply (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool)
    (sSeq : Fin n → S) (xSeq : Fin n → X) :
    inducedChannel C m sSeq xSeq =
      (∑ k : Fin r → Bool, C.channel (C.encoder sSeq m k, sSeq) xSeq) /
        ((2 ^ r : ℕ) : ℝ≥0∞) := by
  rw [inducedChannel_def, PMF.bind_apply, tsum_fintype]
  have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by simp [Fintype.card_bool]
  simp_rw [PMF.uniformFintype_apply, hcard, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- Real-valued pointwise formula for `inducedChannel`. -/
theorem toReal_inducedChannel_apply (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool)
    (sSeq : Fin n → S) (xSeq : Fin n → X) :
    (inducedChannel C m sSeq xSeq).toReal =
      (∑ k : Fin r → Bool, (C.channel (C.encoder sSeq m k, sSeq) xSeq).toReal) /
        (2 : ℝ) ^ r := by
  rw [inducedChannel_apply, ENNReal.div_eq_inv_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun k _ ↦
      (C.channel (C.encoder sSeq m k, sSeq)).apply_ne_top xSeq, ← div_eq_inv_mul]
  push_cast; rfl

/-- Induced joint distribution `\widetilde{P}^m_{S^n X^n}` for a fixed message `m`. -/
def inducedMsgJointPMF (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) :
    PMF ((Fin n → S) × (Fin n → X)) :=
  channelJointPMF (stateSeqPMF pS n) (inducedChannel C m)

/-- Definitional unfolding of `inducedMsgJointPMF`. -/
lemma inducedMsgJointPMF_def (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) :
    inducedMsgJointPMF pS C m = channelJointPMF (stateSeqPMF pS n) (inducedChannel C m) := by rfl

/-- Product form for `inducedMsgJointPMF` before expanding `stateSeqPMF` and `inducedChannel`. -/
theorem inducedMsgJointPMF_apply_eq_mul (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    inducedMsgJointPMF pS C m (sSeq, xSeq) =
      stateSeqPMF pS n sSeq * inducedChannel C m sSeq xSeq := by
  rw [inducedMsgJointPMF_def, channelJointPMF_apply]

/-- Pointwise evaluation of `inducedMsgJointPMF`. -/
@[simp, grind =]
theorem inducedMsgJointPMF_apply (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    inducedMsgJointPMF pS C m (sSeq, xSeq) =
      (∏ i : Fin n, pS (sSeq i)) *
        ((∑ k : Fin r → Bool, C.channel (C.encoder sSeq m k, sSeq) xSeq) /
          ((2 ^ r : ℕ) : ℝ≥0∞)) := by
  rw [inducedMsgJointPMF_apply_eq_mul, stateSeqPMF_apply, inducedChannel_apply]

/-- First coordinate marginal of `inducedMsgJointPMF` recovers `stateSeqPMF pS n`. -/
@[simp, grind =]
theorem map_fst_inducedMsgJointPMF (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) :
    (inducedMsgJointPMF pS C m).map Prod.fst = stateSeqPMF pS n := by
  rw [inducedMsgJointPMF_def, map_fst_channelJointPMF]

/-- Full induced joint distribution over `(M, K, S^n, X^n)`. -/
def inducedCodeJointPMF (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    PMF ((Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) × (Fin n → X)) :=
  (PMF.uniformFintype (Fin ℓ → Bool)).bind fun m ↦
    (PMF.uniformFintype (Fin r → Bool)).bind fun k ↦
      (stateSeqPMF pS n).bind fun sSeq ↦
        (C.channel (C.encoder sSeq m k, sSeq)).map fun xSeq ↦ (m, k, sSeq, xSeq)

/-- Definitional unfolding of `inducedCodeJointPMF`. -/
lemma inducedCodeJointPMF_def (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    inducedCodeJointPMF pS C =
      (PMF.uniformFintype (Fin ℓ → Bool)).bind fun m ↦
        (PMF.uniformFintype (Fin r → Bool)).bind fun k ↦
          (stateSeqPMF pS n).bind fun sSeq ↦
            (C.channel (C.encoder sSeq m k, sSeq)).map fun xSeq ↦ (m, k, sSeq, xSeq) := by rfl

/-- Pointwise evaluation of `inducedCodeJointPMF` in terms of `stateSeqPMF`. -/
theorem inducedCodeJointPMF_apply_eq_mul (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) (k : Fin r → Bool) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    inducedCodeJointPMF pS C (m, k, sSeq, xSeq) =
      ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq *
        C.channel (C.encoder sSeq m k, sSeq) xSeq := by
  classical
  have hcardL : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by simp [Fintype.card_bool]
  have hcardR : Fintype.card (Fin r → Bool) = 2 ^ r := by simp [Fintype.card_bool]
  rw [inducedCodeJointPMF_def, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.bind_apply, tsum_eq_single k]
    · rw [PMF.bind_apply, tsum_eq_single sSeq]
      · rw [PMF.map_apply, tsum_eq_single xSeq]
        · simp [PMF.uniformFintype_apply, hcardL, hcardR, mul_assoc]
        · intro x' hx'; simp [Ne.symm hx']
      · intro s' hs'; simp [PMF.map_apply, Ne.symm hs']
    · intro k' hk'; simp [PMF.bind_apply, PMF.map_apply, Ne.symm hk']
  · intro m' hm'; simp [PMF.bind_apply, PMF.map_apply, Ne.symm hm']

/-- Pointwise evaluation of `inducedCodeJointPMF`. -/
@[simp, grind =]
theorem inducedCodeJointPMF_apply (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) (k : Fin r → Bool) (sSeq : Fin n → S) (xSeq : Fin n → X) :
    inducedCodeJointPMF pS C (m, k, sSeq, xSeq) =
      ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ * (∏ i : Fin n, pS (sSeq i)) *
        C.channel (C.encoder sSeq m k, sSeq) xSeq := by
  rw [inducedCodeJointPMF_apply_eq_mul, stateSeqPMF_apply]

/-- Message marginal of `inducedCodeJointPMF` is uniform over `Fin ℓ → Bool`. -/
@[simp]
theorem inducedCodeJointPMF_map_fst (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (inducedCodeJointPMF pS C).map Prod.fst = PMF.uniformFintype (Fin ℓ → Bool) := by
  rw [inducedCodeJointPMF_def, PMF.map_bind]
  have h1 : (fun m ↦ ((PMF.uniformFintype (Fin r → Bool)).bind fun k ↦
      (stateSeqPMF pS n).bind fun sSeq ↦
        (C.channel (C.encoder sSeq m k, sSeq)).map fun xSeq ↦ (m, k, sSeq, xSeq)).map
        Prod.fst) = PMF.pure := funext fun m ↦ by
    simp_rw [PMF.map_bind, PMF.map_comp,
      show Prod.fst ∘ (fun xSeq ↦ (m, _, _, xSeq)) = Function.const _ m from rfl,
      PMF.map_const, PMF.bind_const]
  rw [h1, PMF.bind_pure]

/-- Key marginal of `inducedCodeJointPMF` is uniform over `Fin r → Bool`. -/
@[simp]
theorem inducedCodeJointPMF_map_key (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (inducedCodeJointPMF pS C).map (fun z ↦ z.2.1) = PMF.uniformFintype (Fin r → Bool) := by
  rw [inducedCodeJointPMF_def, PMF.map_bind]
  have h1 : (fun m ↦ ((PMF.uniformFintype (Fin r → Bool)).bind fun k ↦
      (stateSeqPMF pS n).bind fun sSeq ↦
        (C.channel (C.encoder sSeq m k, sSeq)).map fun xSeq ↦ (m, k, sSeq, xSeq)).map
        fun z ↦ z.2.1) = fun _ ↦ PMF.uniformFintype (Fin r → Bool) := funext fun m ↦ by
    simp_rw [PMF.map_bind, PMF.map_comp,
      show (fun z : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) × (Fin n → X) ↦ z.2.1) ∘
        (fun xSeq ↦ (m, _, _, xSeq)) = Function.const _ _ from rfl,
      PMF.map_const, PMF.bind_const, PMF.bind_pure]
  rw [h1, PMF.bind_const]

/-- State-sequence marginal of `inducedCodeJointPMF` recovers `stateSeqPMF pS n`. -/
@[simp]
theorem inducedCodeJointPMF_map_state (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (inducedCodeJointPMF pS C).map (fun z ↦ z.2.2.1) = stateSeqPMF pS n := by
  rw [inducedCodeJointPMF_def, PMF.map_bind]
  have h1 : (fun m ↦ ((PMF.uniformFintype (Fin r → Bool)).bind fun k ↦
      (stateSeqPMF pS n).bind fun sSeq ↦
        (C.channel (C.encoder sSeq m k, sSeq)).map fun xSeq ↦ (m, k, sSeq, xSeq)).map
        fun z ↦ z.2.2.1) = fun _ ↦ stateSeqPMF pS n := funext fun m ↦ by
    simp_rw [PMF.map_bind, PMF.map_comp,
      show (fun z : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) × (Fin n → X) ↦ z.2.2.1) ∘
        (fun xSeq ↦ (m, _, _, xSeq)) = Function.const _ _ from rfl,
      PMF.map_const, PMF.bind_pure, PMF.bind_const]
  rw [h1, PMF.bind_const]

/-- Joint marginal of `(M, K, S^n)` under `inducedCodeJointPMF`. -/
theorem inducedCodeJointPMF_map_msg_key_state (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (inducedCodeJointPMF pS C).map (fun z ↦ (z.1, z.2.1, z.2.2.1)) =
      (PMF.uniformFintype (Fin ℓ → Bool)).bind fun m ↦
        (PMF.uniformFintype (Fin r → Bool)).bind fun k ↦
          (stateSeqPMF pS n).map fun sSeq ↦ (m, k, sSeq) := by
  rw [inducedCodeJointPMF_def]
  simp_rw [PMF.map_bind, PMF.map_comp,
    show ∀ m k sSeq,
      (fun z : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) × (Fin n → X) ↦
        (z.1, z.2.1, z.2.2.1)) ∘ (fun xSeq ↦ (m, k, sSeq, xSeq)) =
          Function.const (Fin n → X) (m, k, sSeq) from fun _ _ _ ↦ rfl,
    PMF.map_const]
  rfl

/-- Pointwise evaluation of the `(M, K, S^n)` marginal of `inducedCodeJointPMF`. -/
theorem inducedCodeJointPMF_map_msg_key_state_apply (pS : PMF S)
    (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) (k : Fin r → Bool)
    (sSeq : Fin n → S) :
    (inducedCodeJointPMF pS C).map (fun z ↦ (z.1, z.2.1, z.2.2.1)) (m, k, sSeq) =
      ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq := by
  classical
  have hcardL : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by simp [Fintype.card_bool]
  have hcardR : Fintype.card (Fin r → Bool) = 2 ^ r := by simp [Fintype.card_bool]
  rw [inducedCodeJointPMF_map_msg_key_state, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.bind_apply, tsum_eq_single k]
    · rw [PMF.map_apply, tsum_eq_single sSeq]
      · simp [PMF.uniformFintype_apply, hcardL, hcardR, mul_assoc]
      · intro s' hs'; simp [Ne.symm hs']
    · intro k' hk'; simp [PMF.map_apply, Ne.symm hk']
  · intro m' hm'; simp [PMF.bind_apply, PMF.map_apply, Ne.symm hm']

/-- Joint `(S^n, X^n)` marginal of `inducedCodeJointPMF` equals the uniform-message mixture of
`inducedMsgJointPMF pS C`. -/
theorem inducedCodeJointPMF_map_snd_snd (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (inducedCodeJointPMF pS C).map (fun z ↦ (z.2.2.1, z.2.2.2)) =
      (PMF.uniformFintype (Fin ℓ → Bool)).bind (inducedMsgJointPMF pS C) := by
  rw [inducedCodeJointPMF_def, PMF.map_bind]
  congr 1; funext m; simp_rw [PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm, inducedMsgJointPMF_def, channelJointPMF_def]
  congr 1; funext sSeq; rw [inducedChannel_def, PMF.map_bind]; rfl

end CodeLaws

section CodeMetrics

variable {X S U : Type*} [Fintype X] [Fintype S] {n ℓ r : ℕ} (pS : PMF S)

/-- Average decoding error probability `P(g(X^n, K) ≠ M)` under `inducedCodeJointPMF`. -/
def watermarkAvgError (C : WatermarkBlockCode X S U n ℓ r) : ℝ :=
  ∑ z : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) × (Fin n → X),
    if C.decoder z.2.2.2 z.2.1 ≠ z.1 then (inducedCodeJointPMF pS C z).toReal else 0

/-- Definitional unfolding of `watermarkAvgError`. -/
lemma watermarkAvgError_def (C : WatermarkBlockCode X S U n ℓ r) :
    watermarkAvgError pS C =
      ∑ z : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) × (Fin n → X),
        if C.decoder z.2.2.2 z.2.1 ≠ z.1 then (inducedCodeJointPMF pS C z).toReal else 0 := by rfl

/-- Average decoding error probability is nonnegative. -/
theorem watermarkAvgError_nonneg (C : WatermarkBlockCode X S U n ℓ r) :
    0 ≤ watermarkAvgError pS C := by
  rw [watermarkAvgError_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Average decoding error probability is at most `1`. -/
theorem watermarkAvgError_le_one (C : WatermarkBlockCode X S U n ℓ r) :
    watermarkAvgError pS C ≤ 1 := by
  rw [watermarkAvgError_def]
  refine (Finset.sum_le_sum fun z _ ↦ ?_).trans_eq (inducedCodeJointPMF pS C).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Measure-theoretic representation of `watermarkAvgError`. -/
theorem watermarkAvgError_eq_measureReal [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S] (C : WatermarkBlockCode X S U n ℓ r) :
    watermarkAvgError pS C =
      (inducedCodeJointPMF pS C).toMeasure.real {z | C.decoder z.2.2.2 z.2.1 ≠ z.1} := by
  classical
  rw [watermarkAvgError_def, Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun z _ ↦ by
      by_cases hz : C.decoder z.2.2.2 z.2.1 ≠ z.1
      · simp [hz, (inducedCodeJointPMF pS C).apply_ne_top z]
      · simp [hz]]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hz : C.decoder z.2.2.2 z.2.1 ≠ z.1 <;> simp [hz]

variable (pXGivenS : DiscreteChannel S X)

/-- Covertness total-variation distance `V(\widetilde{P}^m_{X^n S^n}, P_{X^n S^n})`. -/
def watermarkCovertTV (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) : ℝ :=
  pmfTVDist (inducedMsgJointPMF pS C m) (baseJointPMF pS pXGivenS n)

/-- Definitional unfolding of `watermarkCovertTV`. -/
lemma watermarkCovertTV_def (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) :
    watermarkCovertTV pS pXGivenS C m =
      pmfTVDist (inducedMsgJointPMF pS C m) (baseJointPMF pS pXGivenS n) := by rfl

/-- Message-wise covertness total-variation distance is nonnegative. -/
theorem watermarkCovertTV_nonneg (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) :
    0 ≤ watermarkCovertTV pS pXGivenS C m := by
  rw [watermarkCovertTV_def]; exact pmfTVDist_nonneg _ _

/-- Message-wise covertness total-variation distance is at most `1`. -/
theorem watermarkCovertTV_le_one (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) :
    watermarkCovertTV pS pXGivenS C m ≤ 1 := by
  rw [watermarkCovertTV_def]; exact pmfTVDist_le_one _ _

/-- Worst-case covertness total-variation distance over all messages `m : Fin ℓ → Bool`. -/
def watermarkMaxCovertTV (C : WatermarkBlockCode X S U n ℓ r) : ℝ :=
  sSup (Set.range fun m : Fin ℓ → Bool ↦ watermarkCovertTV pS pXGivenS C m)

/-- Definitional unfolding of `watermarkMaxCovertTV`. -/
lemma watermarkMaxCovertTV_def (C : WatermarkBlockCode X S U n ℓ r) :
    watermarkMaxCovertTV pS pXGivenS C =
      sSup (Set.range fun m : Fin ℓ → Bool ↦ watermarkCovertTV pS pXGivenS C m) := by rfl

private lemma bddAbove_range_watermarkCovertTV (C : WatermarkBlockCode X S U n ℓ r) :
    BddAbove (Set.range fun m : Fin ℓ → Bool ↦ watermarkCovertTV pS pXGivenS C m) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact watermarkCovertTV_le_one pS pXGivenS C m⟩

/-- Every message-wise TV distance is bounded above by `watermarkMaxCovertTV`. -/
theorem watermarkCovertTV_le_watermarkMaxCovertTV (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) :
    watermarkCovertTV pS pXGivenS C m ≤ watermarkMaxCovertTV pS pXGivenS C := by
  rw [watermarkMaxCovertTV_def]
  exact le_csSup (bddAbove_range_watermarkCovertTV pS pXGivenS C) ⟨m, rfl⟩

/-- `watermarkMaxCovertTV` is nonnegative. -/
theorem watermarkMaxCovertTV_nonneg (C : WatermarkBlockCode X S U n ℓ r) :
    0 ≤ watermarkMaxCovertTV pS pXGivenS C :=
  (watermarkCovertTV_nonneg pS pXGivenS C (fun _ ↦ false)).trans
    (watermarkCovertTV_le_watermarkMaxCovertTV pS pXGivenS C _)

/-- `watermarkMaxCovertTV` is at most `1`. -/
theorem watermarkMaxCovertTV_le_one (C : WatermarkBlockCode X S U n ℓ r) :
    watermarkMaxCovertTV pS pXGivenS C ≤ 1 := by
  rw [watermarkMaxCovertTV_def]
  exact csSup_le (Set.range_nonempty _)
    fun _ ⟨m, hm⟩ ↦ hm ▸ watermarkCovertTV_le_one pS pXGivenS C m

/-- Universal upper-bound characterization of `watermarkMaxCovertTV`. -/
theorem watermarkMaxCovertTV_le_iff (C : WatermarkBlockCode X S U n ℓ r) {δ : ℝ} :
    watermarkMaxCovertTV pS pXGivenS C ≤ δ ↔
      ∀ m : Fin ℓ → Bool, watermarkCovertTV pS pXGivenS C m ≤ δ := by
  rw [watermarkMaxCovertTV_def,
    csSup_le_iff (bddAbove_range_watermarkCovertTV pS pXGivenS C) (Set.range_nonempty _),
    Set.forall_mem_range]

end CodeMetrics

section OperationalCapacity

variable {X S : Type*} [Fintype X] [Fintype S] (pS : PMF S) (pXGivenS : DiscreteChannel S X)

/-- Operational achievability of a message/key rate pair `(R, R_K)` for covert multi-bit
watermarking under base state law `pS` and token law `pXGivenS`. -/
def IsAchievableRatePair (R R_K : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ R_K ∧
    ∃ (U : ℕ → Type) (ℓ r : ℕ → ℕ) (C : ∀ n, WatermarkBlockCode X S (U n) n (ℓ n) (r n)),
      (∃ L L_K : ℝ,
        Tendsto (fun n ↦ (ℓ n : ℝ) / (n : ℝ)) atTop (nhds L) ∧ R ≤ L ∧
        Tendsto (fun n ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds L_K) ∧ L_K ≤ R_K) ∧
      Tendsto (fun n ↦ watermarkAvgError pS (C n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ watermarkMaxCovertTV pS pXGivenS (C n)) atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableRatePair`. -/
lemma isAchievableRatePair_def (R R_K : ℝ) :
    IsAchievableRatePair pS pXGivenS R R_K =
      (0 ≤ R ∧ 0 ≤ R_K ∧
        ∃ (U : ℕ → Type) (ℓ r : ℕ → ℕ) (C : ∀ n, WatermarkBlockCode X S (U n) n (ℓ n) (r n)),
          (∃ L L_K : ℝ,
            Tendsto (fun n ↦ (ℓ n : ℝ) / (n : ℝ)) atTop (nhds L) ∧ R ≤ L ∧
            Tendsto (fun n ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds L_K) ∧ L_K ≤ R_K) ∧
          Tendsto (fun n ↦ watermarkAvgError pS (C n)) atTop (nhds 0) ∧
          Tendsto (fun n ↦ watermarkMaxCovertTV pS pXGivenS (C n)) atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsAchievableRatePair`. -/
@[simp, grind =]
theorem isAchievableRatePair_iff {pS : PMF S} {pXGivenS : DiscreteChannel S X} {R R_K : ℝ} :
    IsAchievableRatePair pS pXGivenS R R_K ↔
      0 ≤ R ∧ 0 ≤ R_K ∧
        ∃ (U : ℕ → Type) (ℓ r : ℕ → ℕ) (C : ∀ n, WatermarkBlockCode X S (U n) n (ℓ n) (r n)),
          (∃ L L_K : ℝ,
            Tendsto (fun n ↦ (ℓ n : ℝ) / (n : ℝ)) atTop (nhds L) ∧ R ≤ L ∧
            Tendsto (fun n ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds L_K) ∧ L_K ≤ R_K) ∧
          Tendsto (fun n ↦ watermarkAvgError pS (C n)) atTop (nhds 0) ∧
          Tendsto (fun n ↦ watermarkMaxCovertTV pS pXGivenS (C n)) atTop (nhds 0) := by
  rw [isAchievableRatePair_def]

/-- Zero rate pair `(0, 0)` is achievable via `dmcExtend n pXGivenS`. -/
theorem isAchievableRatePair_zero : IsAchievableRatePair pS pXGivenS 0 0 := by
  rw [isAchievableRatePair_iff]
  let C : ∀ n, WatermarkBlockCode X S Unit n 0 0 := fun n ↦
    { encoder := fun _ _ _ _ ↦ (), channel := fun p ↦ dmcExtend n pXGivenS p.2,
      decoder := fun _ _ _ ↦ false }
  refine ⟨le_rfl, le_rfl, fun _ ↦ Unit, fun _ ↦ 0, fun _ ↦ 0, C,
    ⟨0, 0, by simp, le_rfl, by simp, le_rfl⟩, ?_, ?_⟩
  · have herr : ∀ n, watermarkAvgError pS (C n) = 0 := fun n ↦ by
      have hsub :
          ∀ z : (Fin 0 → Bool) × (Fin 0 → Bool) × (Fin n → S) × (Fin n → X),
            (C n).decoder z.2.2.2 z.2.1 = z.1 := fun _ ↦ Subsingleton.elim _ _
      simp [watermarkAvgError_def, hsub]
    simp_rw [herr]; exact tendsto_const_nhds
  · have htv : ∀ n, watermarkMaxCovertTV pS pXGivenS (C n) = 0 := fun n ↦ by
      refine le_antisymm ?_ (watermarkMaxCovertTV_nonneg _ _ _)
      rw [watermarkMaxCovertTV_le_iff]; intro m; refine le_of_eq ?_
      rw [watermarkCovertTV_def, pmfTVDist_eq_zero_iff, inducedMsgJointPMF_def, baseJointPMF_def]
      congr 1; funext sSeq; rw [inducedChannel_def]; dsimp only [C]; rw [PMF.bind_const]
    simp_rw [htv]; exact tendsto_const_nhds

/-- Operational covert multi-bit watermarking capacity. -/
def covertWatermarkCapacity : ℝ :=
  sSup {R : ℝ | ∃ R_K : ℝ, IsAchievableRatePair pS pXGivenS R R_K}

/-- Definitional unfolding of `covertWatermarkCapacity`. -/
lemma covertWatermarkCapacity_def :
    covertWatermarkCapacity pS pXGivenS =
      sSup {R : ℝ | ∃ R_K : ℝ, IsAchievableRatePair pS pXGivenS R R_K} := by rfl

/-- Operational covert watermarking capacity is nonnegative. -/
theorem covertWatermarkCapacity_nonneg : 0 ≤ covertWatermarkCapacity pS pXGivenS := by
  rw [covertWatermarkCapacity_def]
  exact Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ (isAchievableRatePair_iff.mp h).1

end OperationalCapacity

end WatermarkCodes

/-! ### 4. Single-letter joint law, covert constraint, and capacity optimization -/

section SingleLetter

/-- Single-letter joint distribution `P_{UXS}(u, x, s) = p_S(s) p_{U|S}(u | s) W(x | u, s)`. -/
def singleLetterJointPMF {X S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) : PMF (U × X × S) :=
  pS.bind fun s ↦ (pUGivenS s).bind fun u ↦ (W (u, s)).map fun x ↦ (u, x, s)

/-- Definitional unfolding of `singleLetterJointPMF`. -/
lemma singleLetterJointPMF_def {X S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) :
    singleLetterJointPMF pS pUGivenS W =
      pS.bind fun s ↦ (pUGivenS s).bind fun u ↦ (W (u, s)).map fun x ↦ (u, x, s) := by rfl

/-- Pointwise evaluation of `singleLetterJointPMF`. -/
@[simp, grind =]
theorem singleLetterJointPMF_apply {X S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) (u : U) (x : X) (s : S) :
    singleLetterJointPMF pS pUGivenS W (u, x, s) = pS s * pUGivenS s u * W (u, s) x := by
  classical
  rw [singleLetterJointPMF_def, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.bind_apply, tsum_eq_single u]
    · rw [PMF.map_apply, tsum_eq_single x]
      · simp [mul_assoc]
      · intro x' hx'; simp [Ne.symm hx']
    · intro u' hu'; simp [PMF.map_apply, Ne.symm hu']
  · intro s' hs'; simp [PMF.bind_apply, PMF.map_apply, Ne.symm hs']

/-- Real-valued pointwise evaluation of `singleLetterJointPMF`. -/
theorem toReal_singleLetterJointPMF_apply {X S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) (u : U) (x : X) (s : S) :
    (singleLetterJointPMF pS pUGivenS W (u, x, s)).toReal =
      (pS s).toReal * (pUGivenS s u).toReal * (W (u, s) x).toReal := by
  rw [singleLetterJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- State marginal of `singleLetterJointPMF` recovers `pS`. -/
@[simp, grind =]
theorem map_snd_snd_singleLetterJointPMF {X S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ z.2.2) = pS := by
  rw [singleLetterJointPMF_def, PMF.map_bind]
  have h1 : (fun s ↦ ((pUGivenS s).bind fun u ↦ (W (u, s)).map fun x ↦ (u, x, s)).map
      fun z ↦ z.2.2) = PMF.pure := funext fun s ↦ by
    simp_rw [PMF.map_bind, PMF.map_comp,
      show ∀ u, (fun z : U × X × S ↦ z.2.2) ∘ (fun x ↦ (u, x, s)) = Function.const X s from
        fun _ ↦ rfl,
      PMF.map_const, PMF.bind_const]
  rw [h1, PMF.bind_pure]

/-- Auxiliary marginal of `singleLetterJointPMF` recovers `channelOutputPMF pS pUGivenS`. -/
@[simp, grind =]
theorem map_fst_singleLetterJointPMF {X S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    (singleLetterJointPMF pS pUGivenS W).map Prod.fst = channelOutputPMF pS pUGivenS := by
  rw [singleLetterJointPMF_def, channelOutputPMF_def, PMF.map_bind]
  congr 1; funext s; rw [PMF.map_bind]
  have h1 : (fun u ↦ ((W (u, s)).map fun x ↦ (u, x, s)).map Prod.fst) = PMF.pure :=
    funext fun u ↦ by
      rw [PMF.map_comp, show Prod.fst ∘ (fun x ↦ (u, x, s)) = Function.const X u from rfl,
        PMF.map_const]
  rw [h1, PMF.bind_pure]

/-- `(U, S)` marginal of `singleLetterJointPMF` equals
`(channelJointPMF pS pUGivenS).map Prod.swap`. -/
theorem map_fst_snd_snd_singleLetterJointPMF {X S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ (z.1, z.2.2)) =
      (channelJointPMF pS pUGivenS).map Prod.swap := by
  rw [singleLetterJointPMF_def, channelJointPMF_def, PMF.map_bind, PMF.map_bind]
  congr 1; funext s; simp_rw [PMF.map_bind, PMF.map_comp]
  have h1 : ∀ u : U,
      ((W (u, s)).map ((fun z : U × X × S ↦ (z.1, z.2.2)) ∘ fun x ↦ (u, x, s))) =
        PMF.pure (u, s) := fun u ↦ by
    rw [show (fun z : U × X × S ↦ (z.1, z.2.2)) ∘ (fun x ↦ (u, x, s)) =
      Function.const X (u, s) from rfl, PMF.map_const]
  simp_rw [h1, ← PMF.bind_pure_comp]; rfl

/-- Single-letter covertness constraint `∑_u P_{UXS}(u, x, s) = P_{XS}(x, s)`. -/
def IsCovertSingleLetter {X S U : Type*} [Fintype U] (pS : PMF S)
    (pXGivenS : DiscreteChannel S X) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) : Prop :=
  ∀ (x : X) (s : S), ∑ u : U, singleLetterJointPMF pS pUGivenS W (u, x, s) = pS s * pXGivenS s x

/-- Definitional unfolding of `IsCovertSingleLetter`. -/
lemma isCovertSingleLetter_def {X S U : Type*} [Fintype U] (pS : PMF S)
    (pXGivenS : DiscreteChannel S X) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) :
    IsCovertSingleLetter pS pXGivenS pUGivenS W =
      (∀ (x : X) (s : S),
        ∑ u : U, singleLetterJointPMF pS pUGivenS W (u, x, s) = pS s * pXGivenS s x) := by rfl

/-- Expanded pointwise equivalence for `IsCovertSingleLetter`. -/
@[simp, grind =]
theorem isCovertSingleLetter_iff {X S U : Type*} [Fintype U] {pS : PMF S}
    {pXGivenS : DiscreteChannel S X} {pUGivenS : DiscreteChannel S U}
    {W : DiscreteChannel (U × S) X} :
    IsCovertSingleLetter pS pXGivenS pUGivenS W ↔
      ∀ (x : X) (s : S), ∑ u : U, pS s * pUGivenS s u * W (u, s) x = pS s * pXGivenS s x := by
  simp_rw [isCovertSingleLetter_def, singleLetterJointPMF_apply]

/-- Marginal-law characterization of `IsCovertSingleLetter`. -/
theorem isCovertSingleLetter_iff_map {X S U : Type*} [Fintype U] {pS : PMF S}
    {pXGivenS : DiscreteChannel S X} {pUGivenS : DiscreteChannel S U}
    {W : DiscreteChannel (U × S) X} :
    IsCovertSingleLetter pS pXGivenS pUGivenS W ↔
      (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ (z.2.2, z.2.1)) =
        channelJointPMF pS pXGivenS := by
  classical
  have hsum : ∀ (x : X) (s : S),
      ((singleLetterJointPMF pS pUGivenS W).map fun z ↦ (z.2.2, z.2.1)) (s, x) =
        ∑ u : U, singleLetterJointPMF pS pUGivenS W (u, x, s) := fun x s ↦ by
    rw [PMF.map_apply, tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [tsum_prod', tsum_eq_single x]
    · rw [tsum_eq_single s]
      · simp
      · intro s' hs'; simp [Ne.symm hs']
    · intro x' hx'
      exact tsum_eq_zero_iff.mpr fun s' ↦ by simp [Ne.symm hx']
  rw [isCovertSingleLetter_def, PMF.ext_iff]
  exact ⟨fun h ⟨s, x⟩ ↦ (hsum x s).trans ((h x s).trans (channelJointPMF_apply _ _ _ _).symm),
    fun h x s ↦ (hsum x s).symm.trans ((h (s, x)).trans (channelJointPMF_apply _ _ _ _))⟩

/-- Under `IsCovertSingleLetter`, the `X`-marginal equals `channelOutputPMF pS pXGivenS`. -/
theorem IsCovertSingleLetter.map_token {X S U : Type*} [Fintype U] {pS : PMF S}
    {pXGivenS : DiscreteChannel S X} {pUGivenS : DiscreteChannel S U}
    {W : DiscreteChannel (U × S) X} (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W) :
    (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ z.2.1) = channelOutputPMF pS pXGivenS := by
  rw [← map_snd_channelJointPMF pS pXGivenS, ← isCovertSingleLetter_iff_map.mp hcov, PMF.map_comp]
  rfl

section MutualInformation

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma pmfEntropyBase_two_map_eq_rv {Ω α : Type*} [Fintype α]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF Ω) {f : Ω → α} (hf : Measurable f) :
    pmfEntropyBase 2 (p.map f) = shannonEntropyRVReal f p.toMeasure / Real.log 2 := by
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, ← shannonEntropyReal_toMeasure,
    ← PMF.toMeasure_map f p hf, shannonEntropyRVReal_def, Nat.cast_ofNat]

private lemma pmfEntropyBase_two_eq_measure {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω) :
    pmfEntropyBase 2 p = shannonEntropyReal p.toMeasure / Real.log 2 := by
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, ← shannonEntropyReal_toMeasure,
    Nat.cast_ofNat]

/-- Base-2 mutual information `I(U; X)` of a joint distribution `p : PMF (U × X × S)`. -/
def miUX {U X S : Type*} [Fintype U] [Fintype X] (p : PMF (U × X × S)) : ℝ :=
  pmfEntropyBase 2 (p.map Prod.fst) + pmfEntropyBase 2 (p.map (fun z ↦ z.2.1)) -
    pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.1)))

/-- Definitional unfolding of `miUX`. -/
lemma miUX_def {U X S : Type*} [Fintype U] [Fintype X] (p : PMF (U × X × S)) :
    miUX p = pmfEntropyBase 2 (p.map Prod.fst) + pmfEntropyBase 2 (p.map (fun z ↦ z.2.1)) -
      pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.1))) := by rfl

/-- Base-2 mutual information `I(U; S)` of a joint distribution `p : PMF (U × X × S)`. -/
def miUS {U X S : Type*} [Fintype U] [Fintype S] (p : PMF (U × X × S)) : ℝ :=
  pmfEntropyBase 2 (p.map Prod.fst) + pmfEntropyBase 2 (p.map (fun z ↦ z.2.2)) -
    pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.2)))

/-- Definitional unfolding of `miUS`. -/
lemma miUS_def {U X S : Type*} [Fintype U] [Fintype S] (p : PMF (U × X × S)) :
    miUS p = pmfEntropyBase 2 (p.map Prod.fst) + pmfEntropyBase 2 (p.map (fun z ↦ z.2.2)) -
      pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.2))) := by rfl

/-- Base-2 conditional mutual information `I(U; X | S)` of `p : PMF (U × X × S)`. -/
def miUXGivenS {U X S : Type*} [Fintype U] [Fintype X] [Fintype S] (p : PMF (U × X × S)) : ℝ :=
  pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.2))) +
    pmfEntropyBase 2 (p.map (fun z ↦ (z.2.1, z.2.2))) -
    pmfEntropyBase 2 (p.map (fun z ↦ z.2.2)) - pmfEntropyBase 2 p

/-- Definitional unfolding of `miUXGivenS`. -/
lemma miUXGivenS_def {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) :
    miUXGivenS p = pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.2))) +
      pmfEntropyBase 2 (p.map (fun z ↦ (z.2.1, z.2.2))) -
      pmfEntropyBase 2 (p.map (fun z ↦ z.2.2)) - pmfEntropyBase 2 p := by rfl

/-- Base-2 mutual information `I(U; X, S)` of a joint distribution `p : PMF (U × X × S)`. -/
def miUXS {U X S : Type*} [Fintype U] [Fintype X] [Fintype S] (p : PMF (U × X × S)) : ℝ :=
  pmfEntropyBase 2 (p.map Prod.fst) + pmfEntropyBase 2 (p.map Prod.snd) - pmfEntropyBase 2 p

/-- Definitional unfolding of `miUXS`. -/
lemma miUXS_def {U X S : Type*} [Fintype U] [Fintype X] [Fintype S] (p : PMF (U × X × S)) :
    miUXS p =
      pmfEntropyBase 2 (p.map Prod.fst) + pmfEntropyBase 2 (p.map Prod.snd) -
        pmfEntropyBase 2 p := by rfl

/-- Chain rule `I(U; X, S) = I(U; S) + I(U; X | S)`. -/
theorem miUXS_eq_miUS_add_miUXGivenS {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) : miUXS p = miUS p + miUXGivenS p := by
  rw [miUXS_def, miUS_def, miUXGivenS_def]
  have h : (fun z : U × X × S ↦ (z.2.1, z.2.2)) = Prod.snd := rfl
  rw [h]; ring

section MeasureBridges

/-- Measure-theoretic mutual-information bridge for `miUX`. -/
theorem miUX_eq_toReal_mutualInfoRV {U X S : Type*} [Fintype U] [Fintype X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace S]
    (p : PMF (U × X × S)) :
    miUX p =
      (mutualInfoRV (fun z : U × X × S ↦ z.1) (fun z ↦ z.2.1) p.toMeasure).toReal /
        Real.log 2 := by
  have h1 : Measurable (fun z : U × X × S ↦ z.1) := measurable_fst
  have h2 : Measurable (fun z : U × X × S ↦ z.2.1) := measurable_fst.comp measurable_snd
  rw [miUX_def, pmfEntropyBase_two_map_eq_rv p h1, pmfEntropyBase_two_map_eq_rv p h2,
    pmfEntropyBase_two_map_eq_rv p (h1.prodMk h2),
    toReal_mutualInfoRV_eq_add_sub_joint h1.aemeasurable h2.aemeasurable]
  ring

/-- Measure-theoretic mutual-information bridge for `miUS`. -/
theorem miUS_eq_toReal_mutualInfoRV {U X S : Type*} [Fintype U] [Fintype S]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF (U × X × S)) :
    miUS p =
      (mutualInfoRV (fun z : U × X × S ↦ z.1) (fun z ↦ z.2.2) p.toMeasure).toReal /
        Real.log 2 := by
  have h1 : Measurable (fun z : U × X × S ↦ z.1) := measurable_fst
  have h3 : Measurable (fun z : U × X × S ↦ z.2.2) := measurable_snd.comp measurable_snd
  rw [miUS_def, pmfEntropyBase_two_map_eq_rv p h1, pmfEntropyBase_two_map_eq_rv p h3,
    pmfEntropyBase_two_map_eq_rv p (h1.prodMk h3),
    toReal_mutualInfoRV_eq_add_sub_joint h1.aemeasurable h3.aemeasurable]
  ring

/-- Measure-theoretic mutual-information bridge for `miUXS`. -/
theorem miUXS_eq_toReal_mutualInfoRV {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF (U × X × S)) :
    miUXS p =
      (mutualInfoRV (fun z : U × X × S ↦ z.1) (fun z ↦ z.2) p.toMeasure).toReal /
        Real.log 2 := by
  have h1 : Measurable (fun z : U × X × S ↦ z.1) := measurable_fst
  have h23 : Measurable (fun z : U × X × S ↦ z.2) := measurable_snd
  have hjoint : shannonEntropyRVReal (fun z : U × X × S ↦ (z.1, z.2)) p.toMeasure =
      shannonEntropyReal p.toMeasure := by
    rw [shannonEntropyRVReal_def, show (fun z : U × X × S ↦ (z.1, z.2)) = id from rfl,
      Measure.map_id]
  rw [miUXS_def, pmfEntropyBase_two_map_eq_rv p h1, pmfEntropyBase_two_map_eq_rv p h23,
    pmfEntropyBase_two_eq_measure p,
    toReal_mutualInfoRV_eq_add_sub_joint h1.aemeasurable h23.aemeasurable, hjoint]
  ring

/-- Measure-theoretic conditional mutual-information bridge for `miUXGivenS`. -/
theorem miUXGivenS_eq_condMutualInfoRVReal {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF (U × X × S)) :
    miUXGivenS p =
      condMutualInfoRVReal (fun z : U × X × S ↦ z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2)
        p.toMeasure / Real.log 2 := by
  have h1 : Measurable (fun z : U × X × S ↦ z.1) := measurable_fst
  have h2 : Measurable (fun z : U × X × S ↦ z.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun z : U × X × S ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hassoc : shannonEntropyRVReal (fun z : U × X × S ↦ ((z.1, z.2.1), z.2.2)) p.toMeasure =
      shannonEntropyReal p.toMeasure := by
    let e : (U × X) × S ≃ᵐ U × X × S := MeasurableEquiv.prodAssoc
    have he : id = e ∘ fun z : U × X × S ↦ ((z.1, z.2.1), z.2.2) := rfl
    rw [← shannonEntropyRVReal_comp_equiv e ((h1.prodMk h2).prodMk h3).aemeasurable, ← he,
      shannonEntropyRVReal_def, Measure.map_id]
  rw [miUXGivenS_def, pmfEntropyBase_two_map_eq_rv p (h1.prodMk h3),
    pmfEntropyBase_two_map_eq_rv p (h2.prodMk h3), pmfEntropyBase_two_map_eq_rv p h3,
    pmfEntropyBase_two_eq_measure p,
    condMutualInfoRVReal_eq_joint h1.aemeasurable h2.aemeasurable h3.aemeasurable, hassoc]
  ring

/-- Conditional-entropy difference identity `I(U; X) - I(U; S) = H_2(U | S) - H_2(U | X)`. -/
theorem miUX_sub_miUS_eq_condEntropy {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF (U × X × S)) :
    miUX p - miUS p =
      (condEntropyRVReal (fun z : U × X × S ↦ z.1) (fun z ↦ z.2.2) p.toMeasure -
        condEntropyRVReal (fun z : U × X × S ↦ z.1) (fun z ↦ z.2.1) p.toMeasure) /
          Real.log 2 := by
  have h1 : Measurable (fun z : U × X × S ↦ z.1) := measurable_fst
  have h2 : Measurable (fun z : U × X × S ↦ z.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun z : U × X × S ↦ z.2.2) := measurable_snd.comp measurable_snd
  rw [miUX_eq_toReal_mutualInfoRV, miUS_eq_toReal_mutualInfoRV,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal h1.aemeasurable h2.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal h1.aemeasurable h3.aemeasurable]
  ring

end MeasureBridges

/-- Nonnegativity of `miUX`. -/
theorem miUX_nonneg {U X S : Type*} [Fintype U] [Fintype X] (p : PMF (U × X × S)) :
    0 ≤ miUX p := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤
  rw [miUX_eq_toReal_mutualInfoRV]; exact div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Nonnegativity of `miUS`. -/
theorem miUS_nonneg {U X S : Type*} [Fintype U] [Fintype S] (p : PMF (U × X × S)) :
    0 ≤ miUS p := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [miUS_eq_toReal_mutualInfoRV]; exact div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Nonnegativity of `miUXGivenS`. -/
theorem miUXGivenS_nonneg {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) : 0 ≤ miUXGivenS p := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [miUXGivenS_eq_condMutualInfoRVReal]
  exact div_nonneg (condMutualInfoRVReal_nonneg measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable) log_two_pos.le

/-- Nonnegativity of `miUXS`. -/
theorem miUXS_nonneg {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) : 0 ≤ miUXS p := by
  rw [miUXS_eq_miUS_add_miUXGivenS]; exact add_nonneg (miUS_nonneg p) (miUXGivenS_nonneg p)

/-- Data-processing monotonicity `I(U; X) ≤ I(U; X, S)`. -/
theorem miUX_le_miUXS {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) : miUX p ≤ miUXS p := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [miUX_eq_toReal_mutualInfoRV, miUXS_eq_toReal_mutualInfoRV]
  refine div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ _) ?_) log_two_pos.le
  exact mutualInfoRV_comp_le (X := fun z : U × X × S ↦ z.1) (Y := fun z ↦ z.2)
    measurable_fst.aemeasurable measurable_snd.aemeasurable measurable_id measurable_fst

/-- Bound `I(U; X) - I(U; S) ≤ I(U; X | S)`. -/
theorem miUX_sub_miUS_le_miUXGivenS {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) : miUX p - miUS p ≤ miUXGivenS p := by
  linarith [miUX_le_miUXS p, miUXS_eq_miUS_add_miUXGivenS p]

/-- Alphabet-size upper bound `I(U; X) - I(U; S) ≤ log_2 |X|`. -/
theorem miUX_sub_miUS_le_logb_card {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) : miUX p - miUS p ≤ Real.logb 2 (Fintype.card X) := by
  have h1 : miUX p - miUS p ≤ miUX p := sub_le_self _ (miUS_nonneg p)
  have hmap : p.map Prod.fst = (p.map (fun z ↦ (z.1, z.2.1))).map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hle : pmfEntropyBase 2 (p.map Prod.fst) ≤
      pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.1))) := by
    rw [hmap, pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le _ _) log_two_pos.le
  have h2 : miUX p ≤ pmfEntropyBase 2 (p.map (fun z ↦ z.2.1)) := by
    rw [miUX_def]; linarith
  have h3 : pmfEntropyBase 2 (p.map (fun z ↦ z.2.1)) ≤ Real.logb 2 (Fintype.card X) := by
    rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, Real.logb, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card _) log_two_pos.le
  exact h1.trans (h2.trans h3)

/-- When `U` is a `Subsingleton`, `miUX p = 0`. -/
theorem miUX_eq_zero_of_subsingleton {U X S : Type*} [Fintype U] [Fintype X] [Subsingleton U]
    (p : PMF (U × X × S)) : miUX p = 0 := by
  classical
  obtain ⟨z₀, _⟩ := p.support_nonempty
  have hfst : p.map Prod.fst = PMF.pure z₀.1 := by
    ext u; rw [PMF.map_apply, PMF.pure_apply]
    have h1 : u = z₀.1 := Subsingleton.elim _ _
    have h2 : ∀ z : U × X × S, z₀.1 = z.1 ↔ True := fun _ ↦ iff_true_intro (Subsingleton.elim _ _)
    simp [h1, h2]
  have hinj : Function.Injective (Prod.snd : U × X → X) :=
    fun _ _ h ↦ Prod.ext (Subsingleton.elim _ _) h
  have hmap : p.map (fun z ↦ z.2.1) = (p.map (fun z ↦ (z.1, z.2.1))).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hent : pmfEntropyBase 2 (p.map (fun z ↦ z.2.1)) =
      pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.1))) := by
    rw [hmap, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_map_of_injective _ hinj, pmfShannonEntropyReal_def,
      ← pmfEntropyBase_def]
  rw [miUX_def, hfst, pmfEntropyBase_pure, hent]; ring

end MutualInformation

section SingleLetterChannels

/-- Backward conditional channel `P_{S | U}` induced by `pS` and `pUGivenS`. -/
def singleLetterCondS {S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U) :
    DiscreteChannel U S :=
  fun u ↦
    let q := (channelJointPMF pS pUGivenS).map Prod.swap
    if h : q.map Prod.fst u ≠ 0 then (q.fiberCond Prod.fst u h).map Prod.snd
    else PMF.pure pS.support_nonempty.some

/-- Definitional unfolding of `singleLetterCondS`. -/
lemma singleLetterCondS_def {S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U) :
    singleLetterCondS pS pUGivenS = fun u ↦
      let q := (channelJointPMF pS pUGivenS).map Prod.swap
      if h : q.map Prod.fst u ≠ 0 then (q.fiberCond Prod.fst u h).map Prod.snd
      else PMF.pure pS.support_nonempty.some := by rfl

/-- Joint `(U, X, S)` forward channel `P_{XS | U}` induced by `(pS, pUGivenS, W)`. -/
def singleLetterCondXS {X S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) : DiscreteChannel U (X × S) :=
  fun u ↦ (singleLetterCondS pS pUGivenS u).bind fun s ↦ (W (u, s)).map fun x ↦ (x, s)

/-- Definitional unfolding of `singleLetterCondXS`. -/
lemma singleLetterCondXS_def {X S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) :
    singleLetterCondXS pS pUGivenS W = fun u ↦
      (singleLetterCondS pS pUGivenS u).bind fun s ↦ (W (u, s)).map fun x ↦ (x, s) := by rfl

/-- Forward token channel `P_{X | U}` induced by `(pS, pUGivenS, W)`. -/
def singleLetterCondX {X S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) : DiscreteChannel U X :=
  fun u ↦ (singleLetterCondXS pS pUGivenS W u).map Prod.fst

/-- Definitional unfolding of `singleLetterCondX`. -/
lemma singleLetterCondX_def {X S U : Type*} (pS : PMF S) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X) :
    singleLetterCondX pS pUGivenS W =
      fun u ↦ (singleLetterCondXS pS pUGivenS W u).map Prod.fst := by rfl

/-- `channelJointPMF (channelOutputPMF pS pUGivenS) (singleLetterCondS pS pUGivenS)` recovers
`(channelJointPMF pS pUGivenS).map Prod.swap`. -/
theorem channelJointPMF_singleLetterCondS {S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) :
    channelJointPMF (channelOutputPMF pS pUGivenS) (singleLetterCondS pS pUGivenS) =
      (channelJointPMF pS pUGivenS).map Prod.swap := by
  classical
  let q := (channelJointPMF pS pUGivenS).map Prod.swap
  have hqfst : q.map Prod.fst = channelOutputPMF pS pUGivenS := by
    rw [← map_snd_channelJointPMF pS pUGivenS, PMF.map_comp]; rfl
  ext ⟨u, s⟩; rw [channelJointPMF_apply, singleLetterCondS_def]; dsimp only
  split_ifs with h
  · rw [← hqfst]
    conv_lhs => rhs; rw [PMF.map_apply]
    rw [tsum_eq_single (u, s)]
    · simp only [↓reduceIte, PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
        Set.mem_singleton_iff]
      rw [mul_comm (q (u, s)), ← mul_assoc,
        ENNReal.mul_inv_cancel h ((q.map Prod.fst).apply_ne_top u), one_mul]
    · rintro ⟨u', s'⟩ hne
      by_cases hs' : s' = s
      · subst hs'; have hu' : u' ≠ u := fun heq ↦ hne (congrArg (·, s') heq)
        simp only [↓reduceIte, PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
          Set.mem_singleton_iff, hu', ↓reduceIte, zero_mul]
      · simp [Ne.symm hs']
  · have hu : q.map Prod.fst u = 0 := not_not.mp h
    rw [← hqfst, hu, zero_mul]
    have hle : q (u, s) ≤ q.map Prod.fst u := by
      conv_rhs => rw [PMF.map_apply]
      simpa using le_tsum (fun z : U × S ↦ if u = z.1 then q z else 0) (u, s)
    exact (le_zero_iff.mp (hle.trans_eq hu)).symm

/-- Output marginal of `singleLetterCondS pS pUGivenS` recovers `pS`. -/
@[simp]
theorem channelOutputPMF_singleLetterCondS {S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) :
    channelOutputPMF (channelOutputPMF pS pUGivenS) (singleLetterCondS pS pUGivenS) = pS := by
  rw [← map_snd_channelJointPMF, channelJointPMF_singleLetterCondS, PMF.map_comp,
    show Prod.snd ∘ (Prod.swap : S × U → U × S) = Prod.fst from rfl, map_fst_channelJointPMF]

/-- `channelJointPMF (channelOutputPMF pS pUGivenS) (singleLetterCondXS pS pUGivenS W)`
recovers `singleLetterJointPMF pS pUGivenS W`. -/
theorem channelJointPMF_singleLetterCondXS {X S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    channelJointPMF (channelOutputPMF pS pUGivenS) (singleLetterCondXS pS pUGivenS W) =
      singleLetterJointPMF pS pUGivenS W := by
  classical
  ext ⟨u, x, s⟩; rw [channelJointPMF_apply, singleLetterCondXS_def]; dsimp only
  rw [PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single x]
    · simp only [ite_true]
      rw [← mul_assoc, ← channelJointPMF_apply, channelJointPMF_singleLetterCondS, PMF.map_apply,
        tsum_eq_single (s, u)]
      · simp [channelJointPMF_apply]
      · rintro ⟨s', u'⟩ hne
        have hns : (u, s) ≠ (u', s') := fun h ↦ hne (by cases h; rfl)
        simp only [Prod.swap_prod_mk]
        simp [hns]
    · intro x' hx'; simp [Ne.symm hx']
  · intro s' hs'; simp [PMF.map_apply, Ne.symm hs']

/-- `channelJointPMF (channelOutputPMF pS pUGivenS) (singleLetterCondX pS pUGivenS W)` recovers
the `(U, X)` marginal of `singleLetterJointPMF pS pUGivenS W`. -/
theorem channelJointPMF_singleLetterCondX {X S U : Type*} (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    channelJointPMF (channelOutputPMF pS pUGivenS) (singleLetterCondX pS pUGivenS W) =
      (singleLetterJointPMF pS pUGivenS W).map (fun z ↦ (z.1, z.2.1)) := by
  rw [← channelJointPMF_singleLetterCondXS pS pUGivenS W, channelJointPMF_def,
    channelJointPMF_def, singleLetterCondX_def, PMF.map_bind]
  congr 1; funext u; rw [PMF.map_comp, PMF.map_comp]; rfl

section ChannelMutualInfoBridges

/-- Channel mutual-information representation of `miUS (singleLetterJointPMF pS pUGivenS W)`. -/
theorem miUS_singleLetter {U X S : Type*} [Fintype U] [Fintype S] (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    miUS (singleLetterJointPMF pS pUGivenS W) =
      channelMutualInfo (channelOutputPMF pS pUGivenS) (singleLetterCondS pS pUGivenS) := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have h1 : Measurable (fun z : U × X × S ↦ (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [miUS_eq_toReal_mutualInfoRV, mutualInfoRV_def,
    ← toReal_mutualInfo_channelJointPMF (channelOutputPMF pS pUGivenS)
      (singleLetterCondS pS pUGivenS),
    channelJointPMF_singleLetterCondS, ← map_fst_snd_snd_singleLetterJointPMF pS pUGivenS W,
    ← PMF.toMeasure_map _ _ h1]

/-- Channel mutual-information representation of `miUX (singleLetterJointPMF pS pUGivenS W)`. -/
theorem miUX_singleLetter {U X S : Type*} [Fintype U] [Fintype X] (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    miUX (singleLetterJointPMF pS pUGivenS W) =
      channelMutualInfo (channelOutputPMF pS pUGivenS) (singleLetterCondX pS pUGivenS W) := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤
  have h1 : Measurable (fun z : U × X × S ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [miUX_eq_toReal_mutualInfoRV, mutualInfoRV_def,
    ← toReal_mutualInfo_channelJointPMF (channelOutputPMF pS pUGivenS)
      (singleLetterCondX pS pUGivenS W),
    channelJointPMF_singleLetterCondX, ← PMF.toMeasure_map _ _ h1]

/-- Channel mutual-information representation of `miUXS (singleLetterJointPMF pS pUGivenS W)`. -/
theorem miUXS_singleLetter {U X S : Type*} [Fintype U] [Fintype X] [Fintype S] (pS : PMF S)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X) :
    miUXS (singleLetterJointPMF pS pUGivenS W) =
      channelMutualInfo (channelOutputPMF pS pUGivenS) (singleLetterCondXS pS pUGivenS W) := by
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [miUXS_eq_toReal_mutualInfoRV, mutualInfoRV_def,
    ← toReal_mutualInfo_channelJointPMF (channelOutputPMF pS pUGivenS)
      (singleLetterCondXS pS pUGivenS W),
    channelJointPMF_singleLetterCondXS, show (fun z : U × X × S ↦ (z.1, z.2)) = id from rfl,
    Measure.map_id]

end ChannelMutualInfoBridges

end SingleLetterChannels

section Capacity

variable {X S : Type*} [Fintype X] [Fintype S] (pS : PMF S) (pXGivenS : DiscreteChannel S X)

/-- Set of single-letter achievable rates `I(U; X) - I(U; S)` under covertness. -/
def singleLetterFeasibleRates : Set ℝ :=
  {r : ℝ | ∃ (U : Type) (_ : Fintype U) (pUGivenS : DiscreteChannel S U)
    (W : DiscreteChannel (U × S) X),
    IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
      r = miUX (singleLetterJointPMF pS pUGivenS W) -
        miUS (singleLetterJointPMF pS pUGivenS W)}

/-- Definitional unfolding of `singleLetterFeasibleRates`. -/
lemma singleLetterFeasibleRates_def :
    singleLetterFeasibleRates pS pXGivenS =
      {r : ℝ | ∃ (U : Type) (_ : Fintype U) (pUGivenS : DiscreteChannel S U)
        (W : DiscreteChannel (U × S) X),
        IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
          r = miUX (singleLetterJointPMF pS pUGivenS W) -
            miUS (singleLetterJointPMF pS pUGivenS W)} := by rfl

/-- Membership characterization for `singleLetterFeasibleRates`. -/
theorem mem_singleLetterFeasibleRates_iff {pS : PMF S} {pXGivenS : DiscreteChannel S X}
    {r : ℝ} :
    r ∈ singleLetterFeasibleRates pS pXGivenS ↔
      ∃ (U : Type) (_ : Fintype U) (pUGivenS : DiscreteChannel S U)
        (W : DiscreteChannel (U × S) X),
        IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
          r = miUX (singleLetterJointPMF pS pUGivenS W) -
            miUS (singleLetterJointPMF pS pUGivenS W) := by
  rw [singleLetterFeasibleRates_def]; rfl

/-- Single-letter covert watermarking capacity `sup_{p(u|s), W(x|u,s)} (I(U;X) - I(U;S))`. -/
def singleLetterCapacity : ℝ := sSup (singleLetterFeasibleRates pS pXGivenS)

/-- Definitional unfolding of `singleLetterCapacity`. -/
lemma singleLetterCapacity_def :
    singleLetterCapacity pS pXGivenS = sSup (singleLetterFeasibleRates pS pXGivenS) := by rfl

/-- Zero rate is feasible in `singleLetterFeasibleRates` via a unit auxiliary alphabet. -/
theorem zero_mem_singleLetterFeasibleRates : 0 ∈ singleLetterFeasibleRates pS pXGivenS := by
  rw [mem_singleLetterFeasibleRates_iff]
  refine ⟨Unit, inferInstance, fun _ ↦ PMF.pure (), fun p ↦ pXGivenS p.2, ?_, ?_⟩
  · rw [isCovertSingleLetter_iff]; intro x s; simp
  · rw [miUX_singleLetter, miUS_singleLetter, channelMutualInfo_eq_zero_of_subsingleton_left,
      channelMutualInfo_eq_zero_of_subsingleton_left, sub_zero]

/-- `singleLetterFeasibleRates pS pXGivenS` is bounded above by `log_2 |X|`. -/
theorem bddAbove_singleLetterFeasibleRates :
    BddAbove (singleLetterFeasibleRates pS pXGivenS) := by
  refine ⟨Real.logb 2 (Fintype.card X), ?_⟩
  rintro r hr; rw [mem_singleLetterFeasibleRates_iff] at hr
  rcases hr with ⟨U, _, pUGivenS, W, _, rfl⟩
  exact miUX_sub_miUS_le_logb_card _

/-- Single-letter covert watermarking capacity is nonnegative. -/
theorem singleLetterCapacity_nonneg : 0 ≤ singleLetterCapacity pS pXGivenS := by
  rw [singleLetterCapacity_def]
  exact le_csSup (bddAbove_singleLetterFeasibleRates pS pXGivenS)
    (zero_mem_singleLetterFeasibleRates pS pXGivenS)

/-- Single-letter covert watermarking capacity is bounded above by `log_2 |X|`. -/
theorem singleLetterCapacity_le_logb_card :
    singleLetterCapacity pS pXGivenS ≤ Real.logb 2 (Fintype.card X) := by
  rw [singleLetterCapacity_def]
  refine csSup_le ⟨0, zero_mem_singleLetterFeasibleRates pS pXGivenS⟩ ?_
  rintro r hr; rw [mem_singleLetterFeasibleRates_iff] at hr
  rcases hr with ⟨U, _, pUGivenS, W, _, rfl⟩
  exact miUX_sub_miUS_le_logb_card _

end Capacity

end SingleLetter

end Papers.arxiv_2605_16709

end

end
