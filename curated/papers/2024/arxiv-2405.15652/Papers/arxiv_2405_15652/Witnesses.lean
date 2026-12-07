module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simen Gaure, Stefanos Koffas, Stjepan
   Picek, Sondre Rønjom, "$$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert
   Channels", arXiv:2405.15652, https://arxiv.org/abs/2405.15652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15652.AnomalyTest
public import Papers.arxiv_2405_15652.GreedyPartition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2405.15652`)

Concrete, non-degenerate finite token-distribution witnesses on `Fin 4` demonstrating joint
satisfiability of all main-theorem hypotheses across Sections 2–5:

- `witnessDist`: a 4-token non-uniform softmax distribution at the paper's temperature `T = 1.1`
  (`main.tex:108`) with exact probabilities `(1/2, 1/4, 1/8, 1/8)`, Shannon entropy `7 / 4`,
  non-trivial top-$p$ truncation at `C = 4 / 5` (`topPCutoff = 3`, statistical distance `1 / 8`),
  strictly positive anomaly-test variance `avgInfoDeviationVariance = 11 / 32 > 0`, and a concrete
  3-level multi-bit binary-splitting channel achieving exact entropy rate `7 / 4` bits/token.
- `witnessImbalancedDist`: a 4-token imbalanced distribution `(9/20, 1/4, 1/5, 1/10)` with a
  single split `(S₀, S₁) = ({0}, {1, 2, 3})` having strictly positive statistical distance `1 / 20`,
  split entropy `≥ 98 / 100`, and jointly satisfying the Cachin KL, multi-token `√N · δ`, and
  Goldreich `O(ε⁻²)` sample-complexity theorems.
-/

public section

open scoped ENNReal NNReal Cslib.Probability.PMF

namespace Papers.arxiv_2405_15652

/-! ### Non-Uniform 4-Token Softmax Witness at Temperature `T = 1.1` -/

section DyadicWitness

/-- Paper's operating temperature `T = 1.1 = 11 / 10` (`main.tex:108`). -/
noncomputable def witnessTemperature : ℝ := 11 / 10

/-- Non-uniform 4-token logits scaled for `T = 1.1` so `softmaxPMF` gives `(1/2, 1/4, 1/8, 1/8)`. -/
noncomputable def witnessLogits : Fin 4 → ℝ :=
  ![0, -(11 / 10) * Real.log 2, -(11 / 10) * Real.log 4, -(11 / 10) * Real.log 4]

/-- Concrete 4-token softmax distribution at temperature `T = 1.1`. -/
noncomputable def witnessDist : PMF (Fin 4) :=
  softmaxPMF witnessLogits witnessTemperature

/-- Exact probabilities of `witnessDist`: `(1/2, 1/4, 1/8, 1/8)`. -/
theorem witnessDist_apply_toReal :
    (witnessDist 0).toReal = 1 / 2 ∧
    (witnessDist 1).toReal = 1 / 4 ∧
    (witnessDist 2).toReal = 1 / 8 ∧
    (witnessDist 3).toReal = 1 / 8 := by
  have he0 : Real.exp (witnessLogits 0 / witnessTemperature) = 1 := by
    simp [witnessLogits, witnessTemperature]
  have he1 : Real.exp (witnessLogits 1 / witnessTemperature) = 1 / 2 := by
    have hdiv : witnessLogits 1 / witnessTemperature = -Real.log 2 := by
      simp [witnessLogits, witnessTemperature]; ring
    rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have he2 : Real.exp (witnessLogits 2 / witnessTemperature) = 1 / 4 := by
    have hdiv : witnessLogits 2 / witnessTemperature = -Real.log 4 := by
      simp [witnessLogits, witnessTemperature]; ring
    rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have he3 : Real.exp (witnessLogits 3 / witnessTemperature) = 1 / 4 := by
    have hdiv : witnessLogits 3 / witnessTemperature = -Real.log 4 := by
      simp [witnessLogits, witnessTemperature]; ring
    rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have hsum : ∑ j : Fin 4, Real.exp (witnessLogits j / witnessTemperature) = 2 := by
    rw [Fin.sum_univ_four, he0, he1, he2, he3]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [witnessDist, softmaxPMF_apply_toReal, hsum, he0]
  · rw [witnessDist, softmaxPMF_apply_toReal, hsum, he1]; norm_num
  · rw [witnessDist, softmaxPMF_apply_toReal, hsum, he2]; norm_num
  · rw [witnessDist, softmaxPMF_apply_toReal, hsum, he3]; norm_num

/-- Exact token surprisals of `witnessDist`: `(1, 2, 3, 3)` bits. -/
theorem witnessDist_surprisal :
    tokenSurprisal witnessDist 0 = 1 ∧
    tokenSurprisal witnessDist 1 = 2 ∧
    tokenSurprisal witnessDist 2 = 3 ∧
    tokenSurprisal witnessDist 3 = 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := witnessDist_apply_toReal
  have hlog2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have hlog4 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [one_div, Real.logb_inv, h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hlog8 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [one_div, Real.logb_inv, h8, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [tokenSurprisal_eq_neg_logb]
      first | rw [h0, hlog2] | rw [h1, hlog4] | rw [h2, hlog8] | rw [h3, hlog8]
      norm_num

/-- Exact Shannon entropy of `witnessDist` is `7 / 4` bits (strictly positive). -/
theorem witnessDist_entropy : tokenEntropy witnessDist = 7 / 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := witnessDist_apply_toReal
  obtain ⟨s0, s1, s2, s3⟩ := witnessDist_surprisal
  rw [tokenEntropy_eq_sum_surprisal, Fin.sum_univ_four, h0, h1, h2, h3, s0, s1, s2, s3]
  norm_num

/-- Non-trivial top-$p$ truncation witness at cutoff `C = 4 / 5` on `witnessDist`:
`topPCutoff witnessDist (4 / 5) = 3` (since `1/2 + 1/4 = 3/4 < 4/5 ≤ 7/8 = 1/2 + 1/4 + 1/8`),
and the statistical distance to `topPPMF` equals `1 / 8 > 0`. -/
theorem witnessDist_topPCutoff :
    topPCutoff witnessDist (4 / 5) = 3 ∧
      dist witnessDist (topPPMF witnessDist (4 / 5) (by norm_num) (by norm_num)) = 1 / 8 := by
  obtain ⟨h0, h1, h2, _⟩ := witnessDist_apply_toReal
  have hp1 : prefixMass witnessDist 1 = 1 / 2 := by
    rw [prefixMass_succ witnessDist (n := 0) (by decide), prefixMass_zero, zero_add]
    exact h0
  have hp2 : prefixMass witnessDist 2 = 3 / 4 := by
    rw [prefixMass_succ witnessDist (n := 1) (by decide), hp1]
    change 1 / 2 + (witnessDist 1).toReal = 3 / 4
    rw [h1]; norm_num
  have hp3 : prefixMass witnessDist 3 = 7 / 8 := by
    rw [prefixMass_succ witnessDist (n := 2) (by decide), hp2]
    change 3 / 4 + (witnessDist 2).toReal = 7 / 8
    rw [h2]; norm_num
  have hge3 : 3 ≤ topPCutoff witnessDist (4 / 5) := by
    by_contra hlt
    push Not at hlt
    have hle2 : topPCutoff witnessDist (4 / 5) ≤ 2 := by omega
    have hmass_le : prefixMass witnessDist (topPCutoff witnessDist (4 / 5)) ≤ 3 / 4 := by
      calc prefixMass witnessDist (topPCutoff witnessDist (4 / 5))
          ≤ prefixMass witnessDist 2 := prefixMass_mono witnessDist hle2
        _ = 3 / 4 := hp2
    have hmass_ge := le_prefixMass_topPCutoff witnessDist (C := 4 / 5) (by norm_num) (by norm_num)
    linarith
  have hle3 : topPCutoff witnessDist (4 / 5) ≤ 3 := by
    by_contra hgt
    push Not at hgt
    have hlt := prefixMass_lt_of_lt_topPCutoff witnessDist (C := 4 / 5) (by norm_num) hgt
    linarith
  have hcut : topPCutoff witnessDist (4 / 5) = 3 := Nat.le_antisymm hle3 hge3
  refine ⟨hcut, ?_⟩
  rw [dist_topPPMF_eq, hcut, hp3]
  norm_num

/-- Exact anomaly-test variance on a 2-token sequence of `witnessDist` is `11 / 32 > 0`,
demonstrating non-vacuity of the Section 4 test statistics and Chebyshev / Gaussian `p`-value
theorems. -/
theorem witnessDist_anomalyVariance :
    avgInfoDeviationVariance (fun _ : Fin 2 ↦ witnessDist) = 11 / 32 := by
  obtain ⟨h0, h1, h2, h3⟩ := witnessDist_apply_toReal
  obtain ⟨s0, s1, s2, s3⟩ := witnessDist_surprisal
  rw [avgInfoDeviationVariance_const, Fin.sum_univ_four, h0, h1, h2, h3, s0, s1, s2, s3,
    witnessDist_entropy]
  norm_num

/-- Concrete 3-level binary partitioner on `Fin 4` matching `witnessDist`:
`{0, 1, 2, 3} ↦ ({0}, {1, 2, 3})`, `{1, 2, 3} ↦ ({1}, {2, 3})`, `{2, 3} ↦ ({2}, {3})`. -/
def witnessDyadicPartition (S : Finset (Fin 4)) : Option (Finset (Fin 4) × Finset (Fin 4)) :=
  if S = Finset.univ then some ({0}, {1, 2, 3})
  else if S = {1, 2, 3} then some ({1}, {2, 3})
  else if S = {2, 3} then some ({2}, {3})
  else none

/-- `witnessDyadicPartition` is a valid partitioner for `witnessDist` at the maximal threshold
`H_s = 1`. -/
theorem isValidPartitioner_witnessDyadic :
    IsValidPartitioner witnessDist 1 witnessDyadicPartition := by
  obtain ⟨h0, h1, h2, h3⟩ := witnessDist_apply_toReal
  refine IsValidPartitioner.of_forall fun S S₀ S₁ _ hsplit ↦ ?_
  simp only [witnessDyadicPartition] at hsplit
  split_ifs at hsplit with hs1 hs2 hs3
  · injection hsplit with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨by decide, by rw [hs1]; decide, by decide, by decide, ?_⟩
    have hm0 : subsetMass witnessDist {0} = 1 / 2 := by
      rw [subsetMass_eq_sum, Finset.sum_singleton, h0]
    have hm1 : subsetMass witnessDist {1, 2, 3} = 1 / 2 := by
      rw [subsetMass_eq_sum]
      have : ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)), (witnessDist a).toReal =
          (witnessDist 1).toReal + (witnessDist 2).toReal + (witnessDist 3).toReal := by
        simp [add_assoc]
      rw [this, h1, h2, h3]; norm_num
    rw [splitEntropy_eq_binaryEntropyBits, hm0, hm1]
    norm_num [binaryEntropyBits_half]
  · injection hsplit with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨by decide, by rw [hs2]; decide, by decide, by decide, ?_⟩
    have hm0 : subsetMass witnessDist {1} = 1 / 4 := by
      rw [subsetMass_eq_sum, Finset.sum_singleton, h1]
    have hm1 : subsetMass witnessDist {2, 3} = 1 / 4 := by
      rw [subsetMass_eq_sum]
      have : ∑ a ∈ ({2, 3} : Finset (Fin 4)), (witnessDist a).toReal =
          (witnessDist 2).toReal + (witnessDist 3).toReal := by simp
      rw [this, h2, h3]; norm_num
    rw [splitEntropy_eq_binaryEntropyBits, hm0, hm1]
    norm_num [binaryEntropyBits_half]
  · injection hsplit with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨by decide, by rw [hs3]; decide, by decide, by decide, ?_⟩
    have hm0 : subsetMass witnessDist {2} = 1 / 8 := by
      rw [subsetMass_eq_sum, Finset.sum_singleton, h2]
    have hm1 : subsetMass witnessDist {3} = 1 / 8 := by
      rw [subsetMass_eq_sum, Finset.sum_singleton, h3]
    rw [splitEntropy_eq_binaryEntropyBits, hm0, hm1]
    norm_num [binaryEntropyBits_half]

/-- `activeSupport witnessDist = Finset.univ` (all 4 tokens have positive probability). -/
theorem activeSupport_witnessDist : activeSupport witnessDist = Finset.univ := by
  ext a
  rw [mem_activeSupport, witnessDist, support_softmaxPMF]
  simp

/-- `witnessDyadicPartition` encodes an expected `7 / 4` bits per token on `witnessDist`, matching
its Shannon entropy `H(witnessDist) = 7 / 4` (`main.tex:106, 118`). -/
theorem expectedEncodedBits_witnessDyadic :
    expectedEncodedBits witnessDist witnessDyadicPartition = 7 / 4 := by
  rw [expectedEncodedBits_eq_aux, activeSupport_witnessDist]
  have h0 : expectedEncodedBitsAux witnessDyadicPartition ({0} : Finset (Fin 4)) = 0 :=
    expectedEncodedBitsAux_none witnessDyadicPartition (by decide)
  have h1 : expectedEncodedBitsAux witnessDyadicPartition ({1} : Finset (Fin 4)) = 0 :=
    expectedEncodedBitsAux_none witnessDyadicPartition (by decide)
  have h2 : expectedEncodedBitsAux witnessDyadicPartition ({2} : Finset (Fin 4)) = 0 :=
    expectedEncodedBitsAux_none witnessDyadicPartition (by decide)
  have h3 : expectedEncodedBitsAux witnessDyadicPartition ({3} : Finset (Fin 4)) = 0 :=
    expectedEncodedBitsAux_none witnessDyadicPartition (by decide)
  have h23 : expectedEncodedBitsAux witnessDyadicPartition ({2, 3} : Finset (Fin 4)) = 1 := by
    rw [expectedEncodedBitsAux_some witnessDyadicPartition (S₀ := {2}) (S₁ := {3})
      (by decide) (by decide), h2, h3]
    norm_num
  have h123 :
      expectedEncodedBitsAux witnessDyadicPartition ({1, 2, 3} : Finset (Fin 4)) = 3 / 2 := by
    rw [expectedEncodedBitsAux_some witnessDyadicPartition (S₀ := {1}) (S₁ := {2, 3})
      (by decide) (by decide), h1, h23]
    norm_num
  rw [expectedEncodedBitsAux_some witnessDyadicPartition (S₀ := {0}) (S₁ := {1, 2, 3})
    (by decide) (by decide), h0, h123]
  norm_num

/-- Concrete multi-bit encoding/decoding witness: sending the all-ones bitstream `fun _ ↦ true`
encodes `3` bits into token `3`, and Algorithm 2 decodes `[true, true, true]`. -/
theorem witness_multiBit_roundTrip :
    (3, (3 : Fin 4)) ∈
      (encodeBitsPMF witnessDist witnessDyadicPartition isValidPartitioner_witnessDyadic
        (fun _ ↦ true)).support ∧
    decodeBits witnessDist witnessDyadicPartition (3 : Fin 4) = [true, true, true] := by
  have hleaf : encodeLeaf witnessDyadicPartition (fun _ ↦ true) (Finset.univ : Finset (Fin 4)) 0 =
      (3, {3}) := by
    rw [encodeLeaf_some witnessDyadicPartition (fun _ ↦ true) (S₀ := {0}) (S₁ := {1, 2, 3})
      (by decide) (by decide) 0]
    simp only [↓reduceIte]
    rw [encodeLeaf_some witnessDyadicPartition (fun _ ↦ true) (S₀ := {1}) (S₁ := {2, 3})
      (by decide) (by decide) 1]
    simp only [↓reduceIte]
    rw [encodeLeaf_some witnessDyadicPartition (fun _ ↦ true) (S₀ := {2}) (S₁ := {3})
      (by decide) (by decide) 2]
    simp only [↓reduceIte]
    exact encodeLeaf_none witnessDyadicPartition (fun _ ↦ true) (by decide) 3
  have hmem : (3, (3 : Fin 4)) ∈
      (encodeBitsPMF witnessDist witnessDyadicPartition isValidPartitioner_witnessDyadic
        (fun _ ↦ true)).support := by
    rw [mem_support_encodeBitsPMF_iff, activeSupport_witnessDist, hleaf]
    refine ⟨rfl, by simp, ?_⟩
    rw [witnessDist, support_softmaxPMF]
    trivial
  refine ⟨hmem, ?_⟩
  have hdec := decodeBits_encodeBits witnessDist witnessDyadicPartition
    isValidPartitioner_witnessDyadic (fun _ ↦ true) hmem
  simpa using hdec

end DyadicWitness

/-! ### Imbalanced Split Witness: Strictly Positive Statistical Distance & Cachin Security -/

section ImbalancedWitness

/-- Non-uniform 4-token distribution `(9/20, 1/4, 1/5, 1/10)` whose binary split
`({0}, {1, 2, 3})` has exact imbalance `δ = 1 / 10` and statistical distance `1 / 20 > 0`. -/
noncomputable def witnessImbalancedDist : PMF (Fin 4) :=
  PMF.ofFintype
    (fun i : Fin 4 ↦ ENNReal.ofReal (![9 / 20, 1 / 4, 1 / 5, 1 / 10] i))
    (by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Exact probabilities of `witnessImbalancedDist`. -/
theorem witnessImbalancedDist_apply_toReal :
    (witnessImbalancedDist 0).toReal = 9 / 20 ∧
    (witnessImbalancedDist 1).toReal = 1 / 4 ∧
    (witnessImbalancedDist 2).toReal = 1 / 5 ∧
    (witnessImbalancedDist 3).toReal = 1 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · change (ENNReal.ofReal _).toReal = _
      rw [ENNReal.toReal_ofReal (by norm_num)]
      simp

/-- Joint non-vacuity witness for the single-split statistical distance, Cachin KL-divergence,
multi-token `√N · δ`, and Goldreich sample-complexity theorems on a strictly imbalanced split
(`δ = 1 / 10`, statistical distance `1 / 20 > 0`, split entropy `≥ 98 / 100`). -/
theorem witness_imbalanced_joint_nonvacuity :
    ∃ (S₀ S₁ : Finset (Fin 4))
      (h₀ : ∃ a ∈ (S₀ : Set (Fin 4)), a ∈ witnessImbalancedDist.support)
      (h₁ : ∃ a ∈ (S₁ : Set (Fin 4)), a ∈ witnessImbalancedDist.support),
      Disjoint S₀ S₁ ∧ witnessImbalancedDist.support ⊆ (S₀ ∪ S₁ : Finset (Fin 4)) ∧
      dist witnessImbalancedDist (oneStepSplitPMF witnessImbalancedDist S₀ S₁ h₀ h₁) = 1 / 20 ∧
      (98 / 100 : ℝ) ≤ splitEntropy witnessImbalancedDist S₀ S₁ ∧
      1 - (98 / 100 : ℝ) ≤ 1 / (4 * Real.log 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := witnessImbalancedDist_apply_toReal
  have hsupp0 : ∃ a ∈ (({0} : Finset (Fin 4)) : Set (Fin 4)),
      a ∈ witnessImbalancedDist.support := by
    refine ⟨0, by simp, ?_⟩
    rw [PMF.mem_support_iff]
    intro hz
    rw [hz, ENNReal.toReal_zero] at h0
    norm_num at h0
  have hsupp1 : ∃ a ∈ (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)),
      a ∈ witnessImbalancedDist.support := by
    refine ⟨1, by simp, ?_⟩
    rw [PMF.mem_support_iff]
    intro hz
    rw [hz, ENNReal.toReal_zero] at h1
    norm_num at h1
  refine ⟨{0}, {1, 2, 3}, hsupp0, hsupp1, by decide, ?_, ?_, ?_, ?_⟩
  · intro a _
    have huniv : ({0} ∪ {1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    rw [huniv]
    simp
  · have hcov : witnessImbalancedDist.support ⊆ ({0} ∪ {1, 2, 3} : Finset (Fin 4)) := by
      intro a _
      have huniv : ({0} ∪ {1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      rw [huniv]; simp
    rw [dist_oneStepSplitPMF_eq witnessImbalancedDist (by decide) hcov hsupp0 hsupp1,
      subsetMass_eq_sum, Finset.sum_singleton, h0]
    norm_num
  · have hm0 : subsetMass witnessImbalancedDist {0} = 9 / 20 := by
      rw [subsetMass_eq_sum, Finset.sum_singleton, h0]
    have hm1 : subsetMass witnessImbalancedDist {1, 2, 3} = 11 / 20 := by
      rw [subsetMass_eq_sum]
      have : ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)), (witnessImbalancedDist a).toReal =
          (witnessImbalancedDist 1).toReal + (witnessImbalancedDist 2).toReal +
            (witnessImbalancedDist 3).toReal := by simp [add_assoc]
      rw [this, h1, h2, h3]; norm_num
    rw [splitEntropy_eq_splitEntropyDelta witnessImbalancedDist (by linarith), hm0, hm1]
    have hdiff : ((11 / 20 : ℝ) - 9 / 20) / (9 / 20 + 11 / 20) = 1 / 10 := by norm_num
    rw [hdiff]
    have hub := one_sub_splitEntropyDelta_le_sq_div_log_two (δ := 1 / 10)
      (by norm_num) (by norm_num)
    have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hdiv : (1 / 10 : ℝ) ^ 2 / Real.log 2 ≤ 2 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have hlog : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    linarith

end ImbalancedWitness

end Papers.arxiv_2405_15652
