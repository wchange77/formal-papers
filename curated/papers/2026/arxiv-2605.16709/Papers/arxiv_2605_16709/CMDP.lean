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

public import Papers.arxiv_2605_16709.Model
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Continuity
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constrained Markov Decision Process Formulation for Multi-Block Watermarking

Formalization of the finite-horizon constrained Markov decision process (CMDP) formulation,
exact augmented-state distribution update, discounted GP-rate objective and TV-covertness cost,
Lagrangian weak duality and saddle-point optimality, and primal-dual policy gradient update from
`Twocolumn.tex` (Section IV-A, `tab:CMDP`, `eq:optimization problem`, `eq:augmentationstate`, and
Algorithm 1). All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_16709

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### 1. CMDP components and augmented-state transition -/

section CMDPComponents
variable {S_blk U_blk X_blk : Type*}

/-- Policy action `(P_{U^{(b)}|S^{(b)}}, W_{X^{(b)}|U^{(b)}, S^{(b)}})` at block `b`. -/
abbrev BlockPolicyAction (S_blk U_blk X_blk : Type*) : Type _ :=
  DiscreteChannel S_blk U_blk × DiscreteChannel (U_blk × S_blk) X_blk

/-- Exact augmented-state transition `Z^{(b+1)} = \mathcal{T}_\theta(Z^{(b)}, a^{(b)})`
induced by deterministic context update `fTheta : X_blk → S_blk → S_blk`. -/
def cmdpTransition (fTheta : X_blk → S_blk → S_blk) (Z : PMF S_blk)
    (a : BlockPolicyAction S_blk U_blk X_blk) : PMF S_blk :=
  Z.bind fun s ↦ (a.1 s).bind fun u ↦ (a.2 (u, s)).map fun x ↦ fTheta x s
/-- Definitional unfolding of `cmdpTransition`. -/
lemma cmdpTransition_def (fTheta : X_blk → S_blk → S_blk) (Z : PMF S_blk)
    (a : BlockPolicyAction S_blk U_blk X_blk) : cmdpTransition fTheta Z a =
      Z.bind fun s ↦ (a.1 s).bind fun u ↦ (a.2 (u, s)).map fun x ↦ fTheta x s := by rfl

/-- Representation of `cmdpTransition` as pushforward of `singleLetterJointPMF`. -/
theorem cmdpTransition_eq_map_singleLetterJointPMF (fTheta : X_blk → S_blk → S_blk)
    (Z : PMF S_blk) (a : BlockPolicyAction S_blk U_blk X_blk) :
    cmdpTransition fTheta Z a =
      (singleLetterJointPMF Z a.1 a.2).map (fun z ↦ fTheta z.2.1 z.2.2) := by
  rw [cmdpTransition_def, singleLetterJointPMF_def, PMF.map_bind]
  congr 1; funext s; rw [PMF.map_bind]; congr 1; funext u; rw [PMF.map_comp]; rfl

/-- Pointwise state-distribution update formula (`eq:augmentationstate`). -/
@[simp, grind =]
theorem cmdpTransition_apply [Fintype S_blk] [Fintype U_blk] [Fintype X_blk] [DecidableEq S_blk]
    (fTheta : X_blk → S_blk → S_blk) (Z : PMF S_blk)
    (a : BlockPolicyAction S_blk U_blk X_blk) (s' : S_blk) :
    cmdpTransition fTheta Z a s' =
      ∑ s : S_blk, Z s * ∑ u : U_blk, a.1 s u *
        ∑ x ∈ Finset.univ.filter (fun x : X_blk ↦ fTheta x s = s'), a.2 (u, s) x := by
  classical
  rw [cmdpTransition_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1; rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : fTheta x s = s'
    · simp [hx]
    · simp [hx, Ne.symm hx]

/-- Support-restricted state-distribution update when `a.2 (u, s)` is supported in
`(pXGivenS s).support` for every `s ∈ Z.support` and `u : U_blk`. -/
theorem cmdpTransition_apply_support [Fintype S_blk] [Fintype U_blk] [Fintype X_blk]
    [DecidableEq S_blk] (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z : PMF S_blk) (a : BlockPolicyAction S_blk U_blk X_blk)
    (hsupp : ∀ s ∈ Z.support, ∀ u : U_blk, (a.2 (u, s)).support ⊆ (pXGivenS s).support)
    (s' : S_blk) :
    cmdpTransition fTheta Z a s' =
      ∑ s : S_blk, Z s * ∑ u : U_blk, a.1 s u *
        ∑ x ∈ Finset.univ.filter (fun x : X_blk ↦ fTheta x s = s'),
          ((pXGivenS s).support.indicator (a.2 (u, s))) x := by
  rw [cmdpTransition_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : Z s = 0
  · simp [hs]
  · have hmem : s ∈ Z.support := (Z.mem_support_iff s).mpr hs
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ (pXGivenS s).support
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact (a.2 (u, s)).apply_eq_zero_iff x |>.mpr fun h ↦ hx (hsupp s hmem u h)

/-- Any single-letter covert action preserves the unwatermarked next-block state law. -/
theorem cmdpTransition_of_isCovertSingleLetter [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} (fTheta : X_blk → S_blk → S_blk) (Z : PMF S_blk)
    {a : BlockPolicyAction S_blk U_blk X_blk} (hcov : IsCovertSingleLetter Z pXGivenS a.1 a.2) :
    cmdpTransition fTheta Z a = Z.bind fun s ↦ (pXGivenS s).map fun x ↦ fTheta x s := by
  rw [cmdpTransition_eq_map_singleLetterJointPMF,
    show (fun z : U_blk × X_blk × S_blk ↦ fTheta z.2.1 z.2.2) =
      (fun p : S_blk × X_blk ↦ fTheta p.2 p.1) ∘ (fun z ↦ (z.2.2, z.2.1)) from rfl,
    ← PMF.map_comp, isCovertSingleLetter_iff_map.mp hcov, channelJointPMF_def, PMF.map_bind]
  congr 1; funext s; rw [PMF.map_comp]; rfl

/-- Single-block CMDP reward `r(Z, a) = I(U; X) - I(U; S)` (`tab:CMDP`, row 3). -/
def cmdpReward [Fintype S_blk] [Fintype U_blk] [Fintype X_blk] (Z : PMF S_blk)
    (a : BlockPolicyAction S_blk U_blk X_blk) : ℝ :=
  miUX (singleLetterJointPMF Z a.1 a.2) - miUS (singleLetterJointPMF Z a.1 a.2)
/-- Definitional unfolding of `cmdpReward`. -/
lemma cmdpReward_def [Fintype S_blk] [Fintype U_blk] [Fintype X_blk] (Z : PMF S_blk)
    (a : BlockPolicyAction S_blk U_blk X_blk) : cmdpReward Z a =
      miUX (singleLetterJointPMF Z a.1 a.2) - miUS (singleLetterJointPMF Z a.1 a.2) := by rfl

/-- Alphabet-size upper bound `cmdpReward Z a ≤ log₂ |X_blk|`. -/
theorem cmdpReward_le_logb_card [Fintype S_blk] [Fintype U_blk] [Fintype X_blk] (Z : PMF S_blk)
    (a : BlockPolicyAction S_blk U_blk X_blk) :
    cmdpReward Z a ≤ Real.logb 2 (Fintype.card X_blk) := by
  rw [cmdpReward_def]; exact miUX_sub_miUS_le_logb_card (singleLetterJointPMF Z a.1 a.2)

/-- Conditional mutual-information upper bound `cmdpReward Z a ≤ I(U; X | S)`. -/
theorem cmdpReward_le_miUXGivenS [Fintype S_blk] [Fintype U_blk] [Fintype X_blk] (Z : PMF S_blk)
    (a : BlockPolicyAction S_blk U_blk X_blk) :
    cmdpReward Z a ≤ miUXGivenS (singleLetterJointPMF Z a.1 a.2) := by
  rw [cmdpReward_def]; exact miUX_sub_miUS_le_miUXGivenS (singleLetterJointPMF Z a.1 a.2)

/-- Deterministic constant auxiliary channel `u₀` yields zero CMDP reward. -/
theorem cmdpReward_eq_zero_of_pure [Fintype S_blk] [Fintype U_blk] [Fintype X_blk]
    (Z : PMF S_blk) (u₀ : U_blk) (W : DiscreteChannel (U_blk × S_blk) X_blk) :
    cmdpReward Z (fun _ ↦ PMF.pure u₀, W) = 0 := by
  have hout : channelOutputPMF Z (fun _ ↦ PMF.pure u₀) = PMF.pure u₀ := by
    rw [channelOutputPMF_def, PMF.bind_const]
  rw [cmdpReward_def, miUX_singleLetter, miUS_singleLetter, hout,
    channelMutualInfo_pure, channelMutualInfo_pure, sub_zero]

/-- Single-block CMDP covertness cost `V(\widetilde{P}_{XS}, P_{XS})` (`tab:CMDP`, row 4). -/
def cmdpCost [Fintype S_blk] [Fintype X_blk] (pXGivenS : DiscreteChannel S_blk X_blk)
    (Z : PMF S_blk) (a : BlockPolicyAction S_blk U_blk X_blk) : ℝ :=
  pmfTVDist ((singleLetterJointPMF Z a.1 a.2).map fun z ↦ (z.2.2, z.2.1))
    (channelJointPMF Z pXGivenS)
/-- Definitional unfolding of `cmdpCost`. -/
lemma cmdpCost_def [Fintype S_blk] [Fintype X_blk] (pXGivenS : DiscreteChannel S_blk X_blk)
    (Z : PMF S_blk) (a : BlockPolicyAction S_blk U_blk X_blk) : cmdpCost pXGivenS Z a =
      pmfTVDist ((singleLetterJointPMF Z a.1 a.2).map fun z ↦ (z.2.2, z.2.1))
        (channelJointPMF Z pXGivenS) := by rfl

private lemma pmfTVDist_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : PMF α) : pmfTVDist (p.map e) (q.map e) = pmfTVDist p q := by
  classical
  have hmap : ∀ (r : PMF α) (a : α), (r.map e) (e a) = r a := fun r a ↦ by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [e.injective.ne (Ne.symm ha')]
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def,
    pmfL1Dist_def]; congr 1
  refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
  have hy : e (e.symm y) = y := e.apply_symm_apply y
  conv_lhs => rw [← hy, hmap p, hmap q]

/-- Equivalence of `cmdpCost` with `(X, S)` coordinate ordering
`V(\widetilde{P}_{XS}, P_{XS})`. -/
theorem cmdpCost_eq_swap [Fintype S_blk] [Fintype X_blk] (pXGivenS : DiscreteChannel S_blk X_blk)
    (Z : PMF S_blk) (a : BlockPolicyAction S_blk U_blk X_blk) :
    cmdpCost pXGivenS Z a =
      pmfTVDist ((singleLetterJointPMF Z a.1 a.2).map fun z ↦ (z.2.1, z.2.2))
        ((channelJointPMF Z pXGivenS).map Prod.swap) := by
  rw [cmdpCost_def, ← pmfTVDist_map_equiv (Equiv.prodComm S_blk X_blk), PMF.map_comp]; rfl

/-- Single-block CMDP cost is nonnegative. -/
theorem cmdpCost_nonneg [Fintype S_blk] [Fintype X_blk] (pXGivenS : DiscreteChannel S_blk X_blk)
    (Z : PMF S_blk) (a : BlockPolicyAction S_blk U_blk X_blk) : 0 ≤ cmdpCost pXGivenS Z a := by
  rw [cmdpCost_def]; exact pmfTVDist_nonneg _ _

/-- Single-block CMDP cost is at most `1`. -/
theorem cmdpCost_le_one [Fintype S_blk] [Fintype X_blk] (pXGivenS : DiscreteChannel S_blk X_blk)
    (Z : PMF S_blk) (a : BlockPolicyAction S_blk U_blk X_blk) : cmdpCost pXGivenS Z a ≤ 1 := by
  rw [cmdpCost_def]; exact pmfTVDist_le_one _ _

/-- Zero single-block CMDP cost characterizes `IsCovertSingleLetter`. -/
@[simp, grind =]
theorem cmdpCost_eq_zero_iff_covert [Fintype S_blk] [Fintype U_blk] [Fintype X_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {Z : PMF S_blk}
    {a : BlockPolicyAction S_blk U_blk X_blk} :
    cmdpCost pXGivenS Z a = 0 ↔ IsCovertSingleLetter Z pXGivenS a.1 a.2 := by
  rw [cmdpCost_def, pmfTVDist_eq_zero_iff, isCovertSingleLetter_iff_map]

end CMDPComponents

/-! ### 2. Multi-block CMDP trajectory and constrained optimization -/

section CMDPOptimization
variable {S_blk U_blk X_blk : Type*}

/-- Augmented-state sequence `Z^{(b)}` generated by stationary policy `π` from `Z₁`. -/
def cmdpStateSeq (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) : ℕ → PMF S_blk
  | 0 => Z₁
  | b + 1 => cmdpTransition fTheta (cmdpStateSeq fTheta Z₁ π b) (π (cmdpStateSeq fTheta Z₁ π b))
/-- Base case of `cmdpStateSeq` at `0` (block `b = 1`). -/
@[simp] lemma cmdpStateSeq_zero (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) :
    cmdpStateSeq fTheta Z₁ π 0 = Z₁ := by rfl
/-- Recursive step of `cmdpStateSeq`. -/
@[simp] lemma cmdpStateSeq_succ (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) (b : ℕ) :
    cmdpStateSeq fTheta Z₁ π (b + 1) =
      cmdpTransition fTheta (cmdpStateSeq fTheta Z₁ π b)
        (π (cmdpStateSeq fTheta Z₁ π b)) := by rfl

section FiniteHorizon
variable [Fintype S_blk] [Fintype X_blk]

/-- Discounted `B`-block cumulative reward `∑_{b=1}^B γ^b r^{(b)}` (`eq:optimization problem`). -/
def cmdpTotalReward [Fintype U_blk] (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ : ℝ) (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) : ℝ :=
  ∑ b : Fin B, γ ^ (b.1 + 1) *
    cmdpReward (cmdpStateSeq fTheta Z₁ π b.1) (π (cmdpStateSeq fTheta Z₁ π b.1))
/-- Definitional unfolding of `cmdpTotalReward`. -/
lemma cmdpTotalReward_def [Fintype U_blk] (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ : ℝ) (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) :
    cmdpTotalReward fTheta Z₁ B γ π = ∑ b : Fin B, γ ^ (b.1 + 1) *
      cmdpReward (cmdpStateSeq fTheta Z₁ π b.1) (π (cmdpStateSeq fTheta Z₁ π b.1)) := by rfl

/-- Discounted `B`-block cumulative covertness cost `∑_{b=1}^B γ^b c^{(b)}`. -/
def cmdpTotalCost (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk)
    (Z₁ : PMF S_blk) (B : ℕ) (γ : ℝ)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) : ℝ :=
  ∑ b : Fin B, γ ^ (b.1 + 1) *
    cmdpCost pXGivenS (cmdpStateSeq fTheta Z₁ π b.1) (π (cmdpStateSeq fTheta Z₁ π b.1))
/-- Definitional unfolding of `cmdpTotalCost`. -/
lemma cmdpTotalCost_def (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) (γ : ℝ)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) :
    cmdpTotalCost pXGivenS fTheta Z₁ B γ π = ∑ b : Fin B, γ ^ (b.1 + 1) *
      cmdpCost pXGivenS (cmdpStateSeq fTheta Z₁ π b.1)
        (π (cmdpStateSeq fTheta Z₁ π b.1)) := by rfl

/-- Total discounted CMDP reward upper bound when `0 ≤ γ`. -/
theorem cmdpTotalReward_le [Fintype U_blk] (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) :
    cmdpTotalReward fTheta Z₁ B γ π ≤
      ∑ b : Fin B, γ ^ (b.1 + 1) * Real.logb 2 (Fintype.card X_blk) := by
  rw [cmdpTotalReward_def]
  exact Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_left (cmdpReward_le_logb_card _ _) (pow_nonneg hγ _)

/-- Total discounted CMDP cost is nonnegative when `0 ≤ γ`. -/
theorem cmdpTotalCost_nonneg (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) :
    0 ≤ cmdpTotalCost pXGivenS fTheta Z₁ B γ π := by
  rw [cmdpTotalCost_def]
  exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (pow_nonneg hγ _) (cmdpCost_nonneg _ _ _)

/-- Feasibility predicate `cmdpTotalCost ... ≤ ε` for `eq:optimization problem`. -/
def IsFeasibleCMDPPolicy (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) (γ ε : ℝ)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) : Prop :=
  cmdpTotalCost pXGivenS fTheta Z₁ B γ π ≤ ε
/-- Definitional unfolding of `IsFeasibleCMDPPolicy`. -/
lemma isFeasibleCMDPPolicy_def (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) (γ ε : ℝ)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) :
    IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π =
      (cmdpTotalCost pXGivenS fTheta Z₁ B γ π ≤ ε) := by rfl
/-- Equivalence characterization of `IsFeasibleCMDPPolicy`. -/
@[simp, grind =] theorem isFeasibleCMDPPolicy_iff {pXGivenS : DiscreteChannel S_blk X_blk}
    {fTheta : X_blk → S_blk → S_blk} {Z₁ : PMF S_blk} {B : ℕ} {γ ε : ℝ}
    {π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk} :
    IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π ↔
      cmdpTotalCost pXGivenS fTheta Z₁ B γ π ≤ ε := by rw [isFeasibleCMDPPolicy_def]

/-- Set of total discounted rewards achieved by feasible CMDP policies. -/
def cmdpFeasibleRewards (U_blk : Type*) [Fintype U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk,
    IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π ∧ r = cmdpTotalReward fTheta Z₁ B γ π}
/-- Definitional unfolding of `cmdpFeasibleRewards`. -/
lemma cmdpFeasibleRewards_def (U_blk : Type*) [Fintype U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ ε : ℝ) : cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε =
      {r : ℝ | ∃ π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk,
        IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π ∧
          r = cmdpTotalReward fTheta Z₁ B γ π} := by rfl
/-- Membership characterization for `cmdpFeasibleRewards`. -/
theorem mem_cmdpFeasibleRewards_iff {U_blk : Type*} [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {fTheta : X_blk → S_blk → S_blk} {Z₁ : PMF S_blk}
    {B : ℕ} {γ ε r : ℝ} : r ∈ cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε ↔
      ∃ π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk,
        IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π ∧
          r = cmdpTotalReward fTheta Z₁ B γ π := by rw [cmdpFeasibleRewards_def]; rfl

/-- Optimal value of the constrained optimization problem (`eq:optimization problem`). -/
def cmdpOptimalValue (U_blk : Type*) [Fintype U_blk] (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) (γ ε : ℝ) : ℝ :=
  sSup (cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε)
/-- Definitional unfolding of `cmdpOptimalValue`. -/
lemma cmdpOptimalValue_def (U_blk : Type*) [Fintype U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ ε : ℝ) : cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε =
      sSup (cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε) := by rfl

/-- If every block action along the trajectory is single-letter covert, total cost vanishes. -/
theorem cmdpTotalCost_eq_zero_of_covert [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {fTheta : X_blk → S_blk → S_blk}
    {Z₁ : PMF S_blk} {B : ℕ} {γ : ℝ} {π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk}
    (hcov : ∀ b : Fin B, IsCovertSingleLetter (cmdpStateSeq fTheta Z₁ π b.1) pXGivenS
      (π (cmdpStateSeq fTheta Z₁ π b.1)).1 (π (cmdpStateSeq fTheta Z₁ π b.1)).2) :
    cmdpTotalCost pXGivenS fTheta Z₁ B γ π = 0 := by
  rw [cmdpTotalCost_def]
  exact Finset.sum_eq_zero fun b _ ↦ by rw [cmdpCost_eq_zero_iff_covert.mpr (hcov b), mul_zero]

/-- A trajectory of single-letter covert actions is feasible for every `ε ≥ 0`. -/
theorem isFeasibleCMDPPolicy_of_covert [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {fTheta : X_blk → S_blk → S_blk}
    {Z₁ : PMF S_blk} {B : ℕ} {γ ε : ℝ} (hε : 0 ≤ ε)
    {π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk}
    (hcov : ∀ b : Fin B, IsCovertSingleLetter (cmdpStateSeq fTheta Z₁ π b.1) pXGivenS
      (π (cmdpStateSeq fTheta Z₁ π b.1)).1 (π (cmdpStateSeq fTheta Z₁ π b.1)).2) :
    IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π := by
  rw [isFeasibleCMDPPolicy_iff, cmdpTotalCost_eq_zero_of_covert hcov]; exact hε
end FiniteHorizon

/-- Covert memoryless baseline action sampling unwatermarked tokens `pXGivenS s`. -/
def covertBaselineAction (pXGivenS : DiscreteChannel S_blk X_blk) (u₀ : U_blk) :
    BlockPolicyAction S_blk U_blk X_blk := (fun _ ↦ PMF.pure u₀, fun p ↦ pXGivenS p.2)
/-- Definitional unfolding of `covertBaselineAction`. -/
lemma covertBaselineAction_def (pXGivenS : DiscreteChannel S_blk X_blk) (u₀ : U_blk) :
    covertBaselineAction pXGivenS u₀ = (fun _ ↦ PMF.pure u₀, fun p ↦ pXGivenS p.2) := by rfl

/-- `covertBaselineAction` satisfies `IsCovertSingleLetter` for every state law `Z`. -/
theorem isCovertSingleLetter_covertBaselineAction [Fintype U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (Z : PMF S_blk) (u₀ : U_blk) :
    IsCovertSingleLetter Z pXGivenS
      (covertBaselineAction pXGivenS u₀).1 (covertBaselineAction pXGivenS u₀).2 := by
  classical
  rw [isCovertSingleLetter_iff]; intro x s; simp [covertBaselineAction_def]

/-- Constant covert baseline policy applying `covertBaselineAction pXGivenS u₀` at every state. -/
def covertBaselinePolicy (pXGivenS : DiscreteChannel S_blk X_blk) (u₀ : U_blk) :
    PMF S_blk → BlockPolicyAction S_blk U_blk X_blk := fun _ ↦ covertBaselineAction pXGivenS u₀
/-- Definitional unfolding of `covertBaselinePolicy`. -/
lemma covertBaselinePolicy_def (pXGivenS : DiscreteChannel S_blk X_blk) (u₀ : U_blk) :
    covertBaselinePolicy pXGivenS u₀ = fun _ ↦ covertBaselineAction pXGivenS u₀ := by rfl

section FiniteHorizonBounds
variable [Fintype S_blk] [Fintype X_blk]

/-- `covertBaselinePolicy` is feasible for every `ε ≥ 0` and obtains zero cumulative reward. -/
theorem isFeasibleCMDPPolicy_covertBaselinePolicy [Fintype U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (u₀ : U_blk) :
    IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε (covertBaselinePolicy pXGivenS u₀) ∧
      cmdpTotalReward fTheta Z₁ B γ (covertBaselinePolicy pXGivenS u₀) = 0 := by
  refine ⟨isFeasibleCMDPPolicy_of_covert hε fun _ ↦
    isCovertSingleLetter_covertBaselineAction pXGivenS _ u₀, ?_⟩
  rw [cmdpTotalReward_def]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [covertBaselinePolicy_def, covertBaselineAction_def, cmdpReward_eq_zero_of_pure, mul_zero]

/-- Reward `0` is always feasible when `U_blk` is nonempty and `0 ≤ ε`. -/
theorem zero_mem_cmdpFeasibleRewards (U_blk : Type*) [Fintype U_blk] [Nonempty U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ∈ cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε := by
  obtain ⟨u₀⟩ := ‹Nonempty U_blk›
  have h := isFeasibleCMDPPolicy_covertBaselinePolicy pXGivenS fTheta Z₁ B γ hε u₀
  exact mem_cmdpFeasibleRewards_iff.mpr ⟨covertBaselinePolicy pXGivenS u₀, h.1, h.2.symm⟩

/-- `cmdpFeasibleRewards` is bounded above when `0 ≤ γ`. -/
theorem bddAbove_cmdpFeasibleRewards (U_blk : Type*) [Fintype U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℝ) :
    BddAbove (cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε) := by
  refine ⟨∑ b : Fin B, γ ^ (b.1 + 1) * Real.logb 2 (Fintype.card X_blk), ?_⟩
  rintro r hr; rw [mem_cmdpFeasibleRewards_iff] at hr
  rcases hr with ⟨π, _, rfl⟩; exact cmdpTotalReward_le fTheta Z₁ B hγ π

/-- Optimal CMDP value is nonnegative when `U_blk` is nonempty, `0 ≤ γ`, and `0 ≤ ε`. -/
theorem cmdpOptimalValue_nonneg (U_blk : Type*) [Fintype U_blk] [Nonempty U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    0 ≤ cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε := by
  rw [cmdpOptimalValue_def]
  exact le_csSup (bddAbove_cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B hγ ε)
    (zero_mem_cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ hε)

/-- Optimal CMDP value is bounded above by the discounted token alphabet entropy sum. -/
theorem cmdpOptimalValue_le (U_blk : Type*) [Fintype U_blk] [Nonempty U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε ≤
      ∑ b : Fin B, γ ^ (b.1 + 1) * Real.logb 2 (Fintype.card X_blk) := by
  rw [cmdpOptimalValue_def]
  refine csSup_le ⟨0, zero_mem_cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ hε⟩ ?_
  rintro r hr; rw [mem_cmdpFeasibleRewards_iff] at hr
  rcases hr with ⟨π, _, rfl⟩; exact cmdpTotalReward_le fTheta Z₁ B hγ π
end FiniteHorizonBounds

/-- Specialization of single-block `cmdpCost` on length-`L` blocks (`Fin L → S`, `Fin L → X`)
with `stateSeqPMF pS L` and `dmcExtend L pX` recovers total variation to `baseJointPMF`. -/
theorem cmdpCost_stateSeqPMF_dmcExtend {S U X : Type*} [Fintype S] [Fintype X] {L : ℕ}
    (pS : PMF S) (pX : DiscreteChannel S X)
    (a : BlockPolicyAction (Fin L → S) (Fin L → U) (Fin L → X)) :
    cmdpCost (dmcExtend L pX) (stateSeqPMF pS L) a =
      pmfTVDist ((singleLetterJointPMF (stateSeqPMF pS L) a.1 a.2).map fun z ↦ (z.2.2, z.2.1))
        (baseJointPMF pS pX L) := by rw [cmdpCost_def, baseJointPMF_def]

end CMDPOptimization

/-! ### 3. Lagrangian duality, saddle-point optimality, and Algorithm 1 -/

section LagrangianAndAlgorithm

section Duality
variable {S_blk X_blk : Type*} [Fintype S_blk] [Fintype X_blk]

/-- CMDP Lagrangian `L(π, β) = J_r(π) - β (J_c(π) - ε)` for multiplier `β : ℝ`. -/
def cmdpLagrangian {U_blk : Type*} [Fintype U_blk] (γ ε : ℝ) (B : ℕ)
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) (β : ℝ) : ℝ :=
  cmdpTotalReward fTheta Z₁ B γ π - β * (cmdpTotalCost pXGivenS fTheta Z₁ B γ π - ε)
/-- Definitional unfolding of `cmdpLagrangian`. -/
lemma cmdpLagrangian_def {U_blk : Type*} [Fintype U_blk] (γ ε : ℝ) (B : ℕ)
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) (β : ℝ) :
    cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β =
      cmdpTotalReward fTheta Z₁ B γ π -
        β * (cmdpTotalCost pXGivenS fTheta Z₁ B γ π - ε) := by rfl

/-- Discounted per-block rewriting `L(π, β) = ∑_b γ^b (r^{(b)} - β c^{(b)}) + β ε`. -/
theorem cmdpLagrangian_eq_sum_sub {U_blk : Type*} [Fintype U_blk] (γ ε : ℝ) (B : ℕ)
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) (β : ℝ) :
    cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β =
      (∑ b : Fin B, γ ^ (b.1 + 1) *
        (cmdpReward (cmdpStateSeq fTheta Z₁ π b.1) (π (cmdpStateSeq fTheta Z₁ π b.1)) -
          β * cmdpCost pXGivenS (cmdpStateSeq fTheta Z₁ π b.1)
            (π (cmdpStateSeq fTheta Z₁ π b.1)))) + β * ε := by
  rw [cmdpLagrangian_def, cmdpTotalReward_def, cmdpTotalCost_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm β]; ring

/-- Lagrangian dual function `g(β) = sup_π L(π, β)`. -/
def cmdpDualFunction (U_blk : Type*) [Fintype U_blk] (γ ε : ℝ) (B : ℕ)
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (β : ℝ) : ℝ :=
  sSup (Set.range fun π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk ↦
    cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β)
/-- Definitional unfolding of `cmdpDualFunction`. -/
lemma cmdpDualFunction_def (U_blk : Type*) [Fintype U_blk] (γ ε : ℝ) (B : ℕ)
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (β : ℝ) : cmdpDualFunction U_blk γ ε B pXGivenS fTheta Z₁ β =
      sSup (Set.range fun π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk ↦
        cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β) := by rfl

/-- For any feasible policy `π` and `0 ≤ β`, `J_r(π) ≤ L(π, β)`. -/
theorem cmdpTotalReward_le_cmdpLagrangian {U_blk : Type*} [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {fTheta : X_blk → S_blk → S_blk}
    {Z₁ : PMF S_blk} {B : ℕ} {γ ε β : ℝ}
    {π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk}
    (hfeas : IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π) (hβ : 0 ≤ β) :
    cmdpTotalReward fTheta Z₁ B γ π ≤ cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β := by
  rw [cmdpLagrangian_def]
  have hle : β * (cmdpTotalCost pXGivenS fTheta Z₁ B γ π - ε) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr (isFeasibleCMDPPolicy_iff.mp hfeas))
  linarith

/-- The range of `π ↦ cmdpLagrangian ... π β` is bounded above for `0 ≤ γ` and `0 ≤ β`. -/
theorem bddAbove_range_cmdpLagrangian (U_blk : Type*) [Fintype U_blk] (γ ε : ℝ) (B : ℕ)
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    {β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    BddAbove (Set.range fun π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk ↦
      cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β) := by
  refine ⟨(∑ b : Fin B, γ ^ (b.1 + 1) * Real.logb 2 (Fintype.card X_blk)) + β * ε, ?_⟩
  rintro _ ⟨π, rfl⟩; dsimp only; rw [cmdpLagrangian_def]
  have hr := cmdpTotalReward_le fTheta Z₁ B hγ π
  have hc := mul_nonneg hβ (cmdpTotalCost_nonneg pXGivenS fTheta Z₁ B hγ π)
  linarith

/-- Weak duality for the finite-horizon CMDP (`eq:optimization problem`). -/
theorem weak_duality_cmdp {U_blk : Type*} [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {fTheta : X_blk → S_blk → S_blk}
    {Z₁ : PMF S_blk} {B : ℕ} {γ ε β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    {π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk}
    (hfeas : IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π) :
    cmdpTotalReward fTheta Z₁ B γ π ≤ cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β ∧
      cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π β ≤
        sSup (Set.range fun π' : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk ↦
          cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π' β) :=
  ⟨cmdpTotalReward_le_cmdpLagrangian hfeas hβ,
    le_csSup (bddAbove_range_cmdpLagrangian U_blk γ ε B pXGivenS fTheta Z₁ hγ hβ) ⟨π, rfl⟩⟩

/-- Weak duality upper bound `cmdpOptimalValue ≤ cmdpDualFunction β` for `0 ≤ γ`, `0 ≤ ε`,
and `0 ≤ β`. -/
theorem cmdpOptimalValue_le_dual (U_blk : Type*) [Fintype U_blk] [Nonempty U_blk]
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) {γ ε β : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) :
    cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε ≤
      cmdpDualFunction U_blk γ ε B pXGivenS fTheta Z₁ β := by
  rw [cmdpOptimalValue_def, cmdpDualFunction_def]
  refine csSup_le ⟨0, zero_mem_cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ hε⟩ ?_
  rintro r hr; rw [mem_cmdpFeasibleRewards_iff] at hr
  rcases hr with ⟨π, hfeas, rfl⟩
  exact (weak_duality_cmdp hγ hβ hfeas).1.trans (weak_duality_cmdp hγ hβ hfeas).2

/-- Saddle-point optimality: if `(πStar, βStar)` satisfies `0 ≤ βStar`, feasibility,
complementary slackness, and Lagrangian maximization at `βStar`, then `πStar` is feasible and
maximizes `cmdpTotalReward` over all feasible CMDP policies. -/
theorem saddle_point_optimality {U_blk : Type*} [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {fTheta : X_blk → S_blk → S_blk}
    {Z₁ : PMF S_blk} {B : ℕ} {γ ε βStar : ℝ}
    {πStar : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk} (hβ : 0 ≤ βStar)
    (hfeasStar : IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε πStar)
    (hcs : βStar * (cmdpTotalCost pXGivenS fTheta Z₁ B γ πStar - ε) = 0)
    (hmax : ∀ π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk,
      cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π βStar ≤
        cmdpLagrangian γ ε B pXGivenS fTheta Z₁ πStar βStar) :
    IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε πStar ∧
      ∀ π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk,
        IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε π →
          cmdpTotalReward fTheta Z₁ B γ π ≤ cmdpTotalReward fTheta Z₁ B γ πStar := by
  refine ⟨hfeasStar, fun π hfeas ↦ ?_⟩
  have hstar : cmdpLagrangian γ ε B pXGivenS fTheta Z₁ πStar βStar =
      cmdpTotalReward fTheta Z₁ B γ πStar := by rw [cmdpLagrangian_def, hcs, sub_zero]
  exact (cmdpTotalReward_le_cmdpLagrangian hfeas hβ).trans ((hmax π).trans_eq hstar)

/-- Under a saddle point `(πStar, βStar)`, zero duality gap holds and `πStar` attains
`cmdpOptimalValue`. -/
theorem saddle_point_optimalValue_eq {U_blk : Type*} [Fintype U_blk]
    {pXGivenS : DiscreteChannel S_blk X_blk} {fTheta : X_blk → S_blk → S_blk}
    {Z₁ : PMF S_blk} {B : ℕ} {γ ε βStar : ℝ}
    {πStar : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk} (hβ : 0 ≤ βStar)
    (hfeasStar : IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε πStar)
    (hcs : βStar * (cmdpTotalCost pXGivenS fTheta Z₁ B γ πStar - ε) = 0)
    (hmax : ∀ π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk,
      cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π βStar ≤
        cmdpLagrangian γ ε B pXGivenS fTheta Z₁ πStar βStar) :
    cmdpTotalReward fTheta Z₁ B γ πStar = cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε ∧
      cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε =
        cmdpDualFunction U_blk γ ε B pXGivenS fTheta Z₁ βStar := by
  have hsad := (saddle_point_optimality hβ hfeasStar hcs hmax).2
  have hmem : cmdpTotalReward fTheta Z₁ B γ πStar ∈
      cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε :=
    mem_cmdpFeasibleRewards_iff.mpr ⟨πStar, hfeasStar, rfl⟩
  have hbound : ∀ r ∈ cmdpFeasibleRewards U_blk pXGivenS fTheta Z₁ B γ ε,
      r ≤ cmdpTotalReward fTheta Z₁ B γ πStar := by
    rintro r hr; rw [mem_cmdpFeasibleRewards_iff] at hr
    rcases hr with ⟨π, hfeas, rfl⟩; exact hsad π hfeas
  have hopt : cmdpTotalReward fTheta Z₁ B γ πStar =
      cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε := by
    rw [cmdpOptimalValue_def]
    exact le_antisymm (le_csSup ⟨_, hbound⟩ hmem) (csSup_le ⟨_, hmem⟩ hbound)
  have hdual : cmdpDualFunction U_blk γ ε B pXGivenS fTheta Z₁ βStar =
      cmdpLagrangian γ ε B pXGivenS fTheta Z₁ πStar βStar := by
    rw [cmdpDualFunction_def]
    refine le_antisymm (csSup_le ⟨_, ⟨πStar, rfl⟩⟩ ?_)
      (le_csSup ⟨cmdpLagrangian γ ε B pXGivenS fTheta Z₁ πStar βStar, ?_⟩ ⟨πStar, rfl⟩)
    · rintro _ ⟨π, rfl⟩; exact hmax π
    · rintro _ ⟨π, rfl⟩; exact hmax π
  have hstar : cmdpLagrangian γ ε B pXGivenS fTheta Z₁ πStar βStar =
      cmdpTotalReward fTheta Z₁ B γ πStar := by rw [cmdpLagrangian_def, hcs, sub_zero]
  exact ⟨hopt, hopt.symm.trans (hstar.symm.trans hdual.symm)⟩
end Duality

section PrimalDualAlgorithm

/-- Projected dual ascent step `β ↦ [β + η_β (c - ε)]_+` (Algorithm 1, line 11). -/
def dualUpdate (η_β ε c β : ℝ) : ℝ := max 0 (β + η_β * (c - ε))
/-- Definitional unfolding of `dualUpdate`. -/
lemma dualUpdate_def (η_β ε c β : ℝ) :
    dualUpdate η_β ε c β = max 0 (β + η_β * (c - ε)) := by rfl

/-- The projected dual update always remains nonnegative. -/
@[simp] theorem dualUpdate_nonneg (η_β ε c β : ℝ) : 0 ≤ dualUpdate η_β ε c β := by
  rw [dualUpdate_def]; exact le_max_left 0 _

/-- Fixed points of projected dual ascent with `0 ≤ β` and `0 < η_β` are exact KKT
dual-feasibility and complementary-slackness pairs. -/
theorem dualUpdate_eq_self_iff {η_β ε c β : ℝ} (hη : 0 < η_β) (hβ : 0 ≤ β) :
    dualUpdate η_β ε c β = β ↔ c ≤ ε ∧ β * (c - ε) = 0 := by
  rw [dualUpdate_def]; constructor
  · intro hfix
    have hstep : β + η_β * (c - ε) ≤ β :=
      (le_max_right (0 : ℝ) (β + η_β * (c - ε))).trans_eq hfix
    have hc : c ≤ ε :=
      sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith : η_β * (c - ε) ≤ 0) hη)
    refine ⟨hc, ?_⟩
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simp
    · have hEq : β + η_β * (c - ε) = β := by
        rw [max_eq_iff] at hfix
        rcases hfix with ⟨rfl, _⟩ | ⟨h, _⟩
        · exfalso; linarith
        · exact h
      have hsub : c - ε = 0 :=
        (mul_eq_zero.mp (by linarith : η_β * (c - ε) = 0)).resolve_left hη.ne'
      simp [hsub]
  · rintro ⟨hc, hcs⟩
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · exact max_eq_left (by simpa using mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr hc))
    · have hsub : c - ε = 0 := (mul_eq_zero.mp hcs).resolve_left hβ_pos.ne'
      simp [hsub, hβ]

section GradientSteps
variable {Φ : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]

/-- Primal-dual policy gradient update (Algorithm 1, lines 10-11). -/
def primalDualUpdate (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (p : Φ × ℝ) : Φ × ℝ :=
  (p.1 + η_φ • gradient (fun ψ ↦ J_r ψ - p.2 * J_c ψ) p.1, dualUpdate η_β ε (J_c p.1) p.2)
/-- Definitional unfolding of `primalDualUpdate`. -/
lemma primalDualUpdate_def (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (p : Φ × ℝ) :
    primalDualUpdate J_r J_c η_φ η_β ε p =
      (p.1 + η_φ • gradient (fun ψ ↦ J_r ψ - p.2 * J_c ψ) p.1,
        dualUpdate η_β ε (J_c p.1) p.2) := by rfl
/-- Primal coordinate of `primalDualUpdate`. -/
@[simp] theorem primalDualUpdate_fst (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (φ : Φ) (β : ℝ) :
    (primalDualUpdate J_r J_c η_φ η_β ε (φ, β)).1 =
      φ + η_φ • gradient (fun ψ ↦ J_r ψ - β * J_c ψ) φ := by rw [primalDualUpdate_def]
/-- Dual coordinate of `primalDualUpdate`. -/
@[simp] theorem primalDualUpdate_snd (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (φ : Φ) (β : ℝ) :
    (primalDualUpdate J_r J_c η_φ η_β ε (φ, β)).2 = dualUpdate η_β ε (J_c φ) β := by
  rw [primalDualUpdate_def]

/-- The dual iterate produced by `primalDualUpdate` is always nonnegative. -/
theorem primalDualUpdate_dual_nonneg (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (p : Φ × ℝ) :
    0 ≤ (primalDualUpdate J_r J_c η_φ η_β ε p).2 := by
  rw [primalDualUpdate_def]; exact dualUpdate_nonneg _ _ _ _

/-- Fixed-point characterization of `primalDualUpdate` for `η_φ ≠ 0`, `0 < η_β`, `0 ≤ β`. -/
theorem primalDualUpdate_fixedPoint_iff (J_r J_c : Φ → ℝ) {η_φ η_β ε : ℝ} (hηφ : η_φ ≠ 0)
    (hηβ : 0 < η_β) (φ : Φ) {β : ℝ} (hβ : 0 ≤ β) :
    primalDualUpdate J_r J_c η_φ η_β ε (φ, β) = (φ, β) ↔
      gradient (fun ψ ↦ J_r ψ - β * J_c ψ) φ = 0 ∧ J_c φ ≤ ε ∧ β * (J_c φ - ε) = 0 := by
  rw [primalDualUpdate_def, Prod.mk.injEq, add_eq_left, smul_eq_zero, or_iff_right hηφ,
    dualUpdate_eq_self_iff hηβ hβ]

/-- `T`-step iteration trajectory of Algorithm 1 starting from `(φ₀, β₀)`. -/
def primalDualTrajectory (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (φ₀ : Φ) (β₀ : ℝ) : ℕ → Φ × ℝ
  | 0 => (φ₀, β₀)
  | t + 1 => primalDualUpdate J_r J_c η_φ η_β ε (primalDualTrajectory J_r J_c η_φ η_β ε φ₀ β₀ t)
/-- Base case of `primalDualTrajectory`. -/
@[simp] lemma primalDualTrajectory_zero (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (φ₀ : Φ) (β₀ : ℝ) :
    primalDualTrajectory J_r J_c η_φ η_β ε φ₀ β₀ 0 = (φ₀, β₀) := by rfl
/-- Recursive step of `primalDualTrajectory`. -/
@[simp] lemma primalDualTrajectory_succ (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (φ₀ : Φ) (β₀ : ℝ)
    (t : ℕ) : primalDualTrajectory J_r J_c η_φ η_β ε φ₀ β₀ (t + 1) =
      primalDualUpdate J_r J_c η_φ η_β ε
        (primalDualTrajectory J_r J_c η_φ η_β ε φ₀ β₀ t) := by rfl

/-- Dual iterates along Algorithm 1 remain nonnegative for all `t` whenever `0 ≤ β₀`. -/
theorem primalDualTrajectory_dual_nonneg (J_r J_c : Φ → ℝ) (η_φ η_β ε : ℝ) (φ₀ : Φ)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (t : ℕ) :
    0 ≤ (primalDualTrajectory J_r J_c η_φ η_β ε φ₀ β₀ t).2 := by
  cases t with
  | zero => exact hβ₀
  | succ t => exact primalDualUpdate_dual_nonneg _ _ _ _ _ _

private lemma gradient_add_const (f : Φ → ℝ) (c : ℝ) (φ : Φ) :
    gradient (fun ψ ↦ f ψ + c) φ = gradient f φ := by
  apply (InnerProductSpace.toDual ℝ Φ).injective
  rw [toDual_gradient, toDual_gradient, fderiv_add_const]

private lemma gradient_sub_const_mul {J_r J_c : Φ → ℝ} {φ : Φ} (hr : DifferentiableAt ℝ J_r φ)
    (hc : DifferentiableAt ℝ J_c φ) (β : ℝ) :
    gradient (fun ψ ↦ J_r ψ - β * J_c ψ) φ = gradient J_r φ - β • gradient J_c φ := by
  apply (InnerProductSpace.toDual ℝ Φ).injective
  rw [toDual_gradient, map_sub, map_smul, toDual_gradient, toDual_gradient]
  simp_rw [← smul_eq_mul]
  rw [fderiv_fun_sub hr (hc.fun_const_smul β), fderiv_fun_const_smul hc β]

variable {S_blk U_blk X_blk : Type*} [Fintype S_blk] [Fintype U_blk] [Fintype X_blk]

/-- Primal-dual policy gradient update specialized to a parameterized CMDP policy `piParam`. -/
def cmdpPrimalDualUpdate (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) (γ ε η_φ η_β : ℝ)
    (piParam : Φ → PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) (p : Φ × ℝ) : Φ × ℝ :=
  primalDualUpdate (fun ψ ↦ cmdpTotalReward fTheta Z₁ B γ (piParam ψ))
    (fun ψ ↦ cmdpTotalCost pXGivenS fTheta Z₁ B γ (piParam ψ)) η_φ η_β ε p
/-- Definitional unfolding of `cmdpPrimalDualUpdate`. -/
lemma cmdpPrimalDualUpdate_def (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) (γ ε η_φ η_β : ℝ)
    (piParam : Φ → PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) (p : Φ × ℝ) :
    cmdpPrimalDualUpdate pXGivenS fTheta Z₁ B γ ε η_φ η_β piParam p =
      primalDualUpdate (fun ψ ↦ cmdpTotalReward fTheta Z₁ B γ (piParam ψ))
        (fun ψ ↦ cmdpTotalCost pXGivenS fTheta Z₁ B γ (piParam ψ)) η_φ η_β ε p := by rfl

/-- Primal step of `cmdpPrimalDualUpdate` uses the exact Lagrangian gradient
`∇_φ ∑_{b=1}^B γ^b (r^{(b)} - β c^{(b)})` (`alg:pd_mb`, line 10). -/
theorem cmdpPrimalDualUpdate_primal_eq_gradient_lagrangian
    (pXGivenS : DiscreteChannel S_blk X_blk) (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk)
    (B : ℕ) (γ ε η_φ η_β : ℝ)
    (piParam : Φ → PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) (φ : Φ) (β : ℝ) :
    (cmdpPrimalDualUpdate pXGivenS fTheta Z₁ B γ ε η_φ η_β piParam (φ, β)).1 =
      φ + η_φ • gradient (fun ψ ↦ cmdpLagrangian γ ε B pXGivenS fTheta Z₁ (piParam ψ) β) φ := by
  have hlag : (fun ψ ↦ cmdpLagrangian γ ε B pXGivenS fTheta Z₁ (piParam ψ) β) =
      fun ψ ↦ (cmdpTotalReward fTheta Z₁ B γ (piParam ψ) -
        β * cmdpTotalCost pXGivenS fTheta Z₁ B γ (piParam ψ)) + β * ε := by
    funext ψ; rw [cmdpLagrangian_def]; ring
  rw [cmdpPrimalDualUpdate_def, primalDualUpdate_fst, hlag, gradient_add_const]

/-- Gradient decomposition for `cmdpPrimalDualUpdate` when total reward and cost are
differentiable at `φ`. -/
theorem cmdpPrimalDualUpdate_primal_eq_sub (pXGivenS : DiscreteChannel S_blk X_blk)
    (fTheta : X_blk → S_blk → S_blk) (Z₁ : PMF S_blk) (B : ℕ) (γ ε η_φ η_β : ℝ)
    (piParam : Φ → PMF S_blk → BlockPolicyAction S_blk U_blk X_blk) {φ : Φ} (β : ℝ)
    (hr : DifferentiableAt ℝ (fun ψ ↦ cmdpTotalReward fTheta Z₁ B γ (piParam ψ)) φ)
    (hc : DifferentiableAt ℝ (fun ψ ↦ cmdpTotalCost pXGivenS fTheta Z₁ B γ (piParam ψ)) φ) :
    (cmdpPrimalDualUpdate pXGivenS fTheta Z₁ B γ ε η_φ η_β piParam (φ, β)).1 =
      φ + η_φ • (gradient (fun ψ ↦ cmdpTotalReward fTheta Z₁ B γ (piParam ψ)) φ -
        β • gradient (fun ψ ↦ cmdpTotalCost pXGivenS fTheta Z₁ B γ (piParam ψ)) φ) := by
  rw [cmdpPrimalDualUpdate_def, primalDualUpdate_fst, gradient_sub_const_mul hr hc β]

/-- Any fixed point `(φStar, βStar)` of Algorithm 1 whose parameterized policy globally
maximizes the Lagrangian at `βStar` solves the constrained CMDP problem. -/
theorem cmdpPrimalDualUpdate_fixedPoint_optimal {pXGivenS : DiscreteChannel S_blk X_blk}
    {fTheta : X_blk → S_blk → S_blk} {Z₁ : PMF S_blk} {B : ℕ} {γ ε η_φ η_β : ℝ}
    {piParam : Φ → PMF S_blk → BlockPolicyAction S_blk U_blk X_blk} {φStar : Φ} {βStar : ℝ}
    (hηβ : 0 < η_β) (hβ : 0 ≤ βStar)
    (hfix : cmdpPrimalDualUpdate pXGivenS fTheta Z₁ B γ ε η_φ η_β piParam (φStar, βStar) =
      (φStar, βStar))
    (hmax : ∀ π : PMF S_blk → BlockPolicyAction S_blk U_blk X_blk,
      cmdpLagrangian γ ε B pXGivenS fTheta Z₁ π βStar ≤
        cmdpLagrangian γ ε B pXGivenS fTheta Z₁ (piParam φStar) βStar) :
    IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε (piParam φStar) ∧
      cmdpTotalReward fTheta Z₁ B γ (piParam φStar) =
        cmdpOptimalValue U_blk pXGivenS fTheta Z₁ B γ ε := by
  have hdual : dualUpdate η_β ε
      (cmdpTotalCost pXGivenS fTheta Z₁ B γ (piParam φStar)) βStar = βStar := by
    simpa [cmdpPrimalDualUpdate_def, primalDualUpdate_snd] using congrArg Prod.snd hfix
  rcases (dualUpdate_eq_self_iff hηβ hβ).mp hdual with ⟨hfeas, hcs⟩
  have hfeas' : IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B γ ε (piParam φStar) :=
    isFeasibleCMDPPolicy_iff.mpr hfeas
  exact ⟨hfeas', (saddle_point_optimalValue_eq hβ hfeas' hcs hmax).1⟩
end GradientSteps

end PrimalDualAlgorithm

end LagrangianAndAlgorithm

/-! ### 4. Non-vacuous finite CMDP witness -/

section Witness

private lemma bool_cmdp_uniform_saddle (B : ℕ) (hB : 0 < B) :
    ∃ (pXGivenS : DiscreteChannel Bool Bool) (fTheta : Bool → Bool → Bool) (Z₁ : PMF Bool)
      (πStar : PMF Bool → BlockPolicyAction Bool Bool Bool),
      IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B 1 0 πStar ∧
      0 < cmdpOptimalValue Bool pXGivenS fTheta Z₁ B 1 0 ∧
      cmdpTotalReward fTheta Z₁ B 1 πStar = cmdpOptimalValue Bool pXGivenS fTheta Z₁ B 1 0 ∧
      cmdpDualFunction Bool 1 0 B pXGivenS fTheta Z₁ 0 =
        cmdpOptimalValue Bool pXGivenS fTheta Z₁ B 1 0 := by
  let pXGivenS : DiscreteChannel Bool Bool := fun _ ↦ PMF.uniformFintype Bool
  let fTheta : Bool → Bool → Bool := fun x _ ↦ x
  let Z₁ : PMF Bool := PMF.uniformFintype Bool
  let aStar : BlockPolicyAction Bool Bool Bool :=
    (fun _ ↦ PMF.uniformFintype Bool, fun p ↦ PMF.pure p.1)
  let πStar : PMF Bool → BlockPolicyAction Bool Bool Bool := fun _ ↦ aStar
  have hcov : ∀ Z : PMF Bool, IsCovertSingleLetter Z pXGivenS aStar.1 aStar.2 := fun Z ↦ by
    rw [isCovertSingleLetter_iff]; intro x s; simp [aStar, pXGivenS, Fintype.card_bool]
  have hfeas : IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ B 1 0 πStar :=
    isFeasibleCMDPPolicy_of_covert le_rfl fun _ ↦ hcov _
  have hseq : ∀ b : ℕ, cmdpStateSeq fTheta Z₁ πStar b = Z₁ := fun b ↦ by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [cmdpStateSeq_succ, ih, cmdpTransition_of_isCovertSingleLetter fTheta Z₁ (hcov Z₁)]
      change Z₁.bind (fun _ ↦ (PMF.uniformFintype Bool).map id) = Z₁
      simp [PMF.bind_const, PMF.map_id, Z₁]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hunif_ent : pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
    rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, Nat.cast_ofNat,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
      Fintype.card_bool, Nat.cast_ofNat, div_self hlog2]
  have hrew : cmdpReward Z₁ aStar = 1 := by
    let p := singleLetterJointPMF Z₁ aStar.1 aStar.2
    have hfst : p.map Prod.fst = PMF.uniformFintype Bool := by
      rw [map_fst_singleLetterJointPMF, channelOutputPMF_def]; exact PMF.bind_const Z₁ _
    have hux_eq : p.map (fun z ↦ (z.1, z.2.1)) =
        (PMF.uniformFintype Bool).map fun u ↦ (u, u) := by
      rw [show p = singleLetterJointPMF Z₁ aStar.1 aStar.2 from rfl, singleLetterJointPMF_def,
        PMF.map_bind]
      have hrow : (fun s ↦ ((aStar.1 s).bind fun u ↦
          (aStar.2 (u, s)).map fun x ↦ (u, x, s)).map (fun z ↦ (z.1, z.2.1))) =
          fun _ ↦ (PMF.uniformFintype Bool).map fun u ↦ (u, u) := funext fun s ↦ by
        rw [PMF.map_bind]; simp_rw [PMF.map_comp]
        have hpure : ∀ u : Bool, (aStar.2 (u, s)).map
            ((fun z : Bool × Bool × Bool ↦ (z.1, z.2.1)) ∘ fun x ↦ (u, x, s)) =
            PMF.pure (u, u) := fun u ↦ by dsimp only [aStar]; rw [PMF.pure_map]; rfl
        simp_rw [hpure, ← PMF.bind_pure_comp]; rfl
      rw [hrow, PMF.bind_const]
    have hmiUX : miUX p = 1 := by
      have htok : p.map (fun z ↦ z.2.1) = PMF.uniformFintype Bool := by
        rw [(hcov Z₁).map_token, channelOutputPMF_def]; exact PMF.bind_const Z₁ _
      have hinj : Function.Injective (fun u : Bool ↦ (u, u)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
      have hj : pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.1))) = 1 := by
        rw [hux_eq, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
          pmfShannonEntropyReal_map_of_injective _ hinj, pmfShannonEntropyReal_def,
          ← pmfEntropyBase_def, hunif_ent]
      rw [miUX_def, hfst, htok, hunif_ent, hj]; ring
    have hmiUS : miUS p = 0 := by
      have hus : pmfEntropyBase 2 (p.map (fun z ↦ (z.1, z.2.2))) = 2 := by
        rw [map_fst_snd_snd_singleLetterJointPMF, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
          pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective,
          pmfShannonEntropyReal_channelJointPMF]
        have hZ : pmfShannonEntropyReal Z₁ = Real.log 2 := by
          simpa [Z₁, Fintype.card_bool] using
            (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
        have hcond : (∑ s : Bool, (Z₁ s).toReal *
            pmfShannonEntropyReal (aStar.1 s)) = Real.log 2 := by
          simp_rw [show ∀ s : Bool, pmfShannonEntropyReal (aStar.1 s) = Real.log 2 from fun _ ↦
            by simpa [aStar] using hZ, ← Finset.sum_mul, Z₁.sum_toReal_eq_one, one_mul]
        rw [hZ, hcond, Nat.cast_ofNat, ← two_mul, mul_div_assoc, div_self hlog2, mul_one]
      rw [miUS_def, map_snd_snd_singleLetterJointPMF, hfst, hus, hunif_ent]; ring
    rw [cmdpReward_def]; exact sub_eq_of_eq_add (by rw [hmiUX, hmiUS, add_zero])
  have htot : cmdpTotalReward fTheta Z₁ B 1 πStar = B := by
    rw [cmdpTotalReward_def]
    simp [πStar, hseq, hrew]
  have hmax : ∀ π : PMF Bool → BlockPolicyAction Bool Bool Bool,
      cmdpLagrangian 1 0 B pXGivenS fTheta Z₁ π 0 ≤
        cmdpLagrangian 1 0 B pXGivenS fTheta Z₁ πStar 0 := fun π ↦ by
    rw [cmdpLagrangian_def, cmdpLagrangian_def, zero_mul, zero_mul, sub_zero, sub_zero, htot]
    simpa [Fintype.card_bool, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      cmdpTotalReward_le fTheta Z₁ B zero_le_one π
  have hsad := saddle_point_optimalValue_eq le_rfl hfeas (by ring) hmax
  refine ⟨pXGivenS, fTheta, Z₁, πStar, hfeas, ?_, hsad.1, hsad.2.symm⟩
  rw [← hsad.1, htot]; exact Nat.cast_pos.mpr hB

/-- Non-degenerate binary CMDP witness (`S_blk = U_blk = X_blk = Bool`, `B = 1`, `γ = 1`,
`ε = 0`) attaining strictly positive optimal reward `1 = log₂ |Bool|` with zero covertness cost
and zero duality gap. -/
theorem exists_bool_cmdp_pos_optimalValue_and_saddle_point :
    ∃ (pXGivenS : DiscreteChannel Bool Bool) (fTheta : Bool → Bool → Bool) (Z₁ : PMF Bool)
      (πStar : PMF Bool → BlockPolicyAction Bool Bool Bool),
      IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ 1 1 0 πStar ∧
      0 < cmdpOptimalValue Bool pXGivenS fTheta Z₁ 1 1 0 ∧
      cmdpTotalReward fTheta Z₁ 1 1 πStar = cmdpOptimalValue Bool pXGivenS fTheta Z₁ 1 1 0 ∧
      cmdpDualFunction Bool 1 0 1 pXGivenS fTheta Z₁ 0 =
        cmdpOptimalValue Bool pXGivenS fTheta Z₁ 1 1 0 :=
  bool_cmdp_uniform_saddle 1 zero_lt_one

/-- Multi-block (`B = 2`) binary CMDP witness (`γ = 1`, `ε = 0`) exercising the augmented-state
transition `Z₁ → Z₂`, attaining positive optimal reward `2` with zero duality gap. -/
theorem exists_bool_cmdp_twoBlock_pos_optimalValue_and_saddle_point :
    ∃ (pXGivenS : DiscreteChannel Bool Bool) (fTheta : Bool → Bool → Bool) (Z₁ : PMF Bool)
      (πStar : PMF Bool → BlockPolicyAction Bool Bool Bool),
      IsFeasibleCMDPPolicy pXGivenS fTheta Z₁ 2 1 0 πStar ∧
      0 < cmdpOptimalValue Bool pXGivenS fTheta Z₁ 2 1 0 ∧
      cmdpTotalReward fTheta Z₁ 2 1 πStar = cmdpOptimalValue Bool pXGivenS fTheta Z₁ 2 1 0 ∧
      cmdpDualFunction Bool 1 0 2 pXGivenS fTheta Z₁ 0 =
        cmdpOptimalValue Bool pXGivenS fTheta Z₁ 2 1 0 :=
  bool_cmdp_uniform_saddle 2 (by norm_num)

end Witness

end Papers.arxiv_2605_16709

end

end
