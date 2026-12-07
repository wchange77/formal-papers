module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, "Topological Content
   Delivery with Feedback and Random Receiver Cache", arXiv:2104.13556 (v1),
   https://arxiv.org/abs/2104.13556, DOI: https://doi.org/10.1109/JSAIT.2021.3126209. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2104_13556.ChannelModel

import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coding Primitives: Four-Topology Model and Operational Capacity Region Structure

Formalizes the four-topology channel model of Section III.B (Figure 4, Eq. (16)) of Alireza Vahid,
*Topological Content Delivery with Feedback and Random Receiver Cache* (`arXiv:2104.13556v1`),
together with general operational structural properties of `capacityRegion`:
- Four-topology channel states `topologyA`–`topologyD`, `fourTopologyPMF`, erasure probabilities,
  and user-swap invariance.
- Operational zero-rate achievability, user symmetry (`swapCode`, `mem_capacityRegion_swap`),
  coordinate downward closure via deterministic padding (`exists_truncateCode_error_le`,
  `capacityRegion_downward_closed`), time-sharing convexity (`concatCode`,
  `convex_capacityRegion`), and idle-slot padding (`padSlotsCode`,
  `isAchievableRatePair_of_subseq`).

## Main declarations

- `Papers.arxiv_2104_13556.topologyA`, `Papers.arxiv_2104_13556.topologyB`,
  `Papers.arxiv_2104_13556.topologyC`, `Papers.arxiv_2104_13556.topologyD`,
  `Papers.arxiv_2104_13556.fourTopologyMass`, `Papers.arxiv_2104_13556.fourTopologyPMF`,
  `Papers.arxiv_2104_13556.swapChannelState`.
- `Papers.arxiv_2104_13556.zeroRateBlockCode`, `Papers.arxiv_2104_13556.swapCode`,
  `Papers.arxiv_2104_13556.exists_truncateCode_error_le`,
  `Papers.arxiv_2104_13556.capacityRegion_downward_closed`,
  `Papers.arxiv_2104_13556.concatCode`, `Papers.arxiv_2104_13556.convex_capacityRegion`,
  `Papers.arxiv_2104_13556.padSlotsCode`,
  `Papers.arxiv_2104_13556.isAchievableRatePair_of_subseq`.

## Source correspondence

In `main.tex`:
- Section III.B (``, Figure 4 ``, Eq. (16), lines
  299–311): `topologyA`–`topologyD`, `fourTopologyPMF`, `linkErasureProb_fourTopologyPMF`,
  `rxErasureProb_fourTopologyPMF`, `txErasureProb_fourTopologyPMF`.
- Section V (``, lines 538–693): operational symmetry,
  time-sharing convexity, downward closure, and monotone-subsequence block-code extension.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2104_13556

/-! ### Four-topology channel model (Section III.B, Figure 4, Eq. (16)) -/

section FourTopology

/-- Topology $A$ of Figure 4: all four links active ($G_{ij} = 1$ for all $i, j$). -/
def topologyA : ChannelState := fun _ _ ↦ 1
lemma topologyA_def : topologyA = fun _ _ ↦ 1 := by rfl
@[simp, grind =] lemma topologyA_apply (i j : Fin 2) : topologyA i j = 1 := by rfl

/-- Topology $B$ of Figure 4: only cross links active ($G_{12} = G_{21} = 1$,
$G_{11} = G_{22} = 0$). -/
def topologyB : ChannelState := fun i j ↦ if i = j then 0 else 1
lemma topologyB_def : topologyB = fun i j ↦ if i = j then 0 else 1 := by rfl
@[simp, grind =] lemma topologyB_apply (i j : Fin 2) :
    topologyB i j = if i = j then 0 else 1 := by rfl

/-- Topology $C$ of Figure 4: only direct links active ($G_{11} = G_{22} = 1$,
$G_{12} = G_{21} = 0$). -/
def topologyC : ChannelState := fun i j ↦ if i = j then 1 else 0
lemma topologyC_def : topologyC = fun i j ↦ if i = j then 1 else 0 := by rfl
@[simp, grind =] lemma topologyC_apply (i j : Fin 2) :
    topologyC i j = if i = j then 1 else 0 := by rfl

/-- Topology $D$ of Figure 4: all four links erased ($G_{ij} = 0$ for all $i, j$). -/
def topologyD : ChannelState := fun _ _ ↦ 0
lemma topologyD_def : topologyD = fun _ _ ↦ 0 := by rfl
@[simp, grind =] lemma topologyD_apply (i j : Fin 2) : topologyD i j = 0 := by rfl

theorem topologyA_ne_topologyB : topologyA ≠ topologyB :=
  fun h ↦ by simpa using congrFun (congrFun h 0) 0
theorem topologyA_ne_topologyC : topologyA ≠ topologyC :=
  fun h ↦ by simpa using congrFun (congrFun h 0) 1
theorem topologyA_ne_topologyD : topologyA ≠ topologyD :=
  fun h ↦ by simpa using congrFun (congrFun h 0) 0
theorem topologyB_ne_topologyC : topologyB ≠ topologyC :=
  fun h ↦ by simpa using congrFun (congrFun h 0) 0
theorem topologyB_ne_topologyD : topologyB ≠ topologyD :=
  fun h ↦ by simpa using congrFun (congrFun h 0) 1
theorem topologyC_ne_topologyD : topologyC ≠ topologyD :=
  fun h ↦ by simpa using congrFun (congrFun h 0) 0

@[grind =] theorem receivedSignal_topologyA (x : Fin 2 → ZMod 2) (i : Fin 2) :
    receivedSignal topologyA x i = x i + x (otherUser i) :=
  receivedSignal_eq_add_of_both_active x rfl rfl

theorem receivedSignal_topologyA_eq_add (x : Fin 2 → ZMod 2) (i : Fin 2) :
    receivedSignal topologyA x i = x 0 + x 1 := by
  rw [receivedSignal_topologyA]; fin_cases i <;> simp [otherUser_zero, otherUser_one, add_comm]

@[simp, grind =] theorem receivedSignal_topologyB (x : Fin 2 → ZMod 2) (i : Fin 2) :
    receivedSignal topologyB x i = x (otherUser i) :=
  receivedSignal_eq_other_of_cross_only x (by simp) (by simp [(otherUser_ne_self i).symm])

@[simp, grind =] theorem receivedSignal_topologyC (x : Fin 2 → ZMod 2) (i : Fin 2) :
    receivedSignal topologyC x i = x i :=
  receivedSignal_eq_self_of_direct_only x (by simp) (by simp [(otherUser_ne_self i).symm])

@[grind =] theorem receivedSignal_topologyD (x : Fin 2 → ZMod 2) (i : Fin 2) :
    receivedSignal topologyD x i = 0 :=
  receivedSignal_zero_of_rx_erased x rfl rfl

/-- Single-slot probability mass function weights of Eq. (16) supported on Topologies $A, B, C, D$:
$p_A = (1 - \delta)^2$, $p_B = \delta(1 - \delta)$, $p_C = \delta(1 - \delta)$,
$p_D = \delta^2$. -/
def fourTopologyMass (δ : ℝ) (g : ChannelState) : ℝ≥0∞ :=
  if g = topologyA then ENNReal.ofReal ((1 - δ) ^ 2)
  else if g = topologyB then ENNReal.ofReal (δ * (1 - δ))
  else if g = topologyC then ENNReal.ofReal (δ * (1 - δ))
  else if g = topologyD then ENNReal.ofReal (δ ^ 2)
  else 0

lemma fourTopologyMass_def (δ : ℝ) (g : ChannelState) :
    fourTopologyMass δ g =
      if g = topologyA then ENNReal.ofReal ((1 - δ) ^ 2)
      else if g = topologyB then ENNReal.ofReal (δ * (1 - δ))
      else if g = topologyC then ENNReal.ofReal (δ * (1 - δ))
      else if g = topologyD then ENNReal.ofReal (δ ^ 2)
      else 0 := by rfl

@[simp, grind =] lemma fourTopologyMass_topologyA (δ : ℝ) :
    fourTopologyMass δ topologyA = ENNReal.ofReal ((1 - δ) ^ 2) := by simp [fourTopologyMass_def]
@[simp, grind =] lemma fourTopologyMass_topologyB (δ : ℝ) :
    fourTopologyMass δ topologyB = ENNReal.ofReal (δ * (1 - δ)) := by
  simp [fourTopologyMass_def, topologyA_ne_topologyB.symm]
@[simp, grind =] lemma fourTopologyMass_topologyC (δ : ℝ) :
    fourTopologyMass δ topologyC = ENNReal.ofReal (δ * (1 - δ)) := by
  simp [fourTopologyMass_def, topologyA_ne_topologyC.symm, topologyB_ne_topologyC.symm]
@[simp, grind =] lemma fourTopologyMass_topologyD (δ : ℝ) :
    fourTopologyMass δ topologyD = ENNReal.ofReal (δ ^ 2) := by
  simp [fourTopologyMass_def, topologyA_ne_topologyD.symm, topologyB_ne_topologyD.symm,
    topologyC_ne_topologyD.symm]

lemma fourTopologyMass_eq_zero_of_ne {δ : ℝ} {g : ChannelState}
    (hA : g ≠ topologyA) (hB : g ≠ topologyB) (hC : g ≠ topologyC) (hD : g ≠ topologyD) :
    fourTopologyMass δ g = 0 := by simp [fourTopologyMass_def, hA, hB, hC, hD]

private lemma sum_fourTopology_eq {M : Type*} [AddCommMonoid M] (f : ChannelState → M)
    (h0 : ∀ g, g ≠ topologyA → g ≠ topologyB → g ≠ topologyC → g ≠ topologyD → f g = 0) :
    ∑ g : ChannelState, f g = f topologyA + (f topologyB + (f topologyC + f topologyD)) := by
  rw [← Finset.sum_subset (Finset.subset_univ
      ({topologyA, topologyB, topologyC, topologyD} : Finset ChannelState))]
  · simp only [Finset.mem_insert, Finset.mem_singleton, topologyA_ne_topologyB,
      topologyA_ne_topologyC, topologyA_ne_topologyD, topologyB_ne_topologyC,
      topologyB_ne_topologyD, topologyC_ne_topologyD, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
  · intro g _ hg; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    exact h0 g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2

/-- The weights of `fourTopologyMass δ` sum to $1$ over `ChannelState` for $\delta \in [0, 1]$. -/
theorem sum_fourTopologyMass_eq_one (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ g : ChannelState, fourTopologyMass δ g = 1 := by
  rw [sum_fourTopology_eq _ fun _ ↦ fourTopologyMass_eq_zero_of_ne]
  simp only [fourTopologyMass_topologyA, fourTopologyMass_topologyB,
    fourTopologyMass_topologyC, fourTopologyMass_topologyD]
  have h1 : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ δ * (1 - δ) := mul_nonneg hδ0 (sub_nonneg.2 hδ1)
  have h3 : 0 ≤ δ ^ 2 := sq_nonneg _
  rw [← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_add h2 (add_nonneg h2 h3),
    ← ENNReal.ofReal_add h1 (add_nonneg h2 (add_nonneg h2 h3)),
    show (1 - δ) ^ 2 + (δ * (1 - δ) + (δ * (1 - δ) + δ ^ 2)) = 1 by ring, ENNReal.ofReal_one]

/-- The four-topology channel state distribution of Section III.B (Figure 4, Eq. (16)) for erasure
parameter $\delta \in [0, 1]$. -/
def fourTopologyPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF ChannelState :=
  PMF.ofFintype (fourTopologyMass δ) (sum_fourTopologyMass_eq_one δ hδ0 hδ1)

lemma fourTopologyPMF_def (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    fourTopologyPMF δ hδ0 hδ1 =
      PMF.ofFintype (fourTopologyMass δ) (sum_fourTopologyMass_eq_one δ hδ0 hδ1) := by rfl

@[simp, grind =] lemma fourTopologyPMF_apply (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (g : ChannelState) : fourTopologyPMF δ hδ0 hδ1 g = fourTopologyMass δ g := by rfl

@[grind =] theorem toReal_fourTopologyPMF_topologyA (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (fourTopologyPMF δ hδ0 hδ1 topologyA).toReal = (1 - δ) ^ 2 := by
  rw [fourTopologyPMF_apply, fourTopologyMass_topologyA, ENNReal.toReal_ofReal (sq_nonneg _)]
@[grind =] theorem toReal_fourTopologyPMF_topologyB (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (fourTopologyPMF δ hδ0 hδ1 topologyB).toReal = δ * (1 - δ) := by
  rw [fourTopologyPMF_apply, fourTopologyMass_topologyB,
    ENNReal.toReal_ofReal (mul_nonneg hδ0 (sub_nonneg.2 hδ1))]
@[grind =] theorem toReal_fourTopologyPMF_topologyC (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (fourTopologyPMF δ hδ0 hδ1 topologyC).toReal = δ * (1 - δ) := by
  rw [fourTopologyPMF_apply, fourTopologyMass_topologyC,
    ENNReal.toReal_ofReal (mul_nonneg hδ0 (sub_nonneg.2 hδ1))]
@[grind =] theorem toReal_fourTopologyPMF_topologyD (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (fourTopologyPMF δ hδ0 hδ1 topologyD).toReal = δ ^ 2 := by
  rw [fourTopologyPMF_apply, fourTopologyMass_topologyD, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- At $\delta = 0$, the four-topology distribution collapses to `PMF.pure topologyA`. -/
theorem fourTopologyPMF_zero :
    fourTopologyPMF 0 (le_refl 0) zero_le_one = PMF.pure topologyA := by
  ext g; rw [fourTopologyPMF_apply, fourTopologyMass_def, PMF.pure_apply]
  by_cases hA : g = topologyA
  · subst hA; simp
  · by_cases hB : g = topologyB <;> by_cases hC : g = topologyC <;> by_cases hD : g = topologyD <;>
      simp [hA, hB, hC, hD]

/-- At $\delta = 1$, the four-topology distribution collapses to `PMF.pure topologyD`. -/
theorem fourTopologyPMF_one :
    fourTopologyPMF 1 zero_le_one (le_refl 1) = PMF.pure topologyD := by
  ext g; rw [fourTopologyPMF_apply, fourTopologyMass_def, PMF.pure_apply]
  by_cases hD : g = topologyD
  · subst hD
    simp [topologyA_ne_topologyD.symm, topologyB_ne_topologyD.symm, topologyC_ne_topologyD.symm]
  · by_cases hA : g = topologyA <;> by_cases hB : g = topologyB <;> by_cases hC : g = topologyC <;>
      simp [hA, hB, hC, hD, topologyA_ne_topologyD, topologyB_ne_topologyD, topologyC_ne_topologyD]

/-- Evaluating the probability of any predicate `P` under `fourTopologyPMF δ hδ0 hδ1` as a sum over
the four supported topologies $A, B, C, D$. -/
theorem sum_filter_fourTopologyPMF_toReal (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (P : ChannelState → Prop) [DecidablePred P] :
    (∑ g : ChannelState with P g, (fourTopologyPMF δ hδ0 hδ1 g).toReal) =
      (if P topologyA then (1 - δ) ^ 2 else 0) + (if P topologyB then δ * (1 - δ) else 0) +
      (if P topologyC then δ * (1 - δ) else 0) + (if P topologyD then δ ^ 2 else 0) := by
  rw [Finset.sum_filter, sum_fourTopology_eq]
  · simp only [toReal_fourTopologyPMF_topologyA, toReal_fourTopologyPMF_topologyB,
      toReal_fourTopologyPMF_topologyC, toReal_fourTopologyPMF_topologyD]; ring
  · intro g hA hB hC hD
    rw [fourTopologyPMF_apply, fourTopologyMass_eq_zero_of_ne hA hB hC hD]; simp

/-- Every trajectory in the support of `(fourTopologyPMF δ hδ0 hδ1)^{\otimes N}` takes values in
$\{A, B, C, D\}$ at every slot. -/
theorem fourTopologyPMF_support_eq {N : ℕ} (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {G : Fin N → ChannelState}
    (hG : PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G ≠ 0) :
    ∀ t : Fin N, G t = topologyA ∨ G t = topologyB ∨ G t = topologyC ∨ G t = topologyD := by
  intro t; by_contra hne; push Not at hne; apply hG; rw [PMF.pi_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  rw [fourTopologyPMF_apply]; exact fourTopologyMass_eq_zero_of_ne hne.1 hne.2.1 hne.2.2.1 hne.2.2.2

@[simp, grind =] theorem linkErasureProb_fourTopologyPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i j : Fin 2) : linkErasureProb (fourTopologyPMF δ hδ0 hδ1) i j = δ := by
  rw [linkErasureProb_def, sum_filter_fourTopologyPMF_toReal]
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem rxErasureProb_fourTopologyPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i : Fin 2) : rxErasureProb (fourTopologyPMF δ hδ0 hδ1) i = δ ^ 2 := by
  rw [rxErasureProb_def, sum_filter_fourTopologyPMF_toReal]; fin_cases i <;> simp

@[simp, grind =] theorem txErasureProb_fourTopologyPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin 2) : txErasureProb (fourTopologyPMF δ hδ0 hδ1) j = δ ^ 2 := by
  rw [txErasureProb_def, sum_filter_fourTopologyPMF_toReal]; fin_cases j <;> simp

/-- User-swap involution on single-slot channel states: $(g')_{ij} = g_{\bar{i}\bar{j}}$. -/
def swapChannelState (g : ChannelState) : ChannelState := fun i j ↦ g (otherUser i) (otherUser j)
lemma swapChannelState_def (g : ChannelState) :
    swapChannelState g = fun i j ↦ g (otherUser i) (otherUser j) := by rfl
@[simp, grind =] lemma swapChannelState_apply (g : ChannelState) (i j : Fin 2) :
    swapChannelState g i j = g (otherUser i) (otherUser j) := by rfl
@[simp, grind =] theorem swapChannelState_swapChannelState (g : ChannelState) :
    swapChannelState (swapChannelState g) = g := by funext i j; simp [swapChannelState_apply]
@[simp, grind =] theorem swapChannelState_topologyA : swapChannelState topologyA = topologyA :=
  funext fun _ ↦ funext fun _ ↦ rfl
@[simp, grind =] theorem swapChannelState_topologyB : swapChannelState topologyB = topologyB := by
  funext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem swapChannelState_topologyC : swapChannelState topologyC = topologyC := by
  funext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem swapChannelState_topologyD : swapChannelState topologyD = topologyD :=
  funext fun _ ↦ funext fun _ ↦ rfl

/-- The four-topology channel state distribution is invariant under swapping users
$1 \leftrightarrow 2$. -/
theorem fourTopologyPMF_swap (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (g : ChannelState) :
    fourTopologyPMF δ hδ0 hδ1 (swapChannelState g) = fourTopologyPMF δ hδ0 hδ1 g := by
  have hiff : ∀ t : ChannelState, swapChannelState t = t → (swapChannelState g = t ↔ g = t) :=
    fun t ht ↦ ⟨fun h ↦ by simpa [ht] using congrArg swapChannelState h, fun h ↦ by rw [h, ht]⟩
  simp only [fourTopologyPMF_apply, fourTopologyMass_def,
    hiff topologyA swapChannelState_topologyA, hiff topologyB swapChannelState_topologyB,
    hiff topologyC swapChannelState_topologyC, hiff topologyD swapChannelState_topologyD]

end FourTopology

/-! ### Operational structural properties of `capacityRegion` -/

section OperationalStructure

private lemma codeJointPMF_apply' (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) (ω : CodeSample n m) :
    codeJointPMF P_G ε hε0 hε1 n m ω =
      (PMF.pi fun i : Fin 2 ↦ PMF.uniformFintype (Fin (m i) → ZMod 2)) ω.1 *
      (PMF.pi fun i : Fin 2 ↦ PMF.pi fun _ : Fin (m i) ↦
        bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))) ω.2.1 *
      (PMF.pi fun _ : Fin n ↦ P_G) ω.2.2 := by
  rcases ω with ⟨W, E, G⟩
  rw [codeJointPMF_def, PMF.bind_apply, tsum_eq_single W]
  · rw [PMF.bind_apply, tsum_eq_single E]
    · rw [PMF.map_apply, tsum_eq_single G]; · simp [mul_assoc]
      · intro G' hG'; simp [hG'.symm]
    · intro E' hE'; rw [PMF.map_apply, tsum_eq_zero_iff.2 fun G' ↦ by simp [hE'.symm], mul_zero]
  · intro W' hW'; rw [PMF.bind_apply, tsum_eq_zero_iff.2 fun E' ↦ ?_, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff.2 fun G' ↦ by simp [hW'.symm], mul_zero]

/-- Finite-average pigeonhole principle for a `PMF` on a finite type: some sample achieves a value
at most its expectation. -/
theorem exists_le_sum_pmf_mul {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    ∃ a : α, f a ≤ ∑ x : α, (p x).toReal * f x := by
  by_contra h; push Not at h
  have ⟨a, ha⟩ : ∃ a : α, 0 < (p a).toReal := by
    by_contra hall; push Not at hall
    linarith [p.sum_toReal_eq_one,
      Finset.sum_eq_zero (s := Finset.univ) fun x _ ↦ le_antisymm (hall x) ENNReal.toReal_nonneg]
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (fun x _ ↦ mul_le_mul_of_nonneg_left (h x).le ENNReal.toReal_nonneg)
    ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (h a) ha⟩
  rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul] at hlt; exact lt_irrefl _ hlt

private def castBlockCode {n n' : ℕ} {m : Fin 2 → ℕ} (hn : n = n')
    (code : DelayedCSITBlockCode n m) : DelayedCSITBlockCode n' m := hn ▸ code

private lemma decodingErrorProb_castBlockCode {n n' : ℕ} {m : Fin 2 → ℕ} (hn : n = n')
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    (castBlockCode hn code).decodingErrorProb P_G ε hε0 hε1 i =
      code.decodingErrorProb P_G ε hε0 hε1 i := by subst hn; rfl

private lemma tendsto_nat_floor_mul_div (r : ℝ) (hr : 0 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦ (⌊r * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds r) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [le_div_iff₀ hnpos, sub_mul, inv_mul_cancel₀ hnpos.ne']
    exact (Nat.sub_one_lt_floor (r * (n : ℝ))).le
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (Nat.cast_pos.2 hn)]; exact Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n))

private lemma ennreal_inv_two_pow_add (a b : ℕ) :
    ((2 ^ (a + b) : ℕ) : ℝ≥0∞)⁻¹ = ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 (by positivity)))
    (Or.inl (ENNReal.natCast_ne_top _)), ← Nat.cast_mul, ← pow_add]

private lemma prod_otherUser {α : Type*} [CommMonoid α] (f : Fin 2 → α) :
    ∏ i : Fin 2, f (otherUser i) = ∏ i : Fin 2, f i := by
  simp [Fin.prod_univ_two, otherUser_zero, otherUser_one, mul_comm]

/-- Trivial zero-rate delayed-CSIT block code transmitting $0$ bits per user over $n$ slots. -/
def zeroRateBlockCode (n : ℕ) : DelayedCSITBlockCode n (fun _ ↦ 0) where
  encode _ _ _ _ _ := 0
  decode _ _ _ _ _ := Fin.elim0

lemma zeroRateBlockCode_def (n : ℕ) :
    zeroRateBlockCode n = ⟨fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ Fin.elim0⟩ := by rfl

@[simp, grind =] theorem decodingErrorProb_zeroRateBlockCode (P_G : PMF ChannelState)
    (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (n : ℕ) (i : Fin 2) :
    (zeroRateBlockCode n).decodingErrorProb P_G ε hε0 hε1 i = 0 := by
  rw [DelayedCSITBlockCode.decodingErrorProb_def]
  exact Finset.sum_eq_zero fun _ hω ↦
    False.elim ((Finset.mem_filter.1 hω).2 (funext fun k ↦ Fin.elim0 k))

/-- The origin $(0, 0)$ is always an achievable rate pair. -/
theorem isAchievableRatePair_zero (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) : IsAchievableRatePair P_G ε hε0 hε1 0 0 := by
  rw [isAchievableRatePair_def]; exact ⟨fun _ _ ↦ 0, zeroRateBlockCode, by simp, by simp, by simp⟩

/-- The origin $(0, 0)$ always belongs to `capacityRegion`. -/
theorem zero_mem_capacityRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    ((0 : ℝ), (0 : ℝ)) ∈ capacityRegion P_G ε hε0 hε1 :=
  achievableRateSet_subset_capacityRegion P_G ε hε0 hε1
    ((mem_achievableRateSet_iff P_G ε hε0 hε1 (0, 0)).2 (isAchievableRatePair_zero P_G ε hε0 hε1))

/-- Every achievable rate pair has nonnegative coordinates. -/
theorem nonneg_of_isAchievableRatePair {P_G : PMF ChannelState} {ε : Fin 2 → ℝ}
    {hε0 : ∀ i, 0 ≤ ε i} {hε1 : ∀ i, ε i ≤ 1} {R₁ R₂ : ℝ}
    (h : IsAchievableRatePair P_G ε hε0 hε1 R₁ R₂) : 0 ≤ R₁ ∧ 0 ≤ R₂ := by
  rw [isAchievableRatePair_def] at h; rcases h with ⟨m, _, hR₁, hR₂, _⟩
  exact ⟨ge_of_tendsto' hR₁ fun _ ↦ by positivity, ge_of_tendsto' hR₂ fun _ ↦ by positivity⟩

/-- Swapping the roles of users $1$ and $2$ in a delayed-CSIT block code. -/
def swapCode {n : ℕ} {m : Fin 2 → ℕ} (code : DelayedCSITBlockCode n m) :
    DelayedCSITBlockCode n (fun i ↦ m (otherUser i)) where
  encode i t w e hist := code.encode (otherUser i) t w e (fun s ↦ swapChannelState (hist s))
  decode i y G cache e := code.decode (otherUser i) y (fun t ↦ swapChannelState (G t)) cache e

lemma swapCode_def {n : ℕ} {m : Fin 2 → ℕ} (code : DelayedCSITBlockCode n m) :
    swapCode code =
      ⟨fun i t w e hist ↦ code.encode (otherUser i) t w e (fun s ↦ swapChannelState (hist s)),
       fun i y G cache e ↦
         code.decode (otherUser i) y (fun t ↦ swapChannelState (G t)) cache e⟩ := by rfl

private def swapSampleMap {n : ℕ} {m : Fin 2 → ℕ} (ω : CodeSample n m) :
    CodeSample n (fun i ↦ m (otherUser i)) :=
  (fun i ↦ ω.1 (otherUser i), fun i ↦ ω.2.1 (otherUser i), fun t ↦ swapChannelState (ω.2.2 t))

private lemma swapSampleMap_bijective {n : ℕ} {m : Fin 2 → ℕ} :
    Function.Bijective (swapSampleMap (n := n) (m := m)) := by
  have hfun : ∀ (f₁ f₂ : ∀ i : Fin 2, Fin (m i) → ZMod 2),
      (fun i ↦ f₁ (otherUser i)) = (fun i ↦ f₂ (otherUser i)) → f₁ = f₂ := fun f₁ f₂ hf ↦ by
    funext i
    have h1 : HEq (f₁ (otherUser (otherUser i))) (f₂ (otherUser (otherUser i))) :=
      heq_of_eq (congr_fun hf (otherUser i))
    rw [otherUser_otherUser] at h1
    exact eq_of_heq h1
  refine ⟨?_, ?_⟩
  · rintro ⟨W₁, E₁, G₁⟩ ⟨W₂, E₂, G₂⟩ h
    simp only [swapSampleMap, Prod.mk.injEq] at h; rcases h with ⟨hW, hE, hG⟩
    exact Prod.ext (hfun W₁ W₂ hW) (Prod.ext (hfun E₁ E₂ hE)
      (funext fun t ↦ by simpa using congrArg swapChannelState (congrFun hG t)))
  · rintro ⟨W, E, G⟩
    let castV : (∀ i : Fin 2, Fin (m (otherUser i)) → ZMod 2) → ∀ i : Fin 2, Fin (m i) → ZMod 2 :=
      fun f i ↦ cast (congrArg (fun j ↦ Fin (m j) → ZMod 2) (otherUser_otherUser i))
        (f (otherUser i))
    have hcast : ∀ (f : ∀ i : Fin 2, Fin (m (otherUser i)) → ZMod 2) (i : Fin 2),
        castV f (otherUser i) = f i := fun f i ↦
      eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f (otherUser_otherUser i)))
    exact ⟨(castV W, castV E, fun t ↦ swapChannelState (G t)),
      Prod.ext (funext (hcast W)) (Prod.ext (funext (hcast E))
        (funext fun t ↦ swapChannelState_swapChannelState (G t)))⟩

/-- Under a user-symmetric channel law $P_G$ and symmetric cache erasure probability $\epsilon_0$,
swapping the users in `code` swaps the per-user decoding error probabilities. -/
theorem decodingErrorProb_swapCode {n : ℕ} {m : Fin 2 → ℕ}
    (P_G : PMF ChannelState) (hPG : ∀ g, P_G (swapChannelState g) = P_G g)
    (ε₀ : ℝ) (hε0 : ∀ j : Fin 2, 0 ≤ (fun _ : Fin 2 ↦ ε₀) j)
    (hε1 : ∀ j : Fin 2, (fun _ : Fin 2 ↦ ε₀) j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    (swapCode code).decodingErrorProb P_G (fun _ ↦ ε₀) hε0 hε1 i =
      code.decodingErrorProb P_G (fun _ ↦ ε₀) hε0 hε1 (otherUser i) := by
  classical
  have htx : ∀ (ω : CodeSample n m) (j : Fin 2) (t : Fin n),
      (swapCode code).txSignal (swapSampleMap ω) j t = code.txSignal ω (otherUser j) t := by
    intro ω j t
    rw [DelayedCSITBlockCode.txSignal_def, DelayedCSITBlockCode.txSignal_def, swapCode_def]
    dsimp only [swapSampleMap]; congr 1; funext s; simp [causalPrefix_def]
  have hdec : ∀ (ω : CodeSample n m),
      (swapCode code).decodedMsg (swapSampleMap ω) i = code.decodedMsg ω (otherUser i) := fun ω ↦ by
    have htraj : (swapCode code).rxTrajectory (swapSampleMap ω) i =
        code.rxTrajectory ω (otherUser i) := funext fun t ↦ by
      rw [DelayedCSITBlockCode.rxTrajectory_def, DelayedCSITBlockCode.rxTrajectory_def]
      dsimp only; rw [DelayedCSITBlockCode.rxSignal_def, DelayedCSITBlockCode.rxSignal_def,
        receivedSignal_def, receivedSignal_def, htx ω i t, htx ω (otherUser i) t]
      simp [swapSampleMap, swapChannelState_apply]
    have hG : (fun t ↦ swapChannelState ((swapSampleMap ω).2.2 t)) = ω.2.2 :=
      funext fun t ↦ by simp [swapSampleMap]
    have hcache : cacheSideInfo (swapSampleMap ω) (otherUser i) =
        cacheSideInfo ω (otherUser (otherUser i)) := by
      rw [cacheSideInfo_def, cacheSideInfo_def]; rfl
    rw [DelayedCSITBlockCode.decodedMsg_def, DelayedCSITBlockCode.decodedMsg_def, htraj, hcache]
    change code.decode (otherUser i) (code.rxTrajectory ω (otherUser i))
      (fun t ↦ swapChannelState ((swapSampleMap ω).2.2 t))
      (cacheSideInfo ω (otherUser (otherUser i))) ((swapSampleMap ω).2.1 i) = _
    rw [hG]; rfl
  have hpmf : ∀ ω : CodeSample n m,
      codeJointPMF P_G (fun _ ↦ ε₀) hε0 hε1 n (fun j ↦ m (otherUser j)) (swapSampleMap ω) =
        codeJointPMF P_G (fun _ ↦ ε₀) hε0 hε1 n m ω := fun ω ↦ by
    rw [codeJointPMF_apply', codeJointPMF_apply']; simp only [PMF.pi_apply, swapSampleMap, hPG]
    rw [prod_otherUser (fun j ↦ (PMF.uniformFintype (Fin (m j) → ZMod 2)) (ω.1 j)),
      prod_otherUser (fun j ↦ ∏ k : Fin (m j), bernoulliBitPMF ε₀ (hε0 0) (hε1 0) (ω.2.1 j k))]
  rw [DelayedCSITBlockCode.decodingErrorProb_def, DelayedCSITBlockCode.decodingErrorProb_def,
    Finset.sum_filter, Finset.sum_filter]; symm
  exact Fintype.sum_bijective swapSampleMap swapSampleMap_bijective _ _ fun ω ↦ by
    rw [hdec ω, hpmf ω]; rfl

/-- User symmetry of achievability for symmetric channels and symmetric cache parameters. -/
theorem isAchievableRatePair_swap {P_G : PMF ChannelState}
    (hPG : ∀ g, P_G (swapChannelState g) = P_G g)
    {ε₀ : ℝ} {hε0 : ∀ j : Fin 2, 0 ≤ (fun _ : Fin 2 ↦ ε₀) j}
    {hε1 : ∀ j : Fin 2, (fun _ : Fin 2 ↦ ε₀) j ≤ 1} {R₁ R₂ : ℝ}
    (h : IsAchievableRatePair P_G (fun _ ↦ ε₀) hε0 hε1 R₁ R₂) :
    IsAchievableRatePair P_G (fun _ ↦ ε₀) hε0 hε1 R₂ R₁ := by
  rw [isAchievableRatePair_def] at h ⊢; rcases h with ⟨m, code, hR₁, hR₂, herr⟩
  refine ⟨fun n i ↦ m n (otherUser i), fun n ↦ swapCode (code n),
    by simpa using hR₂, by simpa using hR₁, fun i ↦ ?_⟩
  simp_rw [decodingErrorProb_swapCode P_G hPG ε₀ hε0 hε1]; exact herr (otherUser i)

/-- User symmetry of `capacityRegion` for symmetric channels and symmetric cache parameters. -/
theorem mem_capacityRegion_swap {P_G : PMF ChannelState}
    (hPG : ∀ g, P_G (swapChannelState g) = P_G g)
    {ε₀ : ℝ} {hε0 : ∀ j : Fin 2, 0 ≤ (fun _ : Fin 2 ↦ ε₀) j}
    {hε1 : ∀ j : Fin 2, (fun _ : Fin 2 ↦ ε₀) j ≤ 1} {R₁ R₂ : ℝ}
    (h : (R₁, R₂) ∈ capacityRegion P_G (fun _ ↦ ε₀) hε0 hε1) :
    (R₂, R₁) ∈ capacityRegion P_G (fun _ ↦ ε₀) hε0 hε1 := by
  rw [capacityRegion_def, mem_closure_iff_seq_limit] at h ⊢; rcases h with ⟨u, hu_mem, hu_lim⟩
  exact ⟨fun k ↦ ((u k).2, (u k).1), fun k ↦ (mem_achievableRateSet_iff _ _ _ _ _).2
    (isAchievableRatePair_swap hPG ((mem_achievableRateSet_iff _ _ _ _ _).1 (hu_mem k))),
    continuous_swap.continuousAt.tendsto.comp hu_lim⟩

/-! #### Coordinate downward closure via deterministic padding -/

private lemma cacheOutput_addCases {a b : ℕ} (e₁ w₁ : Fin a → ZMod 2) (e₂ w₂ : Fin b → ZMod 2) :
    cacheOutput (Fin.addCases e₁ e₂) (Fin.addCases w₁ w₂) =
      Fin.addCases (cacheOutput e₁ w₁) (cacheOutput e₂ w₂) :=
  funext fun k ↦ Fin.addCases (fun _ ↦ by simp [cacheOutput_apply])
    (fun _ ↦ by simp [cacheOutput_apply]) k

/-- Truncating message bit-lengths from `m` to `m' ≤ m` by fixing a deterministic padding vector
chosen via finite-average pigeonhole preserves the sum of decoding error probabilities. -/
theorem exists_truncateCode_error_le {n : ℕ} {m m' : Fin 2 → ℕ} (hm : ∀ i, m' i ≤ m i)
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) :
    ∃ code' : DelayedCSITBlockCode n m',
      code'.decodingErrorProb P_G ε hε0 hε1 0 + code'.decodingErrorProb P_G ε hε0 hε1 1 ≤
        code.decodingErrorProb P_G ε hε0 hε1 0 + code.decodingErrorProb P_G ε hε0 hε1 1 := by
  classical
  let eFin (i : Fin 2) : Fin (m' i + (m i - m' i)) ≃ Fin (m i) :=
    finCongr (Nat.add_sub_of_le (hm i))
  let merge {α : Type} (i : Fin 2) (x : Fin (m' i) → α) (y : Fin (m i - m' i) → α) :
      Fin (m i) → α :=
    fun k ↦ Fin.addCases x y ((eFin i).symm k)
  let restr {α : Type} (i : Fin 2) (z : Fin (m i) → α) : Fin (m' i) → α :=
    fun k ↦ z (eFin i (Fin.castAdd _ k))
  let tail {α : Type} (i : Fin 2) (z : Fin (m i) → α) : Fin (m i - m' i) → α :=
    fun k ↦ z (eFin i (Fin.natAdd _ k))
  have hrm : ∀ {α : Type} (i : Fin 2) (x : Fin (m' i) → α) (y : Fin (m i - m' i) → α),
      restr i (merge i x y) = x := fun i x y ↦ funext fun _ ↦ by simp [restr, merge]
  have htm : ∀ {α : Type} (i : Fin 2) (x : Fin (m' i) → α) (y : Fin (m i - m' i) → α),
      tail i (merge i x y) = y := fun i x y ↦ funext fun _ ↦ by simp [tail, merge]
  have hmrt : ∀ {α : Type} (i : Fin 2) (z : Fin (m i) → α), merge i (restr i z) (tail i z) = z :=
    fun i z ↦ funext fun k ↦ by
      have hk := (eFin i).apply_symm_apply k
      generalize (eFin i).symm k = q at hk; subst hk
      induction q using Fin.addCases with
      | left a => simp [merge, restr]
      | right b => simp [merge, tail]
  let pW (l : Fin 2 → ℕ) := PMF.pi fun i : Fin 2 ↦ PMF.uniformFintype (Fin (l i) → ZMod 2)
  let pE (l : Fin 2 → ℕ) := PMF.pi fun i : Fin 2 ↦ PMF.pi fun _ : Fin (l i) ↦
    bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))
  let d : Fin 2 → ℕ := fun i ↦ m i - m' i
  let PadType := (∀ i : Fin 2, Fin (d i) → ZMod 2) × (∀ i : Fin 2, Fin (d i) → ZMod 2)
  let padPMF : PMF PadType := (pW d).bind fun Wp ↦ (pE d).map fun Ep ↦ (Wp, Ep)
  let mkCode (pad : PadType) : DelayedCSITBlockCode n m' :=
    { encode := fun i t w e hist ↦ code.encode i t (merge i w (pad.1 i)) (merge i e (pad.2 i)) hist
      decode := fun i y G cache e ↦ restr i (code.decode i y G
        (merge (otherUser i) cache (cacheOutput (pad.2 (otherUser i)) (pad.1 (otherUser i))))
        (merge i e (pad.2 i))) }
  let mergeSample : CodeSample n m' × PadType ≃ CodeSample n m :=
    { toFun := fun ⟨ω, pad⟩ ↦
        (fun i ↦ merge i (ω.1 i) (pad.1 i), fun i ↦ merge i (ω.2.1 i) (pad.2 i), ω.2.2)
      invFun := fun ω ↦ ((fun i ↦ restr i (ω.1 i), fun i ↦ restr i (ω.2.1 i), ω.2.2),
        (fun i ↦ tail i (ω.1 i), fun i ↦ tail i (ω.2.1 i)))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦
        Prod.ext (Prod.ext (funext fun i ↦ hrm i _ _) (Prod.ext (funext fun i ↦ hrm i _ _) rfl))
          (Prod.ext (funext fun i ↦ htm i _ _) (funext fun i ↦ htm i _ _))
      right_inv := fun ⟨_, _, _⟩ ↦
        Prod.ext (funext fun i ↦ hmrt i _) (Prod.ext (funext fun i ↦ hmrt i _) rfl) }
  have hpmf_factor : ∀ (ω : CodeSample n m') (pad : PadType),
      codeJointPMF P_G ε hε0 hε1 n m (mergeSample (ω, pad)) =
        codeJointPMF P_G ε hε0 hε1 n m' ω * padPMF pad := fun ω ⟨Wp, Ep⟩ ↦ by
    have hpad : padPMF (Wp, Ep) = pW d Wp * pE d Ep := by
      rw [PMF.bind_apply, tsum_eq_single Wp]
      · rw [PMF.map_apply, tsum_eq_single Ep]; · simp
        · intro Ep' h; split_ifs with heq
          · exact absurd (congrArg Prod.snd heq).symm h
          · rfl
      · intro Wp' h
        rw [PMF.map_apply]
        exact mul_eq_zero.2 (Or.inr (tsum_eq_zero_iff.2 fun Ep' ↦ by
          split_ifs with heq
          · exact absurd (congrArg Prod.fst heq).symm h
          · rfl))
    rw [codeJointPMF_apply', codeJointPMF_apply', hpad]
    have hW : pW m (mergeSample (ω, (Wp, Ep))).1 = pW m' ω.1 * pW d Wp := by
      simp only [pW, PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← ennreal_inv_two_pow_add, Nat.add_sub_of_le (hm i)]
    have hE : pE m (mergeSample (ω, (Wp, Ep))).2.1 = pE m' ω.2.1 * pE d Ep := by
      simp only [pE, PMF.pi_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (∏ k : Fin (m i), bernoulliBitPMF (ε (otherUser i)) _ _
        (merge i (ω.2.1 i) (Ep i) k)) = _
      rw [← (eFin i).prod_comp, Fin.prod_univ_add]; simp [merge]; rfl
    change pW m (mergeSample (ω, (Wp, Ep))).1 * pE m (mergeSample (ω, (Wp, Ep))).2.1 * _ =
      pW m' ω.1 * pE m' ω.2.1 * _ * (pW d Wp * pE d Ep)
    rw [hW, hE]; change _ * (PMF.pi fun _ : Fin n ↦ P_G) ω.2.2 = _; ring
  have hdec : ∀ (pad : PadType) (ω : CodeSample n m') (i : Fin 2),
      (mkCode pad).decodedMsg ω i = restr i (code.decodedMsg (mergeSample (ω, pad)) i) := by
    intro pad ω i
    have htraj : (mkCode pad).rxTrajectory ω i = code.rxTrajectory (mergeSample (ω, pad)) i :=
      funext fun t ↦ by
        rw [DelayedCSITBlockCode.rxTrajectory_def, DelayedCSITBlockCode.rxTrajectory_def]
        dsimp only; rw [DelayedCSITBlockCode.rxSignal_def, DelayedCSITBlockCode.rxSignal_def]
        congr 1; funext j; rw [DelayedCSITBlockCode.txSignal_def, DelayedCSITBlockCode.txSignal_def]
        rfl
    rw [DelayedCSITBlockCode.decodedMsg_def, DelayedCSITBlockCode.decodedMsg_def, htraj]
    dsimp only [mkCode]; congr 1; congr 1; rw [cacheSideInfo_def, cacheSideInfo_def]
    funext k; have hk := (eFin (otherUser i)).apply_symm_apply k
    generalize (eFin (otherUser i)).symm k = q at hk; subst hk
    induction q using Fin.addCases with
    | left a => simp [mergeSample, merge, cacheOutput_apply]
    | right b => simp [mergeSample, merge, cacheOutput_apply]
  have havg : ∀ i : Fin 2,
      (∑ pad : PadType, (padPMF pad).toReal * (mkCode pad).decodingErrorProb P_G ε hε0 hε1 i) ≤
        code.decodingErrorProb P_G ε hε0 hε1 i := fun i ↦ by
    simp_rw [DelayedCSITBlockCode.decodingErrorProb_def, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← mergeSample.sum_comp]
    refine Finset.sum_le_sum fun ⟨ω, pad⟩ _ ↦ ?_
    have hfac : (padPMF pad).toReal * (codeJointPMF P_G ε hε0 hε1 n m' ω).toReal =
        (codeJointPMF P_G ε hε0 hε1 n m (mergeSample (ω, pad))).toReal := by
      rw [hpmf_factor ω pad, ENNReal.toReal_mul, mul_comm]
    split_ifs with h1 h2
    · rw [hfac]
    · exfalso; apply h1; rw [hdec pad ω i, not_not.1 h2]; exact hrm i (ω.1 i) (pad.1 i)
    · rw [mul_zero]; exact ENNReal.toReal_nonneg
    · rw [mul_zero]
  rcases exists_le_sum_pmf_mul padPMF (fun pad ↦
      (mkCode pad).decodingErrorProb P_G ε hε0 hε1 0 +
      (mkCode pad).decodingErrorProb P_G ε hε0 hε1 1) with ⟨pad, hpad⟩
  refine ⟨mkCode pad, hpad.trans ?_⟩
  simp_rw [mul_add, Finset.sum_add_distrib]; exact add_le_add (havg 0) (havg 1)

/-- Coordinate downward closure of `achievableRateSet`. -/
theorem achievableRateSet_downward_closed (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    {R : ℝ × ℝ} (hR : R ∈ achievableRateSet P_G ε hε0 hε1)
    (R' : ℝ × ℝ) (h10 : 0 ≤ R'.1) (h1 : R'.1 ≤ R.1) (h20 : 0 ≤ R'.2) (h2 : R'.2 ≤ R.2) :
    R' ∈ achievableRateSet P_G ε hε0 hε1 := by
  rw [mem_achievableRateSet_iff, isAchievableRatePair_def] at hR ⊢
  rcases hR with ⟨m, code, hR₁, hR₂, herr⟩
  let target : Fin 2 → ℝ := fun i ↦ if i = 0 then R'.1 else R'.2
  let m' : ℕ → Fin 2 → ℕ := fun n i ↦ min (m n i) ⌊target i * (n : ℝ)⌋₊
  choose code' hcode'_err using
    fun n ↦ exists_truncateCode_error_le (fun i ↦ min_le_left _ _) P_G ε hε0 hε1 (code n)
  have hrate : ∀ (i : Fin 2) (r : ℝ),
      Filter.Tendsto (fun n : ℕ ↦ (m n i : ℝ) / (n : ℝ)) Filter.atTop (nhds r) →
      0 ≤ target i → target i ≤ r →
      Filter.Tendsto (fun n : ℕ ↦ (m' n i : ℝ) / (n : ℝ)) Filter.atTop (nhds (target i)) :=
    fun i r hr ht0 htr ↦ by
      have hmin : (fun n : ℕ ↦ (m' n i : ℝ) / (n : ℝ)) =
          fun n ↦ min ((m n i : ℝ) / (n : ℝ)) ((⌊target i * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) :=
        funext fun n ↦ by
          simp only [m', Nat.cast_min]
          rcases le_total (m n i : ℝ) (⌊target i * (n : ℝ)⌋₊ : ℝ) with h | h <;>
            simp [h, div_le_div_of_nonneg_right h (Nat.cast_nonneg n)]
      rw [hmin]; simpa [min_eq_right htr] using hr.min (tendsto_nat_floor_mul_div (target i) ht0)
  have ht0 : Filter.Tendsto (fun n : ℕ ↦ (m' n 0 : ℝ) / (n : ℝ)) Filter.atTop (nhds R'.1) := by
    simpa [target] using hrate 0 R.1 hR₁ (by simpa [target] using h10) (by simpa [target] using h1)
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ (m' n 1 : ℝ) / (n : ℝ)) Filter.atTop (nhds R'.2) := by
    simpa [target] using hrate 1 R.2 hR₂ (by simpa [target] using h20) (by simpa [target] using h2)
  refine ⟨m', code', ht0, ht1, fun i ↦ squeeze_zero
    (fun n ↦ (code' n).decodingErrorProb_nonneg P_G ε hε0 hε1 i) (fun n ↦ ?_)
    (by simpa using (herr 0).add (herr 1))⟩
  have h0 := (code' n).decodingErrorProb_nonneg P_G ε hε0 hε1 0
  have h1' := (code' n).decodingErrorProb_nonneg P_G ε hε0 hε1 1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [hcode'_err n]

/-- Coordinate downward closure of `capacityRegion`. -/
theorem capacityRegion_downward_closed (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    ∀ R ∈ capacityRegion P_G ε hε0 hε1, ∀ R' : ℝ × ℝ,
      0 ≤ R'.1 → R'.1 ≤ R.1 → 0 ≤ R'.2 → R'.2 ≤ R.2 →
      R' ∈ capacityRegion P_G ε hε0 hε1 := by
  intro R hR R' h10 h1 h20 h2
  rw [capacityRegion_def, mem_closure_iff_seq_limit] at hR ⊢; rcases hR with ⟨u, hu_mem, hu_lim⟩
  have h1lim : Filter.Tendsto (fun k ↦ min (u k).1 R'.1) Filter.atTop (nhds R'.1) := by
    simpa [min_eq_right h1] using
      (continuous_fst.continuousAt.tendsto.comp hu_lim).min (tendsto_const_nhds (x := R'.1))
  have h2lim : Filter.Tendsto (fun k ↦ min (u k).2 R'.2) Filter.atTop (nhds R'.2) := by
    simpa [min_eq_right h2] using
      (continuous_snd.continuousAt.tendsto.comp hu_lim).min (tendsto_const_nhds (x := R'.2))
  refine ⟨fun k ↦ (min (u k).1 R'.1, min (u k).2 R'.2), fun k ↦ ?_, h1lim.prodMk_nhds h2lim⟩
  have hnn := nonneg_of_isAchievableRatePair
    ((mem_achievableRateSet_iff P_G ε hε0 hε1 (u k)).1 (hu_mem k))
  exact achievableRateSet_downward_closed P_G ε hε0 hε1 (hu_mem k) _
    (le_min hnn.1 h10) (min_le_left _ _) (le_min hnn.2 h20) (min_le_left _ _)

/-! #### Time-sharing concatenation and convexity of `capacityRegion` -/

/-- Time-sharing concatenation of two delayed-CSIT block codes of blocklengths $n_1, n_2$ and
message bit-lengths $m_1, m_2$. -/
def concatCode {n₁ n₂ : ℕ} {m₁ m₂ : Fin 2 → ℕ}
    (code₁ : DelayedCSITBlockCode n₁ m₁) (code₂ : DelayedCSITBlockCode n₂ m₂) :
    DelayedCSITBlockCode (n₁ + n₂) (fun i ↦ m₁ i + m₂ i) where
  encode i t w e :=
    Fin.addCases (motive := fun t : Fin (n₁ + n₂) ↦ (Fin t.val → ChannelState) → ZMod 2)
      (fun t₁ hist ↦ code₁.encode i t₁ (fun k ↦ w (Fin.castAdd (m₂ i) k))
        (fun k ↦ e (Fin.castAdd (m₂ i) k)) hist)
      (fun t₂ hist ↦ code₂.encode i t₂ (fun k ↦ w (Fin.natAdd (m₁ i) k))
        (fun k ↦ e (Fin.natAdd (m₁ i) k))
        (fun s ↦ hist ⟨n₁ + s.val, Nat.add_lt_add_left s.isLt n₁⟩)) t
  decode i y G cache e :=
    Fin.addCases
      (code₁.decode i (fun t ↦ y (Fin.castAdd n₂ t)) (fun t ↦ G (Fin.castAdd n₂ t))
        (fun k ↦ cache (Fin.castAdd (m₂ (otherUser i)) k)) (fun k ↦ e (Fin.castAdd (m₂ i) k)))
      (code₂.decode i (fun t ↦ y (Fin.natAdd n₁ t)) (fun t ↦ G (Fin.natAdd n₁ t))
        (fun k ↦ cache (Fin.natAdd (m₁ (otherUser i)) k)) (fun k ↦ e (Fin.natAdd (m₁ i) k)))

/-- By the union bound over the two independent blocks, the decoding error probability of
`concatCode code₁ code₂` is at most the sum of the component error probabilities. -/
theorem decodingErrorProb_concatCode_le {n₁ n₂ : ℕ} {m₁ m₂ : Fin 2 → ℕ}
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code₁ : DelayedCSITBlockCode n₁ m₁) (code₂ : DelayedCSITBlockCode n₂ m₂) (i : Fin 2) :
    (concatCode code₁ code₂).decodingErrorProb P_G ε hε0 hε1 i ≤
      code₁.decodingErrorProb P_G ε hε0 hε1 i + code₂.decodingErrorProb P_G ε hε0 hε1 i := by
  classical
  let catSample : CodeSample n₁ m₁ × CodeSample n₂ m₂ ≃
      CodeSample (n₁ + n₂) (fun j ↦ m₁ j + m₂ j) :=
    { toFun := fun ⟨ω₁, ω₂⟩ ↦ (fun j ↦ Fin.addCases (ω₁.1 j) (ω₂.1 j),
        fun j ↦ Fin.addCases (ω₁.2.1 j) (ω₂.2.1 j), Fin.addCases ω₁.2.2 ω₂.2.2)
      invFun := fun ω ↦ ((fun j k ↦ ω.1 j (Fin.castAdd _ k), fun j k ↦ ω.2.1 j (Fin.castAdd _ k),
          fun t ↦ ω.2.2 (Fin.castAdd _ t)),
        (fun j k ↦ ω.1 j (Fin.natAdd _ k), fun j k ↦ ω.2.1 j (Fin.natAdd _ k),
          fun t ↦ ω.2.2 (Fin.natAdd _ t)))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext
        (funext fun _ ↦ funext fun k ↦ Fin.addCases (by simp) (by simp) k)
        (Prod.ext (funext fun _ ↦ funext fun k ↦ Fin.addCases (by simp) (by simp) k)
          (funext fun t ↦ Fin.addCases (by simp) (by simp) t)) }
  have hpmf : ∀ (ω₁ : CodeSample n₁ m₁) (ω₂ : CodeSample n₂ m₂),
      codeJointPMF P_G ε hε0 hε1 (n₁ + n₂) (fun j ↦ m₁ j + m₂ j) (catSample (ω₁, ω₂)) =
        codeJointPMF P_G ε hε0 hε1 n₁ m₁ ω₁ * codeJointPMF P_G ε hε0 hε1 n₂ m₂ ω₂ := fun ω₁ ω₂ ↦ by
    let pW (l : Fin 2 → ℕ) := PMF.pi fun j : Fin 2 ↦ PMF.uniformFintype (Fin (l j) → ZMod 2)
    let pE (l : Fin 2 → ℕ) := PMF.pi fun j : Fin 2 ↦ PMF.pi fun _ : Fin (l j) ↦
      bernoulliBitPMF (ε (otherUser j)) (hε0 (otherUser j)) (hε1 (otherUser j))
    rw [codeJointPMF_apply', codeJointPMF_apply', codeJointPMF_apply']
    have hW : pW (fun j ↦ m₁ j + m₂ j) (catSample (ω₁, ω₂)).1 = pW m₁ ω₁.1 * pW m₂ ω₂.1 := by
      simp only [pW, PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ ennreal_inv_two_pow_add (m₁ j) (m₂ j)
    have hE : pE (fun j ↦ m₁ j + m₂ j) (catSample (ω₁, ω₂)).2.1 = pE m₁ ω₁.2.1 * pE m₂ ω₂.2.1 := by
      simp only [pE, PMF.pi_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change (∏ k : Fin (m₁ j + m₂ j),
        bernoulliBitPMF (ε (otherUser j)) _ _ (Fin.addCases (ω₁.2.1 j) (ω₂.2.1 j) k)) = _
      rw [Fin.prod_univ_add]; simp
    have hG : (PMF.pi fun _ : Fin (n₁ + n₂) ↦ P_G) (catSample (ω₁, ω₂)).2.2 =
        (PMF.pi fun _ : Fin n₁ ↦ P_G) ω₁.2.2 * (PMF.pi fun _ : Fin n₂ ↦ P_G) ω₂.2.2 := by
      simp only [PMF.pi_apply]
      change (∏ t : Fin (n₁ + n₂), P_G (Fin.addCases ω₁.2.2 ω₂.2.2 t)) = _
      rw [Fin.prod_univ_add]; simp
    change pW (fun j ↦ m₁ j + m₂ j) (catSample (ω₁, ω₂)).1 *
      pE (fun j ↦ m₁ j + m₂ j) (catSample (ω₁, ω₂)).2.1 * _ =
      pW m₁ ω₁.1 * pE m₁ ω₁.2.1 * _ * (pW m₂ ω₂.1 * pE m₂ ω₂.2.1 * _)
    rw [hW, hE, hG]; ring
  have hdec : ∀ (ω₁ : CodeSample n₁ m₁) (ω₂ : CodeSample n₂ m₂),
      (concatCode code₁ code₂).decodedMsg (catSample (ω₁, ω₂)) i =
        Fin.addCases (code₁.decodedMsg ω₁ i) (code₂.decodedMsg ω₂ i) := fun ω₁ ω₂ ↦ by
    have htx1 : ∀ (j : Fin 2) (t : Fin n₁),
        (concatCode code₁ code₂).txSignal (catSample (ω₁, ω₂)) j (Fin.castAdd n₂ t) =
          code₁.txSignal ω₁ j t := fun j t ↦ by
      rw [DelayedCSITBlockCode.txSignal_def, DelayedCSITBlockCode.txSignal_def]
      dsimp only [concatCode, catSample, Equiv.coe_fn_mk]; rw [Fin.addCases_left]
      congr 1; · funext _; simp
      · funext _; simp
      · funext s; rw [causalPrefix_def, causalPrefix_def]
        exact Fin.addCases_left (m := n₁) (n := n₂) (motive := fun _ ↦ ChannelState)
          (left := ω₁.2.2) (right := ω₂.2.2) ⟨s.val, s.isLt.trans t.isLt⟩
    have htx2 : ∀ (j : Fin 2) (t : Fin n₂),
        (concatCode code₁ code₂).txSignal (catSample (ω₁, ω₂)) j (Fin.natAdd n₁ t) =
          code₂.txSignal ω₂ j t := fun j t ↦ by
      rw [DelayedCSITBlockCode.txSignal_def, DelayedCSITBlockCode.txSignal_def]
      dsimp only [concatCode, catSample, Equiv.coe_fn_mk]; rw [Fin.addCases_right]
      congr 1; · funext _; simp
      · funext _; simp
      · funext s; rw [causalPrefix_def, causalPrefix_def]
        exact Fin.addCases_right (m := n₁) (n := n₂) (motive := fun _ ↦ ChannelState)
          (left := ω₁.2.2) (right := ω₂.2.2) ⟨s.val, s.isLt.trans t.isLt⟩
    have htraj1 : (fun t ↦ (concatCode code₁ code₂).rxTrajectory (catSample (ω₁, ω₂)) i
        (Fin.castAdd n₂ t)) = code₁.rxTrajectory ω₁ i := funext fun t ↦ by
      rw [DelayedCSITBlockCode.rxTrajectory_def, DelayedCSITBlockCode.rxTrajectory_def]; dsimp only
      rw [DelayedCSITBlockCode.rxSignal_def, DelayedCSITBlockCode.rxSignal_def]
      dsimp only [catSample, Equiv.coe_fn_mk]; rw [Fin.addCases_left]
      congr 1; funext j; exact htx1 j t
    have htraj2 : (fun t ↦ (concatCode code₁ code₂).rxTrajectory (catSample (ω₁, ω₂)) i
        (Fin.natAdd n₁ t)) = code₂.rxTrajectory ω₂ i := funext fun t ↦ by
      rw [DelayedCSITBlockCode.rxTrajectory_def, DelayedCSITBlockCode.rxTrajectory_def]; dsimp only
      rw [DelayedCSITBlockCode.rxSignal_def, DelayedCSITBlockCode.rxSignal_def]
      dsimp only [catSample, Equiv.coe_fn_mk]; rw [Fin.addCases_right]
      congr 1; funext j; exact htx2 j t
    have hcache : cacheSideInfo (catSample (ω₁, ω₂)) (otherUser i) =
        Fin.addCases (cacheSideInfo ω₁ (otherUser i)) (cacheSideInfo ω₂ (otherUser i)) := by
      rw [cacheSideInfo_def, cacheSideInfo_def, cacheSideInfo_def]
      exact cacheOutput_addCases _ _ _ _
    rw [DelayedCSITBlockCode.decodedMsg_def, DelayedCSITBlockCode.decodedMsg_def,
      DelayedCSITBlockCode.decodedMsg_def]
    have hdec_y : ∀ (y : Fin (n₁ + n₂) → ZMod 2),
        (fun t ↦ y (Fin.castAdd n₂ t)) = code₁.rxTrajectory ω₁ i →
        (fun t ↦ y (Fin.natAdd n₁ t)) = code₂.rxTrajectory ω₂ i →
        (concatCode code₁ code₂).decode i y (catSample (ω₁, ω₂)).2.2
          (cacheSideInfo (catSample (ω₁, ω₂)) (otherUser i)) ((catSample (ω₁, ω₂)).2.1 i) =
        Fin.addCases
          (code₁.decode i (code₁.rxTrajectory ω₁ i) ω₁.2.2
            (cacheSideInfo ω₁ (otherUser i)) (ω₁.2.1 i))
          (code₂.decode i (code₂.rxTrajectory ω₂ i) ω₂.2.2
            (cacheSideInfo ω₂ (otherUser i)) (ω₂.2.1 i)) := by
      intro y hy1 hy2; dsimp only [concatCode]; rw [hy1, hy2, hcache]
      simp only [catSample, Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right]
    exact hdec_y _ htraj1 htraj2
  let P₁ := codeJointPMF P_G ε hε0 hε1 n₁ m₁
  let P₂ := codeJointPMF P_G ε hε0 hε1 n₂ m₂
  rw [DelayedCSITBlockCode.decodingErrorProb_def, DelayedCSITBlockCode.decodingErrorProb_def,
    DelayedCSITBlockCode.decodingErrorProb_def, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← catSample.sum_comp, Fintype.sum_prod_type]
  have h1 : (∑ ω₁, if code₁.decodedMsg ω₁ i ≠ ω₁.1 i then (P₁ ω₁).toReal else 0) =
      ∑ ω₁, ∑ ω₂, if code₁.decodedMsg ω₁ i ≠ ω₁.1 i then (P₁ ω₁).toReal * (P₂ ω₂).toReal else 0 :=
    Finset.sum_congr rfl fun ω₁ _ ↦ by
      split_ifs <;> simp [← Finset.mul_sum, P₂.sum_toReal_eq_one]
  have h2 : (∑ ω₂, if code₂.decodedMsg ω₂ i ≠ ω₂.1 i then (P₂ ω₂).toReal else 0) =
      ∑ ω₁, ∑ ω₂, if code₂.decodedMsg ω₂ i ≠ ω₂.1 i then
        (P₁ ω₁).toReal * (P₂ ω₂).toReal else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω₂ _ ↦ by
      split_ifs <;> simp [← Finset.sum_mul, P₁.sum_toReal_eq_one]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω₁ _ ↦ by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun ω₂ _ ↦ ?_
    rw [hdec ω₁ ω₂, hpmf ω₁ ω₂, ENNReal.toReal_mul]
    have hnn : 0 ≤ (P₁ ω₁).toReal * (P₂ ω₂).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    split_ifs with hboth h1' h2' h2' <;> try linarith
    exact absurd (by rw [not_not.1 h1', not_not.1 h2']; rfl) hboth

/-- Time-sharing convexity of `achievableRateSet`. -/
theorem convex_achievableRateSet (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    Convex ℝ (achievableRateSet P_G ε hε0 hε1) := by
  intro R hR R' hR' a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hR'
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hR
  rw [mem_achievableRateSet_iff, isAchievableRatePair_def] at hR hR' ⊢
  rcases hR with ⟨m₁, code₁, hR1₁, hR1₂, herr₁⟩; rcases hR' with ⟨m₂, code₂, hR2₁, hR2₂, herr₂⟩
  let n₁ (n : ℕ) := ⌊a * (n : ℝ)⌋₊
  let n₂ (n : ℕ) := n - n₁ n
  have hn_le : ∀ n, n₁ n ≤ n := fun n ↦ Nat.floor_le_of_le (by nlinarith)
  let m (n : ℕ) (i : Fin 2) := m₁ (n₁ n) i + m₂ (n₂ n) i
  let code (n : ℕ) : DelayedCSITBlockCode n (m n) :=
    castBlockCode (Nat.add_sub_of_le (hn_le n)) (concatCode (code₁ (n₁ n)) (code₂ (n₂ n)))
  have hn1_ratio := tendsto_nat_floor_mul_div a ha
  have hn2_ratio : Filter.Tendsto (fun n : ℕ ↦ (n₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds b) := by
    refine Filter.Tendsto.congr' ?_ (by simpa [show (1 : ℝ) - a = b by linarith] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hn1_ratio)
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Nat.cast_sub (hn_le n), sub_div, div_self (Nat.cast_pos.2 hn).ne']
  have hn1_top : Filter.Tendsto n₁ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun K ↦ ⟨⌈(K : ℝ) / a⌉₊, fun n hn ↦ Nat.le_floor <| by
      have h1 : (K : ℝ) / a ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      rwa [div_le_iff₀ ha_pos, mul_comm] at h1⟩
  have hn2_top : Filter.Tendsto n₂ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun K ↦ ⟨⌈((K : ℝ) + 1) / b⌉₊, fun n hn ↦ by
      have h1 : ((K : ℝ) + 1) / b ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      rw [div_le_iff₀ hb_pos] at h1
      have h2 : (n₁ n : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
      exact_mod_cast (by rw [Nat.cast_sub (hn_le n)]; nlinarith : (K : ℝ) ≤ (n₂ n : ℝ))⟩
  have hrate : ∀ (i : Fin 2) (r₁ r₂ : ℝ),
      Filter.Tendsto (fun k : ℕ ↦ (m₁ k i : ℝ) / (k : ℝ)) Filter.atTop (nhds r₁) →
      Filter.Tendsto (fun k : ℕ ↦ (m₂ k i : ℝ) / (k : ℝ)) Filter.atTop (nhds r₂) →
      Filter.Tendsto (fun n : ℕ ↦ (m n i : ℝ) / (n : ℝ)) Filter.atTop (nhds (a * r₁ + b * r₂)) := by
    intro i r₁ r₂ hr₁ hr₂
    refine Filter.Tendsto.congr' ?_ (by simpa [mul_comm] using
      ((hr₁.comp hn1_top).mul hn1_ratio).add ((hr₂.comp hn2_top).mul hn2_ratio))
    filter_upwards [hn1_top.eventually (Filter.eventually_gt_atTop 0),
      hn2_top.eventually (Filter.eventually_gt_atTop 0)] with n h1 h2
    have h1' : (n₁ n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).2 h1).ne'
    have h2' : (n₂ n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).2 h2).ne'
    simp only [m, Nat.cast_add, add_div]
    change (n₁ n : ℝ) / (n : ℝ) * ((m₁ (n₁ n) i : ℝ) / (n₁ n : ℝ)) +
      (n₂ n : ℝ) / (n : ℝ) * ((m₂ (n₂ n) i : ℝ) / (n₂ n : ℝ)) = _
    rw [div_mul_div_comm, mul_comm (n : ℝ), mul_div_mul_left _ _ h1',
      div_mul_div_comm, mul_comm (n : ℝ), mul_div_mul_left _ _ h2']
  refine ⟨m, code, by simpa [Prod.smul_fst, smul_eq_mul] using hrate 0 R.1 R'.1 hR1₁ hR2₁,
    by simpa [Prod.smul_snd, smul_eq_mul] using hrate 1 R.2 R'.2 hR1₂ hR2₂, fun i ↦ ?_⟩
  refine squeeze_zero (fun n ↦ (code n).decodingErrorProb_nonneg P_G ε hε0 hε1 i) (fun n ↦ ?_)
    (by simpa using ((herr₁ i).comp hn1_top).add ((herr₂ i).comp hn2_top))
  dsimp only [code]; rw [decodingErrorProb_castBlockCode]
  exact decodingErrorProb_concatCode_le P_G ε hε0 hε1 (code₁ (n₁ n)) (code₂ (n₂ n)) i

/-- The operational capacity region is convex. -/
theorem convex_capacityRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) : Convex ℝ (capacityRegion P_G ε hε0 hε1) := by
  rw [capacityRegion_def]; exact (convex_achievableRateSet P_G ε hε0 hε1).closure

/-! #### Idle-slot padding and monotone-subsequence achievability -/

/-- Padding a delayed-CSIT block code with $k$ idle channel uses transmitting $0$ that are ignored
by both decoders. -/
def padSlotsCode {n : ℕ} {m : Fin 2 → ℕ} (code : DelayedCSITBlockCode n m) (k : ℕ) :
    DelayedCSITBlockCode (n + k) m where
  encode i t w e :=
    Fin.addCases (motive := fun t : Fin (n + k) ↦ (Fin t.val → ChannelState) → ZMod 2)
      (fun t₁ hist ↦ code.encode i t₁ w e hist) (fun _ _ ↦ 0) t
  decode i y G cache e :=
    code.decode i (fun t ↦ y (Fin.castAdd k t)) (fun t ↦ G (Fin.castAdd k t)) cache e

/-- Appending $k$ idle channel uses leaves both per-user decoding error probabilities unchanged. -/
theorem decodingErrorProb_padSlotsCode_eq {n : ℕ} {m : Fin 2 → ℕ}
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (k : ℕ) (i : Fin 2) :
    (padSlotsCode code k).decodingErrorProb P_G ε hε0 hε1 i =
      code.decodingErrorProb P_G ε hε0 hε1 i := by
  classical
  let padSample : CodeSample n m × (Fin k → ChannelState) ≃ CodeSample (n + k) m :=
    { toFun := fun ⟨ω, G'⟩ ↦ (ω.1, ω.2.1, Fin.addCases ω.2.2 G')
      invFun := fun ω ↦ ((ω.1, ω.2.1, fun t ↦ ω.2.2 (Fin.castAdd k t)),
        fun t ↦ ω.2.2 (Fin.natAdd n t))
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _, _⟩ ↦
        Prod.ext rfl (Prod.ext rfl (funext fun t ↦ Fin.addCases (by simp) (by simp) t)) }
  have hpmf : ∀ (ω : CodeSample n m) (G' : Fin k → ChannelState),
      codeJointPMF P_G ε hε0 hε1 (n + k) m (padSample (ω, G')) =
        codeJointPMF P_G ε hε0 hε1 n m ω * (PMF.pi fun _ : Fin k ↦ P_G) G' := fun ω G' ↦ by
    rw [codeJointPMF_apply', codeJointPMF_apply']
    have hG : (PMF.pi fun _ : Fin (n + k) ↦ P_G) (padSample (ω, G')).2.2 =
        (PMF.pi fun _ : Fin n ↦ P_G) ω.2.2 * (PMF.pi fun _ : Fin k ↦ P_G) G' := by
      simp only [PMF.pi_apply]
      change (∏ t : Fin (n + k), P_G (Fin.addCases ω.2.2 G' t)) = _; rw [Fin.prod_univ_add]; simp
    dsimp only [padSample, Equiv.coe_fn_mk] at hG ⊢; rw [hG]; ring
  have hdec : ∀ (ω : CodeSample n m) (G' : Fin k → ChannelState),
      (padSlotsCode code k).decodedMsg (padSample (ω, G')) i = code.decodedMsg ω i := fun ω G' ↦ by
    have htx : ∀ (j : Fin 2) (t : Fin n),
        (padSlotsCode code k).txSignal (padSample (ω, G')) j (Fin.castAdd k t) =
          code.txSignal ω j t := fun j t ↦ by
      rw [DelayedCSITBlockCode.txSignal_def, DelayedCSITBlockCode.txSignal_def]
      dsimp only [padSlotsCode, padSample, Equiv.coe_fn_mk]; rw [Fin.addCases_left]
      congr 1; funext s; rw [causalPrefix_def, causalPrefix_def]
      exact Fin.addCases_left (m := n) (n := k) (motive := fun _ ↦ ChannelState)
        (left := ω.2.2) (right := G') ⟨s.val, s.isLt.trans t.isLt⟩
    have htraj : (fun t ↦ (padSlotsCode code k).rxTrajectory (padSample (ω, G')) i
        (Fin.castAdd k t)) = code.rxTrajectory ω i := funext fun t ↦ by
      rw [DelayedCSITBlockCode.rxTrajectory_def, DelayedCSITBlockCode.rxTrajectory_def]; dsimp only
      rw [DelayedCSITBlockCode.rxSignal_def, DelayedCSITBlockCode.rxSignal_def]
      dsimp only [padSample, Equiv.coe_fn_mk]; rw [Fin.addCases_left]
      congr 1; funext j; exact htx j t
    rw [DelayedCSITBlockCode.decodedMsg_def, DelayedCSITBlockCode.decodedMsg_def]
    change code.decode i
        (fun t ↦ (padSlotsCode code k).rxTrajectory (padSample (ω, G')) i (Fin.castAdd k t))
        (fun t ↦ (padSample (ω, G')).2.2 (Fin.castAdd k t))
        (cacheSideInfo (padSample (ω, G')) (otherUser i)) ((padSample (ω, G')).2.1 i) = _
    rw [htraj]
    have hG1 : (fun t ↦ (padSample (ω, G')).2.2 (Fin.castAdd k t)) = ω.2.2 :=
      funext fun _ ↦ by simp [padSample]
    have hcache : cacheSideInfo (padSample (ω, G')) (otherUser i) =
        cacheSideInfo ω (otherUser i) := by rw [cacheSideInfo_def, cacheSideInfo_def]; rfl
    rw [hG1, hcache]; rfl
  rw [DelayedCSITBlockCode.decodingErrorProb_def, DelayedCSITBlockCode.decodingErrorProb_def,
    Finset.sum_filter, Finset.sum_filter, ← padSample.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hterm : ∀ G' : Fin k → ChannelState,
      (if (padSlotsCode code k).decodedMsg (padSample (ω, G')) i ≠ (padSample (ω, G')).1 i then
          (codeJointPMF P_G ε hε0 hε1 (n + k) m (padSample (ω, G'))).toReal else 0) =
        (if code.decodedMsg ω i ≠ ω.1 i then (codeJointPMF P_G ε hε0 hε1 n m ω).toReal else 0) *
          ((PMF.pi fun _ : Fin k ↦ P_G) G').toReal := fun G' ↦ by
    rw [hdec ω G', hpmf ω G', ENNReal.toReal_mul]
    change (if code.decodedMsg ω i ≠ ω.1 i then _ else 0) = _; split_ifs <;> simp
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi fun _ : Fin k ↦ P_G).sum_toReal_eq_one, mul_one]

/-- Extending a sequence of delayed-CSIT block codes along a monotone blocklength subsequence
$N_k \to \infty$ with $N_{k+1} / N_k \to 1$ to all blocklengths $n \in \mathbb{N}$ via idle-slot
padding. -/
theorem isAchievableRatePair_of_subseq (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    {R₁ R₂ : ℝ} (N : ℕ → ℕ) (M : ℕ → Fin 2 → ℕ)
    (codes : ∀ k : ℕ, DelayedCSITBlockCode (N k) (M k))
    (hN_top : Filter.Tendsto N Filter.atTop Filter.atTop) (hN_mono : ∀ k, N k ≤ N (k + 1))
    (hN_ratio : Filter.Tendsto (fun k : ℕ ↦ (N (k + 1) : ℝ) / (N k : ℝ)) Filter.atTop (nhds 1))
    (hM0 : Filter.Tendsto (fun k : ℕ ↦ (M k 0 : ℝ) / (N k : ℝ)) Filter.atTop (nhds R₁))
    (hM1 : Filter.Tendsto (fun k : ℕ ↦ (M k 1 : ℝ) / (N k : ℝ)) Filter.atTop (nhds R₂))
    (herr : ∀ i : Fin 2,
      Filter.Tendsto (fun k : ℕ ↦ (codes k).decodingErrorProb P_G ε hε0 hε1 i)
        Filter.atTop (nhds 0)) : IsAchievableRatePair P_G ε hε0 hε1 R₁ R₂ := by
  classical
  have hN_mono_le : Monotone N := monotone_nat_of_le_succ hN_mono
  have hex : ∀ n : ℕ, ∃ k : ℕ, n < N k := fun n ↦
    let ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.1 hN_top (n + 1); ⟨k, Nat.lt_of_succ_le (hk k le_rfl)⟩
  let idx (n : ℕ) := Nat.find (hex n) - 1
  have hidx_bounds : ∀ n : ℕ, N 0 ≤ n → N (idx n) ≤ n ∧ n < N (idx n + 1) := fun n hn ↦ by
    have hlt : n < N (Nat.find (hex n)) := Nat.find_spec (hex n)
    have hpos : 0 < Nat.find (hex n) := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hlt; exact absurd hlt (Nat.not_lt.2 hn)
    exact ⟨Nat.le_of_not_lt (Nat.find_min (hex n) (m := idx n) (Nat.sub_lt hpos zero_lt_one)),
      by rwa [Nat.sub_add_cancel hpos]⟩
  have hidx_top : Filter.Tendsto idx Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun K ↦ ⟨max (N 0) (N (K + 1)), fun n hn ↦ by
      have hlt2 : N (K + 1) < N (idx n + 1) :=
        lt_of_le_of_lt ((le_max_right _ _).trans hn) (hidx_bounds n ((le_max_left _ _).trans hn)).2
      by_contra hnot; push Not at hnot
      exact absurd hlt2 (not_lt.2 (hN_mono_le (Nat.succ_le_succ hnot.le)))⟩
  let m (n : ℕ) : Fin 2 → ℕ := if N 0 ≤ n then M (idx n) else fun _ ↦ 0
  let code (n : ℕ) : DelayedCSITBlockCode n (m n) :=
    if h : N 0 ≤ n then
      cast (by simp [m, h]) (castBlockCode (Nat.add_sub_of_le (hidx_bounds n h).1)
        (padSlotsCode (codes (idx n)) (n - N (idx n))))
    else cast (by simp [m, h]) (zeroRateBlockCode n)
  have hcode_err : ∀ n : ℕ, N 0 ≤ n → ∀ i : Fin 2,
      (code n).decodingErrorProb P_G ε hε0 hε1 i =
        (codes (idx n)).decodingErrorProb P_G ε hε0 hε1 i := fun n hn i ↦ by
    have hcast : ∀ {m₁ m₂ : Fin 2 → ℕ} (hm : m₁ = m₂) (c : DelayedCSITBlockCode n m₁),
        (cast (by rw [hm]) c : DelayedCSITBlockCode n m₂).decodingErrorProb P_G ε hε0 hε1 i =
          c.decodingErrorProb P_G ε hε0 hε1 i := fun hm _ ↦ by subst hm; rfl
    dsimp only [code]
    rw [dite_eq_left hn, hcast (show M (idx n) = m n by simp [m, hn]),
      decodingErrorProb_castBlockCode, decodingErrorProb_padSlotsCode_eq]
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (N (idx n) : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (N k : ℝ) / (N (k + 1) : ℝ)) Filter.atTop (nhds 1) := by
      simpa [inv_div] using hN_ratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hinv.comp hidx_top) tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max (N 0) 1)] with n hn
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.2 ((le_max_right _ _).trans hn))
        (Nat.cast_le.2 (hidx_bounds n ((le_max_left _ _).trans hn)).2.le)
    · filter_upwards [Filter.eventually_ge_atTop (max (N 0) 1)] with n hn
      rw [div_le_one (Nat.cast_pos.2 ((le_max_right _ _).trans hn))]
      exact Nat.cast_le.2 (hidx_bounds n ((le_max_left _ _).trans hn)).1
  have hrate : ∀ (i : Fin 2) (r : ℝ),
      Filter.Tendsto (fun k : ℕ ↦ (M k i : ℝ) / (N k : ℝ)) Filter.atTop (nhds r) →
      Filter.Tendsto (fun n : ℕ ↦ (m n i : ℝ) / (n : ℝ)) Filter.atTop (nhds r) := fun i r hr ↦ by
    refine Filter.Tendsto.congr' ?_ (by simpa [mul_one] using (hr.comp hidx_top).mul hratio)
    filter_upwards [Filter.eventually_ge_atTop (N 0),
      hidx_top.eventually (hN_top.eventually (Filter.eventually_gt_atTop 0))] with n hn hNpos
    have hN' : (N (idx n) : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).2 hNpos).ne'
    simp only [m, hn, ↓reduceIte]
    rw [div_mul_div_comm, mul_comm (N (idx n) : ℝ) (n : ℝ), mul_div_mul_right _ _ hN']
  rw [isAchievableRatePair_def]
  refine ⟨m, code, hrate 0 R₁ hM0, hrate 1 R₂ hM1, fun i ↦ Filter.Tendsto.congr' ?_
    ((herr i).comp hidx_top)⟩
  filter_upwards [Filter.eventually_ge_atTop (N 0)] with n hn; exact (hcode_err n hn i).symm

end OperationalStructure

end Papers.arxiv_2104_13556

end
