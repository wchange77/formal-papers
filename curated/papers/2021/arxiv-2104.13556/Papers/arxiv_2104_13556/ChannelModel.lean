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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation: Two-User Erasure Interference Channel with Delayed CSIT and Random Cache

Formalizes Section II of Alireza Vahid, *Topological Content Delivery with Feedback and Random
Receiver Cache* (`arXiv:2104.13556v1`):
- Two-user index involution `otherUser` ($\bar{i} = 3 - i$ on $\{1, 2\}$, represented on `Fin 2` as
  $1 - i$).
- Binary channel state quadruples $G[t] = (G_{11}[t], G_{12}[t], G_{21}[t], G_{22}[t]) \in
  \mathbb{F}_2^{2 \times 2}$ and erasure probabilities $\delta_{ij}, \delta_{\mathsf{Rx}_i},
  \delta_{\mathsf{Tx}_j}$ for an arbitrary single-letter channel state distribution
  $P_G : \mathrm{PMF}\,\mathrm{ChannelState}$, together with the independent-link product law
  `indepChannelPMF` and its factorizations $\delta_{\mathsf{Rx}_i} = \delta_{i1}\delta_{i2}$ and
  $\delta_{\mathsf{Tx}_j} = \delta_{1j}\delta_{2j}$.
- Binary field ($\mathbb{F}_2 \cong \mathrm{ZMod}\,2$) input-output signal relation
  $Y_i[t] = G_{ii}[t] X_i[t] \oplus G_{i\bar{i}}[t] X_{\bar{i}}[t]$ and its $n$-letter block
  extension.
- Base-$2$ discrete Shannon entropy and conditional entropy on `PMF` backed by
  `InformationTheory.pmfEntropyBase 2`, together with the i.i.d. Bernoulli$(1 - \epsilon_i)$
  erasure side-channel representation of Remark 2 (`cacheOutput`, `erasureSideChannelOutput`,
  `singleBitSideChannelPMF`, `bernoulliSideChannelPMF`).
- Faithful delayed-CSIT block codes `DelayedCSITBlockCode n m` on uniform binary message vectors
  $W_i \in \mathbb{F}_2^{m_i}$ and i.i.d. Bernoulli$(1 - \epsilon_{\bar{i}})$ receiver cache masks
  $E_{\bar{i}} \in \mathbb{F}_2^{m_i}$, average decoding error probabilities $\lambda_{i,n}$,
  sequentially achievable rate pairs `IsAchievableRatePair` ($\lambda_{i,n} \to 0$ as
  $n \to \infty$), and the operational capacity region `capacityRegion` ($\mathcal{C}$).

## Main declarations

- `Papers.arxiv_2104_13556.otherUser`, `Papers.arxiv_2104_13556.ChannelState`,
  `Papers.arxiv_2104_13556.linkErasureProb`, `Papers.arxiv_2104_13556.rxErasureProb`,
  `Papers.arxiv_2104_13556.txErasureProb`, `Papers.arxiv_2104_13556.bernoulliBitPMF`,
  `Papers.arxiv_2104_13556.indepChannelPMF`.
- `Papers.arxiv_2104_13556.receivedSignal`, `Papers.arxiv_2104_13556.receivedTrajectory`.
- `Papers.arxiv_2104_13556.pmfEntropy2`, `Papers.arxiv_2104_13556.rvEntropy2`,
  `Papers.arxiv_2104_13556.rvCondEntropy2`, `Papers.arxiv_2104_13556.rvCondMutualInfo2`.
- `Papers.arxiv_2104_13556.cacheOutput`, `Papers.arxiv_2104_13556.erasureSideChannelOutput`,
  `Papers.arxiv_2104_13556.singleBitSideChannelPMF`,
  `Papers.arxiv_2104_13556.bernoulliSideChannelPMF`.
- `Papers.arxiv_2104_13556.DelayedCSITBlockCode`,
  `Papers.arxiv_2104_13556.CodeSample`,
  `Papers.arxiv_2104_13556.codeJointPMF`,
  `Papers.arxiv_2104_13556.DelayedCSITBlockCode.decodingErrorProb`,
  `Papers.arxiv_2104_13556.IsAchievableRatePair`,
  `Papers.arxiv_2104_13556.capacityRegion`.

## Source correspondence

In `main.tex` (``):
- `` and Eq. (2) (lines 135–143): `linkErasureProb`, `rxErasureProb`,
  `txErasureProb`, `indepChannelPMF`, `linkErasureProb_indepChannelPMF`,
  `rxErasureProb_indepChannelPMF`, `txErasureProb_indepChannelPMF`.
- ``, Remark 1, ``, and Eq. (6) (lines 145–171):
  `otherUser`, `ChannelState`, `receivedSignal`, `receivedSignal_zero_of_rx_erased`,
  `receivedSignal_eq_self_of_direct_only`, `receivedTrajectory`.
- `` and `` (lines 183–198):
  `cacheOutput`, `erasureSideChannelOutput`, `singleBitSideChannelPMF`,
  `bernoulliSideChannelPMF`, `rvCondEntropy2_singleBitSideChannel_output_given_mask`,
  `rvCondEntropy2_singleBitSideChannel_message_given_output`.
- ``, ``, and lines 202–223:
  `DelayedCSITBlockCode`, `codeJointPMF`, `DelayedCSITBlockCode.txSignal`,
  `DelayedCSITBlockCode.rxSignal`, `DelayedCSITBlockCode.decodingErrorProb`,
  `IsAchievableRatePair`, `achievableRateSet`, `capacityRegion`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2104_13556

/-! ### Two-user indexing and involution -/

section UserIndex

/-- Complementary user index $\bar{i} = 3 - i$ on $\{1, 2\}$, represented on `Fin 2` by
$i \mapsto 1 - i$ (`0 ↦ 1` and `1 ↦ 0`). -/
def otherUser (i : Fin 2) : Fin 2 := 1 - i

/-- Definitional unfolding of `otherUser`. -/
lemma otherUser_def (i : Fin 2) : otherUser i = 1 - i := by rfl

@[simp, grind =] lemma otherUser_zero : otherUser 0 = 1 := by rfl

@[simp, grind =] lemma otherUser_one : otherUser 1 = 0 := by rfl

@[simp, grind =] theorem otherUser_otherUser (i : Fin 2) : otherUser (otherUser i) = i := by
  fin_cases i <;> rfl

theorem otherUser_ne_self (i : Fin 2) : otherUser i ≠ i := by
  fin_cases i <;> decide

theorem otherUser_involutive : Function.Involutive otherUser := otherUser_otherUser

theorem otherUser_bijective : Function.Bijective otherUser := otherUser_involutive.bijective

/-- Equivalence of `Fin 2` given by swapping the two users via `otherUser`. -/
def otherUserEquiv : Fin 2 ≃ Fin 2 where
  toFun := otherUser
  invFun := otherUser
  left_inv := otherUser_otherUser
  right_inv := otherUser_otherUser

@[simp, grind =] lemma otherUserEquiv_apply (i : Fin 2) : otherUserEquiv i = otherUser i := by rfl

@[simp, grind =] lemma otherUserEquiv_symm : otherUserEquiv.symm = otherUserEquiv := by rfl

end UserIndex

/-! ### Channel state space and erasure probabilities -/

section ChannelParameters

/-- Single-slot channel state $G[t] = (G_{11}[t], G_{12}[t], G_{21}[t], G_{22}[t])$, represented as
a matrix `Fin 2 → Fin 2 → ZMod 2` where `g i j` is the binary channel gain $G_{ij}$ from
transmitter $j$ to receiver $i$. -/
abbrev ChannelState : Type := Fin 2 → Fin 2 → ZMod 2

/-- Link erasure probability $\delta_{ij} = \Pr(G_{ij}[t] = 0)$ under a single-letter channel state
distribution `P_G : PMF ChannelState`. -/
def linkErasureProb (P_G : PMF ChannelState) (i j : Fin 2) : ℝ :=
  ∑ g : ChannelState with g i j = 0, (P_G g).toReal

/-- Definitional unfolding of `linkErasureProb`. -/
lemma linkErasureProb_def (P_G : PMF ChannelState) (i j : Fin 2) :
    linkErasureProb P_G i j = ∑ g : ChannelState with g i j = 0, (P_G g).toReal := by rfl

/-- Receiver-side joint erasure probability $\delta_{\mathsf{Rx}_i} =
\Pr(G_{i1}[t] = 0, G_{i2}[t] = 0)$ at receiver $i$. -/
def rxErasureProb (P_G : PMF ChannelState) (i : Fin 2) : ℝ :=
  ∑ g : ChannelState with g i 0 = 0 ∧ g i 1 = 0, (P_G g).toReal

/-- Definitional unfolding of `rxErasureProb`. -/
lemma rxErasureProb_def (P_G : PMF ChannelState) (i : Fin 2) :
    rxErasureProb P_G i = ∑ g : ChannelState with g i 0 = 0 ∧ g i 1 = 0, (P_G g).toReal := by rfl

/-- Transmitter-side joint erasure probability $\delta_{\mathsf{Tx}_j} =
\Pr(G_{1j}[t] = 0, G_{2j}[t] = 0)$ at transmitter $j$. -/
def txErasureProb (P_G : PMF ChannelState) (j : Fin 2) : ℝ :=
  ∑ g : ChannelState with g 0 j = 0 ∧ g 1 j = 0, (P_G g).toReal

/-- Definitional unfolding of `txErasureProb`. -/
lemma txErasureProb_def (P_G : PMF ChannelState) (j : Fin 2) :
    txErasureProb P_G j = ∑ g : ChannelState with g 0 j = 0 ∧ g 1 j = 0, (P_G g).toReal := by rfl

private lemma sum_filter_toReal_add_compl {α : Type*} [Fintype α] (p : PMF α)
    (P : α → Prop) [DecidablePred P] :
    (∑ a : α with P a, (p a).toReal) + (∑ a : α with ¬ P a, (p a).toReal) = 1 := by
  rw [Finset.sum_filter_add_sum_filter_not, p.sum_toReal_eq_one]

private lemma sum_filter_toReal_nonneg {α : Type*} [Fintype α] (p : PMF α)
    (P : α → Prop) [DecidablePred P] :
    0 ≤ ∑ a : α with P a, (p a).toReal :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma sum_filter_toReal_le_one {α : Type*} [Fintype α] (p : PMF α)
    (P : α → Prop) [DecidablePred P] :
    (∑ a : α with P a, (p a).toReal) ≤ 1 := by
  linarith [sum_filter_toReal_add_compl p P, sum_filter_toReal_nonneg p (fun a ↦ ¬ P a)]

private lemma sum_filter_toReal_mono {α : Type*} [Fintype α] (p : PMF α)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a → Q a) :
    (∑ a : α with P a, (p a).toReal) ≤ ∑ a : α with Q a, (p a).toReal :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ a, hPQ a (Finset.mem_filter.1 ha).2⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- Every link erasure probability $\delta_{ij}$ is nonnegative. -/
theorem linkErasureProb_nonneg (P_G : PMF ChannelState) (i j : Fin 2) :
    0 ≤ linkErasureProb P_G i j :=
  sum_filter_toReal_nonneg P_G _

/-- Every link erasure probability $\delta_{ij}$ is at most $1$. -/
theorem linkErasureProb_le_one (P_G : PMF ChannelState) (i j : Fin 2) :
    linkErasureProb P_G i j ≤ 1 :=
  sum_filter_toReal_le_one P_G _

/-- Every receiver joint erasure probability $\delta_{\mathsf{Rx}_i}$ is nonnegative. -/
theorem rxErasureProb_nonneg (P_G : PMF ChannelState) (i : Fin 2) :
    0 ≤ rxErasureProb P_G i :=
  sum_filter_toReal_nonneg P_G _

/-- Every receiver joint erasure probability $\delta_{\mathsf{Rx}_i}$ is at most $1$. -/
theorem rxErasureProb_le_one (P_G : PMF ChannelState) (i : Fin 2) :
    rxErasureProb P_G i ≤ 1 :=
  sum_filter_toReal_le_one P_G _

/-- Every transmitter joint erasure probability $\delta_{\mathsf{Tx}_j}$ is nonnegative. -/
theorem txErasureProb_nonneg (P_G : PMF ChannelState) (j : Fin 2) :
    0 ≤ txErasureProb P_G j :=
  sum_filter_toReal_nonneg P_G _

/-- Every transmitter joint erasure probability $\delta_{\mathsf{Tx}_j}$ is at most $1$. -/
theorem txErasureProb_le_one (P_G : PMF ChannelState) (j : Fin 2) :
    txErasureProb P_G j ≤ 1 :=
  sum_filter_toReal_le_one P_G _

/-- Receiver $i$'s joint erasure probability $\delta_{\mathsf{Rx}_i}$ is at most the individual
link erasure probability $\delta_{ij}$ for any transmitter $j$. -/
theorem rxErasureProb_le_linkErasureProb (P_G : PMF ChannelState) (i j : Fin 2) :
    rxErasureProb P_G i ≤ linkErasureProb P_G i j := by
  refine sum_filter_toReal_mono P_G fun g hg ↦ ?_
  fin_cases j <;> [exact hg.1; exact hg.2]

/-- Transmitter $j$'s joint erasure probability $\delta_{\mathsf{Tx}_j}$ is at most the individual
link erasure probability $\delta_{ij}$ to any receiver $i$. -/
theorem txErasureProb_le_linkErasureProb (P_G : PMF ChannelState) (i j : Fin 2) :
    txErasureProb P_G j ≤ linkErasureProb P_G i j := by
  refine sum_filter_toReal_mono P_G fun g hg ↦ ?_
  fin_cases i <;> [exact hg.1; exact hg.2]

/-- Complementary probability $1 - \delta_{ij} = \Pr(G_{ij}[t] \ne 0) = \Pr(G_{ij}[t] = 1)$. -/
theorem one_sub_linkErasureProb_eq (P_G : PMF ChannelState) (i j : Fin 2) :
    1 - linkErasureProb P_G i j = ∑ g : ChannelState with g i j ≠ 0, (P_G g).toReal := by
  have h := sum_filter_toReal_add_compl P_G (fun g : ChannelState ↦ g i j = 0)
  rw [← linkErasureProb_def] at h
  linarith

/-- Complementary probability $1 - \delta_{\mathsf{Rx}_i} =
\Pr(\neg (G_{i1}[t] = 0 \land G_{i2}[t] = 0))$. -/
theorem one_sub_rxErasureProb_eq (P_G : PMF ChannelState) (i : Fin 2) :
    1 - rxErasureProb P_G i =
      ∑ g : ChannelState with ¬ (g i 0 = 0 ∧ g i 1 = 0), (P_G g).toReal := by
  have h := sum_filter_toReal_add_compl P_G (fun g : ChannelState ↦ g i 0 = 0 ∧ g i 1 = 0)
  rw [← rxErasureProb_def] at h
  linarith

/-- Complementary probability $1 - \delta_{\mathsf{Tx}_j} =
\Pr(\neg (G_{1j}[t] = 0 \land G_{2j}[t] = 0))$. -/
theorem one_sub_txErasureProb_eq (P_G : PMF ChannelState) (j : Fin 2) :
    1 - txErasureProb P_G j =
      ∑ g : ChannelState with ¬ (g 0 j = 0 ∧ g 1 j = 0), (P_G g).toReal := by
  have h := sum_filter_toReal_add_compl P_G (fun g : ChannelState ↦ g 0 j = 0 ∧ g 1 j = 0)
  rw [← txErasureProb_def] at h
  linarith

theorem one_sub_linkErasureProb_nonneg (P_G : PMF ChannelState) (i j : Fin 2) :
    0 ≤ 1 - linkErasureProb P_G i j :=
  sub_nonneg.2 (linkErasureProb_le_one P_G i j)

theorem one_sub_rxErasureProb_nonneg (P_G : PMF ChannelState) (i : Fin 2) :
    0 ≤ 1 - rxErasureProb P_G i :=
  sub_nonneg.2 (rxErasureProb_le_one P_G i)

theorem one_sub_txErasureProb_nonneg (P_G : PMF ChannelState) (j : Fin 2) :
    0 ≤ 1 - txErasureProb P_G j :=
  sub_nonneg.2 (txErasureProb_le_one P_G j)

theorem one_sub_linkErasureProb_le_one_sub_txErasureProb (P_G : PMF ChannelState) (i j : Fin 2) :
    1 - linkErasureProb P_G i j ≤ 1 - txErasureProb P_G j :=
  sub_le_sub_left (txErasureProb_le_linkErasureProb P_G i j) 1

theorem one_sub_linkErasureProb_le_one_sub_rxErasureProb (P_G : PMF ChannelState) (i j : Fin 2) :
    1 - linkErasureProb P_G i j ≤ 1 - rxErasureProb P_G i :=
  sub_le_sub_left (rxErasureProb_le_linkErasureProb P_G i j) 1

/-! ### Independent-link Bernoulli channel distribution -/

/-- Bernoulli distribution on `ZMod 2` with erasure probability $\Pr(G = 0) = \delta \in [0, 1]$
and active probability $\Pr(G = 1) = 1 - \delta$. -/
def bernoulliBitPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun b : ZMod 2 ↦ if b = 0 then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ)) (by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0)]
    rw [← ENNReal.ofReal_add hδ0 (sub_nonneg.2 hδ1), add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `bernoulliBitPMF`. -/
lemma bernoulliBitPMF_def (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    bernoulliBitPMF δ hδ0 hδ1 =
      PMF.ofFintype (fun b : ZMod 2 ↦ if b = 0 then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ))
        (by
          rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
            Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
          simp only [↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0)]
          rw [← ENNReal.ofReal_add hδ0 (sub_nonneg.2 hδ1), add_sub_cancel,
            ENNReal.ofReal_one]) := by
  rfl

@[simp, grind =] lemma bernoulliBitPMF_apply_zero (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    bernoulliBitPMF δ hδ0 hδ1 0 = ENNReal.ofReal δ := by rfl

@[simp, grind =] lemma bernoulliBitPMF_apply_one (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    bernoulliBitPMF δ hδ0 hδ1 1 = ENNReal.ofReal (1 - δ) := by rfl

@[grind =] lemma toReal_bernoulliBitPMF_zero (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bernoulliBitPMF δ hδ0 hδ1 0).toReal = δ :=
  ENNReal.toReal_ofReal hδ0

@[grind =] lemma toReal_bernoulliBitPMF_one (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bernoulliBitPMF δ hδ0 hδ1 1).toReal = 1 - δ :=
  ENNReal.toReal_ofReal (sub_nonneg.2 hδ1)

/-- Channel state distribution with independent Bernoulli$(1 - \delta_{ij})$ link gains across all
four links $(i, j) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def indepChannelPMF (δ : Fin 2 → Fin 2 → ℝ) (hδ0 : ∀ i j, 0 ≤ δ i j)
    (hδ1 : ∀ i j, δ i j ≤ 1) : PMF ChannelState :=
  PMF.pi fun i : Fin 2 ↦ PMF.pi fun j : Fin 2 ↦ bernoulliBitPMF (δ i j) (hδ0 i j) (hδ1 i j)

/-- Definitional unfolding of `indepChannelPMF`. -/
lemma indepChannelPMF_def (δ : Fin 2 → Fin 2 → ℝ) (hδ0 : ∀ i j, 0 ≤ δ i j)
    (hδ1 : ∀ i j, δ i j ≤ 1) :
    indepChannelPMF δ hδ0 hδ1 =
      PMF.pi fun i : Fin 2 ↦
        PMF.pi fun j : Fin 2 ↦ bernoulliBitPMF (δ i j) (hδ0 i j) (hδ1 i j) := by
  rfl

/-- Marginalizing a product distribution `PMF.pi p` onto coordinate `i` recovers `p i`. -/
theorem map_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ j, PMF (α j)) (i : ι) :
    (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  ext a
  rw [PMF.map_apply]
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.1) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : α i) (g : ∀ j : {j // j ≠ i}, α j.1),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.1 = g j := by simp [eqv, j.2]
    simpa [esub] using congrArg (p j.1) hj
  have hrow : ∀ b : α i,
      (∑' g : ∀ j : {j // j ≠ i}, α j.1,
        if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) =
        if a = b then p i b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp [hab]
  simp_rw [hrow]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

private lemma sum_filter_toReal_eq_map_toReal {α β : Type*} [Fintype α] (p : PMF α)
    (f : α → β) (b : β) [DecidableEq β] :
    (∑ a : α with f a = b, (p a).toReal) = (p.map f b).toReal := by
  have heq : p.map f b = ∑ a : α with f a = b, p a := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
  rw [heq, ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a]

/-- Under `indepChannelPMF δ hδ0 hδ1`, the marginal link erasure probability $\delta_{ij}$ equals
$\delta(i, j)$. -/
@[simp, grind =] theorem linkErasureProb_indepChannelPMF (δ : Fin 2 → Fin 2 → ℝ)
    (hδ0 : ∀ i j, 0 ≤ δ i j) (hδ1 : ∀ i j, δ i j ≤ 1) (i j : Fin 2) :
    linkErasureProb (indepChannelPMF δ hδ0 hδ1) i j = δ i j := by
  rw [linkErasureProb_def, sum_filter_toReal_eq_map_toReal _ (fun g : ChannelState ↦ g i j) 0]
  have hmap : (indepChannelPMF δ hδ0 hδ1).map (fun g : ChannelState ↦ g i j) =
      bernoulliBitPMF (δ i j) (hδ0 i j) (hδ1 i j) := by
    rw [show (fun g : ChannelState ↦ g i j) = (fun r : Fin 2 → ZMod 2 ↦ r j) ∘
        (fun g : ChannelState ↦ g i) from rfl,
      ← PMF.map_comp, indepChannelPMF_def, map_eval_pi, map_eval_pi]
  rw [hmap, toReal_bernoulliBitPMF_zero]

/-- When channel gains are distributed independently across links, receiver $i$'s joint erasure
probability factors as $\delta_{\mathsf{Rx}_i} = \delta_{i1}\delta_{i2}$ (Eq. (2) of Section II). -/
@[simp, grind =] theorem rxErasureProb_indepChannelPMF (δ : Fin 2 → Fin 2 → ℝ)
    (hδ0 : ∀ i j, 0 ≤ δ i j) (hδ1 : ∀ i j, δ i j ≤ 1) (i : Fin 2) :
    rxErasureProb (indepChannelPMF δ hδ0 hδ1) i = δ i 0 * δ i 1 := by
  have hcond : ∀ g : ChannelState, (g i 0 = 0 ∧ g i 1 = 0) ↔ (g i 0, g i 1) = (0, 0) :=
    fun _ ↦ ⟨fun ⟨h0, h1⟩ ↦ Prod.ext h0 h1, fun h ↦ ⟨(Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩⟩
  simp_rw [rxErasureProb_def, hcond]
  rw [sum_filter_toReal_eq_map_toReal _ (fun g : ChannelState ↦ (g i 0, g i 1)) (0, 0)]
  have hmap : (indepChannelPMF δ hδ0 hδ1).map (fun g : ChannelState ↦ (g i 0, g i 1)) =
      (PMF.pi fun j : Fin 2 ↦ bernoulliBitPMF (δ i j) (hδ0 i j) (hδ1 i j)).map
        (fun r : Fin 2 → ZMod 2 ↦ (r 0, r 1)) := by
    rw [show (fun g : ChannelState ↦ (g i 0, g i 1)) =
        (fun r : Fin 2 → ZMod 2 ↦ (r 0, r 1)) ∘ (fun g : ChannelState ↦ g i) from rfl,
      ← PMF.map_comp, indepChannelPMF_def, map_eval_pi]
  rw [hmap, PMF.map_apply, tsum_eq_single (fun _ : Fin 2 ↦ (0 : ZMod 2))]
  · simp [PMF.pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul, hδ0]
  · intro r hr
    have hne : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (r 0, r 1) := fun h ↦ hr <| by
      ext j; fin_cases j <;> [exact (Prod.ext_iff.1 h).1.symm; exact (Prod.ext_iff.1 h).2.symm]
    simp [hne]

/-- When channel gains are distributed independently across links, transmitter $j$'s joint erasure
probability factors as $\delta_{\mathsf{Tx}_j} = \delta_{1j}\delta_{2j}$ (Eq. (2) of Section II). -/
@[simp, grind =] theorem txErasureProb_indepChannelPMF (δ : Fin 2 → Fin 2 → ℝ)
    (hδ0 : ∀ i j, 0 ≤ δ i j) (hδ1 : ∀ i j, δ i j ≤ 1) (j : Fin 2) :
    txErasureProb (indepChannelPMF δ hδ0 hδ1) j = δ 0 j * δ 1 j := by
  classical
  have hcond : ∀ g : ChannelState, (g 0 j = 0 ∧ g 1 j = 0) ↔ (g 0 j, g 1 j) = (0, 0) :=
    fun _ ↦ ⟨fun ⟨h0, h1⟩ ↦ Prod.ext h0 h1, fun h ↦ ⟨(Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩⟩
  simp_rw [txErasureProb_def, hcond]
  rw [sum_filter_toReal_eq_map_toReal _ (fun g : ChannelState ↦ (g 0 j, g 1 j)) (0, 0)]
  let colP : PMF (Fin 2 → ZMod 2) :=
    PMF.pi fun i : Fin 2 ↦ bernoulliBitPMF (δ i j) (hδ0 i j) (hδ1 i j)
  have hmap : (indepChannelPMF δ hδ0 hδ1).map (fun g : ChannelState ↦ (g 0 j, g 1 j)) =
      colP.map (fun c : Fin 2 → ZMod 2 ↦ (c 0, c 1)) := by
    ext ⟨b₀, b₁⟩
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    let e : ChannelState ≃ (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) :=
      { toFun := fun g ↦ (fun i ↦ g i j, fun i ↦ g i (otherUser j))
        invFun := fun p i k ↦ if k = j then p.1 i else p.2 i
        left_inv := fun g ↦ by
          ext i k; by_cases hkj : k = j
          · subst hkj; simp
          · have hk : k = otherUser j := by fin_cases j <;> fin_cases k <;> trivial
            subst hk; simp [otherUser_ne_self]
        right_inv := fun ⟨c₁, c₂⟩ ↦ by
          ext i <;> [simp; simp [otherUser_ne_self]] }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    by_cases hb : (b₀, b₁) = (c₁ 0, c₁ 1)
    · rw [ite_eq_left hb]
      trans (∑ c₂ : Fin 2 → ZMod 2, colP c₁ * (PMF.pi fun i : Fin 2 ↦
        bernoulliBitPMF (δ i (otherUser j)) (hδ0 i _) (hδ1 i _)) c₂)
      · refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
        have hj : (e.symm (c₁, c₂) 0 j, e.symm (c₁, c₂) 1 j) = (c₁ 0, c₁ 1) := by simp [e]
        rw [hj, ite_eq_left hb, indepChannelPMF_def, PMF.pi_apply, Fin.prod_univ_two]
        dsimp only [colP, e, Equiv.coe_fn_symm_mk]
        simp only [PMF.pi_apply, Fin.prod_univ_two]
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, otherUser_zero, otherUser_one,
            (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte] <;>
          ring
      · have hsum1 := PMF.tsum_coe (PMF.pi fun i : Fin 2 ↦
          bernoulliBitPMF (δ i (otherUser j)) (hδ0 i _) (hδ1 i _))
        rw [tsum_fintype] at hsum1
        rw [← Finset.mul_sum, hsum1, mul_one]
    · rw [ite_eq_right hb]
      refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
      have hj : (e.symm (c₁, c₂) 0 j, e.symm (c₁, c₂) 1 j) = (c₁ 0, c₁ 1) := by simp [e]
      rw [hj, ite_eq_right hb]
  rw [hmap, PMF.map_apply, tsum_eq_single (fun _ : Fin 2 ↦ (0 : ZMod 2))]
  · simp [colP, PMF.pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul, hδ0]
  · intro r hr
    have hne : ((0 : ZMod 2), (0 : ZMod 2)) ≠ (r 0, r 1) := fun h ↦ hr <| by
      ext i; fin_cases i <;> [exact (Prod.ext_iff.1 h).1.symm; exact (Prod.ext_iff.1 h).2.symm]
    simp [hne]

end ChannelParameters

/-! ### Received signal and trajectory equations -/

section SignalModel

/-- Single-slot received signal $Y_i[t] = G_{ii}[t] X_i[t] \oplus G_{i\bar{i}}[t] X_{\bar{i}}[t]$
in $\mathbb{F}_2 = \mathrm{ZMod}\,2$ at receiver $i \in \mathrm{Fin}\,2$ (Eq. (3)). -/
def receivedSignal (g : ChannelState) (x : Fin 2 → ZMod 2) (i : Fin 2) : ZMod 2 :=
  g i i * x i + g i (otherUser i) * x (otherUser i)

/-- Definitional unfolding of `receivedSignal`. -/
lemma receivedSignal_def (g : ChannelState) (x : Fin 2 → ZMod 2) (i : Fin 2) :
    receivedSignal g x i = g i i * x i + g i (otherUser i) * x (otherUser i) := by rfl

/-- When both incoming links to receiver $i$ are off ($G_{i1} = G_{i2} = 0$), the received signal
$Y_i$ is deterministically $0$ (Remark 1). -/
@[simp, grind =] theorem receivedSignal_zero_of_rx_erased {g : ChannelState}
    (x : Fin 2 → ZMod 2) {i : Fin 2} (h0 : g i 0 = 0) (h1 : g i 1 = 0) :
    receivedSignal g x i = 0 := by
  have hi : g i i = 0 := by fin_cases i <;> [exact h0; exact h1]
  have ho : g i (otherUser i) = 0 := by fin_cases i <;> [exact h1; exact h0]
  simp [receivedSignal_def, hi, ho]

/-- When the direct link $G_{ii} = 1$ is active and the interfering cross-link $G_{i\bar{i}} = 0$
is off, the received signal $Y_i$ equals the intended input $X_i$ (Remark 1). -/
@[simp, grind =] theorem receivedSignal_eq_self_of_direct_only {g : ChannelState}
    (x : Fin 2 → ZMod 2) {i : Fin 2} (hd : g i i = 1) (hc : g i (otherUser i) = 0) :
    receivedSignal g x i = x i := by
  simp [receivedSignal_def, hd, hc]

/-- When the direct link $G_{ii} = 0$ is off and the cross-link $G_{i\bar{i}} = 1$ is active, the
received signal $Y_i$ equals the unintended transmitter's input $X_{\bar{i}}$. -/
@[simp, grind =] theorem receivedSignal_eq_other_of_cross_only {g : ChannelState}
    (x : Fin 2 → ZMod 2) {i : Fin 2} (hd : g i i = 0) (hc : g i (otherUser i) = 1) :
    receivedSignal g x i = x (otherUser i) := by
  simp [receivedSignal_def, hd, hc]

/-- When both incoming links to receiver $i$ are active ($G_{ii} = G_{i\bar{i}} = 1$), the received
signal $Y_i$ is the $\mathbb{F}_2$-sum $X_i \oplus X_{\bar{i}}$. -/
@[simp, grind =] theorem receivedSignal_eq_add_of_both_active {g : ChannelState}
    (x : Fin 2 → ZMod 2) {i : Fin 2} (hd : g i i = 1) (hc : g i (otherUser i) = 1) :
    receivedSignal g x i = x i + x (otherUser i) := by
  simp [receivedSignal_def, hd, hc]

/-- $n$-step block received trajectory $Y_i^n = G_{ii}^n X_i^n \oplus G_{i\bar{i}}^n X_{\bar{i}}^n$
at receiver $i \in \mathrm{Fin}\,2$ (Eq. (6)). -/
def receivedTrajectory (n : ℕ) (G : Fin n → ChannelState) (X : Fin 2 → Fin n → ZMod 2)
    (i : Fin 2) (t : Fin n) : ZMod 2 :=
  receivedSignal (G t) (fun j ↦ X j t) i

/-- Definitional unfolding of `receivedTrajectory`. -/
lemma receivedTrajectory_def (n : ℕ) (G : Fin n → ChannelState) (X : Fin 2 → Fin n → ZMod 2)
    (i : Fin 2) (t : Fin n) :
    receivedTrajectory n G X i t = receivedSignal (G t) (fun j ↦ X j t) i := by rfl

end SignalModel

/-! ### Base-2 discrete Shannon entropy and conditional entropy on `PMF` -/

section Base2Entropy

variable {Ω X Y Z : Type*}

/-- Base-$2$ discrete Shannon entropy $H_2(p) = \mathrm{pmfEntropyBase}\,2\,p$ (in bits) of a
probability mass function `p : PMF X` on a finite type `X`. -/
def pmfEntropy2 [Fintype X] (p : PMF X) : ℝ :=
  pmfEntropyBase 2 p

/-- Definitional unfolding of `pmfEntropy2`. -/
lemma pmfEntropy2_def [Fintype X] (p : PMF X) :
    pmfEntropy2 p = pmfEntropyBase 2 p := by rfl

/-- Base-$2$ discrete Shannon entropy in terms of `pmfShannonEntropyReal`. -/
theorem pmfEntropy2_eq_div_log_two [Fintype X] (p : PMF X) :
    pmfEntropy2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfEntropy2_def, pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat]

/-- Base-$2$ Shannon entropy of a Dirac `PMF.pure x` vanishes. -/
@[simp, grind =] theorem pmfEntropy2_pure [Fintype X] (x : X) :
    pmfEntropy2 (PMF.pure x) = 0 :=
  pmfEntropyBase_pure 2 x

/-- Base-$2$ Shannon entropy is nonnegative. -/
theorem pmfEntropy2_nonneg [Fintype X] (p : PMF X) : 0 ≤ pmfEntropy2 p :=
  pmfEntropyBase_nonneg 2 p

/-- Base-$2$ Shannon entropy on a finite type `X` is bounded above by $\log_2 |X|$. -/
theorem pmfEntropy2_le_logb_card [Fintype X] (p : PMF X) :
    pmfEntropy2 p ≤ Real.logb 2 (Fintype.card X) := by
  rw [pmfEntropy2_eq_div_log_two, Real.logb,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))]
  exact pmfShannonEntropyReal_le_log_card p

/-- Any probability mass function on `ZMod 2` has base-$2$ Shannon entropy at most $1$ bit. -/
theorem pmfEntropy2_zmod2_le_one (p : PMF (ZMod 2)) : pmfEntropy2 p ≤ 1 := by
  rw [pmfEntropy2_eq_div_log_two, div_le_iff₀ (Real.log_pos (by norm_num)), one_mul]
  exact (pmfShannonEntropyReal_le_log_card p).trans_eq (by rw [ZMod.card]; norm_num)

/-- Pushforward along an injective map preserves `pmfEntropy2`. -/
theorem pmfEntropy2_map_of_injective [Fintype X] [Fintype Y] (p : PMF X) {f : X → Y}
    (hf : Function.Injective f) :
    pmfEntropy2 (p.map f) = pmfEntropy2 p := by
  rw [pmfEntropy2_eq_div_log_two, pmfEntropy2_eq_div_log_two,
    pmfShannonEntropyReal_map_of_injective p hf]

/-- Pushforward along any map does not increase `pmfEntropy2`. -/
theorem pmfEntropy2_map_le [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) :
    pmfEntropy2 (p.map f) ≤ pmfEntropy2 p := by
  rw [pmfEntropy2_eq_div_log_two, pmfEntropy2_eq_div_log_two]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p f)
    (Real.log_pos (by norm_num)).le

/-- Base-$2$ Shannon entropy of the uniform distribution on `ZMod 2` is $1$ bit. -/
@[simp, grind =] theorem pmfEntropy2_uniformFintype_zmod2 :
    pmfEntropy2 (PMF.uniformFintype (ZMod 2)) = 1 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hunif : pmfShannonEntropyReal (PMF.uniformFintype (ZMod 2)) =
      Real.log (Fintype.card (ZMod 2)) :=
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by rw [ZMod.card]; norm_num
  rw [pmfEntropy2_eq_div_log_two, hunif, hcard, div_self hlog2]

/-- Base-$2$ Shannon entropy of the uniform distribution on `Fin m → ZMod 2` is $m$ bits. -/
theorem pmfEntropy2_uniformFintype_bitVec (m : ℕ) :
    pmfEntropy2 (PMF.uniformFintype (Fin m → ZMod 2)) = (m : ℝ) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hunif : pmfShannonEntropyReal (PMF.uniformFintype (Fin m → ZMod 2)) =
      Real.log (Fintype.card (Fin m → ZMod 2)) :=
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_cast
  rw [pmfEntropy2_eq_div_log_two, hunif, hcard, Real.log_pow, mul_div_cancel_right₀ _ hlog2]

/-- Base-$2$ Shannon entropy $H_2(U) = H_2(U_\# p)$ of a finite-valued random variable
$U : \Omega \to X$ under `p : PMF Ω`. -/
def rvEntropy2 [Fintype X] (p : PMF Ω) (U : Ω → X) : ℝ :=
  pmfEntropy2 (p.map U)

/-- Definitional unfolding of `rvEntropy2`. -/
lemma rvEntropy2_def [Fintype X] (p : PMF Ω) (U : Ω → X) :
    rvEntropy2 p U = pmfEntropy2 (p.map U) := by rfl

/-- Base-$2$ conditional Shannon entropy $H_2(U \mid V) = H_2(U, V) - H_2(V)$ of random variables
$U : \Omega \to X$ and $V : \Omega \to Y$ under `p : PMF Ω`. -/
def rvCondEntropy2 [Fintype X] [Fintype Y] (p : PMF Ω) (U : Ω → X) (V : Ω → Y) : ℝ :=
  rvEntropy2 p (fun ω ↦ (U ω, V ω)) - rvEntropy2 p V

/-- Definitional unfolding of `rvCondEntropy2`. -/
lemma rvCondEntropy2_def [Fintype X] [Fintype Y] (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    rvCondEntropy2 p U V = rvEntropy2 p (fun ω ↦ (U ω, V ω)) - rvEntropy2 p V := by rfl

/-- Base-$2$ conditional mutual information $I_2(U ; V \mid W) = H_2(U \mid W) - H_2(U \mid V, W)$
under `p : PMF Ω`. -/
def rvCondMutualInfo2 [Fintype X] [Fintype Y] [Fintype Z] (p : PMF Ω)
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) : ℝ :=
  rvCondEntropy2 p U W - rvCondEntropy2 p U (fun ω ↦ (V ω, W ω))

/-- Definitional unfolding of `rvCondMutualInfo2`. -/
lemma rvCondMutualInfo2_def [Fintype X] [Fintype Y] [Fintype Z] (p : PMF Ω)
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    rvCondMutualInfo2 p U V W =
      rvCondEntropy2 p U W - rvCondEntropy2 p U (fun ω ↦ (V ω, W ω)) := by rfl

/-- Fiber decomposition of `rvCondEntropy2 p U V` over the values $y \in Y$ of $V$. -/
theorem rvCondEntropy2_eq_sum_fiber [Fintype X] [Fintype Y] (p : PMF Ω)
    (U : Ω → X) (V : Ω → Y) :
    let q := p.map fun ω ↦ (U ω, V ω)
    rvCondEntropy2 p U V =
      ∑ y : Y, if hy : q.map Prod.snd y ≠ 0 then
        (q.map Prod.snd y).toReal * pmfEntropy2 (q.fiberCond Prod.snd y hy)
      else 0 := by
  intro q
  have hmap_snd : q.map Prod.snd = p.map V := by
    rw [PMF.map_comp]; rfl
  have hgrp := pmfShannonEntropyReal_grouping q Prod.snd
  rw [rvCondEntropy2_def, rvEntropy2_def, rvEntropy2_def, pmfEntropy2_eq_div_log_two,
    pmfEntropy2_eq_div_log_two, ← hmap_snd, hgrp, add_div, add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [mul_div_assoc, ← pmfEntropy2_eq_div_log_two]
  · simp

/-- Base-$2$ conditional Shannon entropy $H_2(U \mid V)$ is nonnegative. -/
theorem rvCondEntropy2_nonneg [Fintype X] [Fintype Y] (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    0 ≤ rvCondEntropy2 p U V := by
  rw [rvCondEntropy2_eq_sum_fiber]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs with hy <;>
    [exact mul_nonneg ENNReal.toReal_nonneg (pmfEntropy2_nonneg _); exact le_rfl]

end Base2Entropy

/-! ### Remark 2: Bernoulli erasure side-channel cache model -/

section ErasureSideChannel

/-- Erasure-cache output on an $m$-bit message $w \in \mathbb{F}_2^m$ under a binary cache mask
$e \in \mathbb{F}_2^m$: position $\ell$ reveals `some (w ℓ)` when `e ℓ = 1` (cached) and `none`
when `e ℓ = 0` (erased), capturing $W_{\bar{i}|i}$ together with the side-channel erasure locations
(Section II, lines 183–196). -/
def cacheOutput {m : ℕ} (e w : Fin m → ZMod 2) : Fin m → Option (ZMod 2) :=
  fun ℓ ↦ if e ℓ = 1 then some (w ℓ) else none

/-- Definitional unfolding of `cacheOutput`. -/
lemma cacheOutput_def {m : ℕ} (e w : Fin m → ZMod 2) :
    cacheOutput e w = fun ℓ ↦ if e ℓ = 1 then some (w ℓ) else none := by rfl

@[simp, grind =] lemma cacheOutput_apply {m : ℕ} (e w : Fin m → ZMod 2) (ℓ : Fin m) :
    cacheOutput e w ℓ = if e ℓ = 1 then some (w ℓ) else none := by rfl

/-- Recovering the binary cache mask $e \in \mathbb{F}_2^m$ directly from `cacheOutput e w`. -/
def cacheMaskOfOutput {m : ℕ} (y : Fin m → Option (ZMod 2)) : Fin m → ZMod 2 :=
  fun ℓ ↦ if (y ℓ).isSome then 1 else 0

/-- Definitional unfolding of `cacheMaskOfOutput`. -/
lemma cacheMaskOfOutput_def {m : ℕ} (y : Fin m → Option (ZMod 2)) :
    cacheMaskOfOutput y = fun ℓ ↦ if (y ℓ).isSome then 1 else 0 := by rfl

@[simp, grind =] theorem cacheMaskOfOutput_cacheOutput {m : ℕ} (e w : Fin m → ZMod 2) :
    cacheMaskOfOutput (cacheOutput e w) = e := by
  funext ℓ
  rw [cacheMaskOfOutput_def]
  dsimp only
  rw [cacheOutput_apply]
  by_cases h : e ℓ = 1
  · simp [h]
  · have h0 : e ℓ = 0 := by
      generalize e ℓ = b at h ⊢
      fin_cases b
      · rfl
      · exact False.elim (h rfl)
    simp [h0]

/-- Packet-wise algebraic erasure side-channel product $E[\ell] W[\ell]$ for
$\ell \in \mathrm{Fin}\,m$ (Remark 2, line 193). -/
def erasureSideChannelOutput (m : ℕ) (e w : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun ℓ ↦ e ℓ * w ℓ

/-- Definitional unfolding of `erasureSideChannelOutput`. -/
lemma erasureSideChannelOutput_def (m : ℕ) (e w : Fin m → ZMod 2) :
    erasureSideChannelOutput m e w = fun ℓ ↦ e ℓ * w ℓ := by rfl

@[simp, grind =] lemma erasureSideChannelOutput_apply (m : ℕ) (e w : Fin m → ZMod 2)
    (ℓ : Fin m) : erasureSideChannelOutput m e w ℓ = e ℓ * w ℓ := by rfl

/-- Single-bit joint distribution of a Bernoulli$(1 - \epsilon)$ erasure gain $E[\ell] \in
\mathrm{ZMod}\,2$ ($\Pr(E[\ell] = 0) = \epsilon$, $\Pr(E[\ell] = 1) = 1 - \epsilon$) and an
independent uniform message bit $W[\ell] \in \mathrm{ZMod}\,2$ (Remark 2). -/
def singleBitSideChannelPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (ZMod 2 × ZMod 2) :=
  (bernoulliBitPMF ε hε0 hε1).bind fun e ↦
    (PMF.uniformFintype (ZMod 2)).map (Prod.mk e)

/-- Definitional unfolding of `singleBitSideChannelPMF`. -/
lemma singleBitSideChannelPMF_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    singleBitSideChannelPMF ε hε0 hε1 =
      (bernoulliBitPMF ε hε0 hε1).bind fun e ↦
        (PMF.uniformFintype (ZMod 2)).map (Prod.mk e) := by rfl

/-- Joint distribution of an i.i.d. Bernoulli$(1 - \epsilon)$ erasure mask
$E \in (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2)$ and an independent uniform $m$-bit message
$W \in (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2)$ (Remark 2). -/
def bernoulliSideChannelPMF (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF ((Fin m → ZMod 2) × (Fin m → ZMod 2)) :=
  (PMF.pi fun _ : Fin m ↦ bernoulliBitPMF ε hε0 hε1).bind fun e ↦
    (PMF.uniformFintype (Fin m → ZMod 2)).map (Prod.mk e)

/-- Definitional unfolding of `bernoulliSideChannelPMF`. -/
lemma bernoulliSideChannelPMF_def (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bernoulliSideChannelPMF m ε hε0 hε1 =
      (PMF.pi fun _ : Fin m ↦ bernoulliBitPMF ε hε0 hε1).bind fun e ↦
        (PMF.uniformFintype (Fin m → ZMod 2)).map (Prod.mk e) := by rfl

/-- Under `bernoulliSideChannelPMF m ε hε0 hε1`, the marginal distribution of the message $W$ is
uniform on `Fin m → ZMod 2`. -/
@[simp, grind =] theorem map_snd_bernoulliSideChannelPMF (m : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bernoulliSideChannelPMF m ε hε0 hε1).map Prod.snd =
      PMF.uniformFintype (Fin m → ZMod 2) := by
  rw [bernoulliSideChannelPMF_def, PMF.map_bind]
  have hrow : (fun e : Fin m → ZMod 2 ↦
      ((PMF.uniformFintype (Fin m → ZMod 2)).map (Prod.mk e)).map Prod.snd) =
      fun _ ↦ PMF.uniformFintype (Fin m → ZMod 2) := funext fun e ↦ by
    rw [PMF.map_comp, show Prod.snd ∘ Prod.mk e = (id : (Fin m → ZMod 2) → _) from rfl, PMF.map_id]
  rw [hrow, PMF.bind_const]

/-- Under `bernoulliSideChannelPMF m ε hε0 hε1`, the message $W$ has base-$2$ Shannon entropy
$H_2(W) = m$ bits. -/
@[simp, grind =] theorem rvEntropy2_bernoulliSideChannel_message (m : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    rvEntropy2 (bernoulliSideChannelPMF m ε hε0 hε1) Prod.snd = (m : ℝ) := by
  rw [rvEntropy2_def, map_snd_bernoulliSideChannelPMF, pmfEntropy2_uniformFintype_bitVec]

/-- Under `singleBitSideChannelPMF ε hε0 hε1`, the marginal distribution of the erasure gain
$E[\ell]$ is `bernoulliBitPMF ε hε0 hε1`. -/
@[simp, grind =] theorem map_fst_singleBitSideChannelPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (singleBitSideChannelPMF ε hε0 hε1).map Prod.fst = bernoulliBitPMF ε hε0 hε1 := by
  rw [singleBitSideChannelPMF_def, PMF.map_bind]
  have hrow : (fun e : ZMod 2 ↦
      ((PMF.uniformFintype (ZMod 2)).map (Prod.mk e)).map Prod.fst) = PMF.pure :=
    funext fun e ↦ by
      rw [PMF.map_comp, show Prod.fst ∘ Prod.mk e = Function.const (ZMod 2) e from rfl,
        PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- Under `singleBitSideChannelPMF ε hε0 hε1`, the message bit $W[\ell]$ has base-$2$ Shannon
entropy $1$ bit. -/
@[simp, grind =] theorem rvEntropy2_singleBitSideChannel_message (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    rvEntropy2 (singleBitSideChannelPMF ε hε0 hε1) Prod.snd = 1 := by
  have hmap : (singleBitSideChannelPMF ε hε0 hε1).map Prod.snd =
      PMF.uniformFintype (ZMod 2) := by
    rw [singleBitSideChannelPMF_def, PMF.map_bind]
    have hrow : (fun e : ZMod 2 ↦
        ((PMF.uniformFintype (ZMod 2)).map (Prod.mk e)).map Prod.snd) =
        fun _ ↦ PMF.uniformFintype (ZMod 2) := funext fun e ↦ by
      rw [PMF.map_comp, show Prod.snd ∘ Prod.mk e = (id : ZMod 2 → ZMod 2) from rfl, PMF.map_id]
    rw [hrow, PMF.bind_const]
  rw [rvEntropy2_def, hmap, pmfEntropy2_uniformFintype_zmod2]

private lemma singleBitSideChannelPMF_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (e w : ZMod 2) :
    singleBitSideChannelPMF ε hε0 hε1 (e, w) =
      bernoulliBitPMF ε hε0 hε1 e * (2 : ℝ≥0∞)⁻¹ := by
  rw [singleBitSideChannelPMF_def, PMF.bind_apply, tsum_eq_single e]
  · rw [PMF.map_apply, tsum_eq_single w]
    · simp [PMF.uniformFintype_apply, ZMod.card]
    · intro w' hw'; simp [hw'.symm]
  · intro e' he'
    rw [PMF.map_apply, tsum_eq_zero_iff.2 fun w' ↦ by simp [he'.symm], mul_zero]

private lemma negMulLog_mul_two_inv_twice (x : ℝ) :
    Real.negMulLog (x * 2⁻¹) + Real.negMulLog (x * 2⁻¹) =
      Real.negMulLog x + x * Real.log 2 := by
  rw [Real.negMulLog_mul]
  simp only [Real.negMulLog, Real.log_inv]
  ring

/-- For a single packet in Remark 2's erasure side channel, the conditional entropy of the side
channel output $E[\ell] W[\ell]$ given the side channel gain $E[\ell]$ equals
$(1 - \epsilon) H_2(W[\ell]) = 1 - \epsilon$ (Eq. (7) / ``). -/
theorem rvCondEntropy2_singleBitSideChannel_output_given_mask (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    rvCondEntropy2 (singleBitSideChannelPMF ε hε0 hε1)
      (fun ω : ZMod 2 × ZMod 2 ↦ ω.1 * ω.2) Prod.fst =
      (1 - ε) * rvEntropy2 (singleBitSideChannelPMF ε hε0 hε1) Prod.snd := by
  rw [rvEntropy2_singleBitSideChannel_message, mul_one]
  let p := singleBitSideChannelPMF ε hε0 hε1
  let q := p.map fun ω : ZMod 2 × ZMod 2 ↦ (ω.1 * ω.2, ω.1)
  have hq00 : (q (0, 0)).toReal = ε := by
    have hq : q (0, 0) = p (0, 0) + p (0, 1) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    rw [hq, singleBitSideChannelPMF_apply, singleBitSideChannelPMF_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by simp))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by simp)),
      ENNReal.toReal_mul, toReal_bernoulliBitPMF_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hq10 : (q (1, 0)).toReal = 0 := by
    have hq : q (1, 0) = 0 := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp [hq]
  have hq01 : (q (0, 1)).toReal = (1 - ε) * 2⁻¹ := by
    have hq : q (0, 1) = p (1, 0) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    rw [hq, singleBitSideChannelPMF_apply, ENNReal.toReal_mul, toReal_bernoulliBitPMF_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hq11 : (q (1, 1)).toReal = (1 - ε) * 2⁻¹ := by
    have hq : q (1, 1) = p (1, 1) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    rw [hq, singleBitSideChannelPMF_apply, ENNReal.toReal_mul, toReal_bernoulliBitPMF_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [rvCondEntropy2_def, rvEntropy2_def, rvEntropy2_def, map_fst_singleBitSideChannelPMF,
    pmfEntropy2_eq_div_log_two, pmfEntropy2_eq_div_log_two, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  simp only [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  change (Real.negMulLog (q (0, 0)).toReal + Real.negMulLog (q (0, 1)).toReal +
      (Real.negMulLog (q (1, 0)).toReal + Real.negMulLog (q (1, 1)).toReal)) / Real.log 2 -
    (Real.negMulLog (bernoulliBitPMF ε hε0 hε1 0).toReal +
      Real.negMulLog (bernoulliBitPMF ε hε0 hε1 1).toReal) / Real.log 2 = 1 - ε
  rw [hq00, hq10, hq01, hq11, toReal_bernoulliBitPMF_zero, toReal_bernoulliBitPMF_one,
    Real.negMulLog_zero, ← sub_div, div_eq_iff hlog2]
  linarith [negMulLog_mul_two_inv_twice (1 - ε)]

/-- For a single packet in Remark 2's erasure side channel, the remaining conditional entropy of the
message bit $W[\ell]$ given $(E[\ell], E[\ell] W[\ell])$ is $\epsilon H_2(W[\ell]) = \epsilon$. -/
theorem rvCondEntropy2_singleBitSideChannel_message_given_output (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    rvCondEntropy2 (singleBitSideChannelPMF ε hε0 hε1) Prod.snd
      (fun ω : ZMod 2 × ZMod 2 ↦ (ω.1 * ω.2, ω.1)) =
      ε * rvEntropy2 (singleBitSideChannelPMF ε hε0 hε1) Prod.snd := by
  rw [rvEntropy2_singleBitSideChannel_message, mul_one]
  let p := singleBitSideChannelPMF ε hε0 hε1
  have hinj : Function.Injective
      (fun ω : ZMod 2 × ZMod 2 ↦ (ω.2, (ω.1 * ω.2, ω.1))) := fun ⟨e₁, w₁⟩ ⟨e₂, w₂⟩ h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.2 h.1
  have hjoint : rvEntropy2 p (fun ω : ZMod 2 × ZMod 2 ↦ (ω.2, (ω.1 * ω.2, ω.1))) =
      pmfEntropy2 (bernoulliBitPMF ε hε0 hε1) + 1 := by
    rw [rvEntropy2_def, pmfEntropy2_map_of_injective p hinj]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hp00 : (p (0, 0)).toReal = ε * 2⁻¹ := by
      dsimp [p]; rw [singleBitSideChannelPMF_apply, ENNReal.toReal_mul,
        toReal_bernoulliBitPMF_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hp01 : (p (0, 1)).toReal = ε * 2⁻¹ := by
      dsimp [p]; rw [singleBitSideChannelPMF_apply, ENNReal.toReal_mul,
        toReal_bernoulliBitPMF_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hp10 : (p (1, 0)).toReal = (1 - ε) * 2⁻¹ := by
      dsimp [p]; rw [singleBitSideChannelPMF_apply, ENNReal.toReal_mul,
        toReal_bernoulliBitPMF_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hp11 : (p (1, 1)).toReal = (1 - ε) * 2⁻¹ := by
      dsimp [p]; rw [singleBitSideChannelPMF_apply, ENNReal.toReal_mul,
        toReal_bernoulliBitPMF_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [pmfEntropy2_eq_div_log_two, pmfEntropy2_eq_div_log_two, pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    change (Real.negMulLog (p (0, 0)).toReal + Real.negMulLog (p (0, 1)).toReal +
        (Real.negMulLog (p (1, 0)).toReal + Real.negMulLog (p (1, 1)).toReal)) / Real.log 2 =
      (Real.negMulLog (bernoulliBitPMF ε hε0 hε1 0).toReal +
        Real.negMulLog (bernoulliBitPMF ε hε0 hε1 1).toReal) / Real.log 2 + 1
    rw [hp00, hp01, hp10, hp11, toReal_bernoulliBitPMF_zero, toReal_bernoulliBitPMF_one,
      div_add_one hlog2]
    congr 1
    linarith [negMulLog_mul_two_inv_twice ε, negMulLog_mul_two_inv_twice (1 - ε)]
  have hout := rvCondEntropy2_singleBitSideChannel_output_given_mask ε hε0 hε1
  rw [rvEntropy2_singleBitSideChannel_message, mul_one, rvCondEntropy2_def] at hout
  have hmap_fst : rvEntropy2 p Prod.fst = pmfEntropy2 (bernoulliBitPMF ε hε0 hε1) := by
    dsimp [p]; rw [rvEntropy2_def, map_fst_singleBitSideChannelPMF]
  rw [rvCondEntropy2_def, hjoint]
  linarith [hout, hmap_fst]

end ErasureSideChannel

/-! ### Delayed-CSIT causal block codes and operational capacity region -/

section OperationalBlockCodes

/-- A block code of blocklength $n$ and binary message bit-lengths `m : Fin 2 → ℕ` for the two-user
erasure interference channel with delayed CSIT and random receiver cache (Section II, lines
174–223).

For each user $i \in \mathrm{Fin}\,2$:
- Message $W_i \in (\mathrm{Fin}\,(m\,i) \to \mathrm{ZMod}\,2)$ consists of $m_i$ i.i.d. uniform
  binary packets.
- Cache erasure mask $E_{\bar{i}} \in (\mathrm{Fin}\,(m\,i) \to \mathrm{ZMod}\,2)$ is an i.i.d.
  Bernoulli$(1 - \epsilon_{\bar{i}})$ vector ($\Pr(E_{\bar{i}}[\ell] = 0) = \epsilon_{\bar{i}}$)
  determining the cached side-information $W_{i|\bar{i}} = \mathrm{cacheOutput}\,E_{\bar{i}}\,W_i$
  available at the unintended receiver $\mathsf{Rx}_{\bar{i}}$ (Remark 2).
- At slot $t \in \mathrm{Fin}\,n$, the strictly causal encoding function `encode i t` maps
  $(W_i, E_{\bar{i}}, G^{t-1})$ (equivalently $(W_i, W_{i|\bar{i}}, G^{t-1})$) to the binary
  transmitted symbol $X_i[t] \in \mathrm{ZMod}\,2$ (Eqs. (9)–(10)).
- At the end of block $n$, receiver $i$'s decoding function `decode i` maps the received signal
  trajectory $Y_i^n$, full channel state $G^n$, cached side-information $W_{\bar{i}|i}$, and
  side-channel erasure mask $E_{\bar{i}}$ (instantaneous CSI of the side-channel erasures in the
  packet model of Section II, line 180 & Remark 2) to an estimate $\widehat{W}_i$ of $W_i$. -/
structure DelayedCSITBlockCode (n : ℕ) (m : Fin 2 → ℕ) where
  /-- Strictly causal encoding function $f_{i,t}(W_i, E_{\bar{i}}, G^{t-1}) \in \mathrm{ZMod}\,2$
  at time $t \in \mathrm{Fin}\,n$ (Eqs. (9)–(10)). -/
  encode : ∀ (i : Fin 2) (t : Fin n),
    (Fin (m i) → ZMod 2) → (Fin (m i) → ZMod 2) → (Fin t.val → ChannelState) → ZMod 2
  /-- Decoding function $\varphi_{i,n}(Y_i^n, G^n, W_{\bar{i}|i}, E_{\bar{i}})$ producing an
  estimate $\widehat{W}_i \in (\mathrm{Fin}\,(m\,i) \to \mathrm{ZMod}\,2)$ at receiver $i$. -/
  decode : ∀ i : Fin 2,
    (Fin n → ZMod 2) → (Fin n → ChannelState) →
    (Fin (m (otherUser i)) → Option (ZMod 2)) → (Fin (m i) → ZMod 2) →
    (Fin (m i) → ZMod 2)

/-- Strictly causal channel history $G^{t-1} = (G[0], \dots, G[t-1])$ before time slot
$t \in \mathrm{Fin}\,n$. -/
def causalPrefix {n : ℕ} (G : Fin n → ChannelState) (t : Fin n) : Fin t.val → ChannelState :=
  fun s ↦ G ⟨s.val, s.isLt.trans t.isLt⟩

/-- Definitional unfolding of `causalPrefix`. -/
lemma causalPrefix_def {n : ℕ} (G : Fin n → ChannelState) (t : Fin n) :
    causalPrefix G t = fun s ↦ G ⟨s.val, s.isLt.trans t.isLt⟩ := by rfl

/-- Joint sample space of uniform binary messages $(W_1, W_2)$, independent Bernoulli cache masks
$(E_2, E_1)$ (where coordinate `i` is the cache mask $E_{\bar{i}}$ acting on $W_i$), and $n$-step
channel state trajectory $G^n$. -/
abbrev CodeSample (n : ℕ) (m : Fin 2 → ℕ) : Type :=
  (∀ i : Fin 2, Fin (m i) → ZMod 2) ×
  (∀ i : Fin 2, Fin (m i) → ZMod 2) ×
  (Fin n → ChannelState)

/-- Cached side-information $W_{i|\bar{i}} = \mathrm{cacheOutput}\,E_{\bar{i}}\,W_i$ of user $i$'s
message available at the unintended receiver $\mathsf{Rx}_{\bar{i}}$. -/
def cacheSideInfo {n : ℕ} {m : Fin 2 → ℕ} (ω : CodeSample n m) (i : Fin 2) :
    Fin (m i) → Option (ZMod 2) :=
  cacheOutput (ω.2.1 i) (ω.1 i)

/-- Definitional unfolding of `cacheSideInfo`. -/
lemma cacheSideInfo_def {n : ℕ} {m : Fin 2 → ℕ} (ω : CodeSample n m) (i : Fin 2) :
    cacheSideInfo ω i = cacheOutput (ω.2.1 i) (ω.1 i) := by rfl

/-- Joint probability mass function on `CodeSample n m`: independent uniform binary messages
$W_i \sim \mathrm{Unif}(\mathbb{F}_2^{m_i})$, independent i.i.d. Bernoulli$(1 - \epsilon_{\bar{i}})$
cache erasure masks $E_{\bar{i}}$ (with erasure probability $\epsilon_{\bar{i}}$), and i.i.d.
channel state sequence $G^n \sim P_G^{\otimes n}$. -/
def codeJointPMF (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) :
    PMF (CodeSample n m) :=
  (PMF.pi fun i : Fin 2 ↦ PMF.uniformFintype (Fin (m i) → ZMod 2)).bind fun W ↦
    (PMF.pi fun i : Fin 2 ↦
      PMF.pi fun _ : Fin (m i) ↦
        bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))).bind fun E ↦
      (PMF.pi fun _ : Fin n ↦ P_G).map fun G ↦ (W, E, G)

/-- Definitional unfolding of `codeJointPMF`. -/
lemma codeJointPMF_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) :
    codeJointPMF P_G ε hε0 hε1 n m =
      (PMF.pi fun i : Fin 2 ↦ PMF.uniformFintype (Fin (m i) → ZMod 2)).bind fun W ↦
        (PMF.pi fun i : Fin 2 ↦
          PMF.pi fun _ : Fin (m i) ↦
            bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))).bind
          fun E ↦
          (PMF.pi fun _ : Fin n ↦ P_G).map fun G ↦ (W, E, G) := by rfl

namespace DelayedCSITBlockCode

variable {n : ℕ} {m : Fin 2 → ℕ}

/-- Transmitted signal $X_i[t] = f_{i,t}(W_i, E_{\bar{i}}, G^{t-1})$ of transmitter $i$ at time
slot $t \in \mathrm{Fin}\,n$. -/
def txSignal (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) (t : Fin n) :
    ZMod 2 :=
  code.encode i t (ω.1 i) (ω.2.1 i) (causalPrefix ω.2.2 t)

/-- Definitional unfolding of `txSignal`. -/
lemma txSignal_def (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) (t : Fin n) :
    code.txSignal ω i t = code.encode i t (ω.1 i) (ω.2.1 i) (causalPrefix ω.2.2 t) := by rfl

/-- Received signal $Y_i[t] = G_{ii}[t] X_i[t] \oplus G_{i\bar{i}}[t] X_{\bar{i}}[t]$ at receiver
$i$ at time slot $t \in \mathrm{Fin}\,n$. -/
def rxSignal (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) (t : Fin n) :
    ZMod 2 :=
  receivedSignal (ω.2.2 t) (fun j ↦ code.txSignal ω j t) i

/-- Definitional unfolding of `rxSignal`. -/
lemma rxSignal_def (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) (t : Fin n) :
    code.rxSignal ω i t = receivedSignal (ω.2.2 t) (fun j ↦ code.txSignal ω j t) i := by rfl

/-- Full $n$-step received signal vector $Y_i^n : \mathrm{Fin}\,n \to \mathrm{ZMod}\,2$ at receiver
$i$. -/
def rxTrajectory (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) :
    Fin n → ZMod 2 :=
  fun t ↦ code.rxSignal ω i t

/-- Definitional unfolding of `rxTrajectory`. -/
lemma rxTrajectory_def (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) :
    code.rxTrajectory ω i = fun t ↦ code.rxSignal ω i t := by rfl

/-- Decoded message estimate $\widehat{W}_i = \varphi_{i,n}(Y_i^n, G^n, W_{\bar{i}|i}, E_{\bar{i}})$
at receiver $i$. -/
def decodedMsg (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) :
    Fin (m i) → ZMod 2 :=
  code.decode i (code.rxTrajectory ω i) ω.2.2 (cacheSideInfo ω (otherUser i)) (ω.2.1 i)

/-- Definitional unfolding of `decodedMsg`. -/
lemma decodedMsg_def (code : DelayedCSITBlockCode n m) (ω : CodeSample n m) (i : Fin 2) :
    code.decodedMsg ω i =
      code.decode i (code.rxTrajectory ω i) ω.2.2 (cacheSideInfo ω (otherUser i)) (ω.2.1 i) := by
  rfl

/-- Transmission rate $R_i = m_i / n$ (in bits per channel use) of user $i$. -/
def codeRate (_code : DelayedCSITBlockCode n m) (i : Fin 2) : ℝ :=
  (m i : ℝ) / (n : ℝ)

/-- Definitional unfolding of `codeRate`. -/
lemma codeRate_def (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    code.codeRate i = (m i : ℝ) / (n : ℝ) := by rfl

theorem codeRate_nonneg (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    0 ≤ code.codeRate i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)

/-- Average probability of decoding error $\lambda_{i,n} = \Pr(\widehat{W}_i \ne W_i)$ at
receiver $i$ (Eq. (11), line 218). -/
def decodingErrorProb (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) : ℝ :=
  ∑ ω : CodeSample n m with code.decodedMsg ω i ≠ ω.1 i,
    (codeJointPMF P_G ε hε0 hε1 n m ω).toReal

/-- Definitional unfolding of `decodingErrorProb`. -/
lemma decodingErrorProb_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    code.decodingErrorProb P_G ε hε0 hε1 i =
      ∑ ω : CodeSample n m with code.decodedMsg ω i ≠ ω.1 i,
        (codeJointPMF P_G ε hε0 hε1 n m ω).toReal := by rfl

theorem decodingErrorProb_nonneg (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    0 ≤ code.decodingErrorProb P_G ε hε0 hε1 i :=
  sum_filter_toReal_nonneg (codeJointPMF P_G ε hε0 hε1 n m) _

theorem decodingErrorProb_le_one (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    code.decodingErrorProb P_G ε hε0 hε1 i ≤ 1 :=
  sum_filter_toReal_le_one (codeJointPMF P_G ε hε0 hε1 n m) _

end DelayedCSITBlockCode

/-- A rate pair $(R_1, R_2) \in \mathbb{R}^2$ is achievable on the two-user erasure interference
channel with channel state distribution `P_G` and cache erasure parameters `ε : Fin 2 → ℝ`
($0 \le \epsilon_i \le 1$) if there exists a sequence of delayed-CSIT block codes of blocklength
$n$ with message bit-lengths `m n : Fin 2 → ℕ` such that $(m_n(0)/n, m_n(1)/n) \to (R_1, R_2)$ and
both average decoding error probabilities $\lambda_{i,n} \to 0$ as $n \to \infty$ (Section II,
line 222). -/
def IsAchievableRatePair (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (R₁ R₂ : ℝ) : Prop :=
  ∃ (m : ℕ → Fin 2 → ℕ) (code : ∀ n : ℕ, DelayedCSITBlockCode n (m n)),
    Filter.Tendsto (fun n : ℕ ↦ (m n 0 : ℝ) / (n : ℝ)) Filter.atTop (nhds R₁) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m n 1 : ℝ) / (n : ℝ)) Filter.atTop (nhds R₂) ∧
    ∀ i : Fin 2, Filter.Tendsto (fun n : ℕ ↦ (code n).decodingErrorProb P_G ε hε0 hε1 i)
      Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableRatePair`. -/
lemma isAchievableRatePair_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (R₁ R₂ : ℝ) :
    IsAchievableRatePair P_G ε hε0 hε1 R₁ R₂ ↔
      ∃ (m : ℕ → Fin 2 → ℕ) (code : ∀ n : ℕ, DelayedCSITBlockCode n (m n)),
        Filter.Tendsto (fun n : ℕ ↦ (m n 0 : ℝ) / (n : ℝ)) Filter.atTop (nhds R₁) ∧
        Filter.Tendsto (fun n : ℕ ↦ (m n 1 : ℝ) / (n : ℝ)) Filter.atTop (nhds R₂) ∧
        ∀ i : Fin 2, Filter.Tendsto (fun n : ℕ ↦ (code n).decodingErrorProb P_G ε hε0 hε1 i)
          Filter.atTop (nhds 0) := by
  rfl

/-- The set of achievable rate pairs $(R_1, R_2) \in \mathbb{R}^2$. -/
def achievableRateSet (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | IsAchievableRatePair P_G ε hε0 hε1 R.1 R.2}

/-- Definitional unfolding of `achievableRateSet`. -/
lemma achievableRateSet_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    achievableRateSet P_G ε hε0 hε1 = {R : ℝ × ℝ | IsAchievableRatePair P_G ε hε0 hε1 R.1 R.2} := by
  rfl

@[simp, grind =] lemma mem_achievableRateSet_iff (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (R : ℝ × ℝ) :
    R ∈ achievableRateSet P_G ε hε0 hε1 ↔ IsAchievableRatePair P_G ε hε0 hε1 R.1 R.2 := by
  rfl

/-- Operational capacity region $\mathcal{C}$ defined as the topological closure of the set of
achievable rate pairs (Section II, line 222). -/
def capacityRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) : Set (ℝ × ℝ) :=
  closure (achievableRateSet P_G ε hε0 hε1)

/-- Definitional unfolding of `capacityRegion`. -/
lemma capacityRegion_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    capacityRegion P_G ε hε0 hε1 = closure (achievableRateSet P_G ε hε0 hε1) := by rfl

theorem achievableRateSet_subset_capacityRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    achievableRateSet P_G ε hε0 hε1 ⊆ capacityRegion P_G ε hε0 hε1 :=
  subset_closure

theorem isClosed_capacityRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    IsClosed (capacityRegion P_G ε hε0 hε1) :=
  isClosed_closure

end OperationalBlockCodes

end Papers.arxiv_2104_13556

end
