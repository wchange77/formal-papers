# Topological Content Delivery with Feedback and Random Receiver Cache (`arXiv:2104.13556v1`)

## Source & Attribution

- **Title**: *Topological Content Delivery with Feedback and Random Receiver Cache*
- **Author(s)**: Alireza Vahid
- **Copyright**: Copyright © 2021 Alireza Vahid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13556 (`arXiv:2104.13556v1`); DOI: https://doi.org/10.1109/JSAIT.2021.3126209; IEEE Journal on Selected Areas in Information Theory 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Mathematical Scope

This directory contains a complete Lean 4 formalization of Alireza Vahid, *"Topological Content Delivery with Feedback and Random Receiver Cache"*, `arXiv:2104.13556v1` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper investigates content delivery in a two-user binary erasure interference channel with altering network topology, unit-delay channel state information at the transmitters (delayed CSIT), and random receiver cache side-information in which receiver $\mathsf{Rx}_i$ has a priori access to an i.i.d. Bernoulli$(1 - \epsilon_i)$ fraction of the $m_{\bar{i}}$ binary packets of message $W_{\bar{i}}$ intended for receiver $\mathsf{Rx}_{\bar{i}}$ ($\bar{i} = 3 - i$) and transmitter $\mathsf{Tx}_i$ knows which part $W_{i|\bar{i}}$ of its own message is cached at $\mathsf{Rx}_{\bar{i}}$.

- **Sections II, III.A, and IV (Operational Channel Model, Fano's Inequality, and Converse Bounds)**:
  Formalized on finite-blocklength delayed-CSIT block codes (`DelayedCSITBlockCode`) with uniform $m_i$-bit messages and independent i.i.d. Bernoulli$(1 - \epsilon_{\bar{i}})$ erasure side-channel cache masks (Section II, Remark 2; as in Section II line 180, receivers observe full instantaneous CSI including both forward-channel states $G^n$ and the independent side-channel erasure masks), joint product probability mass functions (`codeJointPMF`), base-$2$ discrete Shannon entropy and conditional entropy (`pmfEntropy2`, `rvEntropy2`, `rvCondEntropy2`) backed by `PaperLib.InformationTheory.Entropy.{Shannon,SourceCoding,Conditional}`, Fano's inequality proved directly from `decodingErrorProb`, and the operational capacity region (`capacityRegion`). Both Theorem 3 (`THM:Leakage_BIC`, the delayed-CSIT erasure entropy leakage inequality) and Theorem 1 (`THM:Capacity_Out_EICwCache`, $\mathcal{C} \subseteq \mathcal{C}^{\mathrm{out}}$ for arbitrary $P_G$ and $\epsilon \in [0, 1]^2$) are proved from first principles, alongside the symmetric specialization, Remark 3, and the Figures 2–3 sum-rate dominance comparisons.
- **Sections III.B and V (Four-Topology Model and Operational Achievability)**:
  Formalizes the four-topology channel distribution (`fourTopologyPMF` on topologies $A, B, C, D$ with probabilities $(1-\delta)^2, \delta(1-\delta), \delta(1-\delta), \delta^2$), its erasure probabilities and specialization of $\mathcal{C}^{\mathrm{out}}$ (`symmOuterBoundRegion`), operational structural properties of `capacityRegion` (zero-rate achievability, user-swap symmetry, downward closure, time-sharing convexity, and monotone-subsequence padding), the achievability thresholds (`sumCapacityThreshold` and `capacityRegionThreshold`) and golden-ratio crossover $\delta = (3 - \sqrt{5})/2$, extreme points (`maxSumRatePoint`, `cornerPoint1`, `cornerPoint2`) and polygon hull sufficiency, exact $\mathbb{F}_2$ XOR multicast recovery, motivating example ($\delta = 1/5, \epsilon = 2/3$), random $\mathbb{F}_2$-linear broadcast / MAC-with-side-information / superposition / no-cache MAC existence theorems, three-stage delayed-CSIT operational block codes, Theorem 2 Part 1 (`theorem2_sumCapacity_achievable`, proving operational sum-capacity achievability for all $0 \le \delta \le 1$ and $\epsilon \ge \mathrm{sumCapacityThreshold}\,\delta$), Theorem 2 Part 2 (`theorem2_capacityRegion_achievable`, proving $\mathcal{C} = \mathcal{C}^{\mathrm{out}}$ for all $0 \le \delta < 1$ and $\epsilon \ge \mathrm{capacityRegionThreshold}\,\delta$), and the Section V.C violated-condition analysis at $\delta = 1/2, \epsilon = 3/4$.

---

## Module Structure

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2104_13556.lean` | Re-exports all paper modules |
| Section II (`Section:Problem_EICwCache`) | `Papers/arxiv_2104_13556/ChannelModel.lean` | Two-user involution `otherUser`, `ChannelState`, `linkErasureProb`, `rxErasureProb`, `txErasureProb`, `indepChannelPMF`, `receivedSignal`, base-$2$ Shannon entropy on `PMF`, Remark 2 erasure side-channel `cacheOutput` / `singleBitSideChannelPMF` / `bernoulliSideChannelPMF`, `DelayedCSITBlockCode`, `codeJointPMF`, `decodingErrorProb`, `IsAchievableRatePair`, `capacityRegion` |
| Section IV foundation | `Papers/arxiv_2104_13556/EntropyCalculus.lean` | Base-$2$ conditional entropy chain rule, subadditivity, data-processing inequality, $n$-letter trajectory chain rule, product-distribution factorizations, Fano's inequality (`rvCondEntropy2_le_one_add_mul_log2_card`), exact cache entropy splitting (`rvCondEntropy2_cacheSideInfo_given_mask`), deterministic output trajectory vanishing (Eq. (30)), side-information removal inequality (Eq. (32)), slot-$t$ product decomposition `codeJointPMF_splitSlotEquiv` |
| Section III.A (`Section:Main_EIC`) & Section IV (`Section:Converse_EIC`) | `Papers/arxiv_2104_13556/Converse.lean` | Leakage coefficient `leakageCoeff` (Eq. (13)), outer-bound region `outerBoundRegion` (Eq. (12)), symmetric specialization `symmOuterBoundRegion` (Eq. (14)), Remark 3 (`remark3_symmOuterBoundRegion_eq_parallelErasureRegion`), Figure 2/3 comparisons, single-slot and multi-slot leakage bounds, Theorem 3 (`DelayedCSITBlockCode.theorem3_leakage_bound`), Theorem 1 (`theorem1_capacityRegion_subset_outerBoundRegion`) |
| Section III.B & Section V primitives | `Papers/arxiv_2104_13556/CodingPrimitives.lean` | Four-topology channel states `topologyA`–`topologyD`, `fourTopologyPMF` (Eq. (16)), user-swap symmetry (`swapCode`, `mem_capacityRegion_swap`), downward closure (`capacityRegion_downward_closed`), time-sharing convexity (`concatCode`, `convex_capacityRegion`), idle-slot padding (`padSlotsCode`, `isAchievableRatePair_of_subseq`) |
| Section III.B & Section V geometry | `Papers/arxiv_2104_13556/AchievabilityGeometry.lean` | Four-topology outer bound (`outerBoundRegion_fourTopologyPMF`, Eq. (17)), $\delta = 1$ collapse, thresholds `sumCapacityThreshold` and `capacityRegionThreshold` (Eqs. (18)–(21), (39)), golden-ratio regime, extreme points (`maxSumRatePoint`, `cornerPoint1`, `cornerPoint2`), polygon extreme-point sufficiency, XOR multicast recovery (`rx1DecodeMulticast`, `rx2DecodeMulticast`), motivating example ($\delta = 1/5, \epsilon = 2/3$), three-phase duration and Type-I Bernstein error-decay calculus, corner-point superposition calculus, Section V.C analysis ($\delta = 1/2, \epsilon = 3/4$) |
| Section V coding lemmas | `Papers/arxiv_2104_13556/LinearCoding.lean` | Chebyshev concentration on `PMF.pi` and random $\mathbb{F}_2$-linear existence theorems for broadcast (`exists_linearBroadcastMatrix`), MAC-with-side-information (`exists_linearMACWithSideInfo`), superposition (`exists_linearSuperpositionCode`), and no-cache MAC (`exists_linearNoCacheMACCode`) |
| Section V Phase 1 helpers | `Papers/arxiv_2104_13556/Phase1Helpers.lean` | Causal non-$D$ slot indexing, cached/uncached index splitting, `codeJointPMF` marginal concentration bounds, and Phase 1 topology-count helpers |
| Section V three-stage architecture | `Papers/arxiv_2104_13556/Phase1Coding.lean` | Generic causal three-stage `DelayedCSITBlockCode` constructor (`threeStageCode`), Phase 1 uncoded transmission and message reconstruction, and asymptotic error-decay lemmas |
| Section V.A & V.B.1 | `Papers/arxiv_2104_13556/SumRateAchievability.lean` | Motivating-example identities, operational achievability of `maxSumRatePoint δ ε` for $0 \le \delta \le 1/2$ (`maxSumRatePoint_mem_capacityRegion`), no-cache ($\epsilon = 1$) operational achievability for all $0 \le \delta < 1$ (`noCache_sumCapacity_achievable`), and combined operational sum-capacity achievability (`sumCapacity_achievable_operational`) |
| Section V.B.2 | `Papers/arxiv_2104_13556/RegionAchievability.lean` | Operational achievability of the asymmetric corner points (`cornerPoint2_mem_capacityRegion`, `cornerPoint1_mem_capacityRegion`) for all $0 \le \delta < 1$ and $\epsilon \ge \mathrm{capacityRegionThreshold}\,\delta$ |
| Section III.B (`Section:MainAch`) | `Papers/arxiv_2104_13556/Achievability.lean` | Operational Theorem 2 assembly (`theorem2_sumCapacity_achievable`, `theorem2_capacityRegion_achievable`) and concrete intended-domain non-vacuity witnesses |

---

## Formalization Notes

The notes below record minor statement and display discrepancies identified while formalizing Alireza Vahid, *"Topological Content Delivery with Feedback and Random Receiver Cache"*, `arXiv:2104.13556v1` (`main.tex`). None of these items affect the main theorems (Theorems 1, 2, and 3) of the paper.

---

### 1. Section III.A, Line 281 (Figure 2 Sum-Rate Dominance Threshold for $\epsilon = 1/2$)

- **Source location**: `main.tex`, Section III.A, line 281 (discussion of Eq. (15) / `` and Figure 2 / ``).
- **Source text**:
  > *"For instance, for $\epsilon = 1/2$, when $(1-\delta) \le (-1+\sqrt{3})/2$, the parallel erasure bounds are dominant and when $(1-\delta) \ge (-1+\sqrt{3})/2$, the bounds in (15) are dominant."*
- **Mathematical note**:
  By Remark 3 (``, lines 263–266), the parallel non-interfering erasure sum-rate bound $2(1 - \delta)$ dominates (is less than or equal to) the Eq. (15) sum-rate bound $\frac{2(1 + \delta)(1 - \delta^2)}{1 + \delta + \epsilon}$ on $\delta \in [0, 1)$ if and only if $\epsilon \le \delta(1 + \delta)$. At $\epsilon = 1/2$, solving $\delta(1 + \delta) \ge 1/2$ for $\delta \in [0, 1)$ yields
  $$\delta \ge \frac{-1 + \sqrt{3}}{2} \approx 0.3660.$$
  In terms of the active-link probability $1 - \delta$ plotted on the horizontal axis of Figure 2, the crossover point is therefore
  $$1 - \delta \le 1 - \frac{-1 + \sqrt{3}}{2} = \frac{3 - \sqrt{3}}{2} \approx 0.6340,$$
  consistent with the plotted curve intersection in Figure 2. Writing $(1 - \delta)$ in place of $\delta$ on the left-hand side of $(-1 + \sqrt{3})/2$ shifts the threshold to $0.3660$.
- **Lean counterexample and amended statement (`Papers/arxiv_2104_13556/Converse.lean`)**:
  - `Papers.arxiv_2104_13556.figure2_sumRate_dominance_half_counterexample`: exhibits $\delta = 1/2 \in [0, 1)$, where $1 - \delta = 1/2 > (-1 + \sqrt{3})/2$, yet the parallel sum-rate bound $2(1 - \delta) = 1$ is strictly smaller than (and hence still dominates) the Eq. (15) sum-rate bound $\frac{2(1 + \delta)(1 - \delta^2)}{1 + \delta + 1/2} = \frac{9}{8}$.
  - `Papers.arxiv_2104_13556.figure2_sumRate_dominance_half`: proves the exact equivalence
    $$2(1 - \delta) \le \frac{2(1 + \delta)(1 - \delta^2)}{1 + \delta + 1/2} \iff 1 - \delta \le \frac{3 - \sqrt{3}}{2}$$
    for all $\delta \in [0, 1)$.

---

### 2. Section V.A, Line 533 (Factor of $2$ in the Motivating Example Display Eq. (37) for $t_{\mathrm{total}}$)

- **Source location**: `main.tex`, Section V.A (``), line 533, Eq. (37) (motivating example at $\delta = 1/5, \epsilon = 2/3$).
- **Source text**:
  $$t_{\mathrm{total}} = \underbrace{\frac{\epsilon m}{1-\delta^2}}_{\text{initial phase}} + \underbrace{\frac{\epsilon (1-\delta)^2 m}{(1-\delta^2)^2}}_{\text{multicasting XORed bits}} \approx 1.62.$$
- **Mathematical note**:
  In Phase 2, *each* of the two transmitters has $\frac{\epsilon(1-\delta)^2 m}{1-\delta^2} = \frac{4}{9} m$ XORed bits to deliver to both receivers at the joint multicast sum-rate $1 - \delta^2 = \frac{24}{25}$, requiring a factor of $2$ in the Phase 2 duration (as explicitly written in the general Phase 2 duration formula at line 592, Eq. (44), $t_{\mathrm{P.2}} = \frac{2}{1-\delta^2}\left((1-\epsilon)m + \frac{\delta(1-\delta)\epsilon m}{1-\delta^2}\right)$, and in the total duration formula at line 611, Eq. (47)). At $\delta = 1/5, \epsilon = 2/3$:
  - Without the factor of $2$, the displayed sum evaluates to $\frac{25}{36} m + \frac{25}{54} m = \frac{125}{108} m \approx 1.1574 m$.
  - With the factor of $2$ from line 592, the total time evaluates to $\frac{25}{36} m + \frac{50}{54} m = \frac{175}{108} m \approx 1.6204 m$, which matches both the numerical approximation $1.62$ reported on line 533 and the reciprocal of the per-user rate $R_i = \frac{108}{175} \approx 0.6171 \approx 0.62$ on line 524 (Eq. (35)).
- **Lean counterexample and amended statement (`Papers/arxiv_2104_13556/AchievabilityGeometry.lean`)**:
  - `Papers.arxiv_2104_13556.motivatingExample_displayedEq37_ne_totalMulticastTime`: proves at $\delta = 1/5, \epsilon = 2/3$ that the unadjusted two-term sum in Eq. (37) equals $\frac{125}{108} m \ne \frac{175}{108} m$.
  - `Papers.arxiv_2104_13556.motivatingExample_totalMulticastTime`: proves that the two-user multicast duration equals $\frac{175}{108} m$ (within $10^{-3}$ of $1.62 m$) and yields per-user rate $\frac{m}{t_{\mathrm{total}}} = \frac{108}{175} = \mathrm{maxSumRateCoord}\,(1/5)\,(2/3)$.

---

### 3. Section V.C, Line 704 (Middle-Term Prefactor in the Violated-Condition Example Eq. (57))

- **Source location**: `main.tex`, Section V.C (``), line 704, Eq. (57) (example at $\delta = 1/2, \epsilon = 3/4$).
- **Source text**:
  $$t_{\mathrm{total}} = \underbrace{\frac{1}{1-.5^2} \times \frac{3m}{4}}_{\text{Phase 1}} + \underbrace{\frac{1}{1-.5^2} \times \frac{.5^2}{1-.5^2} \times \frac{3m}{4}}_{\text{Phase 2 multicast}} + \underbrace{\frac{2}{1-.5} \times \frac{1m}{4}}_{\text{Phase 3 point-to-point}} = \frac{9m}{4}.$$
- **Mathematical note**:
  Evaluating the three printed terms on the left-hand side of Eq. (57) at $\delta = 0.5$ gives
  $$\frac{4}{3} \cdot \frac{3m}{4} = m, \qquad \frac{4}{3} \cdot \frac{1}{3} \cdot \frac{3m}{4} = \frac{m}{3}, \qquad 4 \cdot \frac{m}{4} = m,$$
  whose sum is $m + \frac{m}{3} + m = \frac{7m}{3}$ (corresponding to sum-rate $\frac{2m}{7m/3} = \frac{6}{7} \approx 0.857$), whereas the stated right-hand side $\frac{9m}{4}$ is the sum $m + \frac{m}{4} + m$ obtained when the middle term is evaluated as the Phase 1 Topology-$A$ bit count $\frac{0.5^2}{1 - 0.5^2} \times \frac{3m}{4} = \frac{m}{4}$ without the leading $\frac{1}{1 - 0.5^2}$ factor. Under either value ($\frac{9m}{4}$ giving sum-rate $\frac{8}{9}$, or $\frac{7m}{3}$ giving sum-rate $\frac{6}{7}$), the qualitative conclusion of Section V.C holds: the achieved sum-rate is strictly less than both the no-cache achievable sum-rate $\frac{9}{10}$ and the outer-bound sum-rate $1$.
- **Lean counterexample and amended statement (`Papers/arxiv_2104_13556/AchievabilityGeometry.lean`)**:
  - `Papers.arxiv_2104_13556.violatedExample_displayedEq57_ne_statedTime`: proves at $\delta = 1/2, \epsilon = 3/4$ that the three printed left-hand terms of Eq. (57) sum to $\frac{7}{3} m \ne \frac{9}{4} m$, yielding sum-rate $\frac{6}{7} < \frac{8}{9}$.
  - `Papers.arxiv_2104_13556.violatedExample_statedSumRate`: proves that $m + \frac{m}{4} + m = \frac{9}{4} m$ yields sum-rate $\frac{8}{9} < \frac{9}{10} < 1$.
