module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Jaimin Shah, Martina
   Cardone, Christina Fragouli, Wei Mao, Hosein Nikopour, Rath Vannithamby, "Achieving Low
   Latency at Low Outage: Multilevel Coding for mmWave Channels", arXiv:2402.06941 (v1),
   https://arxiv.org/abs/2402.06941v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Core Definitions for Multilevel Coding over mmWave Blockage Channels

This module defines the discrete-time Poisson-arrival constant-duration blockage model, the
closed-form single-path and multi-path packet reception probability mass functions (PMFs), the
performance metrics (outage probability, average information rate, and delay), and the symmetric
multilevel coding (`MC`), low-complexity (`MC-RC`), and baseline (`EC-RO`) schemes from
Dogan et al., *Achieving Low Latency at Low Outage: Multilevel Coding for mmWave Channels*
(`arXiv:2402.06941v1`).
-/

namespace Papers.arxiv_2402_06941

public section

open scoped BigOperators ENNReal

/-! ## 1. Discrete-Time Blockage Arrival and Slot-Loss Model (Sections II–III) -/

/-- Per-slot new-blockage probability `ε_j = 1 - exp (-α_j)` under a Poisson blocker arrival
process with intensity `α_j` per TTI (`eq:eps_alpha`, Section III). -/
noncomputable def slotBlockageProb (α : ℝ) : ℝ :=
  1 - Real.exp (-α)

theorem slotBlockageProb_def (α : ℝ) :
    slotBlockageProb α = 1 - Real.exp (-α) := by
  unfold slotBlockageProb; rfl

theorem slotBlockageProb_nonneg {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ slotBlockageProb α := by
  rw [slotBlockageProb_def]
  have h1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem slotBlockageProb_lt_one (α : ℝ) :
    slotBlockageProb α < 1 := by
  rw [slotBlockageProb_def]
  have hpos : 0 < Real.exp (-α) := Real.exp_pos (-α)
  linarith

theorem slotBlockageProb_le_one (α : ℝ) :
    slotBlockageProb α ≤ 1 :=
  le_of_lt (slotBlockageProb_lt_one α)

theorem slotBlockageProb_pos {α : ℝ} (hα : 0 < α) :
    0 < slotBlockageProb α := by
  rw [slotBlockageProb_def]
  have h1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Binary trace of new blockage initiations over the `L - 1` preceding slots and `T` current
code slots (`Appendix B`, Fig. 6). Index `s = L - 1 + k` corresponds to current slot `k`. -/
abbrev BlockageTrace (L T : ℕ) : Type :=
  Fin (L - 1 + T) → Bool

/-- Current slot `k : Fin T` (global index `L - 1 + k`) is blocked if at least one new blockage
event initiated during the `L` consecutive slots `[k, L - 1 + k]`. -/
def isSlotBlocked {L T : ℕ} (ω : BlockageTrace L T) (k : Fin T) : Prop :=
  ∃ s : Fin (L - 1 + T), k.1 ≤ s.1 ∧ s.1 ≤ L - 1 + k.1 ∧ ω s = true

theorem isSlotBlocked_iff {L T : ℕ} (ω : BlockageTrace L T) (k : Fin T) :
    isSlotBlocked ω k ↔
      ∃ s : Fin (L - 1 + T), k.1 ≤ s.1 ∧ s.1 ≤ L - 1 + k.1 ∧ ω s = true := by
  unfold isSlotBlocked; rfl

instance instDecidableIsSlotBlocked {L T : ℕ} (ω : BlockageTrace L T) (k : Fin T) :
    Decidable (isSlotBlocked ω k) :=
  decidable_of_iff _ (isSlotBlocked_iff ω k).symm

/-- Number of unblocked time slots (received packets) in `[1 : T]` for trace `ω`. -/
def receivedPackets {L T : ℕ} (ω : BlockageTrace L T) : ℕ :=
  (Finset.univ.filter fun k : Fin T => ¬ isSlotBlocked ω k).card

theorem receivedPackets_def {L T : ℕ} (ω : BlockageTrace L T) :
    receivedPackets ω = (Finset.univ.filter fun k : Fin T => ¬ isSlotBlocked ω k).card := by
  unfold receivedPackets; rfl

theorem receivedPackets_le {L T : ℕ} (ω : BlockageTrace L T) :
    receivedPackets ω ≤ T := by
  rw [receivedPackets_def]
  calc
    (Finset.univ.filter fun k : Fin T => ¬ isSlotBlocked ω k).card ≤
        (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
    _ = T := Finset.card_fin T

/-- Product Bernoulli(`ε`) probability weight of a blockage trace `ω : BlockageTrace L T`. -/
def traceWeight (ε : ℝ) {L T : ℕ} (ω : BlockageTrace L T) : ℝ :=
  ∏ s : Fin (L - 1 + T), if ω s then ε else 1 - ε

theorem traceWeight_def (ε : ℝ) {L T : ℕ} (ω : BlockageTrace L T) :
    traceWeight ε ω = ∏ s : Fin (L - 1 + T), if ω s then ε else 1 - ε := by
  unfold traceWeight; rfl

/-- Probability of a decidable event `P` on `BlockageTrace L T` under i.i.d. Bernoulli(`ε`)
blockage arrivals. -/
def traceEventProb (ε : ℝ) {L T : ℕ} (P : BlockageTrace L T → Prop) [DecidablePred P] : ℝ :=
  ∑ ω ∈ Finset.univ.filter P, traceWeight ε ω

theorem traceEventProb_def (ε : ℝ) {L T : ℕ} (P : BlockageTrace L T → Prop) [DecidablePred P] :
    traceEventProb ε P = ∑ ω ∈ Finset.univ.filter P, traceWeight ε ω := by
  unfold traceEventProb; rfl

/-! ## 2. Single-Path Closed-Form PMF and Multi-Path Convolution (Proposition 1) -/

/-- Closed-form probability `P_{X_j}(0)` of receiving zero packets in `T` time slots when
`L ≥ T` (`Proposition 1`, first bullet). -/
def singlePathZeroProb (T L : ℕ) (ε : ℝ) : ℝ :=
  ε + ∑ i ∈ Finset.Icc 1 T, (1 - ε) ^ i * ε ^ min (T - i) 1 * (1 - (1 - ε) ^ (L - i))

theorem singlePathZeroProb_def (T L : ℕ) (ε : ℝ) :
    singlePathZeroProb T L ε =
      ε + ∑ i ∈ Finset.Icc 1 T, (1 - ε) ^ i * ε ^ min (T - i) 1 * (1 - (1 - ε) ^ (L - i)) := by
  unfold singlePathZeroProb; rfl

/-- Closed-form probability `P_{X_j}(r)` of receiving `0 < r ≤ T` packets in `T` time slots
when `L ≥ T` (`Proposition 1`, second bullet). -/
def singlePathPosProb (T L : ℕ) (ε : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 0 (T - r),
    (1 - ε) ^ (r + i) * ε ^ min (T - r - i) 1 * (1 - ε) ^ (L - 1 - i) * ε ^ min i 1

theorem singlePathPosProb_def (T L : ℕ) (ε : ℝ) (r : ℕ) :
    singlePathPosProb T L ε r =
      ∑ i ∈ Finset.Icc 0 (T - r),
        (1 - ε) ^ (r + i) * ε ^ min (T - r - i) 1 * (1 - ε) ^ (L - 1 - i) * ε ^ min i 1 := by
  unfold singlePathPosProb; rfl

/-- Full piecewise formula `P_{X_j}(r)` on `ℕ` (supported on `[0 : T]`). -/
def singlePathPMFFun (T L : ℕ) (ε : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then singlePathZeroProb T L ε
  else if r ≤ T then singlePathPosProb T L ε r
  else 0

@[simp]
theorem singlePathPMFFun_zero (T L : ℕ) (ε : ℝ) :
    singlePathPMFFun T L ε 0 = singlePathZeroProb T L ε := by
  simp [singlePathPMFFun]

@[simp]
theorem singlePathPMFFun_pos_of_le {T L r : ℕ} (hr0 : 0 < r) (hrT : r ≤ T) (ε : ℝ) :
    singlePathPMFFun T L ε r = singlePathPosProb T L ε r := by
  simp [singlePathPMFFun, Nat.ne_of_gt hr0, hrT]

@[simp]
theorem singlePathPMFFun_of_gt {T L r : ℕ} (hrT : T < r) (ε : ℝ) :
    singlePathPMFFun T L ε r = 0 := by
  have hr0 : r ≠ 0 := by omega
  have hnot : ¬ r ≤ T := not_le_of_gt hrT
  simp [singlePathPMFFun, hr0, hnot]

/-- Discrete convolution `p * q` of two `ℕ`-valued probability mass functions (`eq:P_X`). -/
noncomputable def pmfConv (p q : PMF ℕ) : PMF ℕ :=
  p.bind fun a => q.bind fun b => PMF.pure (a + b)

theorem pmfConv_def (p q : PMF ℕ) :
    pmfConv p q = p.bind fun a => q.bind fun b => PMF.pure (a + b) := by
  unfold pmfConv; rfl

/-- Total received packet PMF `P_X = P_{X_1} * ... * P_{X_H}` over `H` independent edge-disjoint
paths (`eq:P_X`, Section III). -/
noncomputable def multiPathPMF : (H : ℕ) → (Fin H → PMF ℕ) → PMF ℕ
  | 0, _ => PMF.pure 0
  | H + 1, P => pmfConv (P 0) (multiPathPMF H (fun j => P j.succ))

@[simp]
theorem multiPathPMF_zero (P : Fin 0 → PMF ℕ) :
    multiPathPMF 0 P = PMF.pure 0 := by
  simp [multiPathPMF]

@[simp]
theorem multiPathPMF_succ (H : ℕ) (P : Fin (H + 1) → PMF ℕ) :
    multiPathPMF (H + 1) P = pmfConv (P 0) (multiPathPMF H (fun j => P j.succ)) := by
  simp [multiPathPMF]

/-! ## 3. Performance Metrics and Coding Schemes (Definitions 1–3, Sections II & IV) -/

/-- Transmission delay `T * t_d` for code duration `T` slots of TTI `t_d` (`Section II-3`). -/
def transmissionDelay (T : ℕ) (t_d : ℝ) : ℝ :=
  (T : ℝ) * t_d

theorem transmissionDelay_def (T : ℕ) (t_d : ℝ) :
    transmissionDelay T t_d = (T : ℝ) * t_d := by
  unfold transmissionDelay; rfl

/-- Outage probability `P_{out} = P(X < k)` of an erasure code `(n, k)` (`Definition 1`,
`eq:Pout`). -/
noncomputable def outageProb (P : PMF ℕ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, (P r).toReal

theorem outageProb_def (P : PMF ℕ) (k : ℕ) :
    outageProb P k = ∑ r ∈ Finset.range k, (P r).toReal := by
  unfold outageProb; rfl

@[simp]
theorem outageProb_zero (P : PMF ℕ) :
    outageProb P 0 = 0 := by
  simp [outageProb]

theorem outageProb_nonneg (P : PMF ℕ) (k : ℕ) :
    0 ≤ outageProb P k :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem outageProb_mono (P : PMF ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    outageProb P k₁ ≤ outageProb P k₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ => ENNReal.toReal_nonneg

/-- Reliability `1 - P_{out} = P(X ≥ k)` of an erasure code `(n, k)`. -/
noncomputable def successProb (P : PMF ℕ) (k : ℕ) : ℝ :=
  1 - outageProb P k

theorem successProb_def (P : PMF ℕ) (k : ℕ) :
    successProb P k = 1 - outageProb P k := by
  unfold successProb; rfl

@[simp]
theorem successProb_zero (P : PMF ℕ) :
    successProb P 0 = 1 := by
  simp [successProb]

theorem successProb_anti (P : PMF ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    successProb P k₂ ≤ successProb P k₁ := by
  have h := outageProb_mono P hk
  linarith [successProb_def P k₁, successProb_def P k₂]

/-- Average information rate `R_{E,(n,k)} = (k / n) * (1 - P_{out})` of an erasure code `(n, k)`
(`Definition 2`, `eq:average_rate_singlecode`). -/
noncomputable def erasureAvgRate (P : PMF ℕ) (n k : ℕ) : ℝ :=
  ((k : ℝ) / (n : ℝ)) * (1 - outageProb P k)

theorem erasureAvgRate_def (P : PMF ℕ) (n k : ℕ) :
    erasureAvgRate P n k = ((k : ℝ) / (n : ℝ)) * (1 - outageProb P k) := by
  unfold erasureAvgRate; rfl

/-- Instantaneous information rate `\sum_{i=1}^r (i / (HT)) f_i` achieved by a symmetric
multilevel code with packet fractions `f` when `r` packets are received (`Section IV`). -/
noncomputable def mcInstRate {H T : ℕ} (f : Fin (H * T) → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin (H * T), if i.1 + 1 ≤ r then ((i.1 + 1 : ℝ) / (H * T : ℝ)) * f i else 0

theorem mcInstRate_def {H T : ℕ} (f : Fin (H * T) → ℝ) (r : ℕ) :
    mcInstRate f r =
      ∑ i : Fin (H * T), if i.1 + 1 ≤ r then ((i.1 + 1 : ℝ) / (H * T : ℝ)) * f i else 0 := by
  unfold mcInstRate; rfl

@[simp]
theorem mcInstRate_zero {H T : ℕ} (f : Fin (H * T) → ℝ) :
    mcInstRate f 0 = 0 := by
  simp [mcInstRate]

/-- Average information rate `R_{MC} = \sum_{i \in [1:HT]} f_i P(X ≥ i) (i / (HT))` of a
symmetric multilevel code (`Definition 3`, `eq:avg_rate_mc`). -/
noncomputable def mcAvgRate {H T : ℕ} (P : PMF ℕ) (f : Fin (H * T) → ℝ) : ℝ :=
  ∑ i : Fin (H * T), f i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ))

theorem mcAvgRate_def {H T : ℕ} (P : PMF ℕ) (f : Fin (H * T) → ℝ) :
    mcAvgRate P f =
      ∑ i : Fin (H * T), f i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ)) := by
  unfold mcAvgRate; rfl

/-! ## 4. Packet-Fraction Optimization, MC-RC, and EC-RO (Sections IV–V) -/

/-- Objective function `\sum_{i \in [1:HT]} (i / (HT)) P(X ≥ i) f_i - μ ‖f‖₂²` of the packet
fraction selection problem (`symmetric_optimization`, `Section IV-A`). -/
noncomputable def mcObjective {H T : ℕ} (P : PMF ℕ) (μ : ℝ) (f : Fin (H * T) → ℝ) : ℝ :=
  mcAvgRate P f - μ * ∑ i : Fin (H * T), (f i) ^ 2

theorem mcObjective_def {H T : ℕ} (P : PMF ℕ) (μ : ℝ) (f : Fin (H * T) → ℝ) :
    mcObjective P μ f = mcAvgRate P f - μ * ∑ i : Fin (H * T), (f i) ^ 2 := by
  unfold mcObjective; rfl

@[simp]
theorem mcObjective_zero_mu {H T : ℕ} (P : PMF ℕ) (f : Fin (H * T) → ℝ) :
    mcObjective P 0 f = mcAvgRate P f := by
  simp [mcObjective]

/-- Standard probability simplex `{f | f ≥ 0 ∧ \sum_i f_i = 1}` of valid packet fraction
allocations over `[1 : HT]`. -/
def mcSimplex (H T : ℕ) : Set (Fin (H * T) → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

theorem mem_mcSimplex_iff {H T : ℕ} {f : Fin (H * T) → ℝ} :
    f ∈ mcSimplex H T ↔ (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 := by
  unfold mcSimplex; rfl

/-- Canonical `H`-code support `{j * T | j \in [1 : H]}` for the low-complexity scheme `MC-RC`
(`Section IV-B`). -/
def mcrcSupport (H T : ℕ) : Finset (Fin (H * T)) :=
  (Finset.Icc 1 H).biUnion fun j =>
    Finset.univ.filter fun i : Fin (H * T) => i.1 + 1 = j * T

theorem mem_mcrcSupport_iff {H T : ℕ} {i : Fin (H * T)} :
    i ∈ mcrcSupport H T ↔ ∃ j ∈ Finset.Icc 1 H, i.1 + 1 = j * T := by
  unfold mcrcSupport
  simp

/-- Feasible packet fractions supported on a chosen subset `S` of erasure codes (`MC-RC`,
`Section IV-B`). -/
def mcrcSimplex {H T : ℕ} (S : Finset (Fin (H * T))) : Set (Fin (H * T) → ℝ) :=
  {f ∈ mcSimplex H T | ∀ i ∉ S, f i = 0}

theorem mem_mcrcSimplex_iff {H T : ℕ} {S : Finset (Fin (H * T))} {f : Fin (H * T) → ℝ} :
    f ∈ mcrcSimplex S ↔ f ∈ mcSimplex H T ∧ ∀ i ∉ S, f i = 0 := by
  unfold mcrcSimplex; rfl

/-- Erasure code indices `k \in [1 : HT]` satisfying the outage threshold `P(X < k) ≤ γ`
(`EC-RO`, `Section V`). -/
noncomputable def ecroFeasible (P : PMF ℕ) (H T : ℕ) (γ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (H * T)).filter fun k => outageProb P k ≤ γ

theorem mem_ecroFeasible_iff {P : PMF ℕ} {H T : ℕ} {γ : ℝ} {k : ℕ} :
    k ∈ ecroFeasible P H T γ ↔ k ∈ Finset.Icc 1 (H * T) ∧ outageProb P k ≤ γ := by
  unfold ecroFeasible
  simp

/-- Erasure code index `k^*` selected by `EC-RO`: the largest `k \in [1 : HT]` with
`P(X < k) ≤ γ`, or `1` if all codes exceed `γ` (`Section V`). -/
noncomputable def ecroIndex (P : PMF ℕ) (H T : ℕ) (γ : ℝ) : ℕ :=
  if h : (ecroFeasible P H T γ).Nonempty then (ecroFeasible P H T γ).max' h else 1

theorem ecroIndex_def (P : PMF ℕ) (H T : ℕ) (γ : ℝ) :
    ecroIndex P H T γ =
      if h : (ecroFeasible P H T γ).Nonempty then (ecroFeasible P H T γ).max' h else 1 := by
  unfold ecroIndex; rfl

/-- Information rate `R_{EC-RO} = k^* / (HT)` of the selected `EC-RO` erasure code (`Section V`). -/
noncomputable def ecroRate (P : PMF ℕ) (H T : ℕ) (γ : ℝ) : ℝ :=
  (ecroIndex P H T γ : ℝ) / (H * T : ℝ)

theorem ecroRate_def (P : PMF ℕ) (H T : ℕ) (γ : ℝ) :
    ecroRate P H T γ = (ecroIndex P H T γ : ℝ) / (H * T : ℝ) := by
  unfold ecroRate; rfl

/-- Feasible packet fractions satisfying the `Section V` QoS constraint
`f_{k^*} ≥ R / R_{EC-RO}` for the highest-priority source sequence. -/
noncomputable def mcQoSSimplex (P : PMF ℕ) (H T : ℕ) (γ R : ℝ) : Set (Fin (H * T) → ℝ) :=
  {f ∈ mcSimplex H T |
    ∀ i : Fin (H * T), i.1 + 1 = ecroIndex P H T γ → R / ecroRate P H T γ ≤ f i}

theorem mem_mcQoSSimplex_iff {P : PMF ℕ} {H T : ℕ} {γ R : ℝ} {f : Fin (H * T) → ℝ} :
    f ∈ mcQoSSimplex P H T γ R ↔
      f ∈ mcSimplex H T ∧
        ∀ i : Fin (H * T), i.1 + 1 = ecroIndex P H T γ → R / ecroRate P H T γ ≤ f i := by
  unfold mcQoSSimplex; rfl

end

end Papers.arxiv_2402_06941
