module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishfaq Hussain, Janibul Bashir,
   "Mathematical Analysis of Path MTU Discovery With New Generation Networks", arXiv:2011.06935
   (v2), https://arxiv.org/abs/2011.06935. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operational Model and Time-Wastage Calculus for Path MTU Discovery

This module formalizes the mathematical model of Path MTU Discovery (PMTUD) time delay and
time wastage from Sections IV and V of Ishfaq Hussain and Janibul Bashir,
*"Mathematical Analysis of Path MTU Discovery With New Generation Networks"*
(`arXiv:2011.06935v2`), inside `namespace Papers.arxiv_2011_06935`.

## Main declarations

- **Network paths and delay parameters**:
  - `PmtudPath n`: a source-to-destination network path with `n` intermediate nodes (`n + 1` links
    `e_1, ..., e_{n+1}` with link MTUs `linkMtu : Fin (n + 1) → ℕ`) and initial packet size
    `initSize : ℕ`.
  - `AdmissiblePath path`: every link has a positive MTU and `initSize ≤ linkMtu 0`.
  - `HopDelays`: homogeneous per-hop data packet delay `fwdDelay` (`^p T_d`), per-hop ICMPv6
    Packet-Too-Big return delay `icmpDelay` (`^p T'_d`), and source fragmentation time `fragDelay`
    (`T_f`), with predicates `NonnegDelays` and `PositiveDelays`.
  - `TransHopDelays`: per-transmission heterogeneous forward and ICMPv6 hop delays
    `(T_{di}, T'_{di})`.
- **Operational PMTUD protocol execution**:
  - `pmtudExecute path`: simulates multi-round PMTUD packet transmissions from source to
    destination, returning the strictly increasing list of 1-based intermediate node indices
    `1 ≤ n_1 < ... < n_a ≤ n` where truncation occurs.
  - `pmtudFinalSize path`: packet size on the final successful transmission, proved to satisfy
    `pmtudFinalSize path ≤ path.linkMtu j` across all `n + 1` links (`pmtudFinalSize_le_linkMtu`).
  - `dropSetPath n S`, `worstCasePath n`, `singleDropPath n n₁ hn₁`, `multiDropPath n a drops
    hdrops`: canonical network realizations producing any prescribed strictly increasing drop
    sequence.
- **Time-wastage and total-delay functionals**:
  - `triangular n` (`S_n = ∑ k ∈ Icc 1 n, k = n(n+1)/2`), `singleDropWastage`,
    `listDropWastage`, `seqDropWastage`, `networkWastage`, `worstCaseWastage`,
    `expectedDeliveryTime`, `totalTransmissionTime`, `hetListWastage`.

## Source correspondence

- `math.tex` (`arXiv:2011.06935v2`):
  - Section IV (Table I, Figure 1, Sections IV-A and IV-B, lines 2--121): `PmtudPath`,
    `AdmissiblePath`, `HopDelays`, `TransHopDelays`, `pmtudExecute`, `networkWastage`,
    `expectedDeliveryTime`, `totalTransmissionTime`, `hetListWastage`.
  - Section V (Sections V-A through V-C, lines 123--338): `triangular`, `singleDropWastage`,
    `seqDropWastage`, `worstCaseWastage`, `StrictDropSeq`, `worstCasePath`, `singleDropPath`,
    `multiDropPath`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for verified notes and
counterexamples concerning statements in Sections V and VI of `arXiv:2011.06935v2`.
-/

public section

namespace Papers.arxiv_2011_06935

/-! ### 1. Network Paths, Delay Parameters, and Predicates -/

/-- A source-to-destination path with `n` intermediate nodes and `n + 1` links `e_1, ..., e_{n+1}`
(indexed `0` through `n`), carrying each link's MTU and the source's initial packet size. -/
@[ext]
structure PmtudPath (n : ℕ) where
  /-- Maximum transmission unit (in octets) of link `j` (`0 ≤ j ≤ n`). -/
  linkMtu : Fin (n + 1) → ℕ
  /-- Initial packet size (in octets) sent by the source node. -/
  initSize : ℕ

/-- A path configuration is **admissible** if every link has positive MTU and the initial packet
fits onto the first link `e_1` leaving the source node. -/
@[expose] def AdmissiblePath {n : ℕ} (path : PmtudPath n) : Prop :=
  (∀ j : Fin (n + 1), 0 < path.linkMtu j) ∧
    path.initSize ≤ path.linkMtu ⟨0, Nat.succ_pos n⟩

@[simp]
theorem admissiblePath_iff {n : ℕ} (path : PmtudPath n) :
    AdmissiblePath path ↔
      (∀ j : Fin (n + 1), 0 < path.linkMtu j) ∧
        path.initSize ≤ path.linkMtu ⟨0, Nat.succ_pos n⟩ :=
  Iff.rfl

/-- Homogeneous per-hop end-to-end delay parameters for PMTUD analysis: forward packet hop delay
`^P T_D`, ICMPv6 Packet-Too-Big return hop delay `^P T'_D`, and source fragmentation time `T_F`. -/
@[ext]
structure HopDelays where
  /-- Per-hop end-to-end delay `^P T_D` of the data packet. -/
  fwdDelay : ℝ
  /-- Per-hop end-to-end delay `^P T'_D` of the ICMPv6 Packet-Too-Big message. -/
  icmpDelay : ℝ
  /-- Packet fragmentation/resizing time `T_F` at the source node. -/
  fragDelay : ℝ

/-- Nonnegativity of homogeneous hop and fragmentation delays. -/
@[expose] def NonnegDelays (d : HopDelays) : Prop :=
  0 ≤ d.fwdDelay ∧ 0 ≤ d.icmpDelay ∧ 0 ≤ d.fragDelay

@[simp]
theorem nonnegDelays_iff (d : HopDelays) :
    NonnegDelays d ↔ 0 ≤ d.fwdDelay ∧ 0 ≤ d.icmpDelay ∧ 0 ≤ d.fragDelay :=
  Iff.rfl

theorem NonnegDelays.roundTrip_nonneg {d : HopDelays} (hd : NonnegDelays d) :
    0 ≤ d.fwdDelay + d.icmpDelay :=
  add_nonneg hd.1 hd.2.1

/-- Strict positivity of forward and ICMPv6 hop delays with nonnegative fragmentation time. -/
@[expose] def PositiveDelays (d : HopDelays) : Prop :=
  0 < d.fwdDelay ∧ 0 < d.icmpDelay ∧ 0 ≤ d.fragDelay

@[simp]
theorem positiveDelays_iff (d : HopDelays) :
    PositiveDelays d ↔ 0 < d.fwdDelay ∧ 0 < d.icmpDelay ∧ 0 ≤ d.fragDelay :=
  Iff.rfl

theorem PositiveDelays.nonneg {d : HopDelays} (hd : PositiveDelays d) : NonnegDelays d :=
  ⟨hd.1.le, hd.2.1.le, hd.2.2⟩

theorem PositiveDelays.roundTrip_pos {d : HopDelays} (hd : PositiveDelays d) :
    0 < d.fwdDelay + d.icmpDelay :=
  add_pos hd.1 hd.2.1

/-- Heterogeneous per-hop delays `(T_{Di}, T'_{Di})` for an individual failed transmission. -/
@[ext]
structure TransHopDelays where
  /-- Per-hop end-to-end delay `T_{Di}` of the data packet on transmission `i`. -/
  fwdDelay : ℝ
  /-- Per-hop end-to-end delay `T'_{Di}` of the ICMPv6 error packet on transmission `i`. -/
  icmpDelay : ℝ

/-- A sequence `drops : Fin a → ℕ` is a valid strictly increasing drop sequence along an `n`-node
path (`1 ≤ n_1 < n_2 < ... < n_a ≤ n`). -/
@[expose] def StrictDropSeq (n a : ℕ) (drops : Fin a → ℕ) : Prop :=
  (∀ i : Fin a, 1 ≤ drops i ∧ drops i ≤ n) ∧ StrictMono drops

@[simp]
theorem strictDropSeq_iff (n a : ℕ) (drops : Fin a → ℕ) :
    StrictDropSeq n a drops ↔
      (∀ i : Fin a, 1 ≤ drops i ∧ drops i ≤ n) ∧ StrictMono drops :=
  Iff.rfl

/-! ### 2. Triangular Numbers and Time-Wastage Functionals -/

/-- Sum of the first `n` positive integers `S_n = ∑ k ∈ Icc 1 n, k`. -/
@[expose] def triangular (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, k

theorem triangular_eq (n : ℕ) : triangular n = ∑ k ∈ Finset.Icc 1 n, k :=
  rfl

@[simp]
theorem triangular_zero : triangular 0 = 0 := by
  simp [triangular]

@[simp]
theorem triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  simp only [triangular]
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem two_mul_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [triangular_succ, mul_add, ih]
    ring

theorem triangular_cast_real (n : ℕ) :
    (triangular n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * (triangular n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_triangular n
  linarith

/-- Time wastage `k (^P T_D + ^P T'_D) + T_F` caused by a single packet truncation at intermediate
node `k` (`1 ≤ k ≤ n`). -/
@[expose] def singleDropWastage (d : HopDelays) (k : ℕ) : ℝ :=
  (k : ℝ) * (d.fwdDelay + d.icmpDelay) + d.fragDelay

@[simp]
theorem singleDropWastage_eq (d : HopDelays) (k : ℕ) :
    singleDropWastage d k = (k : ℝ) * (d.fwdDelay + d.icmpDelay) + d.fragDelay :=
  rfl

/-- Total time wastage accumulated over a list of dropping intermediate node indices. -/
@[expose] def listDropWastage (d : HopDelays) (drops : List ℕ) : ℝ :=
  (drops.map (singleDropWastage d)).sum

@[simp]
theorem listDropWastage_nil (d : HopDelays) : listDropWastage d [] = 0 := by
  simp [listDropWastage]

@[simp]
theorem listDropWastage_cons (d : HopDelays) (k : ℕ) (ks : List ℕ) :
    listDropWastage d (k :: ks) = singleDropWastage d k + listDropWastage d ks := by
  simp [listDropWastage]

theorem listDropWastage_append (d : HopDelays) (xs ys : List ℕ) :
    listDropWastage d (xs ++ ys) = listDropWastage d xs + listDropWastage d ys := by
  simp [listDropWastage]

/-- Total time wastage over an indexed drop sequence `drops : Fin a → ℕ`. -/
@[expose] def seqDropWastage (d : HopDelays) {a : ℕ} (drops : Fin a → ℕ) : ℝ :=
  ∑ i : Fin a, singleDropWastage d (drops i)

@[simp]
theorem seqDropWastage_eq (d : HopDelays) {a : ℕ} (drops : Fin a → ℕ) :
    seqDropWastage d drops = ∑ i : Fin a, singleDropWastage d (drops i) :=
  rfl

theorem listDropWastage_ofFn (d : HopDelays) {a : ℕ} (drops : Fin a → ℕ) :
    listDropWastage d (List.ofFn drops) = seqDropWastage d drops := by
  simp [listDropWastage, seqDropWastage, List.sum_ofFn]

/-- Worst-case total time wastage `S_n (^P T_D + ^P T'_D) + n T_F` over a path with `n`
intermediate nodes. -/
@[expose] def worstCaseWastage (n : ℕ) (d : HopDelays) : ℝ :=
  (triangular n : ℝ) * (d.fwdDelay + d.icmpDelay) + (n : ℝ) * d.fragDelay

@[simp]
theorem worstCaseWastage_eq (n : ℕ) (d : HopDelays) :
    worstCaseWastage n d =
      (triangular n : ℝ) * (d.fwdDelay + d.icmpDelay) + (n : ℝ) * d.fragDelay :=
  rfl

/-- Expected end-to-end delivery time `(n + 1) ^P T_D` on a successful transmission across `n`
intermediate nodes (`n + 1` links). -/
@[expose] def expectedDeliveryTime (n : ℕ) (d : HopDelays) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * d.fwdDelay

@[simp]
theorem expectedDeliveryTime_eq (n : ℕ) (d : HopDelays) :
    expectedDeliveryTime n d = ((n + 1 : ℕ) : ℝ) * d.fwdDelay :=
  rfl

/-- Heterogeneous time wastage for a list of `(nodePos, TransHopDelays)` failed transmissions. -/
@[expose] def hetListWastage (fragDelay : ℝ) (drops : List (ℕ × TransHopDelays)) : ℝ :=
  (drops.map fun p => (p.1 : ℝ) * (p.2.fwdDelay + p.2.icmpDelay) + fragDelay).sum

@[simp]
theorem hetListWastage_nil (fragDelay : ℝ) : hetListWastage fragDelay [] = 0 := by
  simp [hetListWastage]

@[simp]
theorem hetListWastage_cons (fragDelay : ℝ) (p : ℕ × TransHopDelays)
    (ps : List (ℕ × TransHopDelays)) :
    hetListWastage fragDelay (p :: ps) =
      (p.1 : ℝ) * (p.2.fwdDelay + p.2.icmpDelay) + fragDelay + hetListWastage fragDelay ps := by
  simp [hetListWastage]

/-! ### 3. Operational PMTUD Simulation Along a Network Path -/

/-- Finds the first intermediate node `i : Fin n` (`i ≥ k`) whose outgoing link MTU
`mtu (i + 1)` is strictly smaller than `pkt`. -/
@[expose] def firstTruncatingNodeFrom {n : ℕ} (mtu : Fin (n + 1) → ℕ)
    (pkt k : ℕ) : Option (Fin n) :=
  if hk : k < n then
    if mtu ⟨k + 1, Nat.succ_lt_succ hk⟩ < pkt then
      some ⟨k, hk⟩
    else
      firstTruncatingNodeFrom mtu pkt (k + 1)
  else
    none
termination_by n - k

private theorem firstTruncatingNodeFrom_lt {n : ℕ} {mtu : Fin (n + 1) → ℕ}
    {pkt k : ℕ} {i : Fin n} (h : firstTruncatingNodeFrom mtu pkt k = some i) :
    mtu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ < pkt := by
  unfold firstTruncatingNodeFrom at h
  split at h
  · split at h
    · cases h
      assumption
    · exact firstTruncatingNodeFrom_lt h
  · cases h
termination_by n - k

private theorem firstTruncatingNodeFrom_shift {n : ℕ} {mtu : Fin (n + 1) → ℕ}
    {pkt k : ℕ} (hk : k ≤ n)
    (hprev : ∀ m : ℕ, (hm : m < k) →
      pkt ≤ mtu ⟨m + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le hm hk)⟩) :
    firstTruncatingNodeFrom mtu pkt 0 = firstTruncatingNodeFrom mtu pkt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [ih hk' (fun m hm => hprev m (Nat.lt_succ_of_lt hm))]
    conv_lhs => unfold firstTruncatingNodeFrom
    have hkn : k < n := hk
    have hnot : ¬ mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩ < pkt :=
      Nat.not_lt.mpr (hprev k (Nat.lt_succ_self k))
    simp [hkn, hnot]

/-- Simulates multi-round PMTUD re-transmissions starting from packet size `pkt`, recording the
1-based intermediate node index `i.1 + 1` of each truncation until a transmission reaches the
destination without drop. -/
@[expose] def pmtudExecuteAux {n : ℕ} (mtu : Fin (n + 1) → ℕ) (pkt : ℕ) : List ℕ :=
  if h : (firstTruncatingNodeFrom mtu pkt 0).isSome then
    let i := (firstTruncatingNodeFrom mtu pkt 0).get h
    (i.1 + 1) :: pmtudExecuteAux mtu (mtu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  else
    []
termination_by pkt
decreasing_by
  exact firstTruncatingNodeFrom_lt (Option.some_get h).symm

private theorem pmtudExecuteAux_none {n : ℕ} {mtu : Fin (n + 1) → ℕ} {pkt : ℕ}
    (h : firstTruncatingNodeFrom mtu pkt 0 = none) :
    pmtudExecuteAux mtu pkt = [] := by
  rw [pmtudExecuteAux]
  simp [h]

private theorem pmtudExecuteAux_some {n : ℕ} {mtu : Fin (n + 1) → ℕ} {pkt : ℕ} {i : Fin n}
    (h : firstTruncatingNodeFrom mtu pkt 0 = some i) :
    pmtudExecuteAux mtu pkt =
      (i.1 + 1) :: pmtudExecuteAux mtu (mtu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
  rw [pmtudExecuteAux]
  simp [h]

/-- Computes the final packet size on the successful transmission at the end of PMTUD. -/
@[expose] def pmtudFinalSizeAux {n : ℕ} (mtu : Fin (n + 1) → ℕ) (pkt : ℕ) : ℕ :=
  if h : (firstTruncatingNodeFrom mtu pkt 0).isSome then
    let i := (firstTruncatingNodeFrom mtu pkt 0).get h
    pmtudFinalSizeAux mtu (mtu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  else
    pkt
termination_by pkt
decreasing_by
  exact firstTruncatingNodeFrom_lt (Option.some_get h).symm

private theorem pmtudFinalSizeAux_none {n : ℕ} {mtu : Fin (n + 1) → ℕ} {pkt : ℕ}
    (h : firstTruncatingNodeFrom mtu pkt 0 = none) :
    pmtudFinalSizeAux mtu pkt = pkt := by
  rw [pmtudFinalSizeAux]
  simp [h]

private theorem pmtudFinalSizeAux_some {n : ℕ} {mtu : Fin (n + 1) → ℕ} {pkt : ℕ} {i : Fin n}
    (h : firstTruncatingNodeFrom mtu pkt 0 = some i) :
    pmtudFinalSizeAux mtu pkt =
      pmtudFinalSizeAux mtu (mtu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
  rw [pmtudFinalSizeAux]
  simp [h]

/-- Sequence of 1-based intermediate node indices `1 ≤ n_1 < ... < n_a ≤ n` that drop/truncate
the packet during Path MTU Discovery along `path`. -/
@[expose] def pmtudExecute {n : ℕ} (path : PmtudPath n) : List ℕ :=
  pmtudExecuteAux path.linkMtu path.initSize

/-- Final packet size transmitted successfully from source to destination after PMTUD finishes. -/
@[expose] def pmtudFinalSize {n : ℕ} (path : PmtudPath n) : ℕ :=
  pmtudFinalSizeAux path.linkMtu path.initSize

/-- Total time wastage `^P T_W` incurred by running PMTUD on `path` under homogeneous delays `d`. -/
@[expose] def networkWastage {n : ℕ} (path : PmtudPath n) (d : HopDelays) : ℝ :=
  listDropWastage d (pmtudExecute path)

@[simp]
theorem networkWastage_eq {n : ℕ} (path : PmtudPath n) (d : HopDelays) :
    networkWastage path d = listDropWastage d (pmtudExecute path) :=
  rfl

/-- Total observed packet transmission time `^P T = (n + 1) ^P T_D + ^P T_W` on `path`. -/
@[expose] def totalTransmissionTime {n : ℕ} (path : PmtudPath n) (d : HopDelays) : ℝ :=
  expectedDeliveryTime n d + networkWastage path d

@[simp]
theorem totalTransmissionTime_eq {n : ℕ} (path : PmtudPath n) (d : HopDelays) :
    totalTransmissionTime path d = expectedDeliveryTime n d + networkWastage path d :=
  rfl

/-! ### 4. Equivalence with Single-Pass Link Scan and Structural Properties of `pmtudExecute` -/

private def pmtudScanFrom {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ) : List ℕ :=
  if hk : k < n then
    if mtu ⟨k + 1, Nat.succ_lt_succ hk⟩ < pkt then
      (k + 1) :: pmtudScanFrom mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hk⟩)
    else
      pmtudScanFrom mtu (k + 1) pkt
  else
    []
termination_by n - k

private def pmtudScanFinal {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ) : ℕ :=
  if hk : k < n then
    if mtu ⟨k + 1, Nat.succ_lt_succ hk⟩ < pkt then
      pmtudScanFinal mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hk⟩)
    else
      pmtudScanFinal mtu (k + 1) pkt
  else
    pkt
termination_by n - k

private theorem pmtudExecuteAux_eq_scan {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ)
    (hk : k ≤ n)
    (hprev : ∀ m : ℕ, (hm : m < k) →
      pkt ≤ mtu ⟨m + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le hm hk)⟩) :
    pmtudExecuteAux mtu pkt = pmtudScanFrom mtu k pkt := by
  unfold pmtudScanFrom
  split
  · next hkn =>
    split
    · next hlt =>
      have hfirst : firstTruncatingNodeFrom mtu pkt 0 = some ⟨k, hkn⟩ := by
        rw [firstTruncatingNodeFrom_shift hk hprev]
        unfold firstTruncatingNodeFrom
        simp [hkn, hlt]
      rw [pmtudExecuteAux_some hfirst]
      congr 1
      apply pmtudExecuteAux_eq_scan mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩) hkn
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmk | rfl
      · exact le_trans hlt.le (hprev m hmk)
      · exact le_rfl
    · next hlt =>
      exact pmtudExecuteAux_eq_scan mtu (k + 1) pkt hkn fun m hm => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmk | rfl
        · exact hprev m hmk
        · exact Nat.le_of_not_lt hlt
  · next hkn =>
    have hnone : firstTruncatingNodeFrom mtu pkt 0 = none := by
      rw [firstTruncatingNodeFrom_shift hk hprev]
      unfold firstTruncatingNodeFrom
      simp [hkn]
    exact pmtudExecuteAux_none hnone
termination_by n - k

private theorem pmtudFinalSizeAux_eq_scan {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ)
    (hk : k ≤ n)
    (hprev : ∀ m : ℕ, (hm : m < k) →
      pkt ≤ mtu ⟨m + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le hm hk)⟩) :
    pmtudFinalSizeAux mtu pkt = pmtudScanFinal mtu k pkt := by
  unfold pmtudScanFinal
  split
  · next hkn =>
    split
    · next hlt =>
      have hfirst : firstTruncatingNodeFrom mtu pkt 0 = some ⟨k, hkn⟩ := by
        rw [firstTruncatingNodeFrom_shift hk hprev]
        unfold firstTruncatingNodeFrom
        simp [hkn, hlt]
      rw [pmtudFinalSizeAux_some hfirst]
      apply pmtudFinalSizeAux_eq_scan mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩) hkn
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmk | rfl
      · exact le_trans hlt.le (hprev m hmk)
      · exact le_rfl
    · next hlt =>
      exact pmtudFinalSizeAux_eq_scan mtu (k + 1) pkt hkn fun m hm => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmk | rfl
        · exact hprev m hmk
        · exact Nat.le_of_not_lt hlt
  · next hkn =>
    have hnone : firstTruncatingNodeFrom mtu pkt 0 = none := by
      rw [firstTruncatingNodeFrom_shift hk hprev]
      unfold firstTruncatingNodeFrom
      simp [hkn]
    exact pmtudFinalSizeAux_none hnone
termination_by n - k

private theorem pmtudScanFrom_bounds {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ) :
    ∀ x ∈ pmtudScanFrom mtu k pkt, k + 1 ≤ x ∧ x ≤ n := by
  intro x hx
  unfold pmtudScanFrom at hx
  split at hx
  · next hkn =>
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨le_rfl, hkn⟩
      · have hrec := pmtudScanFrom_bounds mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩) x hx'
        exact ⟨by omega, hrec.2⟩
    · have hrec := pmtudScanFrom_bounds mtu (k + 1) pkt x hx
      exact ⟨by omega, hrec.2⟩
  · simp at hx
termination_by n - k

private theorem pmtudScanFrom_pairwise {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ) :
    (pmtudScanFrom mtu k pkt).Pairwise (· < ·) := by
  unfold pmtudScanFrom
  split
  · next hkn =>
    split
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_,
        pmtudScanFrom_pairwise mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩)⟩
      have hb := pmtudScanFrom_bounds mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩) y hy
      omega
    · exact pmtudScanFrom_pairwise mtu (k + 1) pkt
  · simp
termination_by n - k

private theorem pmtudScanFrom_length_le {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ) :
    (pmtudScanFrom mtu k pkt).length ≤ n - k := by
  unfold pmtudScanFrom
  split
  · next hkn =>
    split
    · simp only [List.length_cons]
      have hrec := pmtudScanFrom_length_le mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩)
      omega
    · have hrec := pmtudScanFrom_length_le mtu (k + 1) pkt
      omega
  · simp
termination_by n - k

private theorem pmtudScanFinal_le_pkt {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ) :
    pmtudScanFinal mtu k pkt ≤ pkt := by
  unfold pmtudScanFinal
  split
  · next hkn =>
    split
    · next hlt =>
      exact le_trans
        (pmtudScanFinal_le_pkt mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩)) hlt.le
    · exact pmtudScanFinal_le_pkt mtu (k + 1) pkt
  · exact le_rfl
termination_by n - k

private theorem pmtudScanFinal_le_tail {n : ℕ} (mtu : Fin (n + 1) → ℕ) (k pkt : ℕ) :
    ∀ m : ℕ, (hm : k ≤ m ∧ m < n) →
      pmtudScanFinal mtu k pkt ≤ mtu ⟨m + 1, Nat.succ_lt_succ hm.2⟩ := by
  intro m hm
  unfold pmtudScanFinal
  split
  · next hkn =>
    split
    · next hlt =>
      rcases eq_or_lt_of_le hm.1 with rfl | hkm
      · exact pmtudScanFinal_le_pkt mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hm.2⟩)
      · exact pmtudScanFinal_le_tail mtu (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hkn⟩)
          m ⟨hkm, hm.2⟩
    · next hlt =>
      rcases eq_or_lt_of_le hm.1 with rfl | hkm
      · exact le_trans (pmtudScanFinal_le_pkt mtu (k + 1) pkt) (Nat.le_of_not_lt hlt)
      · exact pmtudScanFinal_le_tail mtu (k + 1) pkt m ⟨hkm, hm.2⟩
  · next hkn =>
    omega
termination_by n - k

/-- Every node index recorded by `pmtudExecute path` lies in `{1, ..., n}`. -/
theorem pmtudExecute_bounds {n : ℕ} (path : PmtudPath n) :
    ∀ x ∈ pmtudExecute path, 1 ≤ x ∧ x ≤ n := by
  rw [pmtudExecute, pmtudExecuteAux_eq_scan path.linkMtu 0 path.initSize (Nat.zero_le n)
    (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  exact pmtudScanFrom_bounds path.linkMtu 0 path.initSize

/-- The sequence of dropping intermediate nodes recorded by `pmtudExecute path` is strictly
increasing. -/
theorem pmtudExecute_pairwise {n : ℕ} (path : PmtudPath n) :
    (pmtudExecute path).Pairwise (· < ·) := by
  rw [pmtudExecute, pmtudExecuteAux_eq_scan path.linkMtu 0 path.initSize (Nat.zero_le n)
    (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  exact pmtudScanFrom_pairwise path.linkMtu 0 path.initSize

/-- At most `n` intermediate nodes can drop the packet during PMTUD along an `n`-node path. -/
theorem pmtudExecute_length_le {n : ℕ} (path : PmtudPath n) :
    (pmtudExecute path).length ≤ n := by
  rw [pmtudExecute, pmtudExecuteAux_eq_scan path.linkMtu 0 path.initSize (Nat.zero_le n)
    (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  simpa using pmtudScanFrom_length_le path.linkMtu 0 path.initSize

/-- Indexed view of `pmtudExecute path` as a `StrictDropSeq`. -/
theorem pmtudExecute_strictDropSeq {n : ℕ} (path : PmtudPath n) :
    StrictDropSeq n (pmtudExecute path).length (fun i => (pmtudExecute path)[i]) := by
  refine ⟨fun i => pmtudExecute_bounds path _ (List.getElem_mem i.2), ?_⟩
  intro a b hab
  exact List.pairwise_iff_getElem.mp (pmtudExecute_pairwise path) a.1 b.1 a.2 b.2 hab

/-- On an admissible path, the final resized packet fits every link `e_1, ..., e_{n+1}` from
source to destination, so the final retransmission succeeds without further truncation. -/
theorem pmtudFinalSize_le_linkMtu {n : ℕ} (path : PmtudPath n) (hadm : AdmissiblePath path) :
    ∀ j : Fin (n + 1), pmtudFinalSize path ≤ path.linkMtu j := by
  rw [pmtudFinalSize, pmtudFinalSizeAux_eq_scan path.linkMtu 0 path.initSize (Nat.zero_le n)
    (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  intro ⟨j, hj⟩
  cases j with
  | zero =>
    exact le_trans (pmtudScanFinal_le_pkt path.linkMtu 0 path.initSize) hadm.2
  | succ m =>
    exact pmtudScanFinal_le_tail path.linkMtu 0 path.initSize m
      ⟨Nat.zero_le m, Nat.succ_lt_succ_iff.mp hj⟩

/-- Structural-recursion evaluator for `pmtudExecute`, enabling kernel reduction on concrete
paths. -/
@[expose] def pmtudScanGo {n : ℕ} (mtu : Fin (n + 1) → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | rem + 1, k, pkt =>
    if hk : k < n then
      if mtu ⟨k + 1, Nat.succ_lt_succ hk⟩ < pkt then
        (k + 1) :: pmtudScanGo mtu rem (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hk⟩)
      else
        pmtudScanGo mtu rem (k + 1) pkt
    else
      []

/-- Structural-recursion evaluator for `pmtudFinalSize`, enabling kernel reduction on concrete
paths. -/
@[expose] def pmtudScanFinalGo {n : ℕ} (mtu : Fin (n + 1) → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, pkt => pkt
  | rem + 1, k, pkt =>
    if hk : k < n then
      if mtu ⟨k + 1, Nat.succ_lt_succ hk⟩ < pkt then
        pmtudScanFinalGo mtu rem (k + 1) (mtu ⟨k + 1, Nat.succ_lt_succ hk⟩)
      else
        pmtudScanFinalGo mtu rem (k + 1) pkt
    else
      pkt

private theorem pmtudScanGo_eq_scanFrom {n : ℕ} (mtu : Fin (n + 1) → ℕ) :
    ∀ rem k pkt : ℕ, n - k ≤ rem → pmtudScanGo mtu rem k pkt = pmtudScanFrom mtu k pkt
  | 0, k, pkt, hrem => by
    have hk : ¬ k < n := by omega
    unfold pmtudScanGo pmtudScanFrom
    simp [hk]
  | rem + 1, k, pkt, hrem => by
    unfold pmtudScanGo pmtudScanFrom
    split
    · next hkn =>
      have hrem' : n - (k + 1) ≤ rem := by omega
      split
      · rw [pmtudScanGo_eq_scanFrom mtu rem (k + 1) _ hrem']
      · rw [pmtudScanGo_eq_scanFrom mtu rem (k + 1) pkt hrem']
    · rfl

private theorem pmtudScanFinalGo_eq_scanFinal {n : ℕ} (mtu : Fin (n + 1) → ℕ) :
    ∀ rem k pkt : ℕ, n - k ≤ rem → pmtudScanFinalGo mtu rem k pkt = pmtudScanFinal mtu k pkt
  | 0, k, pkt, hrem => by
    have hk : ¬ k < n := by omega
    unfold pmtudScanFinalGo pmtudScanFinal
    simp [hk]
  | rem + 1, k, pkt, hrem => by
    unfold pmtudScanFinalGo pmtudScanFinal
    split
    · next hkn =>
      have hrem' : n - (k + 1) ≤ rem := by omega
      split
      · rw [pmtudScanFinalGo_eq_scanFinal mtu rem (k + 1) _ hrem']
      · rw [pmtudScanFinalGo_eq_scanFinal mtu rem (k + 1) pkt hrem']
    · rfl

theorem pmtudExecute_eq_scanGo {n : ℕ} (path : PmtudPath n) :
    pmtudExecute path = pmtudScanGo path.linkMtu n 0 path.initSize := by
  rw [pmtudExecute, pmtudExecuteAux_eq_scan path.linkMtu 0 path.initSize (Nat.zero_le n)
    (fun _ hm => (Nat.not_lt_zero _ hm).elim),
    pmtudScanGo_eq_scanFrom path.linkMtu n 0 path.initSize le_rfl]

theorem pmtudFinalSize_eq_scanGo {n : ℕ} (path : PmtudPath n) :
    pmtudFinalSize path = pmtudScanFinalGo path.linkMtu n 0 path.initSize := by
  rw [pmtudFinalSize, pmtudFinalSizeAux_eq_scan path.linkMtu 0 path.initSize (Nat.zero_le n)
    (fun _ hm => (Nat.not_lt_zero _ hm).elim),
    pmtudScanFinalGo_eq_scanFinal path.linkMtu n 0 path.initSize le_rfl]

/-! ### 5. Canonical Network Realizations of Arbitrary Drop Sets -/

/-- Number of intermediate nodes `< k` belonging to a subset `S : Finset (Fin n)`. -/
def prefixDropCount (n : ℕ) (S : Finset (Fin n)) (k : ℕ) : ℕ :=
  (S.filter fun m : Fin n => m.1 < k).card

@[simp]
theorem prefixDropCount_zero (n : ℕ) (S : Finset (Fin n)) :
    prefixDropCount n S 0 = 0 := by
  simp [prefixDropCount]

theorem prefixDropCount_succ_mem {n : ℕ} {S : Finset (Fin n)} {k : ℕ} (hk : k < n)
    (hmem : ⟨k, hk⟩ ∈ S) :
    prefixDropCount n S (k + 1) = prefixDropCount n S k + 1 := by
  have hsub : (S.filter fun m : Fin n => m.1 < k + 1) =
      insert ⟨k, hk⟩ (S.filter fun m : Fin n => m.1 < k) := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hmS, hmk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
      · exact Or.inr ⟨hmS, hlt⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hmS, hmk⟩)
      · exact ⟨hmem, Nat.lt_succ_self _⟩
      · exact ⟨hmS, Nat.lt_succ_of_lt hmk⟩
  have hnot : (⟨k, hk⟩ : Fin n) ∉ S.filter fun m : Fin n => m.1 < k := by
    simp
  rw [prefixDropCount, hsub, Finset.card_insert_of_notMem hnot, prefixDropCount]

theorem prefixDropCount_succ_notMem {n : ℕ} {S : Finset (Fin n)} {k : ℕ} (hk : k < n)
    (hnot : ⟨k, hk⟩ ∉ S) :
    prefixDropCount n S (k + 1) = prefixDropCount n S k := by
  have hsub : (S.filter fun m : Fin n => m.1 < k + 1) =
      S.filter fun m : Fin n => m.1 < k := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmS, hmk⟩
      refine ⟨hmS, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
      · exact hlt
      · exact (hnot hmS).elim
    · rintro ⟨hmS, hmk⟩
      exact ⟨hmS, Nat.lt_succ_of_lt hmk⟩
  rw [prefixDropCount, hsub, prefixDropCount]

theorem prefixDropCount_le (n : ℕ) (S : Finset (Fin n)) (k : ℕ) :
    prefixDropCount n S k ≤ n := by
  calc
    prefixDropCount n S k ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- Explicit admissible network path on `n` intermediate nodes whose PMTUD execution drops the
packet at precisely the intermediate nodes `i.1 + 1` for `i ∈ S`. -/
@[expose] def dropSetPath (n : ℕ) (S : Finset (Fin n)) : PmtudPath n where
  linkMtu j := (n + 2) - prefixDropCount n S j.1
  initSize := n + 2

theorem dropSetPath_admissible (n : ℕ) (S : Finset (Fin n)) :
    AdmissiblePath (dropSetPath n S) := by
  refine ⟨fun j => ?_, ?_⟩
  · have hle := prefixDropCount_le n S j.1
    change 0 < (n + 2) - prefixDropCount n S j.1
    omega
  · simp [dropSetPath]

private def dropSetTail (n : ℕ) (S : Finset (Fin n)) (k : ℕ) : List ℕ :=
  if hk : k < n then
    if (⟨k, hk⟩ : Fin n) ∈ S then
      (k + 1) :: dropSetTail n S (k + 1)
    else
      dropSetTail n S (k + 1)
  else
    []
termination_by n - k

private theorem pmtudScanFrom_dropSet {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    pmtudScanFrom (dropSetPath n S).linkMtu k ((n + 2) - prefixDropCount n S k) =
      dropSetTail n S k := by
  unfold pmtudScanFrom dropSetTail
  split
  · next hkn =>
    by_cases hmem : (⟨k, hkn⟩ : Fin n) ∈ S
    · have hcnt := prefixDropCount_succ_mem hkn hmem
      have hle := prefixDropCount_le n S k
      have hlt : (dropSetPath n S).linkMtu ⟨k + 1, Nat.succ_lt_succ hkn⟩ <
          (n + 2) - prefixDropCount n S k := by
        change (n + 2) - prefixDropCount n S (k + 1) < (n + 2) - prefixDropCount n S k
        omega
      simp only [hmem, ↓reduceIte, hlt]
      congr 1
      exact pmtudScanFrom_dropSet S (k + 1)
    · have hcnt := prefixDropCount_succ_notMem hkn hmem
      have hnot : ¬ (dropSetPath n S).linkMtu ⟨k + 1, Nat.succ_lt_succ hkn⟩ <
          (n + 2) - prefixDropCount n S k := by
        change ¬ (n + 2) - prefixDropCount n S (k + 1) < (n + 2) - prefixDropCount n S k
        omega
      simp only [hmem, ↓reduceIte, hnot]
      have hpkt : (n + 2) - prefixDropCount n S k = (n + 2) - prefixDropCount n S (k + 1) := by
        omega
      rw [hpkt]
      exact pmtudScanFrom_dropSet S (k + 1)
  · simp
termination_by n - k

private theorem listDropWastage_dropSetTail {n : ℕ} (S : Finset (Fin n)) (d : HopDelays)
    (k : ℕ) :
    listDropWastage d (dropSetTail n S k) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => k ≤ m.1 ∧ m ∈ S),
        singleDropWastage d (m.1 + 1) := by
  unfold dropSetTail
  split
  · next hkn =>
    split
    · next hmem =>
      rw [listDropWastage_cons, listDropWastage_dropSetTail S d (k + 1)]
      have hfilt : (Finset.univ.filter fun m : Fin n => k ≤ m.1 ∧ m ∈ S) =
          insert ⟨k, hkn⟩ (Finset.univ.filter fun m : Fin n => k + 1 ≤ m.1 ∧ m ∈ S) := by
        ext ⟨m, hm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hkm, hmS⟩
          rcases eq_or_lt_of_le hkm with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hmS⟩
        · rintro (rfl | ⟨hkm, hmS⟩)
          · exact ⟨le_rfl, hmem⟩
          · exact ⟨Nat.le_of_succ_le hkm, hmS⟩
      have hnot : (⟨k, hkn⟩ : Fin n) ∉
          Finset.univ.filter fun m : Fin n => k + 1 ≤ m.1 ∧ m ∈ S := by
        simp
      rw [hfilt, Finset.sum_insert hnot]
    · next hmem =>
      rw [listDropWastage_dropSetTail S d (k + 1)]
      have hfilt : (Finset.univ.filter fun m : Fin n => k ≤ m.1 ∧ m ∈ S) =
          Finset.univ.filter fun m : Fin n => k + 1 ≤ m.1 ∧ m ∈ S := by
        ext ⟨m, hm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hkm, hmS⟩
          refine ⟨?_, hmS⟩
          rcases eq_or_lt_of_le hkm with rfl | hlt'
          · exact (hmem hmS).elim
          · exact hlt'
        · rintro ⟨hkm, hmS⟩
          exact ⟨Nat.le_of_succ_le hkm, hmS⟩
      rw [hfilt]
  · next hkn =>
    have hfilt : (Finset.univ.filter fun m : Fin n => k ≤ m.1 ∧ m ∈ S) = ∅ := by
      ext ⟨m, hm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ⟨hkm, _⟩
      omega
    simp [hfilt]
termination_by n - k

theorem networkWastage_dropSetPath {n : ℕ} (S : Finset (Fin n)) (d : HopDelays) :
    networkWastage (dropSetPath n S) d =
      ∑ m ∈ S, singleDropWastage d (m.1 + 1) := by
  rw [networkWastage_eq, pmtudExecute,
    pmtudExecuteAux_eq_scan (dropSetPath n S).linkMtu 0 (dropSetPath n S).initSize
      (Nat.zero_le n) (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  have hinit : (dropSetPath n S).initSize = (n + 2) - prefixDropCount n S 0 := by
    simp [dropSetPath]
  rw [hinit, pmtudScanFrom_dropSet S 0, listDropWastage_dropSetTail S d 0]
  have hfilt : (Finset.univ.filter fun m : Fin n => 0 ≤ m.1 ∧ m ∈ S) = S := by
    ext m
    simp
  rw [hfilt]

/-- Worst-case network path on `n` intermediate nodes where every intermediate node drops the
packet consecutively (`linkMtu j = n + 2 - j`). -/
@[expose] def worstCasePath (n : ℕ) : PmtudPath n :=
  dropSetPath n Finset.univ

@[simp]
theorem worstCasePath_eq (n : ℕ) :
    worstCasePath n = dropSetPath n Finset.univ :=
  rfl

theorem worstCasePath_admissible (n : ℕ) : AdmissiblePath (worstCasePath n) :=
  dropSetPath_admissible n Finset.univ

private theorem dropSetTail_univ {n k : ℕ} (hk : k ≤ n) :
    dropSetTail n Finset.univ k = List.ofFn (fun i : Fin (n - k) => k + i.1 + 1) := by
  unfold dropSetTail
  split
  · next hkn =>
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [dropSetTail_univ hkn]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    apply List.ext_getElem
    · simp [hsub]
    · intro i hi1 hi2
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        omega
  · next hkn =>
    have hzero : n - k = 0 := by omega
    simp [hzero]
termination_by n - k

theorem pmtudExecute_worstCasePath (n : ℕ) :
    pmtudExecute (worstCasePath n) = List.ofFn (fun i : Fin n => i.1 + 1) := by
  rw [worstCasePath, pmtudExecute,
    pmtudExecuteAux_eq_scan (dropSetPath n Finset.univ).linkMtu 0
      (dropSetPath n Finset.univ).initSize (Nat.zero_le n)
      (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  have hinit :
      (dropSetPath n Finset.univ).initSize = (n + 2) - prefixDropCount n Finset.univ 0 := by
    simp [dropSetPath]
  rw [hinit, pmtudScanFrom_dropSet Finset.univ 0, dropSetTail_univ (Nat.zero_le n)]
  simp

/-- Single-drop network path on `n` intermediate nodes where only node `n₁` (`1 ≤ n₁ ≤ n`) drops
the packet. -/
@[expose] def singleDropPath (n n₁ : ℕ) (hn₁ : 1 ≤ n₁ ∧ n₁ ≤ n) : PmtudPath n :=
  dropSetPath n {⟨n₁ - 1, by omega⟩}

theorem singleDropPath_admissible (n n₁ : ℕ) (hn₁ : 1 ≤ n₁ ∧ n₁ ≤ n) :
    AdmissiblePath (singleDropPath n n₁ hn₁) :=
  dropSetPath_admissible n _

private theorem dropSetTail_singleton {n k : ℕ} (target : Fin n) :
    dropSetTail n {target} k = if k ≤ target.1 then [target.1 + 1] else [] := by
  unfold dropSetTail
  split
  · next hkn =>
    split
    · next hmem =>
      have heq : (⟨k, hkn⟩ : Fin n) = target := Finset.mem_singleton.mp hmem
      have hk_eq : k = target.1 := congrArg Fin.val heq
      rcases hk_eq with rfl
      rw [dropSetTail_singleton target]
      simp
    · next hmem =>
      have hk_ne : k ≠ target.1 := fun h => hmem (Finset.mem_singleton.mpr (Fin.ext h))
      rw [dropSetTail_singleton target]
      by_cases hle : k ≤ target.1
      · have hle' : k + 1 ≤ target.1 := by omega
        simp [hle, hle']
      · have hle' : ¬ k + 1 ≤ target.1 := by omega
        simp [hle, hle']
  · next hkn =>
    have hnot : ¬ k ≤ target.1 := by omega
    simp [hnot]
termination_by n - k

theorem pmtudExecute_singleDropPath (n n₁ : ℕ) (hn₁ : 1 ≤ n₁ ∧ n₁ ≤ n) :
    pmtudExecute (singleDropPath n n₁ hn₁) = [n₁] := by
  rw [singleDropPath, pmtudExecute,
    pmtudExecuteAux_eq_scan (dropSetPath n {⟨n₁ - 1, by omega⟩}).linkMtu 0
      (dropSetPath n {⟨n₁ - 1, by omega⟩}).initSize (Nat.zero_le n)
      (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  have hinit : (dropSetPath n {⟨n₁ - 1, by omega⟩}).initSize =
      (n + 2) - prefixDropCount n {⟨n₁ - 1, by omega⟩} 0 := by
    simp [dropSetPath]
  rw [hinit, pmtudScanFrom_dropSet {⟨n₁ - 1, by omega⟩} 0, dropSetTail_singleton]
  simp only [Nat.zero_le, ↓reduceIte, List.cons.injEq, and_true]
  omega

/-- Multi-drop network path on `n` intermediate nodes realizing any strictly increasing drop
sequence `drops : Fin a → ℕ` (`1 ≤ n_1 < ... < n_a ≤ n`). -/
@[expose] def multiDropPath (n a : ℕ) (drops : Fin a → ℕ) (hdrops : StrictDropSeq n a drops) :
    PmtudPath n :=
  dropSetPath n (Finset.univ.image fun i : Fin a => ⟨drops i - 1, by
    have hi := hdrops.1 i
    omega⟩)

theorem multiDropPath_admissible (n a : ℕ) (drops : Fin a → ℕ)
    (hdrops : StrictDropSeq n a drops) :
    AdmissiblePath (multiDropPath n a drops hdrops) :=
  dropSetPath_admissible n _

private theorem dropSetTail_image_strictMono {n a : ℕ} (f : Fin a → Fin n)
    (hf : StrictMono f) (k j : ℕ) (hj : j ≤ a)
    (hiff : ∀ r : Fin a, j ≤ r.1 ↔ k ≤ (f r).1) :
    dropSetTail n (Finset.univ.image f) k =
      List.ofFn (fun r : Fin (a - j) => (f ⟨j + r.1, by omega⟩).1 + 1) := by
  unfold dropSetTail
  split
  · next hkn =>
    by_cases hjlt : j < a
    · have hle_j : k ≤ (f ⟨j, hjlt⟩).1 := (hiff ⟨j, hjlt⟩).mp le_rfl
      by_cases hfk : (f ⟨j, hjlt⟩).1 = k
      · have hmem : (⟨k, hkn⟩ : Fin n) ∈ Finset.univ.image f := by
          rw [Finset.mem_image]
          exact ⟨⟨j, hjlt⟩, Finset.mem_univ _, Fin.ext hfk⟩
        simp only [hmem, ↓reduceIte]
        have hiff' : ∀ r : Fin a, j + 1 ≤ r.1 ↔ k + 1 ≤ (f r).1 := by
          intro r
          constructor
          · intro hr
            have hlt_r : f ⟨j, hjlt⟩ < f r := hf (by exact Nat.lt_of_succ_le hr)
            have hval : (f ⟨j, hjlt⟩).1 < (f r).1 := hlt_r
            omega
          · intro hr
            have hjr : j ≤ r.1 := (hiff r).mpr (Nat.le_of_succ_le hr)
            rcases eq_or_lt_of_le hjr with heq | hlt'
            · have hreq : r = ⟨j, hjlt⟩ := Fin.ext heq.symm
              rw [hreq, hfk] at hr
              omega
            · exact hlt'
        rw [dropSetTail_image_strictMono f hf (k + 1) (j + 1) hjlt hiff']
        have hsub : a - j = (a - (j + 1)) + 1 := by omega
        apply List.ext_getElem
        · simp [hsub]
        · intro i hi1 hi2
          cases i with
          | zero => simp [hfk]
          | succ m =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
            congr 3
            rw [Fin.mk.injEq]
            omega
      · have hlt_fk : k < (f ⟨j, hjlt⟩).1 := by omega
        have hnot : (⟨k, hkn⟩ : Fin n) ∉ Finset.univ.image f := by
          rw [Finset.mem_image]
          rintro ⟨r, _, hr⟩
          have hr_val : (f r).1 = k := congrArg Fin.val hr
          have hjr : j ≤ r.1 := (hiff r).mpr (by omega)
          have hmono : (f ⟨j, hjlt⟩).1 ≤ (f r).1 := hf.monotone hjr
          omega
        simp only [hnot, ↓reduceIte]
        have hiff' : ∀ r : Fin a, j ≤ r.1 ↔ k + 1 ≤ (f r).1 := by
          intro r
          constructor
          · intro hr
            have hmono : (f ⟨j, hjlt⟩).1 ≤ (f r).1 := hf.monotone hr
            omega
          · intro hr
            exact (hiff r).mpr (Nat.le_of_succ_le hr)
        exact dropSetTail_image_strictMono f hf (k + 1) j hj hiff'
    · have hj_eq : j = a := by omega
      rcases hj_eq with rfl
      have hnot : (⟨k, hkn⟩ : Fin n) ∉ Finset.univ.image f := by
        rw [Finset.mem_image]
        rintro ⟨r, _, hr⟩
        have hr_val : (f r).1 = k := congrArg Fin.val hr
        have hja : j ≤ r.1 := (hiff r).mpr (by omega)
        omega
      simp only [hnot, ↓reduceIte]
      have hiff' : ∀ r : Fin j, j ≤ r.1 ↔ k + 1 ≤ (f r).1 := fun r =>
        ⟨fun h => absurd h (not_le_of_gt r.2),
          fun h => absurd ((hiff r).mpr (Nat.le_of_succ_le h)) (not_le_of_gt r.2)⟩
      exact dropSetTail_image_strictMono f hf (k + 1) j le_rfl hiff'
  · next hkn =>
    have hja : j = a := by
      by_contra hne
      have hjlt : j < a := by omega
      have hle : k ≤ (f ⟨j, hjlt⟩).1 := (hiff ⟨j, hjlt⟩).mp le_rfl
      have hfin := (f ⟨j, hjlt⟩).2
      omega
    rcases hja with rfl
    simp
termination_by n - k

theorem pmtudExecute_multiDropPath (n a : ℕ) (drops : Fin a → ℕ)
    (hdrops : StrictDropSeq n a drops) :
    pmtudExecute (multiDropPath n a drops hdrops) = List.ofFn drops := by
  let f : Fin a → Fin n := fun i => ⟨drops i - 1, by have hi := hdrops.1 i; omega⟩
  have hf_strict : StrictMono f := by
    intro i j hij
    change drops i - 1 < drops j - 1
    have hi := (hdrops.1 i).1
    have hlt := hdrops.2 hij
    omega
  rw [multiDropPath, pmtudExecute,
    pmtudExecuteAux_eq_scan (dropSetPath n (Finset.univ.image f)).linkMtu 0
      (dropSetPath n (Finset.univ.image f)).initSize (Nat.zero_le n)
      (fun _ hm => (Nat.not_lt_zero _ hm).elim)]
  have hinit : (dropSetPath n (Finset.univ.image f)).initSize =
      (n + 2) - prefixDropCount n (Finset.univ.image f) 0 := by
    simp [dropSetPath]
  rw [hinit, pmtudScanFrom_dropSet (Finset.univ.image f) 0,
    dropSetTail_image_strictMono f hf_strict 0 0 (Nat.zero_le a) (fun _ => by simp)]
  congr 1
  ext i
  have hi := (hdrops.1 i).1
  simp [f]
  omega

end Papers.arxiv_2011_06935
