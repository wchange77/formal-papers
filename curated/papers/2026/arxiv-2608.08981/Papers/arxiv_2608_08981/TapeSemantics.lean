module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhuti Das, "Universal Rendezvous of
   Anonymous Agents with Footprints", arXiv:2608.08981, https://arxiv.org/abs/2608.08981.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08981.AlgorithmFootprint

import Mathlib.Data.List.Infix

/-!
# Level-by-Level Tape Semantics of `AlgorithmFootprint`

Proves the full block-by-block correspondence between the online local state machine
`algorithmFootprint enc` (`AlgorithmFootprint.lean`) and the declarative tape structure
`B₁ F₁ B₂ F₂ … B_K F_K` described in `main.tex:188-243`.

## Main definitions

- `TapeEntry`: single tape bit `(bit, level, path)`.
- `TapePrefix`: chunks `TapeChunk`, bit entries `TapeEntry`, and cumulative footprint word `W_K`.
- `copyEntries`: `TapeEntry` list for one copy of a bit string at level `k` along path `π`.

## Main results

- `pathsOfLength_extend_out`: extending length-`m` paths by endpoint degrees yields the exact
  lexicographically ordered outgoing-port sequences of length `m + 1`.
- `run_explore_copy`: exact execution of one copy `p` of `c₁ᵏ` during Segment 1 of `Bₖ`.
- `run_tape_prefix`: full `K`-level correspondence theorem linking `singleRun` to `TapePrefix`.
-/

public section

namespace Papers.arxiv_2608_08981

/-! ### Outgoing-port extension invariant -/

/-- Extending all length-`m` paths starting at `v` by the degrees of their `m`-th vertices produces
the exact lexicographically ordered list of outgoing-port sequences of length `m + 1`. -/
theorem pathsOfLength_extend_out {V : Type*} (G : PortGraph V) (m : ℕ) (v : V) :
    ((G.pathsOfLength v m).flatMap fun π ↦
      (List.range (G.deg (G.pathNodeAt v π m))).map fun r ↦ π.map Prod.fst ++ [r]) =
    (G.pathsOfLength v (m + 1)).map (List.map Prod.fst) := by
  induction m generalizing v with
  | zero =>
      simp only [PortGraph.pathsOfLength_zero, PortGraph.pathNodeAt_zero, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_nil, List.nil_append]
      rw [PortGraph.pathsOfLength_succ]
      simp only [PortGraph.pathsOfLength_zero, List.map_flatMap, List.map_cons, List.map_nil]
      have hstep : ∀ l : List (Fin (G.deg v)),
          l.flatMap (fun p ↦ [[p.val]]) = l.map (fun p ↦ [p.val]) := fun l ↦ by
        induction l with | nil => rfl | cons a tl ih => simp [ih]
      rw [hstep]
      exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  | succ m ih =>
      rw [G.pathsOfLength_succ v m, G.pathsOfLength_succ v (m + 1)]
      have hff : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ),
          (l.flatMap f).flatMap g = l.flatMap fun x ↦ (f x).flatMap g := by
        intro _ _ _ l f g
        induction l with | nil => rfl | cons a tl ihl => simp [List.flatMap_cons, ihl]
      rw [hff (List.finRange (G.deg v)), List.map_flatMap]
      refine List.flatMap_congr fun p _ ↦ ?_
      rw [List.flatMap_map, List.map_map]
      have hcongr :
          ((G.pathsOfLength (G.neighbor v p) m).flatMap fun rest ↦
            (List.range (G.deg (G.pathNodeAt v ((p.val, (G.enterPort v p).val) :: rest)
              (m + 1)))).map fun r ↦ ((p.val, (G.enterPort v p).val) :: rest).map Prod.fst ++ [r]) =
          ((G.pathsOfLength (G.neighbor v p) m).flatMap fun rest ↦
            (List.range (G.deg (G.pathNodeAt (G.neighbor v p) rest m))).map fun r ↦
              rest.map Prod.fst ++ [r]).map (p.val :: ·) := by
        rw [List.map_flatMap]
        refine List.flatMap_congr fun rest hrest ↦ ?_
        rcases (G.mem_pathsOfLength (G.neighbor v p) m rest).1 hrest with ⟨hlen, hval⟩
        have htk : rest.take m = rest := by rw [← hlen, List.take_length]
        have hnode := G.pathNodeAt_cons_succ v p rest m (by rwa [htk])
        rw [hnode, List.map_map]
        rfl
      rw [hcongr, ih (G.neighbor v p), List.map_map]
      rfl

/-! ### Declarative tape entries and prefix structures -/

/-- A single bit entry on an agent's tape: the bit value, its level `k`, and the associated path
`πₚᵏ` of length `k`. -/
structure TapeEntry where
  /-- Bit value `lᵢ` (`true` = 1, `false` = 0). -/
  bit : Bool
  /-- Level `k ≥ 1` of the block containing `lᵢ`. -/
  level : ℕ
  /-- Path `πₚᵏ` of length `k` associated with `lᵢ`. -/
  path : PortPath
  deriving DecidableEq

/-- Full tape trace of an agent executing `algorithmFootprint enc` through `K` completed levels
(levels `1, 2, …, K`). -/
structure TapePrefix where
  /-- List of atomic `TapeChunk`s (`cⱼᵏ` and `fₖ`) in order across levels `1, …, K`. -/
  chunks : List TapeChunk
  /-- Bit-by-bit entries matching `chunks.flatMap TapeChunk.bits`. -/
  entries : List TapeEntry
  /-- Cumulative footprint word `W_K = V₁ ⋯ V_K` after level `K`. -/
  cumW : List Bool

/-- Build the `TapeEntry` list for one copy of bit string `bits` at level `k` associated with
path `π`. -/
def copyEntries (k : ℕ) (π : PortPath) (bits : List Bool) : List TapeEntry :=
  bits.map fun b ↦ ⟨b, k, π⟩

/-- `copyEntries` maps `.bit` back to `bits`. -/
@[simp]
theorem map_bit_copyEntries (k : ℕ) (π : PortPath) (bits : List Bool) :
    (copyEntries k π bits).map TapeEntry.bit = bits := by
  induction bits with
  | nil => rfl
  | cons b tl ih =>
      simp only [copyEntries, List.map_cons] at ih ⊢
      exact congrArg (b :: ·) ih

/-- Length of `copyEntries` equals `bits.length`. -/
@[simp]
theorem length_copyEntries (k : ℕ) (π : PortPath) (bits : List Bool) :
    (copyEntries k π bits).length = bits.length := by
  simp [copyEntries]

/-- Behavioral property of a `TapeEntry` executed at 1-based bit index `i` (round `startRound i`).
-/
def EntrySpec {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (i : ℕ) (e : TapeEntry) : Prop :=
  1 ≤ e.level ∧ e.level ≤ i ∧ G.IsValidPath base e.path ∧ e.path.length = e.level ∧
  (e.bit = false → ∀ d ≤ periodLen i,
    (singleRun G enc markedAt base (startRound i + d)).1 = base) ∧
  (e.bit = true →
    (∀ q, 1 ≤ q → q ≤ e.level → ∀ d, q ≤ d → d ≤ 3 * i ^ 2 - q →
      (singleRun G enc markedAt base (startRound i + (q - 1) * (3 * i ^ 2) + d)).1 =
        G.pathNodeAt base e.path q) ∧
    (∀ d, (d = 0 ∨ e.level * (3 * i ^ 2) ≤ d) → d ≤ periodLen i →
      (singleRun G enc markedAt base (startRound i + d)).1 = base) ∧
    (∀ d ≤ periodLen i, ∃ m ≤ e.level,
      (singleRun G enc markedAt base (startRound i + d)).1 = G.pathNodeAt base e.path m))

/-- `EntrySpec` implies `e.level ≤ i`. -/
theorem EntrySpec.level_le {V : Type*} {G : PortGraph V} {enc : PortPath → List Bool}
    {markedAt : ℕ → Set V} {base : V} {i : ℕ} {e : TapeEntry}
    (h : EntrySpec G enc markedAt base i e) : e.level ≤ i := h.2.1

/-- Passive-bit position invariant from `EntrySpec`. -/
theorem EntrySpec.passive_pos {V : Type*} {G : PortGraph V} {enc : PortPath → List Bool}
    {markedAt : ℕ → Set V} {base : V} {i : ℕ} {e : TapeEntry}
    (h : EntrySpec G enc markedAt base i e) (hb : e.bit = false) :
    ∀ d ≤ periodLen i, (singleRun G enc markedAt base (startRound i + d)).1 = base :=
  h.2.2.2.2.1 hb

/-- Active-bit node-waiting invariant from `EntrySpec`. -/
theorem EntrySpec.active_wait {V : Type*} {G : PortGraph V} {enc : PortPath → List Bool}
    {markedAt : ℕ → Set V} {base : V} {i : ℕ} {e : TapeEntry}
    (h : EntrySpec G enc markedAt base i e) (hb : e.bit = true) :
    ∀ q, 1 ≤ q → q ≤ e.level → ∀ d, q ≤ d → d ≤ 3 * i ^ 2 - q →
      (singleRun G enc markedAt base (startRound i + (q - 1) * (3 * i ^ 2) + d)).1 =
        G.pathNodeAt base e.path q :=
  (h.2.2.2.2.2 hb).1

/-- Active-bit base-return invariant from `EntrySpec`. -/
theorem EntrySpec.active_base {V : Type*} {G : PortGraph V} {enc : PortPath → List Bool}
    {markedAt : ℕ → Set V} {base : V} {i : ℕ} {e : TapeEntry}
    (h : EntrySpec G enc markedAt base i e) (hb : e.bit = true) :
    ∀ d, (d = 0 ∨ e.level * (3 * i ^ 2) ≤ d) → d ≤ periodLen i →
      (singleRun G enc markedAt base (startRound i + d)).1 = base :=
  (h.2.2.2.2.2 hb).2.1

/-- Active-bit node-visit invariant from `EntrySpec`: every visited vertex lies on `e.path`. -/
theorem EntrySpec.active_mid {V : Type*} {G : PortGraph V} {enc : PortPath → List Bool}
    {markedAt : ℕ → Set V} {base : V} {i : ℕ} {e : TapeEntry}
    (h : EntrySpec G enc markedAt base i e) (hb : e.bit = true) :
    ∀ d ≤ periodLen i, ∃ m ≤ e.level,
      (singleRun G enc markedAt base (startRound i + d)).1 = G.pathNodeAt base e.path m :=
  (h.2.2.2.2.2 hb).2.2

/-- `startCurrentBit` paired with `base` depends only on `level`, `bitIdx`, `prevW`, `outPaths`,
and `stage`. -/
private theorem startCurrentBit_pair_eq {V : Type*} (base : V) {s₁ s₂ : FootprintState}
    (obs : Obs) (h1 : s₁.level = s₂.level) (h2 : s₁.bitIdx = s₂.bitIdx)
    (h3 : s₁.prevW = s₂.prevW) (h4 : s₁.outPaths = s₂.outPaths) (h5 : s₁.stage = s₂.stage) :
    (base, (startCurrentBit s₁ obs).1, (startCurrentBit s₁ obs).2) =
    (base, (startCurrentBit s₂ obs).1, (startCurrentBit s₂ obs).2) := by
  have heq : { s₁ with
      currOutP := s₂.currOutP, recording := s₂.recording,
      recorded := s₂.recorded, phase := s₂.phase } = s₂ := by
    cases s₁; cases s₂
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rfl
  have h :=
    (startCurrentBit_congr_transient s₁ s₂.currOutP s₂.recording s₂.recorded s₂.phase obs).symm
  rw [heq] at h
  exact Prod.ext rfl (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Combining `EntrySpec` across a list concatenation `e = e₁ ++ e₂`. -/
private theorem entrySpec_append {V : Type*} {G : PortGraph V} {enc : PortPath → List Bool}
    {markedAt : ℕ → Set V} {base : V} {i₀ : ℕ} {e₁ e₂ e : List TapeEntry}
    (he : e = e₁ ++ e₂)
    (h₁ : ∀ idx (hidx : idx < e₁.length), EntrySpec G enc markedAt base (i₀ + idx) e₁[idx])
    (h₂ : ∀ idx (hidx : idx < e₂.length),
      EntrySpec G enc markedAt base (i₀ + e₁.length + idx) e₂[idx]) :
    ∀ idx (hidx : idx < e.length), EntrySpec G enc markedAt base (i₀ + idx) e[idx] := by
  subst he
  intro idx hidx
  by_cases h : idx < e₁.length
  · rw [List.getElem_append_left h]
    exact h₁ idx h
  · rw [List.getElem_append_right (by omega)]
    have hm : idx - e₁.length < e₂.length := by rw [List.length_append] at hidx; omega
    have hadd : i₀ + e₁.length + (idx - e₁.length) = i₀ + idx := by omega
    rw [← hadd]
    exact h₂ (idx - e₁.length) hm

/-- Helper: bits of `l.flatMap (fun π ↦ copyEntries k π (T3 (enc σ)))` match `c`-chunks. -/
private theorem map_bit_flatMap_copyEntries_c (k : ℕ) (enc : PortPath → List Bool)
    (σ : PortPath) (l : List PortPath) :
    (l.flatMap fun π ↦ copyEntries k π (T3 (enc σ))).map TapeEntry.bit =
    (List.replicate l.length (TapeChunk.c (enc σ))).flatMap TapeChunk.bits := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp [List.flatMap_cons, List.map_append, map_bit_copyEntries, List.replicate_succ,
        TapeChunk.bits_c, ih]

/-- Helper: bits of `l.flatMap (fun π ↦ copyEntries k π (T2 W))` match `f`-chunks. -/
private theorem map_bit_flatMap_copyEntries_f (k : ℕ) (W : List Bool) (l : List PortPath) :
    (l.flatMap fun π ↦ copyEntries k π (T2 W)).map TapeEntry.bit =
    (List.replicate l.length (TapeChunk.f W)).flatMap TapeChunk.bits := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp [List.flatMap_cons, List.map_append, map_bit_copyEntries, List.replicate_succ,
        TapeChunk.bits_f, ih]

/-! ### Running slices, exploration copies, segments `Bₖ`, and segments `Fₖ` -/

/-- Run a nonempty non-recording slice `bits[pos .. bits.length - 1]` of a bit string at level `k`
along path `π`. -/
private theorem run_bit_slice {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (k : ℕ) (π : PortPath)
    (hval : G.IsValidPath base π) (hlen : π.length = k) (hk : 1 ≤ k)
    (bits : List Bool) (pos : ℕ) (hpos : pos < bits.length)
    (mkSt : ℕ → ℕ → FootprintState) (i₀ : ℕ) (hki : k ≤ i₀)
    (hstage : ∀ m (hm : m < bits.length - pos),
      (mkSt (pos + m) (i₀ + m)).level = k ∧
      (mkSt (pos + m) (i₀ + m)).bitIdx = i₀ + m ∧
      (mkSt (pos + m) (i₀ + m)).stage ≠ .halted ∧
      stageBitInfo (mkSt (pos + m) (i₀ + m)).outPaths (mkSt (pos + m) (i₀ + m)).stage =
        (bits[pos + m]'(by omega), π.map Prod.fst, false))
    (hadv : ∀ m, m + 1 < bits.length - pos →
      advanceOuter enc
        { mkSt (pos + m) (i₀ + m) with
          currOutP := π.map Prod.fst, recording := false, recorded := none } =
        mkSt (pos + (m + 1)) (i₀ + (m + 1)))
    (hstart : singleRun G enc markedAt base (startRound i₀) =
      (base, (startCurrentBit (mkSt pos i₀) ⟨G.deg base, none, true⟩).1,
        (startCurrentBit (mkSt pos i₀) ⟨G.deg base, none, true⟩).2)) :
    (∀ m (hm : m < bits.length - pos),
      EntrySpec G enc markedAt base (i₀ + m) ⟨bits[pos + m]'(by omega), k, π⟩) ∧
    singleRun G enc markedAt base (startRound (i₀ + (bits.length - pos))) =
      let stLast := mkSt (bits.length - 1) (i₀ + (bits.length - pos - 1))
      let stNext := advanceOuter enc
        { stLast with currOutP := π.map Prod.fst, recording := false, recorded := none }
      (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
        (startCurrentBit stNext ⟨G.deg base, none, true⟩).2) := by
  suffices hgen : ∀ (n : ℕ) (hn : pos + n ≤ bits.length) (hn1 : 1 ≤ n),
      (∀ m (hm : m < n),
        EntrySpec G enc markedAt base (i₀ + m) ⟨bits[pos + m]'(by omega), k, π⟩) ∧
      singleRun G enc markedAt base (startRound (i₀ + n)) =
        let stLast := mkSt (pos + (n - 1)) (i₀ + (n - 1))
        let stNext := advanceOuter enc
          { stLast with currOutP := π.map Prod.fst, recording := false, recorded := none }
        (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
          (startCurrentBit stNext ⟨G.deg base, none, true⟩).2) by
    have hres := hgen (bits.length - pos) (by omega) (by omega)
    have hidx : pos + (bits.length - pos - 1) = bits.length - 1 := by omega
    simpa [hidx] using hres
  intro n hn hn1
  induction n with
  | zero => omega
  | succ n ih =>
      have hst_n := hstage n (by omega)
      have hstart_n :
          singleRun G enc markedAt base (startRound (i₀ + n)) =
            (base, (startCurrentBit (mkSt (pos + n) (i₀ + n)) ⟨G.deg base, none, true⟩).1,
              (startCurrentBit (mkSt (pos + n) (i₀ + n)) ⟨G.deg base, none, true⟩).2) := by
        cases n with
        | zero => simpa using hstart
        | succ n' =>
            have hstep := (ih (by omega) (by omega)).2
            rw [Nat.succ_sub_one] at hstep
            simpa [hadv n' (by omega)] using hstep
      have hbi : 1 ≤ (mkSt (pos + n) (i₀ + n)).bitIdx := by rw [hst_n.2.1]; omega
      have hki' : (mkSt (pos + n) (i₀ + n)).level ≤ (mkSt (pos + n) (i₀ + n)).bitIdx := by
        rw [hst_n.1, hst_n.2.1]; omega
      have hsr : startRound (i₀ + (n + 1)) =
          startRound (i₀ + n) + periodLen (mkSt (pos + n) (i₀ + n)).bitIdx := by
        rw [hst_n.2.1, ← Nat.add_assoc, startRound_succ (by omega)]
      have hbit_n :
          EntrySpec G enc markedAt base (i₀ + n) ⟨bits[pos + n]'(by omega), k, π⟩ ∧
          singleRun G enc markedAt base (startRound (i₀ + (n + 1))) =
            let stNext := advanceOuter enc
              { mkSt (pos + n) (i₀ + n) with
                currOutP := π.map Prod.fst, recording := false, recorded := none }
            (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
              (startCurrentBit stNext ⟨G.deg base, none, true⟩).2) := by
        cases hb : bits[pos + n]'(by omega) with
        | false =>
            have hinfo : (stageBitInfo (mkSt (pos + n) (i₀ + n)).outPaths
                (mkSt (pos + n) (i₀ + n)).stage).1 = false := by
              rw [hst_n.2.2.2, hb]
            have hp := run_single_bit_passive G enc markedAt base (startRound (i₀ + n))
              (mkSt (pos + n) (i₀ + n)) hst_n.2.2.1 hbi hinfo hstart_n
            have hspec : EntrySpec G enc markedAt base (i₀ + n) ⟨false, k, π⟩ := by
              refine ⟨hk, by change k ≤ i₀ + n; omega, hval, hlen, fun _ d hd ↦ ?_, fun h ↦ by
                cases h⟩
              exact hp.1 d (by rw [hst_n.2.1]; exact hd)
            refine ⟨hspec, ?_⟩
            rw [hsr, hp.2, hst_n.2.2.2]
        | true =>
            have hinfo1 : (stageBitInfo (mkSt (pos + n) (i₀ + n)).outPaths
                (mkSt (pos + n) (i₀ + n)).stage).1 = true := by
              rw [hst_n.2.2.2, hb]
            have hinfo2 : (stageBitInfo (mkSt (pos + n) (i₀ + n)).outPaths
                (mkSt (pos + n) (i₀ + n)).stage).2.1 = π.map Prod.fst := by
              rw [hst_n.2.2.2]
            have ha := run_single_bit_active G enc markedAt base (startRound (i₀ + n))
              (mkSt (pos + n) (i₀ + n)) π hval (hlen.trans hst_n.1.symm)
              (by rw [hst_n.1]; exact hk) hki' hinfo1 hinfo2 hstart_n
            rcases ha with ⟨_, _, hwait, hbase, hmid, hend⟩
            have hspec : EntrySpec G enc markedAt base (i₀ + n) ⟨true, k, π⟩ := by
              refine ⟨hk, by change k ≤ i₀ + n; omega, hval, hlen, (fun h ↦ by cases h),
                fun _ ↦ ⟨?_, ?_, ?_⟩⟩
              · intro q hq1 hqk d hd1 hd2
                have := hwait q hq1 (by rw [hst_n.1]; exact hqk) d hd1
                  (by rw [hst_n.2.1]; exact hd2)
                simpa [hst_n.2.1] using this
              · intro d hd0 hd
                exact hbase d (by rw [hst_n.1, hst_n.2.1]; exact hd0) (by rw [hst_n.2.1]; exact hd)
              · intro d hd
                have := hmid d (by rw [hst_n.2.1]; exact hd)
                simpa [hst_n.1] using this
            refine ⟨hspec, ?_⟩
            rw [hsr, hend, hst_n.2.2.2]
            simp
      refine ⟨?_, by simpa using hbit_n.2⟩
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
      · cases n with
        | zero => omega
        | succ n' => exact (ih (by omega) (by omega)).1 m hlt
      · exact hbit_n.1

/-- Run one full copy `p` of `c₁ᵏ = T₃(enc π₀ᵏ)` during `LevelStage.explore` at level `k`. -/
theorem run_explore_copy {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (k : ℕ) (hk : 1 ≤ k) (prevW : List Bool)
    (p : ℕ) (hp : p < (G.pathsOfLength base k).length) (i₀ : ℕ) (hki : k ≤ i₀)
    (c1 : List Bool)
    (hc1 : p > 0 → c1 = T3 (enc ((G.pathsOfLength base k)[0]'(by omega))))
    (accP : List PortPath) (accV : List Bool) (accN : List (List ℕ))
    (hstart :
      let outPaths := (G.pathsOfLength base k).map (List.map Prod.fst)
      let st0 : FootprintState :=
        { level := k, bitIdx := i₀, prevW := prevW, outPaths := outPaths,
          stage := .explore p 0 c1 accP accV accN, currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun G enc markedAt base (startRound i₀) =
        (base, (startCurrentBit st0 ⟨G.deg base, none, true⟩).1,
          (startCurrentBit st0 ⟨G.deg base, none, true⟩).2)) :
    let outPaths := (G.pathsOfLength base k).map (List.map Prod.fst)
    let π0 := (G.pathsOfLength base k)[0]'(by omega)
    let πp := (G.pathsOfLength base k)[p]
    let c1Val := T3 (enc π0)
    let wEnd := G.pathNodeAt base πp k
    ∃ (wm : Bool),
      (wm = true ↔
        wEnd ∈ markedAt (startRound (i₀ + 1) + (k - 1) * (3 * (i₀ + 1) ^ 2) + k - 1)) ∧
      (∀ m (hm : m < c1Val.length),
        EntrySpec G enc markedAt base (i₀ + m) ⟨c1Val[m], k, πp⟩) ∧
      (let extOut := (List.range (G.deg wEnd)).map fun r ↦ πp.map Prod.fst ++ [r]
       let accP' := accP ++ [πp]
       let accV' := accV ++ [wm]
       let accN' := accN ++ extOut
       let nextStage :=
         if p + 1 < (G.pathsOfLength base k).length then
           LevelStage.explore (p + 1) 0 c1Val accP' accV' accN'
         else
           let cList := accP'.map fun π ↦ T3 (enc π)
           let Wk := prevW ++ accV'
           let fk := T2 Wk
           if 1 < (G.pathsOfLength base k).length then LevelStage.segB 1 0 0 cList fk Wk accN'
           else LevelStage.segF 0 0 fk Wk accN'
       let stEnd : FootprintState :=
         { level := k, bitIdx := i₀ + c1Val.length, prevW := prevW, outPaths := outPaths,
           stage := nextStage, currOutP := πp.map Prod.fst, recording := false, recorded := none,
           phase := .waitBase 0 }
       singleRun G enc markedAt base (startRound (i₀ + c1Val.length)) =
         (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
           (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
  set paths := G.pathsOfLength base k
  set outPaths := paths.map (List.map Prod.fst)
  set π0 := paths[0]'(by omega)
  set πp := paths[p]
  set c1Val := T3 (enc π0)
  have hc1Len : 7 ≤ c1Val.length := by simp only [c1Val, T3_length]; omega
  have hmemP := (G.mem_pathsOfLength base k πp).1 (List.getElem_mem hp)
  have hvalP : G.IsValidPath base πp := hmemP.2
  have hlenP : πp.length = k := hmemP.1
  have houtP : outPaths.getD p [] = πp.map Prod.fst := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [outPaths, hp])]
    simp [outPaths, πp]
  have houtLen : outPaths.length = paths.length := by simp [outPaths]
  -- Step 1: bit 0 (`false`)
  let st0 : FootprintState :=
    { level := k, bitIdx := i₀, prevW := prevW, outPaths := outPaths,
      stage := .explore p 0 c1 accP accV accN, currOutP := [], recording := false,
      recorded := none, phase := .waitBase 0 }
  have hbit0 := run_single_bit_passive G enc markedAt base (startRound i₀) st0
    (by simp [st0]) (by simp [st0]; omega) (by simp [st0, stageBitInfo_explore]) hstart
  have hsr1 : startRound (i₀ + 1) = startRound i₀ + periodLen i₀ := startRound_succ (by omega)
  let st1 : FootprintState :=
    { level := k, bitIdx := i₀ + 1, prevW := prevW, outPaths := outPaths,
      stage := .explore p 1 c1 accP accV accN, currOutP := πp.map Prod.fst,
      recording := false, recorded := none, phase := .waitBase 0 }
  have hstart1 : singleRun G enc markedAt base (startRound (i₀ + 1)) =
      (base, (startCurrentBit st1 ⟨G.deg base, none, true⟩).1,
        (startCurrentBit st1 ⟨G.deg base, none, true⟩).2) := by
    rw [hsr1, hbit0.2]
    dsimp only
    have hadv0 := advanceOuter_explore_zero enc
      { st0 with
        currOutP := (stageBitInfo outPaths st0.stage).2.1
        recording := (stageBitInfo outPaths st0.stage).2.2
        recorded := none }
      p c1 accP accV accN rfl
    rw [hadv0]
    exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl rfl
  -- Step 2: bit 1 (`true`, recording!)
  have hbit1 := run_single_bit_active G enc markedAt base (startRound (i₀ + 1)) st1
    πp hvalP hlenP hk (by simp [st1]; omega)
    (by simp [st1, stageBitInfo_explore])
    (by simp only [st1, stageBitInfo_explore, houtP, Nat.one_ne_zero, ↓reduceIte]) hstart1
  rcases hbit1 with ⟨wm, hwm, hwait1, hbase1, hmid1, hend1⟩
  have hsr2 : startRound (i₀ + 2) = startRound (i₀ + 1) + periodLen (i₀ + 1) :=
    startRound_succ (by omega)
  let wEnd := G.pathNodeAt base πp k
  let extOut := (List.range (G.deg wEnd)).map fun r ↦ πp.map Prod.fst ++ [r]
  let accP' := accP ++ [πp]
  let accV' := accV ++ [wm]
  let accN' := accN ++ extOut
  have hc1Eq : (if p = 0 then T3 (enc πp) else c1) = c1Val := by
    by_cases hp0 : p = 0
    · subst hp0; simp [c1Val, π0, πp]
    · simp [hp0, hc1 (by omega), c1Val, π0]
  let mkSt : ℕ → ℕ → FootprintState := fun bp bi ↦
    { level := k, bitIdx := bi, prevW := prevW, outPaths := outPaths,
      stage := .explore p bp c1Val accP' accV' accN',
      currOutP := πp.map Prod.fst, recording := false, recorded := none, phase := .waitBase 0 }
  have hstart2 : singleRun G enc markedAt base (startRound (i₀ + 2)) =
      (base, (startCurrentBit (mkSt 2 (i₀ + 2)) ⟨G.deg base, none, true⟩).1,
        (startCurrentBit (mkSt 2 (i₀ + 2)) ⟨G.deg base, none, true⟩).2) := by
    rw [hsr2, hend1]
    dsimp only
    have hadv1 := advanceOuter_explore_one enc
      { st1 with
        currOutP := πp.map Prod.fst
        recording := (stageBitInfo outPaths st1.stage).2.2
        recorded := if (stageBitInfo outPaths st1.stage).2.2 then
          some (πp, G.deg wEnd, wm) else none }
      p c1 accP accV accN rfl
    rw [hadv1]
    exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl
      (by simp only [st1, stageBitInfo_explore, houtP, hc1Eq, mkSt, extOut, accP', accV', accN',
        wEnd, Option.getD_some, ↓reduceIte, Nat.one_ne_zero])
  -- Step 3: remaining bits `2 .. c1Val.length - 1`
  have hslice := run_bit_slice G enc markedAt base k πp hvalP hlenP hk c1Val 2 (by omega)
    mkSt (i₀ + 2) (by omega)
    (by
      intro m hm
      refine ⟨rfl, rfl, by simp [mkSt], ?_⟩
      simp only [mkSt, stageBitInfo_explore, houtP]
      have h0 : 2 + m ≠ 0 := by omega
      have h1 : 2 + m ≠ 1 := by omega
      simp only [h0, h1, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl)
    (by
      intro m hm
      have hadv := advanceOuter_explore_ge_two enc
        { mkSt (2 + m) (i₀ + 2 + m) with
          currOutP := πp.map Prod.fst, recording := false, recorded := none }
        p (2 + m) (by omega) c1Val accP' accV' accN' rfl
      have hlt : 2 + m + 1 < c1Val.length := by omega
      rw [hadv]
      simp only [hlt, ↓reduceIte, mkSt]
      simp only [Nat.add_assoc])
    hstart2
  refine ⟨wm, hwm, ?_, ?_⟩
  · intro m hm
    rcases m with _ | _ | m'
    · have hb0 : c1Val[0]'(by omega) = false := (T3_getElem_zero_one (enc π0)).1
      rw [hb0]
      exact ⟨hk, by change k ≤ i₀ + 0; omega, hvalP, hlenP,
        fun _ d hd ↦ hbit0.1 d hd, (fun h ↦ by cases h)⟩
    · have hb1 : c1Val[1]'(by omega) = true := (T3_getElem_zero_one (enc π0)).2
      rw [hb1]
      exact ⟨hk, by change k ≤ i₀ + 1; omega, hvalP, hlenP, (fun h ↦ by cases h),
        fun _ ↦ ⟨hwait1, hbase1, hmid1⟩⟩
    · have hidx : i₀ + (m' + 2) = i₀ + 2 + m' := by omega
      have hm' : m' < c1Val.length - 2 := by dsimp only [c1Val] at *; omega
      have hs := hslice.1 m' hm'
      have h2m : 2 + m' = m' + 2 := by omega
      simpa [hidx, h2m] using hs
  · have hidxEnd : i₀ + 2 + (c1Val.length - 2) = i₀ + c1Val.length := by omega
    have hlt2 : 2 ≤ c1Val.length - 1 := by omega
    rw [← hidxEnd, hslice.2]
    dsimp only
    have hadvLast := advanceOuter_explore_ge_two enc
      { mkSt (c1Val.length - 1) (i₀ + 2 + (c1Val.length - 2 - 1)) with
        currOutP := πp.map Prod.fst, recording := false, recorded := none }
      p (c1Val.length - 1) hlt2 c1Val accP' accV' accN' rfl
    have hnotlt : ¬ (c1Val.length - 1 + 1 < c1Val.length) := by omega
    rw [hadvLast]
    simp only [hnotlt, ↓reduceIte, mkSt, houtLen]
    by_cases hp1 : p + 1 < paths.length
    · have hp1' : p + 1 < (G.pathsOfLength base k).length := hp1
      simp only [hp1, ↓reduceIte]
      exact startCurrentBit_pair_eq base _ rfl (by dsimp only; omega) rfl rfl
        (by simp only [hp1', ↓reduceIte]; rfl)
    · have hp1' : ¬ (p + 1 < (G.pathsOfLength base k).length) := hp1
      simp only [hp1, ↓reduceIte]
      exact startCurrentBit_pair_eq base _ rfl (by dsimp only; omega) rfl rfl
        (by simp only [hp1', ↓reduceIte]; rfl)

/-- Helper: run `LevelStage.explore` through all `n = paths.length` copies of `c₁ᵏ`. -/
private theorem run_explore_stage {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (k : ℕ) (hk : 1 ≤ k) (prevW : List Bool)
    (i₀ : ℕ) (hki : k ≤ i₀) (hn : 1 ≤ (G.pathsOfLength base k).length)
    (hstart :
      let outPaths := (G.pathsOfLength base k).map (List.map Prod.fst)
      let st0 : FootprintState :=
        { level := k, bitIdx := i₀, prevW := prevW, outPaths := outPaths,
          stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun G enc markedAt base (startRound i₀) =
        (base, (startCurrentBit st0 ⟨G.deg base, none, true⟩).1,
          (startCurrentBit st0 ⟨G.deg base, none, true⟩).2)) :
    let outPaths := (G.pathsOfLength base k).map (List.map Prod.fst)
    let π0 := (G.pathsOfLength base k)[0]'(by omega)
    let c1Val := T3 (enc π0)
    let chunks := List.replicate (G.pathsOfLength base k).length (TapeChunk.c (enc π0))
    let entries := (G.pathsOfLength base k).flatMap fun π ↦ copyEntries k π c1Val
    ∃ (Vk : List Bool),
      Vk.length = (G.pathsOfLength base k).length ∧
      entries.map TapeEntry.bit = chunks.flatMap TapeChunk.bits ∧
      entries.length = (G.pathsOfLength base k).length * c1Val.length ∧
      (∀ idx (hidx : idx < entries.length),
        EntrySpec G enc markedAt base (i₀ + idx) entries[idx]) ∧
      (let cList := (G.pathsOfLength base k).map fun π ↦ T3 (enc π)
       let Wk := prevW ++ Vk
       let fk := T2 Wk
       let nextOut := (G.pathsOfLength base (k + 1)).map (List.map Prod.fst)
       let nextStage :=
         if 1 < (G.pathsOfLength base k).length then LevelStage.segB 1 0 0 cList fk Wk nextOut
         else LevelStage.segF 0 0 fk Wk nextOut
       let stEnd : FootprintState :=
         { level := k, bitIdx := i₀ + entries.length, prevW := prevW, outPaths := outPaths,
           stage := nextStage, currOutP := [], recording := false, recorded := none,
           phase := .waitBase 0 }
       singleRun G enc markedAt base (startRound (i₀ + entries.length)) =
         (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
           (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
  let paths := G.pathsOfLength base k
  let outPaths := paths.map (List.map Prod.fst)
  let π0 := paths[0]'(by dsimp [paths]; omega)
  let c1Val := T3 (enc π0)
  -- Induct over `cnt = 0 .. paths.length` copies completed
  have hloop : ∀ cnt (hcnt : cnt ≤ paths.length),
      ∃ (accV : List Bool),
        accV.length = cnt ∧
        let accP := paths.take cnt
        let accN := accP.flatMap fun π ↦
          (List.range (G.deg (G.pathNodeAt base π k))).map fun r ↦ π.map Prod.fst ++ [r]
        let ents := accP.flatMap fun π ↦ copyEntries k π c1Val
        ents.length = cnt * c1Val.length ∧
        (∀ idx (hidx : idx < ents.length),
          EntrySpec G enc markedAt base (i₀ + idx) ents[idx]) ∧
        (cnt < paths.length →
          let c1Cur := if cnt = 0 then [] else c1Val
          let stC : FootprintState :=
            { level := k, bitIdx := i₀ + ents.length, prevW := prevW, outPaths := outPaths,
              stage := .explore cnt 0 c1Cur accP accV accN, currOutP := [],
              recording := false, recorded := none, phase := .waitBase 0 }
          singleRun G enc markedAt base (startRound (i₀ + ents.length)) =
            (base, (startCurrentBit stC ⟨G.deg base, none, true⟩).1,
              (startCurrentBit stC ⟨G.deg base, none, true⟩).2)) ∧
        (cnt = paths.length →
          let cList := paths.map fun π ↦ T3 (enc π)
          let Wk := prevW ++ accV
          let fk := T2 Wk
          let nextOut := (G.pathsOfLength base (k + 1)).map (List.map Prod.fst)
          let nextStage :=
            if 1 < paths.length then LevelStage.segB 1 0 0 cList fk Wk nextOut
            else LevelStage.segF 0 0 fk Wk nextOut
          let stEnd : FootprintState :=
            { level := k, bitIdx := i₀ + ents.length, prevW := prevW, outPaths := outPaths,
              stage := nextStage, currOutP := [], recording := false, recorded := none,
              phase := .waitBase 0 }
          singleRun G enc markedAt base (startRound (i₀ + ents.length)) =
            (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
              (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
    intro cnt hcnt
    induction cnt with
    | zero =>
        refine ⟨[], rfl, by simp, by intro idx hidx; simp at hidx, fun _ ↦ by simpa using hstart,
          fun h ↦ by dsimp [paths] at h; omega⟩
    | succ cnt ih =>
        rcases ih (by omega) with ⟨accV, hVlen, hEntLen, hEntSpec, hCont, _⟩
        have hlt : cnt < paths.length := by omega
        let accP := paths.take cnt
        let accN := accP.flatMap fun π ↦
          (List.range (G.deg (G.pathNodeAt base π k))).map fun r ↦ π.map Prod.fst ++ [r]
        let ents := accP.flatMap fun π ↦ copyEntries k π c1Val
        let c1Cur := if cnt = 0 then [] else c1Val
        have hc1Cur : cnt > 0 → c1Cur = c1Val := fun h ↦ by simp [c1Cur, Nat.ne_of_gt h]
        rcases run_explore_copy G enc markedAt base k hk prevW cnt hlt (i₀ + ents.length)
            (by omega) c1Cur hc1Cur accP accV accN (hCont hlt) with
          ⟨wm, _, hCopySpec, hCopyEnd⟩
        have htakeSucc : paths.take (cnt + 1) = accP ++ [paths[cnt]] :=
          List.take_succ_eq_append_getElem hlt
        have haccNEq :
            (paths.take (cnt + 1)).flatMap
              (fun π ↦ (List.range (G.deg (G.pathNodeAt base π k))).map fun r ↦
                π.map Prod.fst ++ [r]) =
            accN ++ (List.range (G.deg (G.pathNodeAt base paths[cnt] k))).map fun r ↦
              paths[cnt].map Prod.fst ++ [r] := by
          rw [htakeSucc, List.flatMap_append, List.flatMap_singleton]
        have hentSucc :
            (paths.take (cnt + 1)).flatMap (fun π ↦ copyEntries k π c1Val) =
            ents ++ copyEntries k paths[cnt] c1Val := by
          rw [htakeSucc, List.flatMap_append, List.flatMap_singleton]
        have hlenSucc :
            ((paths.take (cnt + 1)).flatMap (fun π ↦ copyEntries k π c1Val)).length =
            (cnt + 1) * c1Val.length := by
          rw [hentSucc, List.length_append, hEntLen, length_copyEntries, Nat.add_mul, Nat.one_mul]
        have hidxSum :
            i₀ + ((paths.take (cnt + 1)).flatMap fun π ↦ copyEntries k π c1Val).length =
            i₀ + ents.length + c1Val.length := by
          rw [hentSucc, List.length_append, length_copyEntries, Nat.add_assoc]
        refine ⟨accV ++ [wm], by simp [hVlen], hlenSucc, ?_, ?_, ?_⟩
        · exact entrySpec_append hentSucc hEntSpec fun m hm ↦ by
            have hm' : m < c1Val.length := by simpa [length_copyEntries] using hm
            simpa [copyEntries] using hCopySpec m hm'
        · intro hlt'
          have hne0 : cnt + 1 ≠ 0 := Nat.succ_ne_zero cnt
          dsimp only
          rw [hidxSum, hCopyEnd]
          exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl
            (by simp only [paths, π0, c1Val, hlt', ↓reduceIte, hne0, ← htakeSucc, ← haccNEq])
        · intro heq
          have hnotlt : ¬ (cnt + 1 < paths.length) := by omega
          have htakeAll : paths.take (cnt + 1) = paths := by rw [heq, List.take_length]
          dsimp only
          rw [hidxSum, hCopyEnd]
          exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl
            (by simp only [paths, hnotlt, ↓reduceIte, ← htakeSucc, ← haccNEq, htakeAll,
              pathsOfLength_extend_out G k base])
  rcases hloop paths.length le_rfl with ⟨Vk, hVlen, hEntLen, hEntSpec, _, hDone⟩
  have htakeAll : paths.take paths.length = paths := List.take_length
  rw [htakeAll] at hEntLen hEntSpec hDone
  exact ⟨Vk, hVlen, map_bit_flatMap_copyEntries_c k enc π0 paths, hEntLen, hEntSpec, hDone rfl⟩

/-- Run all remaining `Bₖ` segments (`j = 1 .. n - 1`, `p = 0 .. n - 1`) when `1 < n`, advancing to
`LevelStage.segF 0 0 fk Wk nextOut`. -/
private theorem run_segB_stage {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (k : ℕ) (hk : 1 ≤ k) (prevW : List Bool)
    (fk Wk : List Bool) (nextOut : List (List ℕ))
    (hn2 : 1 < (G.pathsOfLength base k).length) (i₀ : ℕ) (hki : k ≤ i₀)
    (hstart :
      let paths := G.pathsOfLength base k
      let outPaths := paths.map (List.map Prod.fst)
      let cList := paths.map fun π ↦ T3 (enc π)
      let st0 : FootprintState :=
        { level := k, bitIdx := i₀, prevW := prevW, outPaths := outPaths,
          stage := .segB 1 0 0 cList fk Wk nextOut, currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun G enc markedAt base (startRound i₀) =
        (base, (startCurrentBit st0 ⟨G.deg base, none, true⟩).1,
          (startCurrentBit st0 ⟨G.deg base, none, true⟩).2)) :
    let paths := G.pathsOfLength base k
    let outPaths := paths.map (List.map Prod.fst)
    let chunks := (paths.drop 1).flatMap fun σ ↦ List.replicate paths.length (TapeChunk.c (enc σ))
    let entries := (paths.drop 1).flatMap fun σ ↦
      paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))
    entries.map TapeEntry.bit = chunks.flatMap TapeChunk.bits ∧
    (∀ idx (hidx : idx < entries.length),
      EntrySpec G enc markedAt base (i₀ + idx) entries[idx]) ∧
    (let stEnd : FootprintState :=
      { level := k, bitIdx := i₀ + entries.length, prevW := prevW, outPaths := outPaths,
        stage := .segF 0 0 fk Wk nextOut, currOutP := [], recording := false, recorded := none,
        phase := .waitBase 0 }
     singleRun G enc markedAt base (startRound (i₀ + entries.length)) =
       (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
         (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
  set paths := G.pathsOfLength base k
  set outPaths := paths.map (List.map Prod.fst)
  set cList := paths.map fun π ↦ T3 (enc π)
  have houtLen : outPaths.length = paths.length := by simp [outPaths]
  -- Inner helper: run one segment `j` (`1 ≤ j < paths.length`) across copies `p = 0 .. n - 1`
  have hsegJ : ∀ j (hj1 : 1 ≤ j) (hjn : j < paths.length) (iJ : ℕ) (hkiJ : k ≤ iJ),
      (let stJ : FootprintState :=
        { level := k, bitIdx := iJ, prevW := prevW, outPaths := outPaths,
          stage := .segB j 0 0 cList fk Wk nextOut, currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
       singleRun G enc markedAt base (startRound iJ) =
         (base, (startCurrentBit stJ ⟨G.deg base, none, true⟩).1,
           (startCurrentBit stJ ⟨G.deg base, none, true⟩).2)) →
      let cj := T3 (enc paths[j])
      let entsJ := paths.flatMap fun π ↦ copyEntries k π cj
      (∀ idx (hidx : idx < entsJ.length),
        EntrySpec G enc markedAt base (iJ + idx) entsJ[idx]) ∧
      (let nextStage :=
        if j + 1 < paths.length then LevelStage.segB (j + 1) 0 0 cList fk Wk nextOut
        else LevelStage.segF 0 0 fk Wk nextOut
       let stNext : FootprintState :=
         { level := k, bitIdx := iJ + entsJ.length, prevW := prevW, outPaths := outPaths,
           stage := nextStage, currOutP := [], recording := false, recorded := none,
           phase := .waitBase 0 }
       singleRun G enc markedAt base (startRound (iJ + entsJ.length)) =
         (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
           (startCurrentBit stNext ⟨G.deg base, none, true⟩).2)) := by
    intro j hj1 hjn iJ hkiJ hstartJ
    set cj := T3 (enc paths[j])
    have hcjGet : cList.getD j [] = cj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cList, hjn])]
      simp [cList, cj]
    have hcjPos : 0 < cj.length := by simp only [cj, T3_length]; omega
    have hloopP : ∀ cnt (hcnt : cnt ≤ paths.length),
        let ents := (paths.take cnt).flatMap fun π ↦ copyEntries k π cj
        (∀ idx (hidx : idx < ents.length),
          EntrySpec G enc markedAt base (iJ + idx) ents[idx]) ∧
        (cnt < paths.length →
          let stP : FootprintState :=
            { level := k, bitIdx := iJ + ents.length, prevW := prevW, outPaths := outPaths,
              stage := .segB j cnt 0 cList fk Wk nextOut, currOutP := [], recording := false,
              recorded := none, phase := .waitBase 0 }
          singleRun G enc markedAt base (startRound (iJ + ents.length)) =
            (base, (startCurrentBit stP ⟨G.deg base, none, true⟩).1,
              (startCurrentBit stP ⟨G.deg base, none, true⟩).2)) ∧
        (cnt = paths.length →
          let nextStage :=
            if j + 1 < paths.length then LevelStage.segB (j + 1) 0 0 cList fk Wk nextOut
            else LevelStage.segF 0 0 fk Wk nextOut
          let stNext : FootprintState :=
            { level := k, bitIdx := iJ + ents.length, prevW := prevW, outPaths := outPaths,
              stage := nextStage, currOutP := [], recording := false, recorded := none,
              phase := .waitBase 0 }
          singleRun G enc markedAt base (startRound (iJ + ents.length)) =
            (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
              (startCurrentBit stNext ⟨G.deg base, none, true⟩).2)) := by
      intro cnt hcnt
      induction cnt with
      | zero =>
          refine ⟨by intro idx hidx; simp at hidx, fun _ ↦ by simpa using hstartJ,
            fun h ↦ by omega⟩
      | succ cnt ih =>
          rcases ih (by omega) with ⟨ihSpec, ihCont, _⟩
          have hlt : cnt < paths.length := by omega
          let ents := (paths.take cnt).flatMap fun π ↦ copyEntries k π cj
          let πp := paths[cnt]
          have hmemP := (G.mem_pathsOfLength base k πp).1 (List.getElem_mem hlt)
          have houtP : outPaths.getD cnt [] = πp.map Prod.fst := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [outPaths, hlt])]
            simp [outPaths, πp]
          let mkSt : ℕ → ℕ → FootprintState := fun bp bi ↦
            { level := k, bitIdx := bi, prevW := prevW, outPaths := outPaths,
              stage := .segB j cnt bp cList fk Wk nextOut, currOutP := πp.map Prod.fst,
              recording := false, recorded := none, phase := .waitBase 0 }
          have hslice := run_bit_slice G enc markedAt base k πp hmemP.2 hmemP.1 hk cj 0 hcjPos
            mkSt (iJ + ents.length) (by omega)
            (by
              intro m hm
              refine ⟨rfl, rfl, by simp [mkSt], ?_⟩
              simp only [mkSt, stageBitInfo_segB, hcjGet, houtP, Nat.zero_add]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
              rfl)
            (by
              intro m hm
              have hadv := advanceOuter_segB enc
                { mkSt (0 + m) (iJ + ents.length + m) with
                  currOutP := πp.map Prod.fst, recording := false, recorded := none }
                j cnt (0 + m) cList fk Wk nextOut rfl
              rw [hadv, hcjGet]
              have hmlt : 0 + m + 1 < cj.length := by omega
              simp only [hmlt, ↓reduceIte, mkSt]
              simp only [Nat.add_assoc])
            (by
              rw [ihCont hlt]
              exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl rfl)
          have htakeSucc : paths.take (cnt + 1) = paths.take cnt ++ [πp] :=
            List.take_succ_eq_append_getElem hlt
          have hentSucc :
              (paths.take (cnt + 1)).flatMap (fun π ↦ copyEntries k π cj) =
              ents ++ copyEntries k πp cj := by
            rw [htakeSucc, List.flatMap_append, List.flatMap_singleton]
          have hidxSum :
              iJ + ((paths.take (cnt + 1)).flatMap fun π ↦ copyEntries k π cj).length =
              iJ + ents.length + (cj.length - 0) := by
            rw [hentSucc, List.length_append, length_copyEntries, Nat.sub_zero, Nat.add_assoc]
          have hadvLast := advanceOuter_segB enc
            { mkSt (cj.length - 1) (iJ + ents.length + (cj.length - 0 - 1)) with
              currOutP := πp.map Prod.fst, recording := false, recorded := none }
            j cnt (cj.length - 1) cList fk Wk nextOut rfl
          have hnotlt : ¬ (cj.length - 1 + 1 < cj.length) := by omega
          refine ⟨?_, ?_, ?_⟩
          · exact entrySpec_append hentSucc ihSpec fun m hm ↦ by
              have hm' : m < cj.length - 0 := by simpa [length_copyEntries] using hm
              simpa [copyEntries] using hslice.1 m hm'
          · intro hlt'
            dsimp only
            rw [hidxSum, hslice.2]
            dsimp only
            rw [hadvLast, hcjGet]
            simp only [hnotlt, ↓reduceIte, mkSt, houtLen, hlt']
            exact startCurrentBit_pair_eq base _ rfl (by dsimp only; omega) rfl rfl rfl
          · intro heq
            have hnotP : ¬ (cnt + 1 < paths.length) := by omega
            dsimp only
            rw [hidxSum, hslice.2]
            dsimp only
            rw [hadvLast, hcjGet]
            simp only [hnotlt, ↓reduceIte, mkSt, houtLen, hnotP]
            by_cases hj' : j + 1 < paths.length
            · simp only [hj', ↓reduceIte]
              exact startCurrentBit_pair_eq base _ rfl (by dsimp only; omega) rfl rfl rfl
            · simp only [hj', ↓reduceIte]
              exact startCurrentBit_pair_eq base _ rfl (by dsimp only; omega) rfl rfl rfl
    have hdone := hloopP paths.length le_rfl
    have htakeAll : paths.take paths.length = paths := List.take_length
    rw [htakeAll] at hdone
    exact ⟨hdone.1, hdone.2.2 rfl⟩
  -- Outer loop: induct over `cntJ = 0 .. paths.length - 1` completed segments (`j = 1 .. cntJ`)
  have hloopJ : ∀ cntJ (hcntJ : cntJ ≤ paths.length - 1),
      let ents := ((paths.drop 1).take cntJ).flatMap fun σ ↦
        paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))
      (∀ idx (hidx : idx < ents.length),
        EntrySpec G enc markedAt base (i₀ + idx) ents[idx]) ∧
      (cntJ < paths.length - 1 →
        let stJ : FootprintState :=
          { level := k, bitIdx := i₀ + ents.length, prevW := prevW, outPaths := outPaths,
            stage := .segB (1 + cntJ) 0 0 cList fk Wk nextOut, currOutP := [],
            recording := false, recorded := none, phase := .waitBase 0 }
        singleRun G enc markedAt base (startRound (i₀ + ents.length)) =
          (base, (startCurrentBit stJ ⟨G.deg base, none, true⟩).1,
            (startCurrentBit stJ ⟨G.deg base, none, true⟩).2)) ∧
      (cntJ = paths.length - 1 →
        let stEnd : FootprintState :=
          { level := k, bitIdx := i₀ + ents.length, prevW := prevW, outPaths := outPaths,
            stage := .segF 0 0 fk Wk nextOut, currOutP := [], recording := false,
            recorded := none, phase := .waitBase 0 }
        singleRun G enc markedAt base (startRound (i₀ + ents.length)) =
          (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
            (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
    intro cntJ hcntJ
    induction cntJ with
    | zero =>
        refine ⟨by intro idx hidx; simp at hidx, fun _ ↦ by simpa using hstart, fun h ↦ by omega⟩
    | succ cntJ ih =>
        rcases ih (by omega) with ⟨ihSpec, ihCont, _⟩
        have hltJ : cntJ < paths.length - 1 := by omega
        have hjn : 1 + cntJ < paths.length := by omega
        let ents := ((paths.drop 1).take cntJ).flatMap fun σ ↦
          paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))
        have hstep := hsegJ (1 + cntJ) (by omega) hjn (i₀ + ents.length) (by omega) (ihCont hltJ)
        have hdropLt : cntJ < (paths.drop 1).length := by simp; omega
        have hdropGet : (paths.drop 1)[cntJ]'hdropLt = paths[1 + cntJ]'hjn := List.getElem_drop
        have htakeSucc :
            (paths.drop 1).take (cntJ + 1) = (paths.drop 1).take cntJ ++ [paths[1 + cntJ]] := by
          rw [List.take_succ_eq_append_getElem hdropLt, hdropGet]
        have hentSucc :
            ((paths.drop 1).take (cntJ + 1)).flatMap
              (fun σ ↦ paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))) =
            ents ++ paths.flatMap fun π ↦ copyEntries k π (T3 (enc paths[1 + cntJ])) := by
          rw [htakeSucc, List.flatMap_append, List.flatMap_singleton]
        have hidxSum :
            i₀ + (((paths.drop 1).take (cntJ + 1)).flatMap
              (fun σ ↦ paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ)))).length =
            i₀ + ents.length +
              (paths.flatMap fun π ↦ copyEntries k π (T3 (enc paths[1 + cntJ]))).length := by
          rw [hentSucc, List.length_append, Nat.add_assoc]
        refine ⟨entrySpec_append hentSucc ihSpec hstep.1, ?_, ?_⟩
        · intro hlt'
          have hlt2 : 1 + cntJ + 1 < paths.length := by omega
          have hidx2 : 1 + cntJ + 1 = 1 + (cntJ + 1) := by omega
          dsimp only
          rw [hidxSum, hstep.2]
          exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl
            (by dsimp only; simp only [hlt2, ↓reduceIte]; rw [hidx2])
        · intro heq
          have hnotlt : ¬ (1 + cntJ + 1 < paths.length) := by omega
          dsimp only
          rw [hidxSum, hstep.2]
          exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl
            (by dsimp only; simp only [hnotlt, ↓reduceIte])
  have hdone := hloopJ (paths.length - 1) le_rfl
  have htakeAll : (paths.drop 1).take (paths.length - 1) = paths.drop 1 := by
    have hlen : (paths.drop 1).length = paths.length - 1 := by simp
    rw [← hlen, List.take_length]
  rw [htakeAll] at hdone
  refine ⟨?_, hdone.1, hdone.2.2 rfl⟩
  have hbits : ∀ l : List PortPath,
      (l.flatMap fun σ ↦ paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))).map TapeEntry.bit =
      (l.flatMap fun σ ↦ List.replicate paths.length (TapeChunk.c (enc σ))).flatMap
        TapeChunk.bits := fun l ↦ by
    induction l with
    | nil => rfl
    | cons σ tl ih =>
        simp [List.flatMap_cons, List.map_append, List.flatMap_append,
          map_bit_flatMap_copyEntries_c, ih]
  exact hbits (paths.drop 1)

/-- Run segment `Fₖ` (`p = 0 .. n - 1`, copies of `fₖ = T₂(Wₖ)`) and advance to level `k + 1`. -/
private theorem run_segF_stage {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (k : ℕ) (hk : 1 ≤ k) (prevW Wk : List Bool)
    (nextOut : List (List ℕ)) (hn : 1 ≤ (G.pathsOfLength base k).length)
    (hnextNe : nextOut.isEmpty = false) (i₀ : ℕ) (hki : k ≤ i₀)
    (hstart :
      let outPaths := (G.pathsOfLength base k).map (List.map Prod.fst)
      let st0 : FootprintState :=
        { level := k, bitIdx := i₀, prevW := prevW, outPaths := outPaths,
          stage := .segF 0 0 (T2 Wk) Wk nextOut, currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun G enc markedAt base (startRound i₀) =
        (base, (startCurrentBit st0 ⟨G.deg base, none, true⟩).1,
          (startCurrentBit st0 ⟨G.deg base, none, true⟩).2)) :
    let paths := G.pathsOfLength base k
    let fk := T2 Wk
    let chunks := List.replicate paths.length (TapeChunk.f Wk)
    let entries := paths.flatMap fun π ↦ copyEntries k π fk
    entries.map TapeEntry.bit = chunks.flatMap TapeChunk.bits ∧
    entries.length = paths.length * fk.length ∧
    (∀ idx (hidx : idx < entries.length),
      EntrySpec G enc markedAt base (i₀ + idx) entries[idx]) ∧
    (let stEnd : FootprintState :=
      { level := k + 1, bitIdx := i₀ + entries.length, prevW := Wk, outPaths := nextOut,
        stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false, recorded := none,
        phase := .waitBase 0 }
     singleRun G enc markedAt base (startRound (i₀ + entries.length)) =
       (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
         (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
  set paths := G.pathsOfLength base k
  set outPaths := paths.map (List.map Prod.fst)
  set fk := T2 Wk
  have houtLen : outPaths.length = paths.length := by simp [outPaths]
  have hfkPos : 0 < fk.length := by simp only [fk, T2_length]; omega
  have hloop : ∀ cnt (hcnt : cnt ≤ paths.length),
      let ents := (paths.take cnt).flatMap fun π ↦ copyEntries k π fk
      ents.length = cnt * fk.length ∧
      (∀ idx (hidx : idx < ents.length),
        EntrySpec G enc markedAt base (i₀ + idx) ents[idx]) ∧
      (cnt < paths.length →
        let stP : FootprintState :=
          { level := k, bitIdx := i₀ + ents.length, prevW := prevW, outPaths := outPaths,
            stage := .segF cnt 0 fk Wk nextOut, currOutP := [], recording := false,
            recorded := none, phase := .waitBase 0 }
        singleRun G enc markedAt base (startRound (i₀ + ents.length)) =
          (base, (startCurrentBit stP ⟨G.deg base, none, true⟩).1,
            (startCurrentBit stP ⟨G.deg base, none, true⟩).2)) ∧
      (cnt = paths.length →
        let stEnd : FootprintState :=
          { level := k + 1, bitIdx := i₀ + ents.length, prevW := Wk, outPaths := nextOut,
            stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false,
            recorded := none, phase := .waitBase 0 }
        singleRun G enc markedAt base (startRound (i₀ + ents.length)) =
          (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
            (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
    intro cnt hcnt
    induction cnt with
    | zero =>
        refine ⟨by simp, by intro idx hidx; simp at hidx, fun _ ↦ by simpa using hstart,
          fun h ↦ by omega⟩
    | succ cnt ih =>
        rcases ih (by omega) with ⟨ihLen, ihSpec, ihCont, _⟩
        have hlt : cnt < paths.length := by omega
        let ents := (paths.take cnt).flatMap fun π ↦ copyEntries k π fk
        let πp := paths[cnt]
        have hmemP := (G.mem_pathsOfLength base k πp).1 (List.getElem_mem hlt)
        have houtP : outPaths.getD cnt [] = πp.map Prod.fst := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [outPaths, hlt])]
          simp [outPaths, πp]
        let mkSt : ℕ → ℕ → FootprintState := fun bp bi ↦
          { level := k, bitIdx := bi, prevW := prevW, outPaths := outPaths,
            stage := .segF cnt bp fk Wk nextOut, currOutP := πp.map Prod.fst,
            recording := false, recorded := none, phase := .waitBase 0 }
        have hslice := run_bit_slice G enc markedAt base k πp hmemP.2 hmemP.1 hk fk 0 hfkPos
          mkSt (i₀ + ents.length) (by omega)
          (by
            intro m hm
            refine ⟨rfl, rfl, by simp [mkSt], ?_⟩
            simp only [mkSt, stageBitInfo_segF, houtP, Nat.zero_add]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            rfl)
          (by
            intro m hm
            have hadv := advanceOuter_segF enc
              { mkSt (0 + m) (i₀ + ents.length + m) with
                currOutP := πp.map Prod.fst, recording := false, recorded := none }
              cnt (0 + m) fk Wk nextOut rfl
            rw [hadv]
            have hmlt : 0 + m + 1 < fk.length := by omega
            simp only [hmlt, ↓reduceIte, mkSt]
            simp only [Nat.add_assoc])
          (by
            rw [ihCont hlt]
            exact startCurrentBit_pair_eq base _ rfl rfl rfl rfl rfl)
        have htakeSucc : paths.take (cnt + 1) = paths.take cnt ++ [πp] :=
          List.take_succ_eq_append_getElem hlt
        have hentSucc :
            (paths.take (cnt + 1)).flatMap (fun π ↦ copyEntries k π fk) =
            ents ++ copyEntries k πp fk := by
          rw [htakeSucc, List.flatMap_append, List.flatMap_singleton]
        have hlenSucc :
            ((paths.take (cnt + 1)).flatMap (fun π ↦ copyEntries k π fk)).length =
            (cnt + 1) * fk.length := by
          rw [hentSucc, List.length_append, ihLen, length_copyEntries, Nat.add_mul, Nat.one_mul]
        have hidxSum :
            i₀ + ((paths.take (cnt + 1)).flatMap fun π ↦ copyEntries k π fk).length =
            i₀ + ents.length + (fk.length - 0) := by
          rw [hentSucc, List.length_append, length_copyEntries, Nat.sub_zero, Nat.add_assoc]
        have hadvLast := advanceOuter_segF enc
          { mkSt (fk.length - 1) (i₀ + ents.length + (fk.length - 0 - 1)) with
            currOutP := πp.map Prod.fst, recording := false, recorded := none }
          cnt (fk.length - 1) fk Wk nextOut rfl
        have hnotlt : ¬ (fk.length - 1 + 1 < fk.length) := by omega
        refine ⟨hlenSucc, ?_, ?_, ?_⟩
        · exact entrySpec_append hentSucc ihSpec fun m hm ↦ by
            have hm' : m < fk.length - 0 := by simpa [length_copyEntries] using hm
            simpa [copyEntries] using hslice.1 m hm'
        · intro hlt'
          dsimp only
          rw [hidxSum, hslice.2]
          dsimp only
          rw [hadvLast]
          simp only [hnotlt, ↓reduceIte, mkSt, houtLen, hlt']
          exact startCurrentBit_pair_eq base _ rfl (by dsimp only; omega) rfl rfl rfl
        · intro heq
          have hnotP : ¬ (cnt + 1 < paths.length) := by omega
          dsimp only
          rw [hidxSum, hslice.2]
          dsimp only
          rw [hadvLast]
          simp only [hnotlt, ↓reduceIte, mkSt, houtLen, hnotP, hnextNe, Bool.false_eq_true]
          exact startCurrentBit_pair_eq base _ rfl (by dsimp only; omega) rfl rfl rfl
  have hdone := hloop paths.length le_rfl
  have htakeAll : paths.take paths.length = paths := List.take_length
  rw [htakeAll] at hdone
  exact ⟨map_bit_flatMap_copyEntries_f k Wk paths, hdone.1, hdone.2.1, hdone.2.2.2 rfl⟩

/-- Helper: bits of nested `flatMap` of `copyEntries` match nested `flatMap` of `c`-chunks. -/
private theorem map_bit_flatMap_nested_c (k : ℕ) (enc : PortPath → List Bool)
    (paths l : List PortPath) :
    (l.flatMap fun s ↦ paths.flatMap fun p ↦ copyEntries k p (T3 (enc s))).map TapeEntry.bit =
    (l.flatMap fun s ↦ List.replicate paths.length (TapeChunk.c (enc s))).flatMap
      TapeChunk.bits := by
  induction l with
  | nil => rfl
  | cons s tl ih =>
      simp [List.flatMap_cons, List.map_append, List.flatMap_append,
        map_bit_flatMap_copyEntries_c, ih]

/-- Helper: locate a `(σ, π)` copy inside `Bₖ`'s uniform chunk and entry lists. -/
private theorem locate_copy_in_B (enc : PortPath → List Bool) (k : ℕ)
    (paths : List PortPath) (σ π : PortPath) (hσ : σ ∈ paths) (hπ : π ∈ paths) :
    let bChunks := paths.flatMap fun s ↦ List.replicate paths.length (TapeChunk.c (enc s))
    let bEntries := paths.flatMap fun s ↦ paths.flatMap fun p ↦ copyEntries k p (T3 (enc s))
    ∃ pre suf : List TapeChunk,
      bChunks = pre ++ TapeChunk.c (enc σ) :: suf ∧
      ∃ (hle : (pre.flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤ bEntries.length),
        ∀ m (hm : m < (T3 (enc σ)).length),
          bEntries[(pre.flatMap TapeChunk.bits).length + m]'(by omega) =
            ⟨(T3 (enc σ))[m], k, π⟩ := by
  rcases List.append_of_mem hσ with ⟨p1, p2, hp⟩
  rcases List.append_of_mem hπ with ⟨q1, q2, hq⟩
  dsimp only
  have hlenQ : paths.length = q1.length + (1 + q2.length) := by
    rw [hq, List.length_append, List.length_cons]; omega
  let preC1 := p1.flatMap fun s ↦ List.replicate paths.length (TapeChunk.c (enc s))
  let preC2 := List.replicate q1.length (TapeChunk.c (enc σ))
  let sufC1 := List.replicate q2.length (TapeChunk.c (enc σ))
  let sufC2 := p2.flatMap fun s ↦ List.replicate paths.length (TapeChunk.c (enc s))
  let preE1 := p1.flatMap fun s ↦ paths.flatMap fun p ↦ copyEntries k p (T3 (enc s))
  let preE2 := q1.flatMap fun p ↦ copyEntries k p (T3 (enc σ))
  let sufE1 := q2.flatMap fun p ↦ copyEntries k p (T3 (enc σ))
  let sufE2 := p2.flatMap fun s ↦ paths.flatMap fun p ↦ copyEntries k p (T3 (enc s))
  have hrep :
      List.replicate paths.length (TapeChunk.c (enc σ)) =
      preC2 ++ TapeChunk.c (enc σ) :: sufC1 := by
    rw [hlenQ, List.replicate_add, List.replicate_add, List.replicate_one]
    simp [preC2, sufC1]
  have hChunksEq :
      (paths.flatMap fun s ↦ List.replicate paths.length (TapeChunk.c (enc s))) =
      (preC1 ++ preC2) ++ TapeChunk.c (enc σ) :: (sufC1 ++ sufC2) := by
    have hsplit := congrArg
      (List.flatMap fun s ↦ List.replicate paths.length (TapeChunk.c (enc s))) hp
    rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, hrep, List.append_assoc, List.cons_append,
      preC1, sufC2]
  have hEntriesMid :
      (paths.flatMap fun p ↦ copyEntries k p (T3 (enc σ))) =
      preE2 ++ copyEntries k π (T3 (enc σ)) ++ sufE1 := by
    have hsplit := congrArg (List.flatMap fun p ↦ copyEntries k p (T3 (enc σ))) hq
    rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, preE2, sufE1]
  have hEntriesEq :
      (paths.flatMap fun s ↦ paths.flatMap fun p ↦ copyEntries k p (T3 (enc s))) =
      (preE1 ++ preE2) ++ copyEntries k π (T3 (enc σ)) ++ (sufE1 ++ sufE2) := by
    have hsplit := congrArg
      (List.flatMap fun s ↦ paths.flatMap fun p ↦ copyEntries k p (T3 (enc s))) hp
    rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, hEntriesMid, List.append_assoc, preE1, sufE2]
  have hbits1 : preE1.map TapeEntry.bit = preC1.flatMap TapeChunk.bits :=
    map_bit_flatMap_nested_c k enc paths p1
  have hbits2 : preE2.map TapeEntry.bit = preC2.flatMap TapeChunk.bits :=
    map_bit_flatMap_copyEntries_c k enc σ q1
  have hoffEq : ((preC1 ++ preC2).flatMap TapeChunk.bits).length = (preE1 ++ preE2).length := by
    rw [List.flatMap_append, List.length_append, ← hbits1, ← hbits2,
      List.length_map, List.length_map, List.length_append]
  have hle : ((preC1 ++ preC2).flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤
      (paths.flatMap fun s ↦ paths.flatMap fun p ↦ copyEntries k p (T3 (enc s))).length := by
    rw [hoffEq, hEntriesEq]
    simp [length_copyEntries]
    omega
  refine ⟨preC1 ++ preC2, sufC1 ++ sufC2, hChunksEq, hle, ?_⟩
  intro m hm
  have hltLeft : (preE1 ++ preE2).length + m <
      ((preE1 ++ preE2) ++ copyEntries k π (T3 (enc σ))).length := by
    rw [T3_length] at hm
    simp [length_copyEntries]
    omega
  simp only [hEntriesEq, hoffEq]
  rw [List.getElem_append_left hltLeft, List.getElem_append_right (by omega)]
  simp [copyEntries]

/-- Execute one complete level `k ≥ 1` (`Bₖ` followed by `Fₖ`) from the start of level `k` to the
start of level `k + 1`. -/
private theorem run_level {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (hd : ∀ v, 1 ≤ G.deg v) (k : ℕ) (hk : 1 ≤ k)
    (prevW : List Bool) (i₀ : ℕ) (hki : k ≤ i₀)
    (hstart :
      let outPaths := (G.pathsOfLength base k).map (List.map Prod.fst)
      let st0 : FootprintState :=
        { level := k, bitIdx := i₀, prevW := prevW, outPaths := outPaths,
          stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun G enc markedAt base (startRound i₀) =
        (base, (startCurrentBit st0 ⟨G.deg base, none, true⟩).1,
          (startCurrentBit st0 ⟨G.deg base, none, true⟩).2)) :
    let paths := G.pathsOfLength base k
    let nextOut := (G.pathsOfLength base (k + 1)).map (List.map Prod.fst)
    ∃ (Vk : List Bool) (lvlChunks : List TapeChunk) (lvlEntries : List TapeEntry),
      let Wk := prevW ++ Vk
      lvlEntries.map TapeEntry.bit = lvlChunks.flatMap TapeChunk.bits ∧
      11 ≤ lvlEntries.length ∧
      (∀ L, TapeChunk.c L ∈ lvlChunks → ∃ σ ∈ paths, L = enc σ) ∧
      (∀ idx (hidx : idx < lvlEntries.length),
        EntrySpec G enc markedAt base (i₀ + idx) lvlEntries[idx]) ∧
      (∀ σ ∈ paths, ∀ π ∈ paths, ∃ pre suf : List TapeChunk,
        lvlChunks = pre ++ TapeChunk.c (enc σ) :: suf ∧
        ∃ (hle : (pre.flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤ lvlEntries.length),
          ∀ m (hm : m < (T3 (enc σ)).length),
            lvlEntries[(pre.flatMap TapeChunk.bits).length + m]'(by omega) =
              ⟨(T3 (enc σ))[m], k, π⟩) ∧
      (let stEnd : FootprintState :=
        { level := k + 1, bitIdx := i₀ + lvlEntries.length, prevW := Wk, outPaths := nextOut,
          stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false, recorded := none,
          phase := .waitBase 0 }
       singleRun G enc markedAt base (startRound (i₀ + lvlEntries.length)) =
         (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
           (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
  let paths := G.pathsOfLength base k
  let nextOut := (G.pathsOfLength base (k + 1)).map (List.map Prod.fst)
  have hn : 1 ≤ paths.length := G.one_le_length_pathsOfLength hd base k
  have hnextPos : 1 ≤ nextOut.length := by
    simpa [nextOut] using G.one_le_length_pathsOfLength hd base (k + 1)
  have hnextNe : nextOut.isEmpty = false := by
    cases h : nextOut with
    | nil => simp [h] at hnextPos
    | cons _ _ => rfl
  rcases run_explore_stage G enc markedAt base k hk prevW i₀ hki hn hstart with
    ⟨Vk, _, hExpBits, hExpLen, hExpSpec, hExpEnd⟩
  let π0 := paths[0]'(by omega)
  let Wk := prevW ++ Vk
  let fk := T2 Wk
  let bChunks := paths.flatMap fun σ ↦ List.replicate paths.length (TapeChunk.c (enc σ))
  let bEntries := paths.flatMap fun σ ↦ paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))
  let fChunks := List.replicate paths.length (TapeChunk.f Wk)
  let fEntries := paths.flatMap fun π ↦ copyEntries k π fk
  have hpathsCons : paths = π0 :: paths.drop 1 := by
    cases h : paths with
    | nil => simp [h] at hn
    | cons a tl => simp [π0, h]
  have hbChunksSplit :
      bChunks = List.replicate paths.length (TapeChunk.c (enc π0)) ++
        (paths.drop 1).flatMap fun σ ↦ List.replicate paths.length (TapeChunk.c (enc σ)) := by
    have hsplit := congrArg
      (List.flatMap fun σ ↦ List.replicate paths.length (TapeChunk.c (enc σ))) hpathsCons
    simpa [bChunks, List.flatMap_cons] using hsplit
  have hbEntriesSplit :
      bEntries = (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))) ++
        (paths.drop 1).flatMap fun σ ↦ paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ)) := by
    have hsplit := congrArg
      (List.flatMap fun σ ↦ paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))) hpathsCons
    simpa [bEntries, List.flatMap_cons] using hsplit
  -- Combine `explore` + `segB` into `bEntries` arriving at `segF`
  have hB :
      bEntries.map TapeEntry.bit = bChunks.flatMap TapeChunk.bits ∧
      (∀ idx (hidx : idx < bEntries.length),
        EntrySpec G enc markedAt base (i₀ + idx) bEntries[idx]) ∧
      (let stF : FootprintState :=
        { level := k, bitIdx := i₀ + bEntries.length, prevW := prevW,
          outPaths := paths.map (List.map Prod.fst),
          stage := .segF 0 0 fk Wk nextOut, currOutP := [], recording := false, recorded := none,
          phase := .waitBase 0 }
       singleRun G enc markedAt base (startRound (i₀ + bEntries.length)) =
         (base, (startCurrentBit stF ⟨G.deg base, none, true⟩).1,
           (startCurrentBit stF ⟨G.deg base, none, true⟩).2)) := by
    by_cases hn2 : 1 < paths.length
    · have hExpEnd' :
          let stB : FootprintState :=
            { level := k,
              bitIdx := i₀ + (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length,
              prevW := prevW, outPaths := paths.map (List.map Prod.fst),
              stage := .segB 1 0 0 (paths.map fun π ↦ T3 (enc π)) fk Wk nextOut,
              currOutP := [], recording := false, recorded := none, phase := .waitBase 0 }
          singleRun G enc markedAt base
            (startRound (i₀ + (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length)) =
            (base, (startCurrentBit stB ⟨G.deg base, none, true⟩).1,
              (startCurrentBit stB ⟨G.deg base, none, true⟩).2) := by
        simpa only [paths, π0, Wk, fk, nextOut, hn2, ↓reduceIte] using hExpEnd
      rcases run_segB_stage G enc markedAt base k hk prevW fk Wk nextOut hn2
          (i₀ + (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length) (by omega)
          hExpEnd' with ⟨hBBits, hBSpec, hBEnd⟩
      refine ⟨?_, entrySpec_append hbEntriesSplit hExpSpec hBSpec, ?_⟩
      · rw [hbEntriesSplit, hbChunksSplit, List.map_append, List.flatMap_append, hExpBits, hBBits]
      · have hlenEq :
            i₀ + bEntries.length =
            i₀ + (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length +
              ((paths.drop 1).flatMap fun σ ↦
                paths.flatMap fun π ↦ copyEntries k π (T3 (enc σ))).length := by
          rw [hbEntriesSplit, List.length_append, Nat.add_assoc]
        dsimp only
        rw [hlenEq]
        exact hBEnd
    · have hdropNil : paths.drop 1 = [] := List.drop_eq_nil_of_le (by omega)
      have hExpEnd' :
          let stF : FootprintState :=
            { level := k,
              bitIdx := i₀ + (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length,
              prevW := prevW, outPaths := paths.map (List.map Prod.fst),
              stage := .segF 0 0 fk Wk nextOut,
              currOutP := [], recording := false, recorded := none, phase := .waitBase 0 }
          singleRun G enc markedAt base
            (startRound (i₀ + (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length)) =
            (base, (startCurrentBit stF ⟨G.deg base, none, true⟩).1,
              (startCurrentBit stF ⟨G.deg base, none, true⟩).2) := by
        simpa only [paths, π0, Wk, fk, nextOut, hn2, ↓reduceIte] using hExpEnd
      have hbC : bChunks = List.replicate paths.length (TapeChunk.c (enc π0)) := by
        rw [hbChunksSplit, hdropNil]; simp
      have hbE : bEntries = paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0)) := by
        rw [hbEntriesSplit, hdropNil]; simp
      refine ⟨?_, ?_, ?_⟩
      · rw [hbC, hbE]; exact hExpBits
      · intro idx hidx
        have hidx' : idx < (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length := by
          rwa [← hbE]
        have hget : bEntries[idx]'hidx =
            (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0)))[idx]'hidx' := by
          congr 1
        rw [hget]
        exact hExpSpec idx hidx'
      · dsimp only
        rw [hbE]
        exact hExpEnd'
  rcases hB with ⟨hBBits, hBSpec, hBEnd⟩
  rcases run_segF_stage G enc markedAt base k hk prevW Wk nextOut hn hnextNe
      (i₀ + bEntries.length) (by omega) hBEnd with ⟨hFBits, hFLen, hFSpec, hFEnd⟩
  refine ⟨Vk, bChunks ++ fChunks, bEntries ++ fEntries, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.flatMap_append, hBBits, hFBits]
  · have hT3 : 7 ≤ (T3 (enc π0)).length := by simp [T3_length]
    have hT2 : 4 ≤ fk.length := by simp [fk, T2_length]
    have hExpLen' : (paths.flatMap fun π ↦ copyEntries k π (T3 (enc π0))).length =
        paths.length * (T3 (enc π0)).length := hExpLen
    have hbLen : 7 ≤ bEntries.length := by
      rw [hbEntriesSplit, List.length_append, hExpLen']
      have : 1 * 7 ≤ paths.length * (T3 (enc π0)).length := Nat.mul_le_mul hn hT3
      omega
    have hFLen' : fEntries.length = paths.length * fk.length := hFLen
    have hfLen : 4 ≤ fEntries.length := by
      rw [hFLen']
      have : 1 * 4 ≤ paths.length * fk.length := Nat.mul_le_mul hn hT2
      omega
    rw [List.length_append]
    omega
  · intro L hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · rw [List.mem_flatMap] at h1
      rcases h1 with ⟨σ, hσ, hrep⟩
      have heq := List.eq_of_mem_replicate hrep
      cases heq
      exact ⟨σ, hσ, rfl⟩
    · have heq := List.eq_of_mem_replicate h2
      cases heq
  · intro idx hidx
    by_cases h1 : idx < bEntries.length
    · rw [List.getElem_append_left h1]
      exact hBSpec idx h1
    · rw [List.getElem_append_right (by omega)]
      have hm : idx - bEntries.length < fEntries.length := by
        rw [List.length_append] at hidx; omega
      have hadd : i₀ + bEntries.length + (idx - bEntries.length) = i₀ + idx := by omega
      simpa [hadd] using hFSpec (idx - bEntries.length) hm
  · intro σ hσ π hπ
    rcases locate_copy_in_B enc k paths σ π hσ hπ with ⟨pre, suf, hch, hle, hget⟩
    have hleB : (pre.flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤ bEntries.length := hle
    have hle' : (pre.flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤
        (bEntries ++ fEntries).length := by
      rw [List.length_append]; exact Nat.le_trans hleB (Nat.le_add_right _ _)
    refine ⟨pre, suf ++ fChunks, by
      rw [show bChunks = pre ++ TapeChunk.c (enc σ) :: suf from hch, List.append_assoc]; rfl,
      hle', ?_⟩
    intro m hm
    rw [List.getElem_append_left (by omega)]
    exact hget m hm
  · have hlenEq : i₀ + (bEntries ++ fEntries).length = i₀ + bEntries.length + fEntries.length := by
      rw [List.length_append, Nat.add_assoc]
    dsimp only
    rw [hlenEq]
    exact hFEnd

/-- Inductive core of `run_tape_prefix`, retaining the exact `singleRun` end-state after `K`
completed levels. -/
private theorem run_tape_prefix_aux {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (hd : ∀ v, 1 ≤ G.deg v) (K : ℕ) :
    ∃ tp : TapePrefix,
      tp.entries.map TapeEntry.bit = tp.chunks.flatMap TapeChunk.bits ∧
      11 * K ≤ tp.entries.length ∧
      (∀ L, TapeChunk.c L ∈ tp.chunks → ∃ τ, G.IsValidPath base τ ∧ L = enc τ) ∧
      (∀ idx (hidx : idx < tp.entries.length),
        EntrySpec G enc markedAt base (1 + idx) tp.entries[idx]) ∧
      (∀ k, 1 ≤ k → k ≤ K → ∀ σ ∈ G.pathsOfLength base k, ∀ π ∈ G.pathsOfLength base k,
        ∃ pre suf : List TapeChunk,
          tp.chunks = pre ++ TapeChunk.c (enc σ) :: suf ∧
          ∃ (hle : (pre.flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤ tp.entries.length),
            ∀ m (hm : m < (T3 (enc σ)).length),
              tp.entries[(pre.flatMap TapeChunk.bits).length + m]'(by omega) =
                ⟨(T3 (enc σ))[m], k, π⟩) ∧
      (let stEnd : FootprintState :=
        { level := K + 1, bitIdx := 1 + tp.entries.length, prevW := tp.cumW,
          outPaths := (G.pathsOfLength base (K + 1)).map (List.map Prod.fst),
          stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false, recorded := none,
          phase := .waitBase 0 }
       singleRun G enc markedAt base (startRound (1 + tp.entries.length)) =
         (base, (startCurrentBit stEnd ⟨G.deg base, none, true⟩).1,
           (startCurrentBit stEnd ⟨G.deg base, none, true⟩).2)) := by
  induction K with
  | zero =>
      refine ⟨⟨[], [], []⟩, rfl, by simp, by simp, by intro idx hidx; simp at hidx,
        by intro k hk1 hk0; omega, ?_⟩
      simpa [startRound_one] using singleRun_zero_eq_startCurrentBit G enc markedAt base (hd base)
  | succ K ih =>
      rcases ih with ⟨tp, hBits, hLen, hValid, hSpec, hLoc, hEnd⟩
      have hki : K + 1 ≤ 1 + tp.entries.length := by omega
      rcases run_level G enc markedAt base hd (K + 1) (by omega) tp.cumW
          (1 + tp.entries.length) hki hEnd with
        ⟨Vk, lvlChunks, lvlEntries, hLBits, hLLen, hLValid, hLSpec, hLLoc, hLEnd⟩
      refine ⟨⟨tp.chunks ++ lvlChunks, tp.entries ++ lvlEntries, tp.cumW ++ Vk⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.flatMap_append, hBits, hLBits]
      · rw [List.length_append]; omega
      · intro L hmem
        rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · exact hValid L h1
        · rcases hLValid L h2 with ⟨σ, hσ, rfl⟩
          exact ⟨σ, ((G.mem_pathsOfLength base (K + 1) σ).1 hσ).2, rfl⟩
      · intro idx hidx
        by_cases h1 : idx < tp.entries.length
        · rw [List.getElem_append_left h1]
          exact hSpec idx h1
        · rw [List.getElem_append_right (by omega)]
          have hm : idx - tp.entries.length < lvlEntries.length := by
            rw [List.length_append] at hidx; omega
          have hadd : 1 + tp.entries.length + (idx - tp.entries.length) = 1 + idx := by omega
          simpa [hadd] using hLSpec (idx - tp.entries.length) hm
      · intro k hk1 hkK σ hσ π hπ
        rcases Nat.lt_or_eq_of_le hkK with hlt | rfl
        · rcases hLoc k hk1 (by omega) σ hσ π hπ with ⟨pre, suf, hch, hle, hget⟩
          have hle' : (pre.flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤
              (tp.entries ++ lvlEntries).length := by
            rw [List.length_append]; exact Nat.le_trans hle (Nat.le_add_right _ _)
          refine ⟨pre, suf ++ lvlChunks, by rw [hch, List.append_assoc]; rfl, hle', ?_⟩
          intro m hm
          rw [List.getElem_append_left (by omega)]
          exact hget m hm
        · rcases hLLoc σ hσ π hπ with ⟨preL, sufL, hchL, hleL, hgetL⟩
          have hpreLen : (tp.chunks.flatMap TapeChunk.bits).length = tp.entries.length := by
            rw [← hBits, List.length_map]
          have hoffEq :
              ((tp.chunks ++ preL).flatMap TapeChunk.bits).length =
              tp.entries.length + (preL.flatMap TapeChunk.bits).length := by
            rw [List.flatMap_append, List.length_append, hpreLen]
          have hle' :
              ((tp.chunks ++ preL).flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤
              (tp.entries ++ lvlEntries).length := by
            rw [hoffEq, List.length_append]; omega
          refine ⟨tp.chunks ++ preL, sufL, by rw [hchL, List.append_assoc], hle', ?_⟩
          intro m hm
          have hadd : ((tp.chunks ++ preL).flatMap TapeChunk.bits).length + m =
              tp.entries.length + ((preL.flatMap TapeChunk.bits).length + m) := by
            rw [hoffEq, Nat.add_assoc]
          simp only [hadd]
          rw [List.getElem_append_right (by omega)]
          have hsub :
              tp.entries.length + ((preL.flatMap TapeChunk.bits).length + m) -
                tp.entries.length =
              (preL.flatMap TapeChunk.bits).length + m := by omega
          simpa [hsub] using hgetL m hm
      · have hlenEq : 1 + (tp.entries ++ lvlEntries).length =
            1 + tp.entries.length + lvlEntries.length := by
          rw [List.length_append, Nat.add_assoc]
        dsimp only
        rw [hlenEq]
        exact hLEnd

/-- **Full `K`-level tape correspondence** (`main.tex:188-243`): executing `algorithmFootprint enc`
from `base` in any graph with minimum degree `≥ 1` produces a `TapePrefix` covering levels
`1, …, K` with exact bit-by-bit `EntrySpec` invariants, valid-path provenance for every `c`-chunk,
and exact `(σ, π)` copy locations for every `1 ≤ k ≤ K`. -/
theorem run_tape_prefix {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (hd : ∀ v, 1 ≤ G.deg v) (K : ℕ) :
    ∃ tp : TapePrefix,
      tp.entries.map TapeEntry.bit = tp.chunks.flatMap TapeChunk.bits ∧
      11 * K ≤ tp.entries.length ∧
      (∀ L, TapeChunk.c L ∈ tp.chunks → ∃ τ, G.IsValidPath base τ ∧ L = enc τ) ∧
      (∀ idx (hidx : idx < tp.entries.length),
        EntrySpec G enc markedAt base (1 + idx) tp.entries[idx]) ∧
      (∀ k, 1 ≤ k → k ≤ K → ∀ σ ∈ G.pathsOfLength base k, ∀ π ∈ G.pathsOfLength base k,
        ∃ pre suf : List TapeChunk,
          tp.chunks = pre ++ TapeChunk.c (enc σ) :: suf ∧
          ∃ (hle : (pre.flatMap TapeChunk.bits).length + (T3 (enc σ)).length ≤ tp.entries.length),
            ∀ m (hm : m < (T3 (enc σ)).length),
              tp.entries[(pre.flatMap TapeChunk.bits).length + m]'(by omega) =
                ⟨(T3 (enc σ))[m], k, π⟩) := by
  rcases run_tape_prefix_aux G enc markedAt base hd K with
    ⟨tp, hBits, hLen, hValid, hSpec, hLoc, _⟩
  exact ⟨tp, hBits, hLen, hValid, hSpec, hLoc⟩

end Papers.arxiv_2608_08981
