module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kelly, Barak A. Pearlmutter, Phil
   Maguire, "Concurrent Robin Hood Hashing", arXiv:1809.04339v2,
   https://arxiv.org/abs/1809.04339v2. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Sequential Robin Hood Hashing and Set Specification

This module formalizes the sequential Robin Hood open-addressing hash table algorithm and the
Robin Hood invariant from Section 2.2 ("Original Robin Hood", `main.tex:307-342`, Figs. 1–4) of
Robert Kelly, Barak A. Pearlmutter, and Phil Maguire, *Concurrent Robin Hood Hashing*
(`arXiv:1809.04339v2`), together with the abstract sequential set specification on top of
`Cslib.Distributed.ConcurrentObjects.SeqSpec`.

## Main definitions

* `Papers.arxiv_1809_04339.advance`, `Papers.arxiv_1809_04339.stepFwd`,
  `Papers.arxiv_1809_04339.stepBack`, `Papers.arxiv_1809_04339.cyclicDist`,
  `Papers.arxiv_1809_04339.dfb`: cyclic bucket indexing and Distance From expected Bucket
  (*DFB*, `main.tex:308`).
* `Papers.arxiv_1809_04339.RHInv`: the Robin Hood table invariant (key uniqueness, stepwise
  DFB monotonicity `dfb(y, j + 1) ≤ dfb(x, j) + 1`, and existence of an anchor bucket that is
  empty or at `dfb = 0`).
* `Papers.arxiv_1809_04339.tableKeys`, `Papers.arxiv_1809_04339.seqContains`,
  `Papers.arxiv_1809_04339.seqAdd`, `Papers.arxiv_1809_04339.seqRemove`: abstract set view
  and sequential Robin Hood search, swap-insertion, and backward-shift deletion.
* `Papers.arxiv_1809_04339.SetOp`, `Papers.arxiv_1809_04339.SetResp`,
  `Papers.arxiv_1809_04339.setStep`, `Papers.arxiv_1809_04339.setSeqSpec`: sequential set
  specification via `Cslib.Distributed.ConcurrentObjects.SeqSpec.ofMachine`.

## Main results

* `Papers.arxiv_1809_04339.RHInv.not_mem_of_cull`: soundness of Robin Hood early search
  culling (`main.tex:326`).
* `Papers.arxiv_1809_04339.seqContains_eq_true_iff`: exactness of sequential Robin Hood
  lookup under `RHInv`.
* `Papers.arxiv_1809_04339.seqAdd_rhInv`, `Papers.arxiv_1809_04339.seqAdd_tableKeys`:
  sequential Robin Hood insertion preserves `RHInv` and updates `tableKeys` by insertion.
* `Papers.arxiv_1809_04339.seqRemove_rhInv`, `Papers.arxiv_1809_04339.seqRemove_tableKeys`:
  backward-shift deletion preserves `RHInv` and updates `tableKeys` by erasure.
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Sequential Set Specification -/

/-- Operations of the concurrent set abstract data type (`main.tex:291, 378-489`). -/
inductive SetOp (K : Type u) where
  /-- Query whether `key` belongs to the set. -/
  | contains (key : K)
  /-- Attempt to insert `key`, returning `true` iff `key` was not already present. -/
  | add (key : K)
  /-- Attempt to remove `key`, returning `true` iff `key` was present. -/
  | remove (key : K)
  deriving @[expose] DecidableEq

/-- Boolean responses returned by `Contains`, `Add`, and `Remove` (`main.tex:378-489`). -/
inductive SetResp where
  /-- Response from `Contains`. -/
  | containsRet (res : Bool)
  /-- Response from `Add`. -/
  | addRet (res : Bool)
  /-- Response from `Remove`. -/
  | removeRet (res : Bool)
  deriving @[expose] DecidableEq

/-- Deterministic sequential state-machine transition function for a finite set over `K`. -/
@[expose]
def setStep {K : Type u} [DecidableEq K] (s : Finset K) : SetOp K → Finset K × SetResp
  | .contains k => (s, .containsRet (decide (k ∈ s)))
  | .add k => if k ∈ s then (s, .addRet false) else (insert k s, .addRet true)
  | .remove k => if k ∈ s then (s.erase k, .removeRet true) else (s, .removeRet false)

@[simp]
theorem setStep_contains {K : Type u} [DecidableEq K] (s : Finset K) (k : K) :
    setStep s (.contains k) = (s, .containsRet (decide (k ∈ s))) :=
  rfl

@[simp]
theorem setStep_add {K : Type u} [DecidableEq K] (s : Finset K) (k : K) :
    setStep s (.add k) = if k ∈ s then (s, .addRet false) else (insert k s, .addRet true) :=
  rfl

@[simp]
theorem setStep_remove {K : Type u} [DecidableEq K] (s : Finset K) (k : K) :
    setStep s (.remove k) = if k ∈ s then (s.erase k, .removeRet true) else (s, .removeRet false) :=
  rfl

/-- Sequential specification of a concurrent set over `K` initialized to `∅`
(`Cslib.Distributed.ConcurrentObjects.SeqSpec.ofMachine`). -/
def setSeqSpec {P : Type u} (K : Type u) [DecidableEq K] :
    SeqSpec P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp) () :=
  SeqSpec.ofMachine () (∅ : Finset K) setStep

/-- Membership in `(setSeqSpec K).allowed` coincides with `SeqSpec.evalMachine`. -/
theorem mem_setSeqSpec_allowed {P : Type u} (K : Type u) [DecidableEq K]
    (H : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)) :
    H ∈ (setSeqSpec (P := P) K).allowed ↔ SeqSpec.evalMachine () setStep (∅ : Finset K) H := by
  unfold setSeqSpec
  exact SeqSpec.mem_ofMachine_allowed () (∅ : Finset K) setStep H

/-! ### Cyclic Bucket Arithmetic and Distance From Expected Bucket (DFB) -/

/-- Advance bucket index `i : Fin n` cyclically forward by `d` steps modulo `n`. -/
@[expose]
def advance {n : ℕ} (i : Fin n) (d : ℕ) : Fin n :=
  ⟨(i.val + d) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Advance bucket index `i : Fin n` by one bucket modulo `n`. -/
@[expose]
def stepFwd {n : ℕ} (i : Fin n) : Fin n :=
  advance i 1

/-- Move bucket index `i : Fin n` backward by one bucket modulo `n`. -/
@[expose]
def stepBack {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic forward distance `(i - b) mod n` from base bucket `b` to bucket `i`. -/
@[expose]
def cyclicDist {n : ℕ} (b i : Fin n) : ℕ :=
  (i.val + n - b.val) % n

/-- Distance From expected Bucket (*DFB*, `main.tex:308`) of key `k` residing at bucket `i`. -/
@[expose]
def dfb {K : Type u} {n : ℕ} (hash : K → Fin n) (k : K) (i : Fin n) : ℕ :=
  cyclicDist (hash k) i

@[simp]
theorem advance_zero {n : ℕ} (i : Fin n) : advance i 0 = i := by
  apply Fin.ext
  simp only [advance, Nat.add_zero]
  exact Nat.mod_eq_of_lt i.isLt

theorem advance_add {n : ℕ} (i : Fin n) (a b : ℕ) :
    advance (advance i a) b = advance i (a + b) := by
  apply Fin.ext
  simp only [advance, Nat.mod_add_mod, Nat.add_assoc]

theorem stepFwd_advance {n : ℕ} (i : Fin n) (d : ℕ) :
    stepFwd (advance i d) = advance i (d + 1) :=
  advance_add i d 1

theorem advance_succ {n : ℕ} (i : Fin n) (d : ℕ) :
    advance i (d + 1) = stepFwd (advance i d) :=
  (stepFwd_advance i d).symm

theorem stepFwd_stepBack {n : ℕ} (i : Fin n) : stepFwd (stepBack i) = i := by
  apply Fin.ext
  simp only [stepFwd, advance, stepBack]
  have hi := i.isLt
  have h1 : ((i.val + n - 1) % n + 1) % n = (i.val + n) % n := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem stepBack_stepFwd {n : ℕ} (i : Fin n) : stepBack (stepFwd i) = i := by
  apply Fin.ext
  simp only [stepFwd, advance, stepBack]
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h2 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cyclicDist_lt {n : ℕ} (b i : Fin n) : cyclicDist b i < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)

theorem dfb_lt {K : Type u} {n : ℕ} (hash : K → Fin n) (k : K) (i : Fin n) :
    dfb hash k i < n :=
  cyclicDist_lt (hash k) i

@[simp]
theorem cyclicDist_self {n : ℕ} (b : Fin n) : cyclicDist b b = 0 := by
  simp only [cyclicDist]
  have hb := b.isLt
  have h : b.val + n - b.val = n := by omega
  rw [h, Nat.mod_self]

@[simp]
theorem dfb_hash_self {K : Type u} {n : ℕ} (hash : K → Fin n) (k : K) :
    dfb hash k (hash k) = 0 :=
  cyclicDist_self (hash k)

theorem cyclicDist_eq_zero_iff {n : ℕ} (b i : Fin n) : cyclicDist b i = 0 ↔ i = b := by
  constructor
  · intro h
    simp only [cyclicDist] at h
    have hb := b.isLt
    have hi := i.isLt
    by_cases hle : b.val ≤ i.val
    · have h1 : (i.val + n - b.val) % n = i.val - b.val := by
        have : i.val + n - b.val = (i.val - b.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at h
      exact Fin.ext (by omega)
    · have h1 : (i.val + n - b.val) % n = i.val + n - b.val := Nat.mod_eq_of_lt (by omega)
      rw [h1] at h
      omega
  · rintro rfl
    exact cyclicDist_self i

theorem advance_cyclicDist {n : ℕ} (b i : Fin n) : advance b (cyclicDist b i) = i := by
  apply Fin.ext
  simp only [advance, cyclicDist]
  have hb := b.isLt
  have hi := i.isLt
  rw [Nat.add_mod_mod]
  have h : b.val + (i.val + n - b.val) = i.val + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem advance_dfb {K : Type u} {n : ℕ} (hash : K → Fin n) (k : K) (i : Fin n) :
    advance (hash k) (dfb hash k i) = i :=
  advance_cyclicDist (hash k) i

theorem cyclicDist_advance {n : ℕ} (b : Fin n) {d : ℕ} (hd : d < n) :
    cyclicDist b (advance b d) = d := by
  simp only [cyclicDist, advance]
  have hb := b.isLt
  by_cases h : b.val + d < n
  · rw [Nat.mod_eq_of_lt h]
    have : b.val + d + n - b.val = d + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hmod : (b.val + d) % n = b.val + d - n := by
      calc (b.val + d) % n
        _ = ((b.val + d - n) + n) % n := by congr 1; omega
        _ = (b.val + d - n) % n := Nat.add_mod_right _ _
        _ = b.val + d - n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : b.val + d - n + n - b.val = d := by omega
    rw [this, Nat.mod_eq_of_lt hd]

theorem advance_inj_of_lt {n : ℕ} (b : Fin n) {a c : ℕ} (ha : a < n) (hc : c < n)
    (heq : advance b a = advance b c) : a = c := by
  have h1 := cyclicDist_advance b ha
  have h2 := cyclicDist_advance b hc
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Projection of `advance` onto its underlying `ℕ` value. -/
theorem advance_val {n : ℕ} (i : Fin n) (d : ℕ) : (advance i d).val = (i.val + d) % n :=
  rfl

/-- Algebraic characterization of `advance` as cyclic addition in `Fin n`. -/
theorem advance_eq_add {n : ℕ} [NeZero n] (i : Fin n) (d : ℕ) :
    advance i d = i + Fin.ofNat n d := by
  apply Fin.ext
  simp only [advance, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

/-- Algebraic characterization of `stepFwd` as adding `1` in `Fin n`. -/
theorem stepFwd_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) : stepFwd i = i + 1 :=
  advance_eq_add i 1

/-- Algebraic characterization of `cyclicDist` as the value of `i - b` in `Fin n`. -/
theorem cyclicDist_eq_sub_val {n : ℕ} (b i : Fin n) :
    cyclicDist b i = (i - b).val := by
  have hb := b.isLt
  simp only [cyclicDist, Fin.val_sub]
  congr 1
  omega

/-- Algebraic characterization of `dfb` as the value of `i - hash k` in `Fin n`. -/
theorem dfb_eq_sub_val {K : Type u} {n : ℕ} (hash : K → Fin n) (k : K) (i : Fin n) :
    dfb hash k i = (i - hash k).val :=
  cyclicDist_eq_sub_val (hash k) i

theorem cyclicDist_stepFwd_of_pos {n : ℕ} {b j : Fin n}
    (hpos : 0 < cyclicDist b (stepFwd j)) :
    cyclicDist b (stepFwd j) = cyclicDist b j + 1 := by
  have hne : stepFwd j ≠ b := fun h => by
    rw [h, cyclicDist_self] at hpos
    omega
  have hj := cyclicDist_lt b j
  by_cases hlast : cyclicDist b j + 1 = n
  · exfalso
    apply hne
    calc stepFwd j = stepFwd (advance b (cyclicDist b j)) := by rw [advance_cyclicDist]
      _ = advance b (cyclicDist b j + 1) := stepFwd_advance b _
      _ = advance b n := by rw [hlast]
      _ = b := by
        apply Fin.ext
        simp only [advance, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  · have hlt : cyclicDist b j + 1 < n := by omega
    calc cyclicDist b (stepFwd j)
      _ = cyclicDist b (stepFwd (advance b (cyclicDist b j))) := by rw [advance_cyclicDist]
      _ = cyclicDist b (advance b (cyclicDist b j + 1)) := by rw [stepFwd_advance]
      _ = cyclicDist b j + 1 := cyclicDist_advance b hlt

theorem dfb_stepFwd_of_pos {K : Type u} {n : ℕ} (hash : K → Fin n) (k : K) (j : Fin n)
    (hpos : 0 < dfb hash k (stepFwd j)) :
    dfb hash k (stepFwd j) = dfb hash k j + 1 :=
  cyclicDist_stepFwd_of_pos hpos

theorem dfb_stepBack_of_pos {K : Type u} {n : ℕ} (hash : K → Fin n) (k : K) (i : Fin n)
    (hpos : 0 < dfb hash k i) :
    dfb hash k i = dfb hash k (stepBack i) + 1 := by
  have h := dfb_stepFwd_of_pos hash k (stepBack i) (by rwa [stepFwd_stepBack])
  rwa [stepFwd_stepBack] at h

theorem advance_mod_eq {n : ℕ} (b : Fin n) (d : ℕ) :
    advance b (d % n) = advance b d := by
  apply Fin.ext
  simp only [advance, Nat.add_mod_mod]

theorem advance_n_eq {n : ℕ} (b : Fin n) : advance b n = b := by
  apply Fin.ext
  simp only [advance, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

theorem exists_advance_eq {n : ℕ} (b i : Fin n) : ∃ d < n, advance b d = i :=
  ⟨cyclicDist b i, cyclicDist_lt b i, advance_cyclicDist b i⟩

/-! ### Robin Hood Invariant and Abstract Key Set -/

/-- The abstract finite set of keys currently stored in an open-addressing hash table
`table : Fin n → Option K`. -/
def tableKeys {K : Type u} [DecidableEq K] {n : ℕ} (table : Fin n → Option K) : Finset K :=
  Finset.univ.biUnion fun i => (table i).toFinset

/-- Membership characterization for `tableKeys`. -/
theorem mem_tableKeys_iff {K : Type u} [DecidableEq K] {n : ℕ}
    {table : Fin n → Option K} {k : K} :
    k ∈ tableKeys table ↔ ∃ i : Fin n, table i = some k := by
  simp only [tableKeys, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def]

@[simp]
theorem tableKeys_empty {K : Type u} [DecidableEq K] {n : ℕ} :
    tableKeys (fun _ : Fin n => (none : Option K)) = ∅ := by
  ext k
  simp [mem_tableKeys_iff]

/-- The **Robin Hood Invariant** (`main.tex:326`) for an open-addressing table of capacity `n`
with hash function `hash : K → Fin n`:
1. `nodup`: every key appears in at most one bucket;
2. `step`: whenever bucket `j + 1` holds key `y` at positive DFB, bucket `j` is occupied by some
   key `x` with `dfb y (j + 1) ≤ dfb x j + 1`;
3. `hasAnchor`: there exists a bucket that is empty (`none`) or holds a key at its home bucket
   (`dfb = 0`), ensuring backward-shift deletion always terminates in `< n` steps. -/
structure RHInv {K : Type u} {n : ℕ} (hash : K → Fin n) (table : Fin n → Option K) : Prop where
  /-- Every key appears in at most one bucket. -/
  nodup : ∀ i j k, table i = some k → table j = some k → i = j
  /-- Stepwise Robin Hood DFB bound across adjacent buckets. -/
  step : ∀ (j : Fin n) (y : K),
    table (stepFwd j) = some y → 0 < dfb hash y (stepFwd j) →
      ∃ x, table j = some x ∧ dfb hash y (stepFwd j) ≤ dfb hash x j + 1
  /-- Existence of an empty slot or a zero-DFB anchor bucket. -/
  hasAnchor : ∃ j : Fin n, table j = none ∨ ∃ k, table j = some k ∧ dfb hash k j = 0

/-- The empty table satisfies `RHInv` whenever `0 < n`. -/
theorem rhInv_empty {K : Type u} {n : ℕ} (hn : 0 < n) (hash : K → Fin n) :
    RHInv hash (fun _ : Fin n => (none : Option K)) where
  nodup _ _ _ h := nomatch h
  step _ _ h := nomatch h
  hasAnchor := ⟨⟨0, hn⟩, Or.inl rfl⟩

/-- **Probe Path Occupancy**: under `RHInv`, if key `k` resides at `pos`, then every bucket along
its linear probe sequence `advance (hash k) s` for `s ≤ dfb hash k pos` is occupied by a key `x`
with `s ≤ dfb hash x (advance (hash k) s)`. -/
theorem RHInv.probe_occupied {K : Type u} {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) {pos : Fin n} {k : K}
    (hk : table pos = some k) {s : ℕ} (hs : s ≤ dfb hash k pos) :
    ∃ x, table (advance (hash k) s) = some x ∧ s ≤ dfb hash x (advance (hash k) s) := by
  have hdown : ∀ r ≤ dfb hash k pos,
      ∃ x, table (advance (hash k) (dfb hash k pos - r)) = some x ∧
        dfb hash k pos - r ≤ dfb hash x (advance (hash k) (dfb hash k pos - r)) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.sub_zero, advance_dfb]
      exact ⟨k, hk, le_rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨y, hy, hdy⟩ := ih (Nat.le_of_succ_le hr)
      have hsub : dfb hash k pos - r = (dfb hash k pos - (r + 1)) + 1 := by omega
      rw [hsub, advance_succ] at hy hdy
      have hpos_y : 0 < dfb hash y (stepFwd (advance (hash k) (dfb hash k pos - (r + 1)))) := by
        omega
      obtain ⟨x, hx, hdx⟩ := h.step _ y hy hpos_y
      exact ⟨x, hx, by omega⟩
  have hres := hdown (dfb hash k pos - s) (Nat.sub_le _ _)
  have heq : dfb hash k pos - (dfb hash k pos - s) = s := by omega
  rwa [heq] at hres

/-- **Soundness of Early Robin Hood Search Culling** (`main.tex:326`): if a linear probe from
`hash k` finds no occurrence of `k` at offsets `0 .. m - 1`, and at offset `m` either reaches
`m ≥ n`, encounters an empty bucket (`none`), or encounters an entry with `dfb < m`, then `k` is
absent from the entire table. -/
theorem RHInv.not_mem_of_cull {K : Type u} {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (k : K) {m : ℕ}
    (hprev : ∀ s < m, table (advance (hash k) s) ≠ some k)
    (hcull : m ≥ n ∨ table (advance (hash k) m) = none ∨
      ∃ x, table (advance (hash k) m) = some x ∧ dfb hash x (advance (hash k) m) < m) :
    ∀ i : Fin n, table i ≠ some k := by
  intro pos hpos
  have hd_lt : dfb hash k pos < n := dfb_lt hash k pos
  by_cases hdm : dfb hash k pos < m
  · exact hprev (dfb hash k pos) hdm (by rwa [advance_dfb])
  · rcases hcull with hmn | hnone | ⟨x, hx, hdx⟩
    · omega
    · obtain ⟨y, hy, _⟩ := h.probe_occupied hpos (by omega : m ≤ dfb hash k pos)
      rw [hnone] at hy
      nomatch hy
    · obtain ⟨y, hy, hdy⟩ := h.probe_occupied hpos (by omega : m ≤ dfb hash k pos)
      rw [hx] at hy
      cases Option.some.inj hy
      omega

/-- Under `RHInv`, if `Fintype.card K < n` then the table always has at least one empty slot. -/
theorem RHInv.exists_none_of_card_lt {K : Type u} [Fintype K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (hcard : Fintype.card K < n) :
    ∃ i : Fin n, table i = none := by
  by_contra hall
  push Not at hall
  let f : Fin n → K := fun i => Option.get (table i) (Option.isSome_iff_ne_none.mpr (hall i))
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : table i = some (f i) := (Option.some_get _).symm
    have hj : table j = some (f j) := (Option.some_get _).symm
    rw [hij] at hi
    exact h.nodup i j (f j) hi hj
  have hle : Fintype.card (Fin n) ≤ Fintype.card K := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_fin] at hle
  omega

/-! ### Sequential Robin Hood Operations (`Contains`, `Add`, `Remove`) -/

/-- Recursive fuel-bounded linear probe for sequential `Contains` (`main.tex:326-333`). -/
def seqContainsAux {K : Type u} [DecidableEq K] {n : ℕ} (hash : K → Fin n)
    (table : Fin n → Option K) (key : K) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, dist =>
    match table (advance (hash key) dist) with
    | none => false
    | some k =>
      if k = key then true
      else if dfb hash k (advance (hash key) dist) < dist then false
      else seqContainsAux hash table key fuel (dist + 1)

/-- Sequential Robin Hood `Contains` (`main.tex:326-333`, Fig. 3): probes linearly from
`hash key` with early culling when `dfb < cur_dist`. -/
def seqContains {K : Type u} [DecidableEq K] {n : ℕ} (hash : K → Fin n)
    (table : Fin n → Option K) (key : K) : Bool :=
  seqContainsAux hash table key (n + 1) 0

private theorem seqContainsAux_eq_true_implies {K : Type u} [DecidableEq K] {n : ℕ}
    {hash : K → Fin n} {table : Fin n → Option K} {key : K} :
    ∀ fuel dist, seqContainsAux hash table key fuel dist = true →
      ∃ i : Fin n, table i = some key
  | 0, _, h => Bool.noConfusion h
  | fuel + 1, dist, h => by
    unfold seqContainsAux at h
    cases htab : table (advance (hash key) dist) with
    | none => rw [htab] at h; exact Bool.noConfusion h
    | some k =>
      rw [htab] at h
      by_cases hk : k = key
      · subst hk; exact ⟨advance (hash k) dist, htab⟩
      · simp only [hk, ↓reduceIte] at h
        by_cases hd : dfb hash k (advance (hash key) dist) < dist
        · simp only [hd, ↓reduceIte] at h; exact Bool.noConfusion h
        · simp only [hd, ↓reduceIte] at h
          exact seqContainsAux_eq_true_implies fuel (dist + 1) h

private theorem seqContainsAux_eq_true_of_mem {K : Type u} [DecidableEq K] {n : ℕ}
    {hash : K → Fin n} {table : Fin n → Option K} (h : RHInv hash table) {pos : Fin n}
    {key : K} (hpos : table pos = some key) :
    ∀ fuel dist, dist ≤ dfb hash key pos → dfb hash key pos - dist < fuel →
      seqContainsAux hash table key fuel dist = true
  | 0, _, _, hlt => by omega
  | fuel + 1, dist, hle, hlt => by
    unfold seqContainsAux
    obtain ⟨x, hx, hdx⟩ := h.probe_occupied hpos hle
    rw [hx]
    by_cases hxk : x = key
    · simp only [hxk, ↓reduceIte]
    · simp only [hxk, ↓reduceIte]
      have hnotlt : ¬ dfb hash x (advance (hash key) dist) < dist := by omega
      simp only [hnotlt, ↓reduceIte]
      have hne_d : dist ≠ dfb hash key pos := by
        intro heq
        subst heq
        rw [advance_dfb, hpos] at hx
        exact hxk (Option.some.inj hx).symm
      exact seqContainsAux_eq_true_of_mem h hpos fuel (dist + 1) (by omega) (by omega)

/-- Exactness of sequential Robin Hood lookup (`main.tex:326`): under `RHInv`, `seqContains`
returns `true` if and only if `key ∈ tableKeys table`. -/
theorem seqContains_eq_true_iff {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (key : K) :
    seqContains hash table key = true ↔ key ∈ tableKeys table := by
  rw [mem_tableKeys_iff]
  constructor
  · exact seqContainsAux_eq_true_implies (n + 1) 0
  · rintro ⟨pos, hpos⟩
    have hd := dfb_lt hash key pos
    exact seqContainsAux_eq_true_of_mem h hpos (n + 1) 0 (Nat.zero_le _) (by omega)

/-! ### Sequential Robin Hood Insertion (`seqAdd`) -/

/-- Pure sequential Robin Hood insertion loop starting at offset `stepIdx` from `base` with
currently carried key `activeKey` (at DFB `activeDist`), returning the updated table after placing
the carried key into the first empty bucket encountered. -/
def seqInsertLoop {K : Type u} {n : ℕ} (hash : K → Fin n) (base : Fin n) :
    ℕ → ℕ → K → ℕ → (Fin n → Option K) → (Fin n → Option K)
  | 0, _, _, _, table => table
  | fuel + 1, stepIdx, activeKey, activeDist, table =>
    match table (advance base stepIdx) with
    | none => Function.update table (advance base stepIdx) (some activeKey)
    | some k =>
      if dfb hash k (advance base stepIdx) < activeDist then
        seqInsertLoop hash base fuel (stepIdx + 1) k (dfb hash k (advance base stepIdx) + 1)
          (Function.update table (advance base stepIdx) (some activeKey))
      else
        seqInsertLoop hash base fuel (stepIdx + 1) activeKey (activeDist + 1) table

/-- One step of `seqInsertLoop` when the inspected bucket is empty. -/
theorem seqInsertLoop_succ_none {K : Type u} {n : ℕ} (hash : K → Fin n) (base : Fin n)
    (fuel stepIdx : ℕ) (activeKey : K) (activeDist : ℕ) (table : Fin n → Option K)
    (hnone : table (advance base stepIdx) = none) :
    seqInsertLoop hash base (fuel + 1) stepIdx activeKey activeDist table =
      Function.update table (advance base stepIdx) (some activeKey) := by
  simp only [seqInsertLoop, hnone]

/-- One step of `seqInsertLoop` when the inspected bucket holds `k` with `dfb < activeDist`
(Robin Hood swap). -/
theorem seqInsertLoop_succ_some_lt {K : Type u} {n : ℕ} (hash : K → Fin n) (base : Fin n)
    (fuel stepIdx : ℕ) (activeKey k : K) (activeDist : ℕ) (table : Fin n → Option K)
    (hsome : table (advance base stepIdx) = some k)
    (hswap : dfb hash k (advance base stepIdx) < activeDist) :
    seqInsertLoop hash base (fuel + 1) stepIdx activeKey activeDist table =
      seqInsertLoop hash base fuel (stepIdx + 1) k (dfb hash k (advance base stepIdx) + 1)
        (Function.update table (advance base stepIdx) (some activeKey)) := by
  simp only [seqInsertLoop, hsome, hswap, ↓reduceIte]

/-- One step of `seqInsertLoop` when the inspected bucket holds `k` with `¬ dfb < activeDist`
(no swap). -/
theorem seqInsertLoop_succ_some_ge {K : Type u} {n : ℕ} (hash : K → Fin n) (base : Fin n)
    (fuel stepIdx : ℕ) (activeKey k : K) (activeDist : ℕ) (table : Fin n → Option K)
    (hsome : table (advance base stepIdx) = some k)
    (hge : ¬ dfb hash k (advance base stepIdx) < activeDist) :
    seqInsertLoop hash base (fuel + 1) stepIdx activeKey activeDist table =
      seqInsertLoop hash base fuel (stepIdx + 1) activeKey (activeDist + 1) table := by
  simp only [seqInsertLoop, hsome, hge, ↓reduceIte]

/-- Sequential Robin Hood `Add` (`main.tex:317-325`, Fig. 1): if `key` is already present, leaves
the table unchanged and returns `false`; otherwise inserts `key` via Robin Hood swapping and
returns `true`. -/
def seqAdd {K : Type u} [DecidableEq K] {n : ℕ} (hash : K → Fin n)
    (table : Fin n → Option K) (key : K) : (Fin n → Option K) × Bool :=
  if seqContains hash table key then (table, false)
  else (seqInsertLoop hash (hash key) n 0 key 0 table, true)

/-- When `seqContains` is `false`, `(seqAdd hash table key).1` reduces to `seqInsertLoop`. -/
theorem seqAdd_fst_of_seqContains_false {K : Type u} [DecidableEq K] {n : ℕ} (hash : K → Fin n)
    (table : Fin n → Option K) (key : K) (h : seqContains hash table key = false) :
    (seqAdd hash table key).1 = seqInsertLoop hash (hash key) n 0 key 0 table := by
  simp only [seqAdd, h, Bool.false_eq_true, ↓reduceIte]

/-- Core inductive specification for `seqInsertLoop`, reusable by both sequential `seqAdd` and
concurrent `K-CAS` `Add`. -/
theorem seqInsertLoop_spec {K : Type u} {n : ℕ}
    {hash : K → Fin n} {orig : Fin n → Option K} {base : Fin n} {L : ℕ}
    (hL_lt : L < n)
    (hnone : orig (advance base L) = none) (hocc : ∀ t < L, orig (advance base t) ≠ none) :
    ∀ (fuel stepIdx : ℕ) (activeKey : K) (activeDist : ℕ) (cur : Fin n → Option K),
      stepIdx ≤ L → L - stepIdx < fuel →
      (∀ i : Fin n, (∀ t < stepIdx, i ≠ advance base t) → cur i = orig i) →
      dfb hash activeKey (advance base stepIdx) = activeDist →
      activeDist ≤ stepIdx →
      (∀ i : Fin n, cur i ≠ some activeKey) →
      (∀ i j k, cur i = some k → cur j = some k → i = j) →
      (∀ (j : Fin n) (y : K), cur (stepFwd j) = some y → 0 < dfb hash y (stepFwd j) →
        ∃ x, cur j = some x ∧ dfb hash y (stepFwd j) ≤ dfb hash x j + 1) →
      (stepIdx > 0 → ∃ x, cur (advance base (stepIdx - 1)) = some x ∧
        activeDist ≤ dfb hash x (advance base (stepIdx - 1)) + 1) →
      (∀ t < stepIdx, cur (advance base t) ≠ none) →
      let out := seqInsertLoop hash base fuel stepIdx activeKey activeDist cur
      RHInv hash out ∧
        (∀ k : K, (∃ i, out i = some k) ↔ (∃ i, cur i = some k) ∨ k = activeKey) ∧
        (∀ i : Fin n, (∀ t, stepIdx ≤ t → t ≤ L → i ≠ advance base t) → out i = cur i) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro stepIdx activeKey activeDist cur hle hfuel heq_ge hdf_act hdist_le hfresh
      hnodup hstep hprev hocc_lt
    unfold seqInsertLoop
    have hi_orig : cur (advance base stepIdx) = orig (advance base stepIdx) :=
      heq_ge _ fun t ht heq => by
        have := advance_inj_of_lt base (by omega) (by omega) heq
        omega
    by_cases hdone : stepIdx = L
    · -- Base case: reached empty slot at `L`, write `activeKey` into `advance base L`.
      subst hdone
      rw [hi_orig, hnone]
      dsimp only
      set pos := advance base stepIdx
      set out := Function.update cur pos (some activeKey)
      have hpos_cur : cur pos = none := hi_orig.trans hnone
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · -- nodup
        intro i j k hi hj
        by_cases hip : i = pos <;> by_cases hjp : j = pos
        · exact hip.trans hjp.symm
        · subst hip
          simp only [out, Function.update_self, Option.some.injEq] at hi
          simp only [out, Function.update_of_ne hjp] at hj
          exact absurd (hi ▸ hj) (hfresh j)
        · subst hjp
          simp only [out, Function.update_self, Option.some.injEq] at hj
          simp only [out, Function.update_of_ne hip] at hi
          exact absurd (hj ▸ hi) (hfresh i)
        · simp only [out, Function.update_of_ne hip, Function.update_of_ne hjp] at hi hj
          exact hnodup i j k hi hj
      · -- step
        intro j y hy hpos_y
        by_cases hj1 : stepFwd j = pos
        · rw [hj1] at hy hpos_y
          simp only [out, Function.update_self, Option.some.injEq] at hy
          subst hy
          have hstep_pos : stepIdx > 0 := by
            by_contra h0
            have hz : stepIdx = 0 := by omega
            rw [hz] at hdist_le
            omega
          obtain ⟨x, hx, hbx⟩ := hprev hstep_pos
          have hj_eq : j = advance base (stepIdx - 1) := by
            have h1 : stepFwd (advance base (stepIdx - 1)) = pos := by
              rw [stepFwd_advance]
              have : stepIdx - 1 + 1 = stepIdx := by omega
              rw [this]
            simpa only [stepBack_stepFwd] using congrArg stepBack (hj1.trans h1.symm)
          have hj_ne : j ≠ pos := by
            rw [hj_eq]
            intro heq
            have := advance_inj_of_lt base (by omega) hL_lt heq
            omega
          have hdfb_eq : dfb hash activeKey pos = activeDist := hdf_act
          refine ⟨x, ?_, ?_⟩
          · dsimp only [out]; rw [Function.update_of_ne hj_ne, hj_eq]; exact hx
          · rw [hj1, hj_eq, hdfb_eq]; exact hbx
        · simp only [out, Function.update_of_ne hj1] at hy
          by_cases hj : j = pos
          · subst hj
            obtain ⟨x, hx, _⟩ := hstep pos y hy hpos_y
            rw [hpos_cur] at hx
            nomatch hx
          · obtain ⟨x, hx, hdx⟩ := hstep j y hy hpos_y
            exact ⟨x, by simp only [out, Function.update_of_ne hj, hx], hdx⟩
      · -- hasAnchor
        by_cases hzero : stepIdx = 0
        · refine ⟨pos, Or.inr ⟨activeKey, ?_, ?_⟩⟩
          · simp only [out, Function.update_self]
          · rw [hdf_act]; omega
        · by_cases hother : ∃ e : Fin n, e ≠ pos ∧ cur e = none
          · obtain ⟨e, hne, he⟩ := hother
            exact ⟨e, Or.inl (by simp only [out, Function.update_of_ne hne, he])⟩
          · push Not at hother
            have hne_sf : stepFwd pos ≠ pos := by
              intro heq
              have h1 : stepFwd pos = advance base (stepIdx + 1) := stepFwd_advance _ _
              rw [h1] at heq
              have hval := congrArg Fin.val heq
              simp only [pos, advance] at hval
              have hmod : (base.val + stepIdx) % n = ((base.val + stepIdx) % n + 1) % n := by
                rw [Nat.mod_add_mod, Nat.add_assoc]
                exact hval.symm
              have hn_gt1 : 1 < n := by omega
              have hlt_m := Nat.mod_lt (base.val + stepIdx) (by omega : 0 < n)
              by_cases htop : (base.val + stepIdx) % n + 1 < n
              · rw [Nat.mod_eq_of_lt htop] at hmod; omega
              · have heqn : (base.val + stepIdx) % n + 1 = n := by omega
                rw [heqn, Nat.mod_self] at hmod; omega
            have hocc_sf : cur (stepFwd pos) ≠ none := hother (stepFwd pos) hne_sf
            obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hocc_sf
            have hdfb_z : dfb hash z (stepFwd pos) = 0 := by
              by_contra hnz
              obtain ⟨x, hx, _⟩ := hstep pos z hz (by omega)
              rw [hpos_cur] at hx
              nomatch hx
            exact ⟨stepFwd pos, Or.inr ⟨z, by simp only [out, Function.update_of_ne hne_sf, hz],
              hdfb_z⟩⟩
      · -- key set
        intro k
        constructor
        · rintro ⟨i, hi⟩
          by_cases hip : i = pos
          · subst hip
            simp only [out, Function.update_self, Option.some.injEq] at hi
            exact Or.inr hi.symm
          · simp only [out, Function.update_of_ne hip] at hi
            exact Or.inl ⟨i, hi⟩
        · rintro (⟨i, hi⟩ | rfl)
          · have hip : i ≠ pos := fun h => by rw [h, hpos_cur] at hi; nomatch hi
            exact ⟨i, by simp only [out, Function.update_of_ne hip, hi]⟩
          · exact ⟨pos, by simp only [out, Function.update_self]⟩
      · -- frame outside `[stepIdx .. L]`
        intro i hi
        exact Function.update_of_ne (hi stepIdx le_rfl le_rfl) _ _
    · -- Step case: `stepIdx < L`, so `orig (advance base stepIdx) = some k`.
      have hlt_L : stepIdx < L := by omega
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (hocc stepIdx hlt_L)
      rw [hi_orig, hk]
      dsimp only
      set pos := advance base stepIdx
      have hpos_cur : cur pos = some k := hi_orig.trans hk
      have hk_ne_act : k ≠ activeKey := fun h => hfresh pos (h ▸ hpos_cur)
      have hnext_lt : stepIdx + 1 < n := by omega
      by_cases hswap : dfb hash k pos < activeDist
      · simp only [hswap, ↓reduceIte]
        set cur' := Function.update cur pos (some activeKey)
        have hdfb_k_next : dfb hash k (advance base (stepIdx + 1)) = dfb hash k pos + 1 := by
          rw [advance_succ]
          have hd_lt : dfb hash k pos + 1 < n := by omega
          calc dfb hash k (stepFwd pos)
            _ = dfb hash k (stepFwd (advance (hash k) (dfb hash k pos))) := by rw [advance_dfb]
            _ = dfb hash k (advance (hash k) (dfb hash k pos + 1)) := by rw [stepFwd_advance]
            _ = dfb hash k pos + 1 := cyclicDist_advance (hash k) hd_lt
        have hfresh_k : ∀ i : Fin n, cur' i ≠ some k := by
          intro i hi
          by_cases hip : i = pos
          · subst hip
            simp only [cur', Function.update_self, Option.some.injEq] at hi
            exact hk_ne_act hi.symm
          · simp only [cur', Function.update_of_ne hip] at hi
            exact hip (hnodup i pos k hi hpos_cur)
        have hnodup' : ∀ i j x, cur' i = some x → cur' j = some x → i = j := by
          intro i j x hi hj
          by_cases hip : i = pos <;> by_cases hjp : j = pos
          · exact hip.trans hjp.symm
          · subst hip
            simp only [cur', Function.update_self, Option.some.injEq] at hi
            simp only [cur', Function.update_of_ne hjp] at hj
            exact absurd (hi ▸ hj) (hfresh j)
          · subst hjp
            simp only [cur', Function.update_self, Option.some.injEq] at hj
            simp only [cur', Function.update_of_ne hip] at hi
            exact absurd (hj ▸ hi) (hfresh i)
          · simp only [cur', Function.update_of_ne hip, Function.update_of_ne hjp] at hi hj
            exact hnodup i j x hi hj
        have hstep' : ∀ (j : Fin n) (y : K),
            cur' (stepFwd j) = some y → 0 < dfb hash y (stepFwd j) →
              ∃ x, cur' j = some x ∧ dfb hash y (stepFwd j) ≤ dfb hash x j + 1 := by
          intro j y hy hpos_y
          by_cases hj1 : stepFwd j = pos
          · rw [hj1] at hy hpos_y
            simp only [cur', Function.update_self, Option.some.injEq] at hy
            subst hy
            have hst_pos : stepIdx > 0 := by omega
            obtain ⟨x, hx, hbx⟩ := hprev hst_pos
            have hj_eq : j = advance base (stepIdx - 1) := by
              have h1 : stepFwd (advance base (stepIdx - 1)) = pos := by
                rw [stepFwd_advance]
                have : stepIdx - 1 + 1 = stepIdx := by omega
                rw [this]
              simpa only [stepBack_stepFwd] using congrArg stepBack (hj1.trans h1.symm)
            have hj_ne : j ≠ pos := by
              rw [hj_eq]
              intro heq
              have := advance_inj_of_lt base (by omega) (by omega) heq
              omega
            have hdfb_eq : dfb hash activeKey pos = activeDist := hdf_act
            refine ⟨x, ?_, ?_⟩
            · dsimp only [cur']; rw [Function.update_of_ne hj_ne, hj_eq]; exact hx
            · rw [hj1, hj_eq, hdfb_eq]; exact hbx
          · simp only [cur', Function.update_of_ne hj1] at hy
            obtain ⟨x, hx, hdx⟩ := hstep j y hy hpos_y
            by_cases hj : j = pos
            · subst hj
              rw [hpos_cur] at hx
              cases Option.some.inj hx
              exact ⟨activeKey, by simp only [cur', Function.update_self], by omega⟩
            · exact ⟨x, by simp only [cur', Function.update_of_ne hj, hx], hdx⟩
        have hprev' : stepIdx + 1 > 0 → ∃ x, cur' (advance base (stepIdx + 1 - 1)) = some x ∧
            dfb hash k pos + 1 ≤ dfb hash x (advance base (stepIdx + 1 - 1)) + 1 := by
          intro _
          simp only [Nat.add_sub_cancel]
          have hdfb_eq : dfb hash activeKey pos = activeDist := hdf_act
          refine ⟨activeKey, ?_, ?_⟩
          · change cur' pos = some activeKey; simp only [cur', Function.update_self]
          · change dfb hash k pos + 1 ≤ dfb hash activeKey pos + 1; omega
        have hocc_lt' : ∀ t < stepIdx + 1, cur' (advance base t) ≠ none := by
          intro t ht
          by_cases hteq : t = stepIdx
          · subst hteq
            change cur' pos ≠ none
            simp only [cur', Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
          · have hne : advance base t ≠ pos := fun h =>
              hteq (advance_inj_of_lt base (by omega) (by omega) h)
            simp only [cur', Function.update_of_ne hne]
            exact hocc_lt t (by omega)
        have heq_ge' : ∀ i : Fin n, (∀ t < stepIdx + 1, i ≠ advance base t) → cur' i = orig i := by
          intro i hi
          dsimp only [cur']
          rw [Function.update_of_ne (hi stepIdx (Nat.lt_succ_self _))]
          exact heq_ge i fun t ht => hi t (Nat.lt_succ_of_lt ht)
        obtain ⟨hrh, hkeys, hframe⟩ := ih (stepIdx + 1) k (dfb hash k pos + 1) cur'
          (by omega) (by omega) heq_ge' hdfb_k_next (by omega) hfresh_k hnodup' hstep'
          hprev' hocc_lt'
        refine ⟨hrh, ?_, ?_⟩
        · intro x
          rw [hkeys x]
          constructor
          · rintro (⟨i, hi⟩ | rfl)
            · by_cases hip : i = pos
              · subst hip
                simp only [cur', Function.update_self, Option.some.injEq] at hi
                exact Or.inr hi.symm
              · simp only [cur', Function.update_of_ne hip] at hi
                exact Or.inl ⟨i, hi⟩
            · exact Or.inl ⟨pos, hpos_cur⟩
          · rintro (⟨i, hi⟩ | rfl)
            · by_cases hip : i = pos
              · subst hip
                rw [hpos_cur] at hi
                exact Or.inr (Option.some.inj hi).symm
              · exact Or.inl ⟨i, by simp only [cur', Function.update_of_ne hip, hi]⟩
            · exact Or.inl ⟨pos, by simp only [cur', Function.update_self]⟩
        · intro i hi
          rw [hframe i fun t ht1 ht2 => hi t (by omega) ht2]
          exact Function.update_of_ne (hi stepIdx le_rfl (by omega)) _ _
      · simp only [hswap, ↓reduceIte]
        have hdfb_act_next : dfb hash activeKey (advance base (stepIdx + 1)) = activeDist + 1 := by
          rw [advance_succ]
          have hd_lt : activeDist + 1 < n := by omega
          calc dfb hash activeKey (stepFwd pos)
            _ = dfb hash activeKey (stepFwd (advance (hash activeKey) activeDist)) := by
              rw [← hdf_act, advance_dfb]
            _ = dfb hash activeKey (advance (hash activeKey) (activeDist + 1)) := by
              rw [stepFwd_advance]
            _ = activeDist + 1 := cyclicDist_advance (hash activeKey) hd_lt
        have hprev' : stepIdx + 1 > 0 → ∃ x, cur (advance base (stepIdx + 1 - 1)) = some x ∧
            activeDist + 1 ≤ dfb hash x (advance base (stepIdx + 1 - 1)) + 1 := by
          intro _
          simp only [Nat.add_sub_cancel]
          exact ⟨k, hpos_cur, by change activeDist + 1 ≤ dfb hash k pos + 1; omega⟩
        have hocc_lt' : ∀ t < stepIdx + 1, cur (advance base t) ≠ none := by
          intro t ht
          by_cases hteq : t = stepIdx
          · subst hteq; rw [hpos_cur]; exact Option.some_ne_none _
          · exact hocc_lt t (by omega)
        have heq_ge' : ∀ i : Fin n, (∀ t < stepIdx + 1, i ≠ advance base t) → cur i = orig i :=
          fun i hi => heq_ge i fun t ht => hi t (Nat.lt_succ_of_lt ht)
        obtain ⟨hrh, hkeys, hframe⟩ := ih (stepIdx + 1) activeKey (activeDist + 1) cur
          (by omega) (by omega) heq_ge' hdfb_act_next (by omega) hfresh hnodup hstep
          hprev' hocc_lt'
        exact ⟨hrh, hkeys, fun i hi => hframe i fun t ht1 ht2 => hi t (by omega) ht2⟩

/-- Minimal empty-slot offset from `base` whenever the table has at least one empty bucket. -/
theorem exists_min_none_offset {K : Type u} {n : ℕ} {table : Fin n → Option K}
    (base : Fin n) (hfree : ∃ e : Fin n, table e = none) :
    ∃ L < n, table (advance base L) = none ∧ ∀ t < L, table (advance base t) ≠ none := by
  classical
  have hex : ∃ d, d < n ∧ table (advance base d) = none := by
    obtain ⟨e, he⟩ := hfree
    obtain ⟨d, hd, rfl⟩ := exists_advance_eq base e
    exact ⟨d, hd, he⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun t ht hnone => ?_⟩
  exact Nat.find_min hex ht ⟨lt_trans ht (Nat.find_spec hex).1, hnone⟩

/-- Sequential Robin Hood insertion preserves `RHInv`, adds `key`, and returns `true` iff `key`
was absent (assuming the table has at least one empty bucket when `key` is absent). -/
theorem seqAdd_spec {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (key : K)
    (hcap : key ∈ tableKeys table ∨ ∃ e : Fin n, table e = none) :
    RHInv hash (seqAdd hash table key).1 ∧
      tableKeys (seqAdd hash table key).1 = insert key (tableKeys table) ∧
      (seqAdd hash table key).2 = decide (key ∉ tableKeys table) := by
  unfold seqAdd
  by_cases hmem : key ∈ tableKeys table
  · have hcont : seqContains hash table key = true := (seqContains_eq_true_iff h key).mpr hmem
    simp only [hcont, ↓reduceIte, hmem, not_true_eq_false, decide_false, Finset.insert_eq_of_mem]
    exact ⟨h, trivial, trivial⟩
  · have hcont : seqContains hash table key = false := by
      cases hc : seqContains hash table key
      · rfl
      · exact absurd ((seqContains_eq_true_iff h key).mp hc) hmem
    have hfree : ∃ e : Fin n, table e = none := hcap.resolve_left hmem
    obtain ⟨L, hL_lt, hnone, hocc⟩ := exists_min_none_offset (hash key) hfree
    have hfresh : ∀ i : Fin n, table i ≠ some key := fun i hi =>
      hmem (mem_tableKeys_iff.mpr ⟨i, hi⟩)
    obtain ⟨hrh, hkeys, _⟩ := seqInsertLoop_spec (hash := hash) hL_lt hnone hocc n 0 key 0 table
      (Nat.zero_le L) (by omega) (fun _ _ => rfl) (by simp) le_rfl hfresh h.nodup h.step
      (by omega) (fun _ ht => by omega)
    simp only [hcont, Bool.false_eq_true, ↓reduceIte, hmem, not_false_eq_true, decide_true]
    refine ⟨hrh, ?_, trivial⟩
    ext k
    simp only [mem_tableKeys_iff, Finset.mem_insert]
    rw [hkeys k, or_comm]

/-- Sequential Robin Hood insertion preserves `RHInv`. -/
theorem seqAdd_rhInv {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (key : K)
    (hcap : key ∈ tableKeys table ∨ ∃ e : Fin n, table e = none) :
    RHInv hash (seqAdd hash table key).1 :=
  (seqAdd_spec h key hcap).1

/-- Sequential Robin Hood insertion updates `tableKeys` by `insert key`. -/
theorem seqAdd_tableKeys {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (key : K)
    (hcap : key ∈ tableKeys table ∨ ∃ e : Fin n, table e = none) :
    tableKeys (seqAdd hash table key).1 = insert key (tableKeys table) :=
  (seqAdd_spec h key hcap).2.1

/-! ### Sequential Robin Hood Backward-Shift Deletion (`seqRemove`) -/

/-- Backward-shift deletion at bucket `pos` with explicit shift length `L`:
for `0 ≤ t < L`, `out (advance pos t) = table (advance pos (t + 1))`,
`out (advance pos L) = none`, and all other buckets are unchanged (`main.tex:335-342`, Fig. 4). -/
def backwardShift {K : Type u} {n : ℕ} (table : Fin n → Option K)
    (pos : Fin n) (L : ℕ) : Fin n → Option K :=
  fun i =>
    if cyclicDist pos i < L then table (stepFwd i)
    else if cyclicDist pos i = L then none
    else table i

/-- Value of `backwardShift` at a bucket strictly inside the shifted prefix (`cyclicDist < L`). -/
theorem backwardShift_of_lt {K : Type u} {n : ℕ} (table : Fin n → Option K)
    (pos i : Fin n) {L : ℕ} (h : cyclicDist pos i < L) :
    backwardShift table pos L i = table (stepFwd i) := by
  simp only [backwardShift, h, ↓reduceIte]

/-- Value of `backwardShift` at the trailing vacated bucket (`cyclicDist = L`). -/
theorem backwardShift_of_eq {K : Type u} {n : ℕ} (table : Fin n → Option K)
    (pos i : Fin n) {L : ℕ} (h : cyclicDist pos i = L) :
    backwardShift table pos L i = none := by
  simp only [backwardShift, h, lt_irrefl, ↓reduceIte]

/-- Value of `backwardShift` at any bucket outside the shifted range (`L < cyclicDist`). -/
theorem backwardShift_of_gt {K : Type u} {n : ℕ} (table : Fin n → Option K)
    (pos i : Fin n) {L : ℕ} (h : L < cyclicDist pos i) :
    backwardShift table pos L i = table i := by
  have h1 : ¬ cyclicDist pos i < L := by omega
  have h2 : cyclicDist pos i ≠ L := by omega
  simp only [backwardShift, h1, h2, ↓reduceIte]

/-- Backward-shift deletion preserves `RHInv` and removes `key` (and only `key`) whenever
`table pos = some key`, `L < n`, every shifted slot `pos + 1 .. pos + L` has positive DFB, and
the stopping slot `pos + L + 1` is either `none` or has `dfb = 0`. -/
theorem backwardShift_spec {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) {pos : Fin n} {key : K} {L : ℕ}
    (hpos : table pos = some key) (hL_lt : L < n)
    (hshift : ∀ t, 1 ≤ t → t ≤ L →
      ∃ z, table (advance pos t) = some z ∧ 0 < dfb hash z (advance pos t))
    (hstop : table (advance pos (L + 1)) = none ∨
      ∃ z, table (advance pos (L + 1)) = some z ∧ dfb hash z (advance pos (L + 1)) = 0) :
    RHInv hash (backwardShift table pos L) ∧
      tableKeys (backwardShift table pos L) = (tableKeys table).erase key := by
  set out := backwardShift table pos L
  have hout_lt : ∀ t < L, out (advance pos t) = table (advance pos (t + 1)) := by
    intro t ht
    simp only [out, backwardShift, cyclicDist_advance pos (by omega : t < n), ht, ↓reduceIte,
      stepFwd_advance]
  have hout_eq : out (advance pos L) = none := by
    simp only [out, backwardShift, cyclicDist_advance pos hL_lt, lt_irrefl, ↓reduceIte]
  have hout_gt : ∀ i : Fin n, L < cyclicDist pos i → out i = table i := by
    intro i hi
    have h1 : ¬ cyclicDist pos i < L := by omega
    have h2 : cyclicDist pos i ≠ L := by omega
    simp only [out, backwardShift, h1, h2, ↓reduceIte]
  have hdfb_shifted : ∀ t < L, ∀ z, table (advance pos (t + 1)) = some z →
      dfb hash z (advance pos t) + 1 = dfb hash z (advance pos (t + 1)) := by
    intro t ht z hz
    obtain ⟨z', hz', hpos_z'⟩ := hshift (t + 1) (by omega) (by omega)
    rw [hz] at hz'
    cases Option.some.inj hz'
    rw [advance_succ] at hpos_z' ⊢
    exact (dfb_stepFwd_of_pos hash z (advance pos t) hpos_z').symm
  have hout_some : ∀ i z, out i = some z →
      (cyclicDist pos i < L ∧ table (stepFwd i) = some z) ∨
      (L < cyclicDist pos i ∧ table i = some z) := by
    intro i z hz
    simp only [out, backwardShift] at hz
    by_cases h1 : cyclicDist pos i < L
    · simp only [h1, ↓reduceIte] at hz
      exact Or.inl ⟨h1, hz⟩
    · simp only [h1, ↓reduceIte] at hz
      by_cases h2 : cyclicDist pos i = L
      · simp only [h2, ↓reduceIte] at hz
        nomatch hz
      · simp only [h2, ↓reduceIte] at hz
        exact Or.inr ⟨by omega, hz⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- nodup
    intro i j z hi hj
    rcases hout_some i z hi with ⟨di, hti⟩ | ⟨di, hti⟩ <;>
      rcases hout_some j z hj with ⟨dj, htj⟩ | ⟨dj, htj⟩
    · have hsf := h.nodup (stepFwd i) (stepFwd j) z hti htj
      simpa only [stepBack_stepFwd] using congrArg stepBack hsf
    · have hsf := h.nodup (stepFwd i) j z hti htj
      have hcd : cyclicDist pos (stepFwd i) = cyclicDist pos i + 1 := by
        calc cyclicDist pos (stepFwd i)
          _ = cyclicDist pos (stepFwd (advance pos (cyclicDist pos i))) := by
            rw [advance_cyclicDist]
          _ = cyclicDist pos (advance pos (cyclicDist pos i + 1)) := by rw [stepFwd_advance]
          _ = cyclicDist pos i + 1 := cyclicDist_advance pos (by omega)
      rw [hsf] at hcd
      omega
    · have hsf := h.nodup i (stepFwd j) z hti htj
      have hcd : cyclicDist pos (stepFwd j) = cyclicDist pos j + 1 := by
        calc cyclicDist pos (stepFwd j)
          _ = cyclicDist pos (stepFwd (advance pos (cyclicDist pos j))) := by
            rw [advance_cyclicDist]
          _ = cyclicDist pos (advance pos (cyclicDist pos j + 1)) := by rw [stepFwd_advance]
          _ = cyclicDist pos j + 1 := cyclicDist_advance pos (by omega)
      rw [← hsf] at hcd
      omega
    · exact h.nodup i j z hti htj
  · -- step
    intro j y hy hpos_y
    set d := cyclicDist pos (stepFwd j)
    have hd_lt : d < n := cyclicDist_lt pos (stepFwd j)
    have hsf_eq : stepFwd j = advance pos d := (advance_cyclicDist pos (stepFwd j)).symm
    by_cases hd0 : d = 0
    · have hsf_pos : stepFwd j = pos := by rw [hsf_eq, hd0, advance_zero]
      rw [hsf_pos] at hy hpos_y
      by_cases hL0 : L = 0
      · rw [← advance_zero pos, ← hL0, hout_eq] at hy
        nomatch hy
      · have hL_pos : 0 < L := by omega
        have hy_tab : table (advance pos 1) = some y := by
          rw [← advance_zero pos, hout_lt 0 hL_pos] at hy
          exact hy
        have hdfb_y : dfb hash y pos + 1 = dfb hash y (advance pos 1) := by
          simpa only [advance_zero] using hdfb_shifted 0 hL_pos y hy_tab
        have hy_sf : table (stepFwd pos) = some y := hy_tab
        have hpos_y1 : 0 < dfb hash y (stepFwd pos) := by
          change 0 < dfb hash y (advance pos 1)
          omega
        obtain ⟨x0, hx0, hdx0⟩ := h.step pos y hy_sf hpos_y1
        rw [hpos] at hx0
        have hx0_eq : x0 = key := (Option.some.inj hx0).symm
        subst hx0_eq
        have hdx0' : dfb hash y (advance pos 1) ≤ dfb hash x0 pos + 1 := hdx0
        by_cases hLmax : L + 1 = n
        · have hstop_pos : advance pos (L + 1) = pos := by rw [hLmax, advance_n_eq]
          rw [hstop_pos, hpos] at hstop
          rcases hstop with hno | ⟨z, hz, hdz⟩
          · nomatch hno
          · have hz_eq : z = x0 := (Option.some.inj hz).symm
            subst hz_eq
            omega
        · have hj_cd : cyclicDist pos j = n - 1 := by
            have h1 : stepFwd (advance pos (n - 1)) = pos := by
              rw [stepFwd_advance]
              have : n - 1 + 1 = n := by omega
              rw [this, advance_n_eq]
            have hjeq : j = advance pos (n - 1) := by
              simpa only [stepBack_stepFwd] using congrArg stepBack (hsf_pos.trans h1.symm)
            rw [hjeq, cyclicDist_advance pos (by omega)]
          have hj_out : out j = table j := hout_gt j (by omega)
          obtain ⟨x, hx, hdx⟩ := h.step j x0 (by rwa [hsf_pos]) (by rw [hsf_pos]; omega)
          rw [hsf_pos] at hdx ⊢
          exact ⟨x, by rw [hj_out, hx], by omega⟩
    · have hj_eq : j = advance pos (d - 1) := by
        have h1 : stepFwd (advance pos (d - 1)) = advance pos d := by
          rw [stepFwd_advance]
          have : d - 1 + 1 = d := by omega
          rw [this]
        simpa only [stepBack_stepFwd] using congrArg stepBack (hsf_eq.trans h1.symm)
      by_cases hd_lt_L : d < L
      · rw [hsf_eq] at hy hpos_y ⊢
        rw [hout_lt d hd_lt_L] at hy
        have hdfb_y := hdfb_shifted d hd_lt_L y hy
        have hpos_y1 : 0 < dfb hash y (stepFwd (advance pos d)) := by
          rw [stepFwd_advance]; omega
        obtain ⟨x, hx, hdx⟩ := h.step (advance pos d) y (by rwa [stepFwd_advance]) hpos_y1
        rw [stepFwd_advance] at hdx
        have hd_sub : d - 1 + 1 = d := by omega
        have hdfb_x := hdfb_shifted (d - 1) (by omega) x (by rwa [hd_sub])
        rw [hd_sub] at hdfb_x
        refine ⟨x, ?_, ?_⟩
        · rw [hj_eq, hout_lt (d - 1) (by omega), hd_sub]
          exact hx
        · rw [hj_eq]; omega
      · by_cases hd_eq_L : d = L
        · rw [hsf_eq, hd_eq_L, hout_eq] at hy
          nomatch hy
        · by_cases hd_eq_L1 : d = L + 1
          · rw [hsf_eq, hd_eq_L1] at hy hpos_y
            have hcd_L1 : L < cyclicDist pos (advance pos (L + 1)) := by
              rw [cyclicDist_advance pos (by omega)]; omega
            rw [hout_gt (advance pos (L + 1)) hcd_L1] at hy
            rcases hstop with hno | ⟨z, hz, hdz⟩
            · rw [hno] at hy; nomatch hy
            · rw [hz] at hy; cases Option.some.inj hy; omega
          · have hj_gt : L < cyclicDist pos j := by
              rw [hj_eq, cyclicDist_advance pos (by omega)]; omega
            rw [hout_gt (stepFwd j) (by omega)] at hy
            obtain ⟨x, hx, hdx⟩ := h.step j y hy hpos_y
            exact ⟨x, by rw [hout_gt j hj_gt, hx], hdx⟩
  · -- hasAnchor: `out (advance pos L) = none`!
    exact ⟨advance pos L, Or.inl hout_eq⟩
  · -- tableKeys = (tableKeys table).erase key
    ext z
    simp only [mem_tableKeys_iff, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi⟩
      rcases hout_some i z hi with ⟨di, hti⟩ | ⟨di, hti⟩
      · refine ⟨?_, ⟨stepFwd i, hti⟩⟩
        rintro rfl
        have hsf := h.nodup (stepFwd i) pos z hti hpos
        have hcd : cyclicDist pos (stepFwd i) = cyclicDist pos i + 1 := by
          calc cyclicDist pos (stepFwd i)
            _ = cyclicDist pos (stepFwd (advance pos (cyclicDist pos i))) := by
              rw [advance_cyclicDist]
            _ = cyclicDist pos (advance pos (cyclicDist pos i + 1)) := by rw [stepFwd_advance]
            _ = cyclicDist pos i + 1 := cyclicDist_advance pos (by omega)
        rw [hsf, cyclicDist_self] at hcd
        omega
      · refine ⟨?_, ⟨i, hti⟩⟩
        rintro rfl
        have heq := h.nodup i pos z hti hpos
        rw [heq, cyclicDist_self] at di
        omega
    · rintro ⟨hne, i, hi⟩
      set d := cyclicDist pos i
      have hd_lt : d < n := cyclicDist_lt pos i
      have hi_eq : i = advance pos d := (advance_cyclicDist pos i).symm
      have hd_pos : 0 < d := by
        by_contra h0
        have hz : d = 0 := by omega
        rw [hi_eq, hz, advance_zero, hpos] at hi
        exact hne (Option.some.inj hi).symm
      by_cases hd_le : d ≤ L
      · refine ⟨advance pos (d - 1), ?_⟩
        rw [hout_lt (d - 1) (by omega)]
        have : d - 1 + 1 = d := by omega
        rw [this, ← hi_eq, hi]
      · exact ⟨i, by rw [hout_gt i (by omega), hi]⟩

/-- Existence of a valid backward-shift stopping offset `L < n` from any occupied bucket `pos`
under `RHInv`. -/
theorem RHInv.exists_shift_stop {K : Type u} {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (pos : Fin n) :
    ∃ L < n,
      (∀ t, 1 ≤ t → t ≤ L →
        ∃ z, table (advance pos t) = some z ∧ 0 < dfb hash z (advance pos t)) ∧
      (table (advance pos (L + 1)) = none ∨
        ∃ z, table (advance pos (L + 1)) = some z ∧ dfb hash z (advance pos (L + 1)) = 0) := by
  classical
  let Stop (L : ℕ) : Prop :=
    table (advance pos (L + 1)) = none ∨
      ∃ z, table (advance pos (L + 1)) = some z ∧ dfb hash z (advance pos (L + 1)) = 0
  have hex : ∃ L, L < n ∧ Stop L := by
    obtain ⟨j, hj⟩ := h.hasAnchor
    obtain ⟨d, hd, rfl⟩ := exists_advance_eq pos j
    by_cases hd0 : d = 0
    · subst hd0
      have hn_pos : 0 < n := Nat.zero_lt_of_lt pos.isLt
      refine ⟨n - 1, by omega, ?_⟩
      dsimp only [Stop]
      have h1 : advance pos (n - 1 + 1) = advance pos 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, advance_n_eq, advance_zero]
      rwa [h1]
    · refine ⟨d - 1, by omega, ?_⟩
      dsimp only [Stop]
      have h1 : d - 1 + 1 = d := by omega
      rwa [h1]
  have hfind_lt : Nat.find hex < n := (Nat.find_spec hex).1
  refine ⟨Nat.find hex, hfind_lt, ?_, (Nat.find_spec hex).2⟩
  intro t ht1 ht2
  have hnot := Nat.find_min hex (by omega : t - 1 < Nat.find hex)
  have hnotStop : ¬ Stop (t - 1) := fun hs => hnot ⟨by omega, hs⟩
  have ht_eq : t - 1 + 1 = t := by omega
  simp only [Stop, ht_eq, not_or, not_exists, not_and] at hnotStop
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hnotStop.1
  exact ⟨z, hz, Nat.pos_of_ne_zero (hnotStop.2 z hz)⟩

/-- Fuel-bounded search for the stopping offset of backward-shift deletion starting from `pos`. -/
def findShiftLen {K : Type u} {n : ℕ} (hash : K → Fin n) (table : Fin n → Option K)
    (pos : Fin n) : ℕ → ℕ → ℕ
  | 0, len => len
  | fuel + 1, len =>
    match table (advance pos (len + 1)) with
    | none => len
    | some z =>
      if dfb hash z (advance pos (len + 1)) = 0 then len
      else findShiftLen hash table pos fuel (len + 1)

/-- Fuel-bounded index lookup for sequential `Remove`. -/
def seqFindIndexAux {K : Type u} [DecidableEq K] {n : ℕ} (hash : K → Fin n)
    (table : Fin n → Option K) (key : K) : ℕ → ℕ → Option (Fin n)
  | 0, _ => none
  | fuel + 1, dist =>
    match table (advance (hash key) dist) with
    | none => none
    | some k =>
      if k = key then some (advance (hash key) dist)
      else if dfb hash k (advance (hash key) dist) < dist then none
      else seqFindIndexAux hash table key fuel (dist + 1)

/-- Sequential Robin Hood `Remove` with backward shifting (`main.tex:335-342`, Fig. 4). -/
def seqRemove {K : Type u} [DecidableEq K] {n : ℕ} (hash : K → Fin n)
    (table : Fin n → Option K) (key : K) : (Fin n → Option K) × Bool :=
  match seqFindIndexAux hash table key (n + 1) 0 with
  | none => (table, false)
  | some pos => (backwardShift table pos (findShiftLen hash table pos n 0), true)

private theorem seqFindIndexAux_eq_some_implies {K : Type u} [DecidableEq K] {n : ℕ}
    {hash : K → Fin n} {table : Fin n → Option K} {key : K} :
    ∀ fuel dist pos, seqFindIndexAux hash table key fuel dist = some pos →
      table pos = some key
  | 0, _, _, h => nomatch h
  | fuel + 1, dist, pos, h => by
    unfold seqFindIndexAux at h
    cases htab : table (advance (hash key) dist) with
    | none => rw [htab] at h; nomatch h
    | some k =>
      rw [htab] at h
      by_cases hk : k = key
      · subst hk
        simp only [↓reduceIte, Option.some.injEq] at h
        rwa [← h]
      · simp only [hk, ↓reduceIte] at h
        by_cases hd : dfb hash k (advance (hash key) dist) < dist
        · simp only [hd, ↓reduceIte] at h; nomatch h
        · simp only [hd, ↓reduceIte] at h
          exact seqFindIndexAux_eq_some_implies fuel (dist + 1) pos h

private theorem seqFindIndexAux_eq_some_of_mem {K : Type u} [DecidableEq K] {n : ℕ}
    {hash : K → Fin n} {table : Fin n → Option K} (h : RHInv hash table) {pos : Fin n}
    {key : K} (hpos : table pos = some key) :
    ∀ fuel dist, dist ≤ dfb hash key pos → dfb hash key pos - dist < fuel →
      seqFindIndexAux hash table key fuel dist = some pos
  | 0, _, _, hlt => by omega
  | fuel + 1, dist, hle, hlt => by
    unfold seqFindIndexAux
    obtain ⟨x, hx, hdx⟩ := h.probe_occupied hpos hle
    rw [hx]
    by_cases hxk : x = key
    · subst hxk
      simp only [↓reduceIte, Option.some.injEq]
      exact h.nodup _ pos x hx hpos
    · simp only [hxk, ↓reduceIte]
      have hnotlt : ¬ dfb hash x (advance (hash key) dist) < dist := by omega
      simp only [hnotlt, ↓reduceIte]
      have hne_d : dist ≠ dfb hash key pos := by
        intro heq
        subst heq
        rw [advance_dfb, hpos] at hx
        exact hxk (Option.some.inj hx).symm
      exact seqFindIndexAux_eq_some_of_mem h hpos fuel (dist + 1) (by omega) (by omega)

private theorem findShiftLen_eq {K : Type u} {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} {pos : Fin n} {L : ℕ}
    (hshift : ∀ t, 1 ≤ t → t ≤ L →
      ∃ z, table (advance pos t) = some z ∧ 0 < dfb hash z (advance pos t))
    (hstop : table (advance pos (L + 1)) = none ∨
      ∃ z, table (advance pos (L + 1)) = some z ∧ dfb hash z (advance pos (L + 1)) = 0) :
    ∀ fuel len, len ≤ L → L - len < fuel → findShiftLen hash table pos fuel len = L
  | 0, _, _, hlt => by omega
  | fuel + 1, len, hle, hlt => by
    unfold findShiftLen
    by_cases hdone : len = L
    · subst hdone
      rcases hstop with hnone | ⟨z, hz, hdz⟩
      · rw [hnone]
      · rw [hz]; simp only [hdz, ↓reduceIte]
    · obtain ⟨z, hz, hpos_z⟩ := hshift (len + 1) (by omega) (by omega)
      rw [hz]
      have hne0 : dfb hash z (advance pos (len + 1)) ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      exact findShiftLen_eq hshift hstop fuel (len + 1) (by omega) (by omega)

/-- Sequential Robin Hood backward-shift deletion preserves `RHInv`, erases `key`, and returns
`true` iff `key` was present (`main.tex:335-342`). -/
theorem seqRemove_spec {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (key : K) :
    RHInv hash (seqRemove hash table key).1 ∧
      tableKeys (seqRemove hash table key).1 = (tableKeys table).erase key ∧
      (seqRemove hash table key).2 = decide (key ∈ tableKeys table) := by
  unfold seqRemove
  by_cases hmem : key ∈ tableKeys table
  · obtain ⟨pos, hpos⟩ := mem_tableKeys_iff.mp hmem
    have hfind : seqFindIndexAux hash table key (n + 1) 0 = some pos :=
      seqFindIndexAux_eq_some_of_mem h hpos (n + 1) 0 (Nat.zero_le _)
        (by have := dfb_lt hash key pos; omega)
    obtain ⟨L, hL_lt, hshift, hstop⟩ := h.exists_shift_stop pos
    have hlen : findShiftLen hash table pos n 0 = L :=
      findShiftLen_eq hshift hstop n 0 (Nat.zero_le L) (by omega)
    rw [hfind]
    dsimp only
    rw [hlen]
    obtain ⟨hrh, hkeys⟩ := backwardShift_spec h hpos hL_lt hshift hstop
    simp only [hmem, decide_true]
    exact ⟨hrh, hkeys, trivial⟩
  · have hfind : seqFindIndexAux hash table key (n + 1) 0 = none := by
      cases hf : seqFindIndexAux hash table key (n + 1) 0 with
      | none => rfl
      | some pos =>
        exact absurd (mem_tableKeys_iff.mpr ⟨pos, seqFindIndexAux_eq_some_implies _ _ _ hf⟩) hmem
    rw [hfind]
    simp only [hmem, decide_false, Finset.erase_eq_of_notMem hmem]
    exact ⟨h, trivial, trivial⟩

/-- Sequential Robin Hood backward-shift deletion preserves `RHInv`. -/
theorem seqRemove_rhInv {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (key : K) :
    RHInv hash (seqRemove hash table key).1 :=
  (seqRemove_spec h key).1

/-- Sequential Robin Hood backward-shift deletion updates `tableKeys` by `erase`. -/
theorem seqRemove_tableKeys {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) (key : K) :
    tableKeys (seqRemove hash table key).1 = (tableKeys table).erase key :=
  (seqRemove_spec h key).2.1

/-- When `key` resides at `pos` and `L < n` is the shift length stopping at `pos + L + 1`,
`(seqRemove hash table key).1` equals `backwardShift table pos L`. -/
theorem seqRemove_fst_eq_backwardShift {K : Type u} [DecidableEq K] {n : ℕ} {hash : K → Fin n}
    {table : Fin n → Option K} (h : RHInv hash table) {pos : Fin n} {key : K} {L : ℕ}
    (hpos : table pos = some key) (hL_lt : L < n)
    (hshift : ∀ t, 1 ≤ t → t ≤ L →
      ∃ z, table (advance pos t) = some z ∧ 0 < dfb hash z (advance pos t))
    (hstop : table (advance pos (L + 1)) = none ∨
      ∃ z, table (advance pos (L + 1)) = some z ∧ dfb hash z (advance pos (L + 1)) = 0) :
    (seqRemove hash table key).1 = backwardShift table pos L := by
  unfold seqRemove
  have hfind : seqFindIndexAux hash table key (n + 1) 0 = some pos :=
    seqFindIndexAux_eq_some_of_mem h hpos (n + 1) 0 (Nat.zero_le _)
      (by have := dfb_lt hash key pos; omega)
  have hlen : findShiftLen hash table pos n 0 = L :=
    findShiftLen_eq hshift hstop n 0 (Nat.zero_le L) (by omega)
  rw [hfind]; dsimp only; rw [hlen]

end Papers.arxiv_1809_04339
