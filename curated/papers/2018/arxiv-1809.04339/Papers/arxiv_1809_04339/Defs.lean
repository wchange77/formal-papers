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

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress
public import Papers.arxiv_1809_04339.Sequential

/-!
# Concurrent `K-CAS` Robin Hood Hashing: Operational Model

This module defines the fine-grained multi-step concurrent `K-CAS` Robin Hood hash table
implementation of Section 3 (`main.tex:349-499`, Figs. 6–9) of Robert Kelly, Barak A. Pearlmutter,
and Phil Maguire, *Concurrent Robin Hood Hashing* (`arXiv:1809.04339v2`), as a
`Cslib.Distributed.ConcurrentObjects.ProgressSystem`.

Each modifying operation (`Add`, `Remove`) collects bucket modifications and sharded timestamp
validations/increments into an atomic multi-word `K-CAS` descriptor (`KCasDesc`). Following the
timestamp-validation repair documented in `Papers/arxiv_1809_04339/README.md`
(`## Formalization Notes`), `Add` validates the first-read timestamp of every visited shard in its
`K-CAS` descriptor and increments the shard timestamp of every modified bucket (including the
terminal empty bucket), and `Remove`'s `shuffle_items` validates every shifted bucket and the
stopping bucket via its first-read shard timestamps while incrementing the shard timestamps of all
modified buckets.

## Main definitions

* `Papers.arxiv_1809_04339.applyUpdates`, `Papers.arxiv_1809_04339.KCasDesc`: multi-word
  compare-and-swap descriptor over bucket slots (`Fin n → Option K`) and sharded timestamps
  (`S → ℕ`).
* `Papers.arxiv_1809_04339.recordShardTs`, `Papers.arxiv_1809_04339.addModShard`,
  `Papers.arxiv_1809_04339.buildTsOps`: deduplicated first-read shard timestamp tracking and
  timestamp `K-CAS` entry construction.
* `Papers.arxiv_1809_04339.RobinHoodPhase`: fine-grained per-thread control phases for
  `Contains` (Fig. 7), repaired `Add` (Fig. 8), and `Remove` (Fig. 9 + `shuffle_items`).
* `Papers.arxiv_1809_04339.RobinHoodState`, `Papers.arxiv_1809_04339.robinHoodInit`,
  `Papers.arxiv_1809_04339.robinHoodInvoke`, `Papers.arxiv_1809_04339.robinHoodStep`,
  `Papers.arxiv_1809_04339.robinHoodSystem`: global configuration and `ProgressSystem P`.

## Main results

* `Papers.arxiv_1809_04339.applyUpdates_eq_of_not_mem`,
  `Papers.arxiv_1809_04339.applyUpdates_eq_of_mem_nodup`,
  `Papers.arxiv_1809_04339.applyUpdates_append`: semantic interface for `K-CAS` updates.
* `Papers.arxiv_1809_04339.robinHoodStep_threads_of_ne`: per-thread frame lemma.
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Multi-Word Compare-And-Swap (`K-CAS`) Descriptors -/

/-- Sequentially apply a list of `(address, expected, desired)` updates to a memory map `f`. -/
@[expose]
def applyUpdates {α β : Type*} [DecidableEq α] (f : α → β) : List (α × β × β) → α → β
  | [] => f
  | (a, _, b) :: rest => applyUpdates (Function.update f a b) rest

@[simp]
theorem applyUpdates_nil {α β : Type*} [DecidableEq α] (f : α → β) :
    applyUpdates f [] = f :=
  rfl

@[simp]
theorem applyUpdates_cons {α β : Type*} [DecidableEq α] (f : α → β) (op : α × β × β)
    (rest : List (α × β × β)) :
    applyUpdates f (op :: rest) = applyUpdates (Function.update f op.1 op.2.2) rest :=
  rfl

theorem applyUpdates_append {α β : Type*} [DecidableEq α] (f : α → β)
    (ops₁ ops₂ : List (α × β × β)) :
    applyUpdates f (ops₁ ++ ops₂) = applyUpdates (applyUpdates f ops₁) ops₂ := by
  induction ops₁ generalizing f with
  | nil => rfl
  | cons op rest ih => exact ih (Function.update f op.1 op.2.2)

theorem applyUpdates_eq_of_not_mem {α β : Type*} [DecidableEq α] (f : α → β)
    (ops : List (α × β × β)) {a : α} (h : ∀ op ∈ ops, op.1 ≠ a) :
    applyUpdates f ops a = f a := by
  induction ops generalizing f with
  | nil => rfl
  | cons op rest ih =>
    have hne : a ≠ op.1 := Ne.symm (h op List.mem_cons_self)
    rw [applyUpdates_cons, ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho)),
      Function.update_of_ne hne]

theorem applyUpdates_eq_of_mem_nodup {α β : Type*} [DecidableEq α] (f : α → β)
    (ops : List (α × β × β)) (hnodup : (ops.map Prod.fst).Nodup)
    {a : α} {old new : β} (hmem : (a, old, new) ∈ ops) :
    applyUpdates f ops a = new := by
  induction ops generalizing f with
  | nil => nomatch hmem
  | cons op rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [applyUpdates_cons, applyUpdates_eq_of_not_mem]
      · exact Function.update_self a new f
      · intro o ho heq
        exact hnodup.1 (List.mem_map.mpr ⟨o, ho, heq⟩)
    · exact ih _ hnodup.2 hrest

/-- Atomic `K-CAS` descriptor (`main.tex:345, 420-436, 461-472`) bundling expected/new values for
table buckets and timestamp shards. -/
@[ext]
structure KCasDesc (K S : Type u) (n : ℕ) where
  /-- Table bucket compare-and-swap entries `(bucket, expected, desired)`. -/
  bucketOps : List (Fin n × Option K × Option K)
  /-- Timestamp shard compare-and-swap entries `(shard, expected, desired)`. -/
  tsOps : List (S × ℕ × ℕ)
  deriving @[expose] DecidableEq

namespace KCasDesc

/-- Whether every bucket and timestamp entry in `d` matches the current `(table, ts)`. -/
@[expose]
def enabled {K S : Type u} [DecidableEq K] {n : ℕ}
    (table : Fin n → Option K) (ts : S → ℕ) (d : KCasDesc K S n) : Bool :=
  (d.bucketOps.all fun op => decide (table op.1 = op.2.1)) &&
    (d.tsOps.all fun op => decide (ts op.1 = op.2.1))

/-- Atomically apply all bucket and timestamp updates in `d`. -/
@[expose]
def apply {K S : Type u} [DecidableEq S] {n : ℕ}
    (table : Fin n → Option K) (ts : S → ℕ) (d : KCasDesc K S n) :
    (Fin n → Option K) × (S → ℕ) :=
  (applyUpdates table d.bucketOps, applyUpdates ts d.tsOps)

/-- Characterization of `KCasDesc.enabled`. -/
theorem enabled_eq_true_iff {K S : Type u} [DecidableEq K] {n : ℕ}
    {table : Fin n → Option K} {ts : S → ℕ} {d : KCasDesc K S n} :
    d.enabled table ts = true ↔
      (∀ op ∈ d.bucketOps, table op.1 = op.2.1) ∧ (∀ op ∈ d.tsOps, ts op.1 = op.2.1) := by
  simp only [enabled, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

@[simp]
theorem enabled_mk {K S : Type u} [DecidableEq K] {n : ℕ}
    (table : Fin n → Option K) (ts : S → ℕ)
    (bOps : List (Fin n × Option K × Option K)) (tOps : List (S × ℕ × ℕ)) :
    (KCasDesc.mk bOps tOps).enabled table ts =
      ((bOps.all fun op => decide (table op.1 = op.2.1)) &&
        (tOps.all fun op => decide (ts op.1 = op.2.1))) :=
  rfl

@[simp]
theorem apply_fst {K S : Type u} [DecidableEq S] {n : ℕ}
    (table : Fin n → Option K) (ts : S → ℕ) (d : KCasDesc K S n) :
    (d.apply table ts).1 = applyUpdates table d.bucketOps :=
  rfl

@[simp]
theorem apply_snd {K S : Type u} [DecidableEq S] {n : ℕ}
    (table : Fin n → Option K) (ts : S → ℕ) (d : KCasDesc K S n) :
    (d.apply table ts).2 = applyUpdates ts d.tsOps :=
  rfl

end KCasDesc

/-! ### Deduplicated Shard Timestamp Helpers -/

/-- Record `(sh, t)` in `tsRead` if shard `sh` has not yet been observed in this attempt. -/
@[expose]
def recordShardTs {S : Type u} [DecidableEq S] (tsRead : List (S × ℕ)) (sh : S) (t : ℕ) :
    List (S × ℕ) :=
  if tsRead.any (fun p => decide (p.1 = sh)) then tsRead else tsRead ++ [(sh, t)]

/-- Add shard `sh` to the list of modified shards if not already present. -/
@[expose]
def addModShard {S : Type u} [DecidableEq S] (modShards : List S) (sh : S) : List S :=
  if sh ∈ modShards then modShards else modShards ++ [sh]

/-- Build timestamp `K-CAS` entries from first-read shard timestamps `tsRead`: increment every shard
in `modShards` and read-validate every other observed shard. -/
@[expose]
def buildTsOps {S : Type u} [DecidableEq S] (tsRead : List (S × ℕ)) (modShards : List S) :
    List (S × ℕ × ℕ) :=
  tsRead.map fun p => (p.1, p.2, if p.1 ∈ modShards then p.2 + 1 else p.2)

@[simp]
theorem recordShardTs_nil {S : Type u} [DecidableEq S] (sh : S) (t : ℕ) :
    recordShardTs ([] : List (S × ℕ)) sh t = [(sh, t)] :=
  rfl

theorem recordShardTs_of_mem {S : Type u} [DecidableEq S] {tsRead : List (S × ℕ)} {sh : S}
    {t t' : ℕ} (h : (sh, t') ∈ tsRead) :
    recordShardTs tsRead sh t = tsRead := by
  have hany : tsRead.any (fun p => decide (p.1 = sh)) = true :=
    List.any_eq_true.mpr ⟨(sh, t'), h, decide_eq_true rfl⟩
  simp only [recordShardTs, hany, ↓reduceIte]

theorem recordShardTs_of_not_mem {S : Type u} [DecidableEq S] {tsRead : List (S × ℕ)} {sh : S}
    {t : ℕ} (h : ∀ p ∈ tsRead, p.1 ≠ sh) :
    recordShardTs tsRead sh t = tsRead ++ [(sh, t)] := by
  have hany : tsRead.any (fun p => decide (p.1 = sh)) = false := by
    rw [List.any_eq_false]
    intro p hp
    simp only [decide_eq_true_eq]
    exact h p hp
  simp only [recordShardTs, hany, Bool.false_eq_true, ↓reduceIte]

theorem recordShardTs_singleton {S : Type u} [DecidableEq S] (sh₀ : S) (t₀ : ℕ) (sh : S) (t : ℕ) :
    recordShardTs [(sh₀, t₀)] sh t =
      if sh₀ = sh then [(sh₀, t₀)] else [(sh₀, t₀), (sh, t)] := by
  simp only [recordShardTs, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq,
    List.cons_append, List.nil_append]

@[simp]
theorem addModShard_nil {S : Type u} [DecidableEq S] (sh : S) :
    addModShard ([] : List S) sh = [sh] :=
  rfl

theorem addModShard_of_mem {S : Type u} [DecidableEq S] {modShards : List S} {sh : S}
    (h : sh ∈ modShards) :
    addModShard modShards sh = modShards := by
  simp only [addModShard, h, ↓reduceIte]

theorem addModShard_of_not_mem {S : Type u} [DecidableEq S] {modShards : List S} {sh : S}
    (h : sh ∉ modShards) :
    addModShard modShards sh = modShards ++ [sh] := by
  simp only [addModShard, h, ↓reduceIte]

theorem addModShard_singleton {S : Type u} [DecidableEq S] (sh₀ sh : S) :
    addModShard [sh₀] sh = if sh = sh₀ then [sh₀] else [sh₀, sh] := by
  simp only [addModShard, List.mem_singleton, List.cons_append, List.nil_append]

@[simp]
theorem buildTsOps_nil {S : Type u} [DecidableEq S] (modShards : List S) :
    buildTsOps ([] : List (S × ℕ)) modShards = [] :=
  rfl

@[simp]
theorem buildTsOps_cons {S : Type u} [DecidableEq S] (p : S × ℕ) (rest : List (S × ℕ))
    (modShards : List S) :
    buildTsOps (p :: rest) modShards =
      (p.1, p.2, if p.1 ∈ modShards then p.2 + 1 else p.2) :: buildTsOps rest modShards :=
  rfl

theorem recordShardTs_nodup {S : Type u} [DecidableEq S] {tsRead : List (S × ℕ)} (sh : S) (t : ℕ)
    (h : (tsRead.map Prod.fst).Nodup) :
    ((recordShardTs tsRead sh t).map Prod.fst).Nodup := by
  unfold recordShardTs
  split_ifs with hany
  · exact h
  · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton]
    refine ⟨h, fun a ha b hb heq => ?_⟩
    subst hb; subst heq
    rw [List.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact hany (List.any_eq_true.mpr ⟨p, hp, decide_eq_true rfl⟩)

theorem mem_recordShardTs_of_mem {S : Type u} [DecidableEq S] {tsRead : List (S × ℕ)}
    {sh : S} {t : ℕ} {p : S × ℕ} (hp : p ∈ tsRead) :
    p ∈ recordShardTs tsRead sh t := by
  unfold recordShardTs
  split_ifs
  · exact hp
  · exact List.mem_append_left _ hp

theorem exists_mem_recordShardTs_self {S : Type u} [DecidableEq S] (tsRead : List (S × ℕ))
    (sh : S) (t : ℕ) :
    ∃ t', (sh, t') ∈ recordShardTs tsRead sh t := by
  unfold recordShardTs
  split_ifs with hany
  · obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp hany
    exact ⟨p.2, by rwa [← of_decide_eq_true hpeq]⟩
  · exact ⟨t, List.mem_append_right _ List.mem_cons_self⟩

theorem mem_recordShardTs_iff {S : Type u} [DecidableEq S] {tsRead : List (S × ℕ)}
    {sh : S} {t : ℕ} {p : S × ℕ} :
    p ∈ recordShardTs tsRead sh t → p ∈ tsRead ∨ (p = (sh, t) ∧ ∀ q ∈ tsRead, q.1 ≠ sh) := by
  unfold recordShardTs
  split_ifs with hany
  · exact Or.inl
  · intro hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ⟨List.mem_singleton.mp h2, fun q hq heq => ?_⟩
      exact hany (List.any_eq_true.mpr ⟨q, hq, decide_eq_true heq⟩)

theorem mem_addModShard_iff {S : Type u} [DecidableEq S] {modShards : List S} {sh s : S} :
    s ∈ addModShard modShards sh ↔ s ∈ modShards ∨ s = sh := by
  unfold addModShard
  split_ifs with h
  · exact ⟨Or.inl, fun hr => hr.elim id (fun heq => heq ▸ h)⟩
  · simp only [List.mem_append, List.mem_singleton]

theorem buildTsOps_map_fst {S : Type u} [DecidableEq S] (tsRead : List (S × ℕ))
    (modShards : List S) :
    (buildTsOps tsRead modShards).map Prod.fst = tsRead.map Prod.fst := by
  simp only [buildTsOps, List.map_map]
  rfl

theorem applyUpdates_buildTsOps_ge {S : Type u} [DecidableEq S] {ts : S → ℕ}
    {tsRead : List (S × ℕ)} {modShards : List S}
    (hnodup : (tsRead.map Prod.fst).Nodup)
    (hen : ∀ op ∈ buildTsOps tsRead modShards, ts op.1 = op.2.1) (s : S) :
    ts s ≤ applyUpdates ts (buildTsOps tsRead modShards) s := by
  by_cases hmem : ∃ t, (s, t) ∈ tsRead
  · obtain ⟨t, ht⟩ := hmem
    have hop : (s, t, if s ∈ modShards then t + 1 else t) ∈ buildTsOps tsRead modShards :=
      List.mem_map.mpr ⟨(s, t), ht, rfl⟩
    have hts_eq : ts s = t := hen _ hop
    have hnew := applyUpdates_eq_of_mem_nodup ts (buildTsOps tsRead modShards)
      (by rwa [buildTsOps_map_fst]) hop
    rw [hts_eq, hnew]
    split_ifs <;> omega
  · push Not at hmem
    have hnot : ∀ op ∈ buildTsOps tsRead modShards, op.1 ≠ s := by
      intro op hop heq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hop
      exact hmem p.2 (heq ▸ hp)
    rw [applyUpdates_eq_of_not_mem ts _ hnot]

theorem applyUpdates_buildTsOps_gt_of_mem {S : Type u} [DecidableEq S] {ts : S → ℕ}
    {tsRead : List (S × ℕ)} {modShards : List S}
    (hnodup : (tsRead.map Prod.fst).Nodup)
    (hen : ∀ op ∈ buildTsOps tsRead modShards, ts op.1 = op.2.1)
    {s : S} {t : ℕ} (ht : (s, t) ∈ tsRead) (hmod : s ∈ modShards) :
    ts s < applyUpdates ts (buildTsOps tsRead modShards) s := by
  have hop : (s, t, t + 1) ∈ buildTsOps tsRead modShards := by
    refine List.mem_map.mpr ⟨(s, t), ht, ?_⟩
    simp only [hmod, ↓reduceIte]
  have hts_eq : ts s = t := hen _ hop
  have hnew := applyUpdates_eq_of_mem_nodup ts (buildTsOps tsRead modShards)
    (by rwa [buildTsOps_map_fst]) hop
  rw [hts_eq, hnew]
  omega

/-! ### Fine-Grained Concurrent Robin Hood State Machine -/

/-- Fine-grained local control phase of a thread executing `Contains` (Fig. 7), repaired `Add`
(Fig. 8), or `Remove` (Fig. 9 + `shuffle_items`) in the concurrent `K-CAS` Robin Hood table. -/
inductive RobinHoodPhase (K S : Type u) (n : ℕ) where
  /-- Idle: no pending operation. -/
  | idle
  /-- `Contains` (`main.tex:387`): read timestamp at `advance (hash key) dist`. -/
  | containsReadTs (key : K) (dist : ℕ) (tsLog : List (Fin n × ℕ))
  /-- `Contains` (`main.tex:388-392`): `K_CAS_load` bucket `advance (hash key) dist`. -/
  | containsLoad (key : K) (dist : ℕ) (tsLog : List (Fin n × ℕ))
  /-- `Contains` (`main.tex:396-400`): validate `tsLog[idx]`. -/
  | containsCheck (key : K) (tsLog : List (Fin n × ℕ)) (idx : ℕ)
  /-- `Add` (`main.tex:423`): read first-seen timestamp of shard at `advance (hash key) stepIdx`. -/
  | addReadTs (key activeKey : K) (stepIdx activeDist : ℕ)
      (tsRead : List (S × ℕ)) (modShards : List S)
      (writes : List (Fin n × Option K × Option K))
  /-- `Add` (`main.tex:424-440`): `K_CAS_load` bucket `advance (hash key) stepIdx`. -/
  | addLoad (key activeKey : K) (stepIdx activeDist : ℕ)
      (tsRead : List (S × ℕ)) (modShards : List S)
      (writes : List (Fin n × Option K × Option K))
  /-- `Add` (`main.tex:427-429`): execute atomic `K_CAS(desc)`. -/
  | addKCas (key : K) (desc : KCasDesc K S n)
  /-- `Remove` search (`main.tex:465`): read timestamp at `advance (hash key) dist`. -/
  | removeReadTs (key : K) (dist : ℕ) (tsLog : List (Fin n × ℕ))
  /-- `Remove` search (`main.tex:466-476`): `K_CAS_load` bucket `advance (hash key) dist`. -/
  | removeLoad (key : K) (dist : ℕ) (tsLog : List (Fin n × ℕ))
  /-- `Remove` not-found validation (`main.tex:480-484`): validate `tsLog[idx]`. -/
  | removeCheck (key : K) (tsLog : List (Fin n × ℕ)) (idx : ℕ)
  /-- `Remove` `shuffle_items` (`main.tex:470`): read timestamp at `advance pos (shiftLen + 1)`. -/
  | removeShuffleReadTs (key : K) (pos : Fin n) (shiftLen : ℕ) (curVal : K)
      (tsRead : List (S × ℕ)) (modShards : List S)
      (writes : List (Fin n × Option K × Option K))
  /-- `Remove` `shuffle_items` (`main.tex:470`): `K_CAS_load` bucket
  `advance pos (shiftLen + 1)`. -/
  | removeShuffleLoad (key : K) (pos : Fin n) (shiftLen : ℕ) (curVal : K)
      (tsRead : List (S × ℕ)) (modShards : List S)
      (writes : List (Fin n × Option K × Option K))
  /-- `Remove` (`main.tex:471-473`): execute atomic `K_CAS(desc)`. -/
  | removeKCas (key : K) (desc : KCasDesc K S n)
  /-- Operation has linearized with `resp`; ready to append `.resp` to `history` and return. -/
  | returning (resp : SetResp)
  deriving @[expose] DecidableEq

/-- Global configuration of the concurrent `K-CAS` Robin Hood hash table:
`table` holds the `n` buckets, `timestamps` holds the sharded monotonic counters, `threads`
tracks each process's control phase, and `history` records external invocation/response events. -/
@[ext]
structure RobinHoodState (P K S : Type u) (n : ℕ) where
  /-- Open-addressing bucket array (`none` represents `Nil`). -/
  table : Fin n → Option K
  /-- Sharded monotonically increasing relocation timestamps (`main.tex:365-372`). -/
  timestamps : S → ℕ
  /-- Per-process fine-grained local execution phase. -/
  threads : P → RobinHoodPhase K S n
  /-- External concurrent invocation/response history (`Obj = Unit`). -/
  history : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)

/-- Initial empty configuration of the concurrent `K-CAS` Robin Hood hash table. -/
@[expose]
def robinHoodInit (P K S : Type u) (n : ℕ) : RobinHoodState P K S n where
  table := fun _ => none
  timestamps := fun _ => 0
  threads := fun _ => .idle
  history := []

@[simp]
theorem robinHoodInit_table (P K S : Type u) (n : ℕ) :
    (robinHoodInit P K S n).table = fun _ => none :=
  rfl

@[simp]
theorem robinHoodInit_timestamps (P K S : Type u) (n : ℕ) :
    (robinHoodInit P K S n).timestamps = fun _ => 0 :=
  rfl

@[simp]
theorem robinHoodInit_threads (P K S : Type u) (n : ℕ) :
    (robinHoodInit P K S n).threads = fun _ => .idle :=
  rfl

@[simp]
theorem robinHoodInit_history (P K S : Type u) (n : ℕ) :
    (robinHoodInit P K S n).history = [] :=
  rfl

/-- Invocation transition: an idle process `p` invokes `Contains k`, `Add k`, or `Remove k`,
appending the corresponding `.inv` event to `s.history`. -/
@[expose]
def robinHoodInvoke {P K S : Type u} [DecidableEq P] {n : ℕ}
    (s : RobinHoodState P K S n) (p : P) (s' : RobinHoodState P K S n) : Prop :=
  s.threads p = .idle ∧
    ((∃ k : K,
        s' = { s with
          threads := Function.update s.threads p (.containsReadTs k 0 [])
          history := s.history ++ [.inv p () (.contains k)] }) ∨
     (∃ k : K,
        s' = { s with
          threads := Function.update s.threads p (.addReadTs k k 0 0 [] [] [])
          history := s.history ++ [.inv p () (.add k)] }) ∨
     (∃ k : K,
        s' = { s with
          threads := Function.update s.threads p (.removeReadTs k 0 [])
          history := s.history ++ [.inv p () (.remove k)] }))

/-- Execute one fine-grained implementation step of process `p` in the concurrent `K-CAS` Robin
Hood hash table (`main.tex:378-489`), returning `(nextState, completed)`. -/
@[expose]
def robinHoodStep {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S] {n : ℕ}
    (hash : K → Fin n) (shard : Fin n → S)
    (s : RobinHoodState P K S n) (p : P) : RobinHoodState P K S n × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .containsReadTs key dist tsLog =>
    let i := advance (hash key) dist
    let t := s.timestamps (shard i)
    ({ s with threads := Function.update s.threads p (.containsLoad key dist (tsLog ++ [(i, t)])) },
      false)
  | .containsLoad key dist tsLog =>
    let i := advance (hash key) dist
    match s.table i with
    | none =>
      ({ s with threads := Function.update s.threads p (.containsCheck key tsLog 0) }, false)
    | some k =>
      if k = key then
        ({ s with threads := Function.update s.threads p (.returning (.containsRet true)) }, false)
      else if dfb hash k i < dist then
        ({ s with threads := Function.update s.threads p (.containsCheck key tsLog 0) }, false)
      else
        ({ s with threads := Function.update s.threads p (.containsReadTs key (dist + 1) tsLog) },
          false)
  | .containsCheck key tsLog idx =>
    match tsLog[idx]? with
    | none =>
      ({ s with threads := Function.update s.threads p (.returning (.containsRet false)) }, false)
    | some (i, t) =>
      if s.timestamps (shard i) ≠ t then
        ({ s with threads := Function.update s.threads p (.containsReadTs key 0 []) }, false)
      else
        ({ s with threads := Function.update s.threads p (.containsCheck key tsLog (idx + 1)) },
          false)
  | .addReadTs key activeKey stepIdx activeDist tsRead modShards writes =>
    if stepIdx ≥ n then
      ({ s with threads := Function.update s.threads p (.addReadTs key key 0 0 [] [] []) }, false)
    else
      let i := advance (hash key) stepIdx
      let sh := shard i
      let tsRead' := recordShardTs tsRead sh (s.timestamps sh)
      ({ s with
          threads := Function.update s.threads p
            (.addLoad key activeKey stepIdx activeDist tsRead' modShards writes) }, false)
  | .addLoad key activeKey stepIdx activeDist tsRead modShards writes =>
    let i := advance (hash key) stepIdx
    let sh := shard i
    match s.table i with
    | none =>
      let writes' := writes ++ [(i, none, some activeKey)]
      let modShards' := addModShard modShards sh
      let desc : KCasDesc K S n := ⟨writes', buildTsOps tsRead modShards'⟩
      ({ s with threads := Function.update s.threads p (.addKCas key desc) }, false)
    | some k =>
      if k = key then
        ({ s with threads := Function.update s.threads p (.returning (.addRet false)) }, false)
      else if dfb hash k i < activeDist then
        let writes' := writes ++ [(i, some k, some activeKey)]
        let modShards' := addModShard modShards sh
        ({ s with
            threads := Function.update s.threads p
              (.addReadTs key k (stepIdx + 1) (dfb hash k i + 1) tsRead modShards' writes') },
          false)
      else
        ({ s with
            threads := Function.update s.threads p
              (.addReadTs key activeKey (stepIdx + 1) (activeDist + 1) tsRead modShards writes) },
          false)
  | .addKCas key desc =>
    if desc.enabled s.table s.timestamps then
      let res := desc.apply s.table s.timestamps
      ({ s with
          table := res.1
          timestamps := res.2
          threads := Function.update s.threads p (.returning (.addRet true)) }, false)
    else
      ({ s with threads := Function.update s.threads p (.addReadTs key key 0 0 [] [] []) }, false)
  | .removeReadTs key dist tsLog =>
    let i := advance (hash key) dist
    let t := s.timestamps (shard i)
    ({ s with threads := Function.update s.threads p (.removeLoad key dist (tsLog ++ [(i, t)])) },
      false)
  | .removeLoad key dist tsLog =>
    let i := advance (hash key) dist
    match s.table i with
    | none =>
      ({ s with threads := Function.update s.threads p (.removeCheck key tsLog 0) }, false)
    | some k =>
      if k = key then
        let t0 := match tsLog.getLast? with
          | some (_, t) => t
          | none => s.timestamps (shard i)
        ({ s with
            threads := Function.update s.threads p
              (.removeShuffleReadTs key i 0 key [(shard i, t0)] [shard i] []) }, false)
      else if dfb hash k i < dist then
        ({ s with threads := Function.update s.threads p (.removeCheck key tsLog 0) }, false)
      else
        ({ s with threads := Function.update s.threads p (.removeReadTs key (dist + 1) tsLog) },
          false)
  | .removeCheck key tsLog idx =>
    match tsLog[idx]? with
    | none =>
      ({ s with threads := Function.update s.threads p (.returning (.removeRet false)) }, false)
    | some (i, t) =>
      if s.timestamps (shard i) ≠ t then
        ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false)
      else
        ({ s with threads := Function.update s.threads p (.removeCheck key tsLog (idx + 1)) },
          false)
  | .removeShuffleReadTs key pos shiftLen curVal tsRead modShards writes =>
    if shiftLen ≥ n then
      ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false)
    else
      let nextPos := advance pos (shiftLen + 1)
      let sh := shard nextPos
      let tsRead' := recordShardTs tsRead sh (s.timestamps sh)
      ({ s with
          threads := Function.update s.threads p
            (.removeShuffleLoad key pos shiftLen curVal tsRead' modShards writes) }, false)
  | .removeShuffleLoad key pos shiftLen curVal tsRead modShards writes =>
    let curSlot := advance pos shiftLen
    let nextPos := advance pos (shiftLen + 1)
    match s.table nextPos with
    | none =>
      let writes' := writes ++ [(curSlot, some curVal, none)]
      let desc : KCasDesc K S n := ⟨writes', buildTsOps tsRead modShards⟩
      ({ s with threads := Function.update s.threads p (.removeKCas key desc) }, false)
    | some z =>
      if dfb hash z nextPos = 0 then
        let writes' := writes ++ [(curSlot, some curVal, none)]
        let desc : KCasDesc K S n := ⟨writes', buildTsOps tsRead modShards⟩
        ({ s with threads := Function.update s.threads p (.removeKCas key desc) }, false)
      else if shiftLen + 1 < n then
        let writes' := writes ++ [(curSlot, some curVal, some z)]
        let modShards' := addModShard modShards (shard nextPos)
        ({ s with
            threads := Function.update s.threads p
              (.removeShuffleReadTs key pos (shiftLen + 1) z tsRead modShards' writes') }, false)
      else
        ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false)
  | .removeKCas key desc =>
    if desc.enabled s.table s.timestamps then
      let res := desc.apply s.table s.timestamps
      ({ s with
          table := res.1
          timestamps := res.2
          threads := Function.update s.threads p (.returning (.removeRet true)) }, false)
    else
      ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false)
  | .returning resp =>
    ({ s with
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () resp] }, true)

/-- Step equation when process `p` is `.idle`. -/
theorem robinHoodStep_idle {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S]
    {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} (hp : s.threads p = .idle) :
    robinHoodStep hash shard s p = (s, false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.containsReadTs`. -/
theorem robinHoodStep_containsReadTs {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {dist : ℕ} {tsLog : List (Fin n × ℕ)}
    (hp : s.threads p = .containsReadTs key dist tsLog) :
    robinHoodStep hash shard s p =
      ({ s with
          threads := Function.update s.threads p
            (.containsLoad key dist
              (tsLog ++ [(advance (hash key) dist,
                s.timestamps (shard (advance (hash key) dist)))])) },
        false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.containsLoad`. -/
theorem robinHoodStep_containsLoad {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {dist : ℕ} {tsLog : List (Fin n × ℕ)}
    (hp : s.threads p = .containsLoad key dist tsLog) :
    robinHoodStep hash shard s p =
      let i := advance (hash key) dist
      match s.table i with
      | none =>
        ({ s with threads := Function.update s.threads p (.containsCheck key tsLog 0) }, false)
      | some k =>
        if k = key then
          ({ s with threads := Function.update s.threads p (.returning (.containsRet true)) },
            false)
        else if dfb hash k i < dist then
          ({ s with threads := Function.update s.threads p (.containsCheck key tsLog 0) }, false)
        else
          ({ s with threads := Function.update s.threads p (.containsReadTs key (dist + 1) tsLog) },
            false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.containsCheck`. -/
theorem robinHoodStep_containsCheck {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {tsLog : List (Fin n × ℕ)} {idx : ℕ}
    (hp : s.threads p = .containsCheck key tsLog idx) :
    robinHoodStep hash shard s p =
      match tsLog[idx]? with
      | none =>
        ({ s with threads := Function.update s.threads p (.returning (.containsRet false)) }, false)
      | some (i, t) =>
        if s.timestamps (shard i) ≠ t then
          ({ s with threads := Function.update s.threads p (.containsReadTs key 0 []) }, false)
        else
          ({ s with threads := Function.update s.threads p (.containsCheck key tsLog (idx + 1)) },
            false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.addReadTs`. -/
theorem robinHoodStep_addReadTs {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key activeKey : K} {stepIdx activeDist : ℕ}
    {tsRead : List (S × ℕ)} {modShards : List S}
    {writes : List (Fin n × Option K × Option K)}
    (hp : s.threads p = .addReadTs key activeKey stepIdx activeDist tsRead modShards writes) :
    robinHoodStep hash shard s p =
      if stepIdx ≥ n then
        ({ s with threads := Function.update s.threads p (.addReadTs key key 0 0 [] [] []) }, false)
      else
        let i := advance (hash key) stepIdx
        let sh := shard i
        let tsRead' := recordShardTs tsRead sh (s.timestamps sh)
        ({ s with
            threads := Function.update s.threads p
              (.addLoad key activeKey stepIdx activeDist tsRead' modShards writes) }, false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.addLoad`. -/
theorem robinHoodStep_addLoad {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key activeKey : K} {stepIdx activeDist : ℕ}
    {tsRead : List (S × ℕ)} {modShards : List S}
    {writes : List (Fin n × Option K × Option K)}
    (hp : s.threads p = .addLoad key activeKey stepIdx activeDist tsRead modShards writes) :
    robinHoodStep hash shard s p =
      let i := advance (hash key) stepIdx
      let sh := shard i
      match s.table i with
      | none =>
        let writes' := writes ++ [(i, none, some activeKey)]
        let modShards' := addModShard modShards sh
        let desc : KCasDesc K S n := ⟨writes', buildTsOps tsRead modShards'⟩
        ({ s with threads := Function.update s.threads p (.addKCas key desc) }, false)
      | some k =>
        if k = key then
          ({ s with threads := Function.update s.threads p (.returning (.addRet false)) }, false)
        else if dfb hash k i < activeDist then
          let writes' := writes ++ [(i, some k, some activeKey)]
          let modShards' := addModShard modShards sh
          ({ s with
              threads := Function.update s.threads p
                (.addReadTs key k (stepIdx + 1) (dfb hash k i + 1) tsRead modShards' writes') },
            false)
        else
          ({ s with
              threads := Function.update s.threads p
                (.addReadTs key activeKey (stepIdx + 1) (activeDist + 1)
                  tsRead modShards writes) },
            false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.addKCas`. -/
theorem robinHoodStep_addKCas {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {desc : KCasDesc K S n}
    (hp : s.threads p = .addKCas key desc) :
    robinHoodStep hash shard s p =
      if desc.enabled s.table s.timestamps then
        let res := desc.apply s.table s.timestamps
        ({ s with
            table := res.1
            timestamps := res.2
            threads := Function.update s.threads p (.returning (.addRet true)) }, false)
      else
        ({ s with threads := Function.update s.threads p (.addReadTs key key 0 0 [] [] []) },
          false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.removeReadTs`. -/
theorem robinHoodStep_removeReadTs {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {dist : ℕ} {tsLog : List (Fin n × ℕ)}
    (hp : s.threads p = .removeReadTs key dist tsLog) :
    robinHoodStep hash shard s p =
      ({ s with
          threads := Function.update s.threads p
            (.removeLoad key dist
              (tsLog ++ [(advance (hash key) dist,
                s.timestamps (shard (advance (hash key) dist)))])) },
        false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.removeLoad`. -/
theorem robinHoodStep_removeLoad {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {dist : ℕ} {tsLog : List (Fin n × ℕ)}
    (hp : s.threads p = .removeLoad key dist tsLog) :
    robinHoodStep hash shard s p =
      let i := advance (hash key) dist
      match s.table i with
      | none =>
        ({ s with threads := Function.update s.threads p (.removeCheck key tsLog 0) }, false)
      | some k =>
        if k = key then
          let t0 := match tsLog.getLast? with
            | some (_, t) => t
            | none => s.timestamps (shard i)
          ({ s with
              threads := Function.update s.threads p
                (.removeShuffleReadTs key i 0 key [(shard i, t0)] [shard i] []) }, false)
        else if dfb hash k i < dist then
          ({ s with threads := Function.update s.threads p (.removeCheck key tsLog 0) }, false)
        else
          ({ s with threads := Function.update s.threads p (.removeReadTs key (dist + 1) tsLog) },
            false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.removeCheck`. -/
theorem robinHoodStep_removeCheck {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {tsLog : List (Fin n × ℕ)} {idx : ℕ}
    (hp : s.threads p = .removeCheck key tsLog idx) :
    robinHoodStep hash shard s p =
      match tsLog[idx]? with
      | none =>
        ({ s with threads := Function.update s.threads p (.returning (.removeRet false)) }, false)
      | some (i, t) =>
        if s.timestamps (shard i) ≠ t then
          ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false)
        else
          ({ s with threads := Function.update s.threads p (.removeCheck key tsLog (idx + 1)) },
            false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.removeShuffleReadTs`. -/
theorem robinHoodStep_removeShuffleReadTs {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {pos : Fin n} {shiftLen : ℕ} {curVal : K}
    {tsRead : List (S × ℕ)} {modShards : List S}
    {writes : List (Fin n × Option K × Option K)}
    (hp : s.threads p = .removeShuffleReadTs key pos shiftLen curVal tsRead modShards writes) :
    robinHoodStep hash shard s p =
      if shiftLen ≥ n then
        ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false)
      else
        let nextPos := advance pos (shiftLen + 1)
        let sh := shard nextPos
        let tsRead' := recordShardTs tsRead sh (s.timestamps sh)
        ({ s with
            threads := Function.update s.threads p
              (.removeShuffleLoad key pos shiftLen curVal tsRead' modShards writes) }, false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.removeShuffleLoad`. -/
theorem robinHoodStep_removeShuffleLoad {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {pos : Fin n} {shiftLen : ℕ} {curVal : K}
    {tsRead : List (S × ℕ)} {modShards : List S}
    {writes : List (Fin n × Option K × Option K)}
    (hp : s.threads p = .removeShuffleLoad key pos shiftLen curVal tsRead modShards writes) :
    robinHoodStep hash shard s p =
      let curSlot := advance pos shiftLen
      let nextPos := advance pos (shiftLen + 1)
      match s.table nextPos with
      | none =>
        let writes' := writes ++ [(curSlot, some curVal, none)]
        let desc : KCasDesc K S n := ⟨writes', buildTsOps tsRead modShards⟩
        ({ s with threads := Function.update s.threads p (.removeKCas key desc) }, false)
      | some z =>
        if dfb hash z nextPos = 0 then
          let writes' := writes ++ [(curSlot, some curVal, none)]
          let desc : KCasDesc K S n := ⟨writes', buildTsOps tsRead modShards⟩
          ({ s with threads := Function.update s.threads p (.removeKCas key desc) }, false)
        else if shiftLen + 1 < n then
          let writes' := writes ++ [(curSlot, some curVal, some z)]
          let modShards' := addModShard modShards (shard nextPos)
          ({ s with
              threads := Function.update s.threads p
                (.removeShuffleReadTs key pos (shiftLen + 1) z tsRead modShards' writes') }, false)
        else
          ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.removeKCas`. -/
theorem robinHoodStep_removeKCas {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {key : K} {desc : KCasDesc K S n}
    (hp : s.threads p = .removeKCas key desc) :
    robinHoodStep hash shard s p =
      if desc.enabled s.table s.timestamps then
        let res := desc.apply s.table s.timestamps
        ({ s with
            table := res.1
            timestamps := res.2
            threads := Function.update s.threads p (.returning (.removeRet true)) }, false)
      else
        ({ s with threads := Function.update s.threads p (.removeReadTs key 0 []) }, false) := by
  simp only [robinHoodStep, hp]

/-- Step equation when process `p` is in `.returning`. -/
theorem robinHoodStep_returning {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P} {resp : SetResp}
    (hp : s.threads p = .returning resp) :
    robinHoodStep hash shard s p =
      ({ s with
          threads := Function.update s.threads p .idle
          history := s.history ++ [.resp p () resp] }, true) := by
  simp only [robinHoodStep, hp]

/-- Local determinism: states agreeing on shared memory and thread `p`'s phase step identically for
`p`. -/
theorem robinHoodStep_sameView {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s₁ s₂ : RobinHoodState P K S n} {p : P}
    (htab : s₁.table = s₂.table) (hts : s₁.timestamps = s₂.timestamps)
    (hth : s₁.threads p = s₂.threads p) :
    ((robinHoodStep hash shard s₁ p).1.table = (robinHoodStep hash shard s₂ p).1.table ∧
      (robinHoodStep hash shard s₁ p).1.timestamps = (robinHoodStep hash shard s₂ p).1.timestamps ∧
      (robinHoodStep hash shard s₁ p).1.threads p = (robinHoodStep hash shard s₂ p).1.threads p) ∧
      (robinHoodStep hash shard s₁ p).2 = (robinHoodStep hash shard s₂ p).2 := by
  unfold robinHoodStep
  rw [← hth]
  cases s₁.threads p <;> dsimp only
  · exact ⟨⟨htab, hts, hth⟩, rfl⟩
  · simp only [htab, hts, Function.update_self, and_self]
  · simp only [htab, hts]
    split <;> (try split_ifs) <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split <;> (try split_ifs) <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split_ifs <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split <;> (try split_ifs) <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split_ifs <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts, Function.update_self, and_self]
  · simp only [htab, hts]
    split <;> (try split_ifs) <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split <;> (try split_ifs) <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split_ifs <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split <;> (try split_ifs) <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts]
    split_ifs <;> simp only [Function.update_self, and_self]
  · simp only [htab, hts, Function.update_self, and_self]

/-- Any step that modifies shared memory (`table` or `timestamps`) transitions the stepping thread
into `.returning` (a successful `K-CAS`). -/
theorem robinHoodStep_returning_of_shared_ne {P K S : Type u} [DecidableEq P]
    [DecidableEq K] [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P}
    (hchg : (robinHoodStep hash shard s p).1.table ≠ s.table ∨
      (robinHoodStep hash shard s p).1.timestamps ≠ s.timestamps) :
    ∃ resp, (robinHoodStep hash shard s p).1.threads p = .returning resp := by
  unfold robinHoodStep at hchg ⊢
  cases htp : s.threads p with
  | addKCas key desc =>
    rw [htp] at hchg; dsimp only at hchg ⊢
    cases hen : desc.enabled s.table s.timestamps
    · simp only [hen, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, or_self] at hchg
    · simp only [↓reduceIte, Function.update_self]
      exact ⟨.addRet true, rfl⟩
  | removeKCas key desc =>
    rw [htp] at hchg; dsimp only at hchg ⊢
    cases hen : desc.enabled s.table s.timestamps
    · simp only [hen, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, or_self] at hchg
    · simp only [↓reduceIte, Function.update_self]
      exact ⟨.removeRet true, rfl⟩
  | _ =>
    rw [htp] at hchg; dsimp only at hchg
    (try split at hchg) <;> (try split_ifs at hchg) <;>
      simp only [ne_eq, not_true_eq_false, or_self] at hchg

/-- Frame lemma: an implementation step by `p` leaves every other process `q ≠ p`'s local phase
unchanged. -/
theorem robinHoodStep_threads_of_ne {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    (s : RobinHoodState P K S n) {p q : P} (hqp : q ≠ p) :
    (robinHoodStep hash shard s p).1.threads q = s.threads q := by
  unfold robinHoodStep
  cases s.threads p <;> dsimp only <;> (try split) <;> (try split_ifs) <;>
    simp only [Function.update_of_ne hqp]

/-- Only a `.returning` step completes an operation (`done = true`). -/
theorem robinHoodStep_snd_eq_true_iff {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    (s : RobinHoodState P K S n) (p : P) :
    (robinHoodStep hash shard s p).2 = true ↔ ∃ resp, s.threads p = .returning resp := by
  constructor
  · intro h
    unfold robinHoodStep at h
    cases htp : s.threads p with
    | returning resp => exact ⟨resp, rfl⟩
    | _ =>
      rw [htp] at h
      dsimp only at h
      (try split at h) <;> (try split_ifs at h) <;> exact Bool.noConfusion h
  · rintro ⟨resp, htp⟩
    simp only [robinHoodStep, htp]

/-- `ProgressSystem` instance for the concurrent `K-CAS` Robin Hood hash table (`main.tex:375-502`).
-/
@[expose]
def robinHoodSystem (P K S : Type u) [DecidableEq P] [DecidableEq K] [DecidableEq S]
    (n : ℕ) (hash : K → Fin n) (shard : Fin n → S) : ProgressSystem P where
  State := RobinHoodState P K S n
  init := robinHoodInit P K S n
  Active s p := s.threads p ≠ .idle
  Invoke := robinHoodInvoke
  step := robinHoodStep hash shard
  invoke_only_idle := by
    rintro s p _ ⟨hp, _⟩ hact
    exact hact hp
  active_after_invoke := by
    rintro s p _ ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ <;>
      simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  invoke_frame_active := by
    rintro s p q _ ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ hqp <;>
      simp only [ne_eq, Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp => simp only [robinHoodStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [robinHoodStep, htp]
      (try split) <;> (try split_ifs) <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p _ htrue
    obtain ⟨resp, htp⟩ := (robinHoodStep_snd_eq_true_iff hash shard s p).mp htrue
    simp only [robinHoodStep, htp, ne_eq, Function.update_self, not_true_eq_false,
      not_false_eq_true]
  step_frame_active := by
    intro s p q _ hqp
    simp only [ne_eq, robinHoodStep_threads_of_ne hash shard s hqp]

@[simp]
theorem robinHoodSystem_init (P K S : Type u) [DecidableEq P] [DecidableEq K] [DecidableEq S]
    (n : ℕ) (hash : K → Fin n) (shard : Fin n → S) :
    (robinHoodSystem P K S n hash shard).init = robinHoodInit P K S n :=
  rfl

@[simp]
theorem robinHoodSystem_Active (P K S : Type u) [DecidableEq P] [DecidableEq K] [DecidableEq S]
    (n : ℕ) (hash : K → Fin n) (shard : Fin n → S)
    (s : RobinHoodState P K S n) (p : P) :
    (robinHoodSystem P K S n hash shard).Active s p ↔ s.threads p ≠ .idle :=
  Iff.rfl

@[simp]
theorem robinHoodSystem_Invoke (P K S : Type u) [DecidableEq P] [DecidableEq K] [DecidableEq S]
    (n : ℕ) (hash : K → Fin n) (shard : Fin n → S) :
    (robinHoodSystem P K S n hash shard).Invoke = robinHoodInvoke :=
  rfl

@[simp]
theorem robinHoodSystem_step (P K S : Type u) [DecidableEq P] [DecidableEq K] [DecidableEq S]
    (n : ℕ) (hash : K → Fin n) (shard : Fin n → S) :
    (robinHoodSystem P K S n hash shard).step = robinHoodStep hash shard :=
  rfl

end Papers.arxiv_1809_04339
