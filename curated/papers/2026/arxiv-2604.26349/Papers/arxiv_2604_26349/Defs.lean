module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Han Hsieh, Ya-Chun Liang,
   "Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management",
   arXiv:2604.26349, https://arxiv.org/abs/2604.26349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Order.SymmDiff
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Model, Schedules, and Performance Metrics for Preemptive FIFO Buffer Management

Formalizes Section 2 of Wen-Han Hsieh and Ya-Chun Liang,
*Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management*
(`arXiv:2604.26349`):

- **Problem model (`main.tex:458-620`)**: packets with nonnegative values, discrete arrival
  sequences, per-packet arrival/preemption transitions, FIFO schedules, finite optimal schedule
  selection `optSchedule` / `optVal`, and arbitrary optimal-schedule oracles `OptOracle`.
- **Algorithm interfaces**: deterministic online algorithms `OnlineAlg` and learning-augmented
  algorithms `LearningAugmentedAlg`.
- **Performance metrics (`main.tex:622-856`)**: competitive ratio (`def:competitive ratio`),
  asymptotic competitive ratio (`def:asymptotic competitive ratio`,
  `rmk:asymptotic equivalent formulation`), learning-augmented properties
  (`def:learning-augmented properties`), symmetric difference (`def:symmetric difference`), and
  output-based prediction error (`def:prediction error`, `remark:prediction error components`).
-/

public section

namespace Papers.arxiv_2604_26349

open scoped NNReal

/-! ### Packets, Buffers, and Arrival Sequences -/

/-- A network packet carrying a distinguishing identifier and a nonnegative real value `v(p)`. -/
@[ext]
structure Packet where
  /-- Identifier distinguishing packets that may share the same value. -/
  id : ℕ
  /-- Nonnegative value `v(p)` of the packet. -/
  val : ℝ≥0

/-- An arrival sequence `σ = (σ₁, ..., σ_T)`, where `σ[i]` is the list of packets arriving at
time step `i + 1`. -/
abbrev ArrivalSeq := List (List Packet)

/-- Total value of a list of packets (buffer or transmitted packet list). -/
def bufVal (buf : List Packet) : ℝ :=
  (buf.map (fun p ↦ (p.val : ℝ))).sum

/-- Value contributed by an optional transmitted packet. -/
def optionVal : Option Packet → ℝ
  | none => 0
  | some p => (p.val : ℝ)

/-- Every arriving packet in `σ` carries a distinct identifier. -/
def HasDistinctPackets (σ : ArrivalSeq) : Prop :=
  (σ.flatten.map Packet.id).Nodup

/-- `σ` ends with `cap` empty arrival steps, guaranteeing that every valid FIFO buffer of capacity
`cap` completely flushes by the end of `σ`. -/
def IsFlushed (cap : ℕ) (σ : ArrivalSeq) : Prop :=
  ∃ core : ArrivalSeq, σ = core ++ List.replicate cap []

/-- All packets arriving in `σ` have values uniformly bounded above by `V`. -/
def BoundedValues (V : ℝ) (σ : ArrivalSeq) : Prop :=
  ∀ arr ∈ σ, ∀ p ∈ arr, (p.val : ℝ) ≤ V

/-- Characterization of `HasDistinctPackets`. -/
theorem hasDistinctPackets_iff {σ : ArrivalSeq} :
    HasDistinctPackets σ ↔ (σ.flatten.map Packet.id).Nodup := by
  rfl

/-- Characterization of `IsFlushed`. -/
theorem isFlushed_iff {cap : ℕ} {σ : ArrivalSeq} :
    IsFlushed cap σ ↔ ∃ core : ArrivalSeq, σ = core ++ List.replicate cap [] := by
  rfl

/-- Characterization of `BoundedValues`. -/
theorem boundedValues_iff {V : ℝ} {σ : ArrivalSeq} :
    BoundedValues V σ ↔ ∀ arr ∈ σ, ∀ p ∈ arr, (p.val : ℝ) ≤ V := by
  rfl

@[simp]
theorem bufVal_nil : bufVal [] = 0 := by rfl

@[simp]
theorem bufVal_cons (p : Packet) (ps : List Packet) :
    bufVal (p :: ps) = (p.val : ℝ) + bufVal ps := by rfl

@[simp]
theorem bufVal_append (l₁ l₂ : List Packet) :
    bufVal (l₁ ++ l₂) = bufVal l₁ + bufVal l₂ := by
  simp [bufVal]

@[simp]
theorem optionVal_none : optionVal none = 0 := by rfl

@[simp]
theorem optionVal_some (p : Packet) : optionVal (some p) = (p.val : ℝ) := by rfl

/-- Total buffer value is always nonnegative. -/
theorem bufVal_nonneg (buf : List Packet) : 0 ≤ bufVal buf := by
  induction buf with
  | nil => simp
  | cons p ps ih =>
      simp only [bufVal_cons]
      linarith [p.val.coe_nonneg]

/-- Value of an optional transmitted packet is always nonnegative. -/
theorem optionVal_nonneg (o : Option Packet) : 0 ≤ optionVal o := by
  cases o with
  | none => simp
  | some p => exact p.val.coe_nonneg

/-- Total value is monotone with respect to `List.Sublist`. -/
theorem bufVal_le_of_sublist {l₁ l₂ : List Packet} (h : List.Sublist l₁ l₂) :
    bufVal l₁ ≤ bufVal l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons p _ ih =>
      simp only [bufVal_cons]
      linarith [p.val.coe_nonneg]
  | cons_cons p _ ih =>
      simp only [bufVal_cons]
      linarith

/-- Total value of a buffer whose packets have values `≤ V` is at most `buf.length * V`. -/
theorem bufVal_le_length_mul {buf : List Packet} {V : ℝ}
    (hV : ∀ p ∈ buf, (p.val : ℝ) ≤ V) :
    bufVal buf ≤ (buf.length : ℝ) * V := by
  induction buf with
  | nil => simp
  | cons p ps ih =>
      have hp : (p.val : ℝ) ≤ V := hV p List.mem_cons_self
      have hps : bufVal ps ≤ (ps.length : ℝ) * V :=
        ih (fun q hq ↦ hV q (List.mem_cons_of_mem p hq))
      simp only [bufVal_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Distinct packet IDs imply no duplicate packets in `σ.flatten`. -/
theorem hasDistinctPackets_nodup {σ : ArrivalSeq} (h : HasDistinctPackets σ) :
    σ.flatten.Nodup :=
  List.Nodup.of_map Packet.id h

/-- Splitting a sublist of an appended list into sublists of the two factors. -/
theorem sublist_append_split {α : Type*} {s l₁ l₂ : List α}
    (h : List.Sublist s (l₁ ++ l₂)) :
    ∃ s₁ s₂, s = s₁ ++ s₂ ∧ List.Sublist s₁ l₁ ∧ List.Sublist s₂ l₂ := by
  induction l₁ generalizing s with
  | nil =>
      exact ⟨[], s, rfl, List.Sublist.slnil, by simpa using h⟩
  | cons a as ih =>
      simp only [List.cons_append] at h
      cases h with
      | cons _ hrest =>
          rcases ih hrest with ⟨s₁, s₂, rfl, h₁, h₂⟩
          exact ⟨s₁, s₂, rfl, List.Sublist.cons a h₁, h₂⟩
      | cons_cons _ hrest =>
          rcases ih hrest with ⟨s₁, s₂, rfl, h₁, h₂⟩
          exact ⟨a :: s₁, s₂, rfl, List.Sublist.cons_cons a h₁, h₂⟩

/-! ### Transmission, Arrival Transitions, and Valid FIFO Schedules -/

/-- Transmission phase (`main.tex:521-530`): transmit the head packet of the buffer (if any) and
return the remaining buffer. -/
def transmit (buf : List Packet) : Option Packet × List Packet :=
  match buf with
  | [] => (none, [])
  | p :: rest => (some p, rest)

@[simp]
theorem transmit_nil : transmit [] = (none, []) := by rfl

@[simp]
theorem transmit_cons (p : Packet) (rest : List Packet) :
    transmit (p :: rest) = (some p, rest) := by rfl

/-- The post-transmission buffer is a sublist of the pre-transmission buffer. -/
theorem transmit_snd_sublist (buf : List Packet) : List.Sublist (transmit buf).2 buf := by
  cases buf with
  | nil => exact List.Sublist.slnil
  | cons p rest => exact List.sublist_cons_self p rest

/-- Transmission never increases buffer length. -/
theorem transmit_snd_length_le (buf : List Packet) : (transmit buf).2.length ≤ buf.length :=
  (transmit_snd_sublist buf).length_le

/-- Transmission strictly decreases length of a nonempty buffer. -/
theorem transmit_snd_length_lt {buf : List Packet} (hne : buf ≠ []) :
    (transmit buf).2.length < buf.length := by
  cases buf with
  | nil => contradiction
  | cons p rest => simp

/-- Per-packet arrival and preemption transition (`main.tex:498-518`): before each arriving packet
(and at the end of the arrival list), any resident packets may be preempted while preserving FIFO
order, and each arriving packet may be either dropped or enqueued at the tail within capacity
`cap`. -/
inductive ArrivalStep (cap : ℕ) : List Packet → List Packet → List Packet → Prop
  | nil {B B' : List Packet} :
      List.Sublist B' B → B'.length ≤ cap → ArrivalStep cap B [] B'
  | drop {B B' B'' : List Packet} {p : Packet} {ps : List Packet} :
      List.Sublist B' B → ArrivalStep cap B' ps B'' → ArrivalStep cap B (p :: ps) B''
  | accept {B B' B'' : List Packet} {p : Packet} {ps : List Packet} :
      List.Sublist B' B → (B' ++ [p]).length ≤ cap →
      ArrivalStep cap (B' ++ [p]) ps B'' → ArrivalStep cap B (p :: ps) B''

private theorem arrivalStep_of_sublist_append {cap : ℕ} {B arr Bkeep Akeep : List Packet}
    (hB : List.Sublist Bkeep B) (hA : List.Sublist Akeep arr)
    (hlen : (Bkeep ++ Akeep).length ≤ cap) :
    ArrivalStep cap B arr (Bkeep ++ Akeep) := by
  induction hA generalizing B Bkeep with
  | slnil =>
      simpa using ArrivalStep.nil hB (by simpa using hlen)
  | cons p _ ih =>
      exact ArrivalStep.drop hB (ih (List.Sublist.refl _) hlen)
  | @cons_cons l₁ _ p _ ih =>
      have hlen1 : (Bkeep ++ [p]).length ≤ cap := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      have hlen2 : ((Bkeep ++ [p]) ++ l₁).length ≤ cap := by
        simpa [List.append_assoc] using hlen
      have hstep := ih (List.Sublist.refl (Bkeep ++ [p])) hlen2
      simpa [List.append_assoc] using ArrivalStep.accept hB hlen1 hstep

/-- Exact characterization of the arrival phase: `post` is reachable from `B` under arriving
packets `arr` via packet-by-packet preemptions and admissions iff `List.Sublist post (B ++ arr)`
and `post.length ≤ cap`. -/
theorem arrivalStep_iff_sublist {cap : ℕ} {B arr post : List Packet} :
    ArrivalStep cap B arr post ↔ List.Sublist post (B ++ arr) ∧ post.length ≤ cap := by
  constructor
  · intro h
    induction h with
    | nil hsub hlen =>
        exact ⟨by simpa using hsub, hlen⟩
    | drop hsub _ ih =>
        refine ⟨ih.1.trans ?_, ih.2⟩
        exact List.Sublist.append hsub (List.sublist_cons_self _ _)
    | @accept B₁ B₁' B₂ p ps hsub _ _ ih =>
        refine ⟨ih.1.trans ?_, ih.2⟩
        have h1 : List.Sublist (B₁' ++ [p]) (B₁ ++ [p]) :=
          List.Sublist.append hsub (List.Sublist.refl [p])
        simpa [List.append_assoc] using List.Sublist.append h1 (List.Sublist.refl ps)
  · rintro ⟨hsub, hlen⟩
    rcases sublist_append_split hsub with ⟨Bkeep, Akeep, rfl, hB, hA⟩
    exact arrivalStep_of_sublist_append hB hA hlen

/-- A list of post-arrival buffers `posts` is a valid preemptive FIFO schedule of capacity `cap`
starting from initial buffer `B` on arrival sequence `σ`. -/
def ValidSchedule (cap : ℕ) : List Packet → ArrivalSeq → List (List Packet) → Prop
  | _, [], [] => True
  | B, arr :: σs, post :: posts =>
      List.Sublist post (B ++ arr) ∧ post.length ≤ cap ∧
        ValidSchedule cap (transmit post).2 σs posts
  | _, _, _ => False

@[simp]
theorem validSchedule_nil (cap : ℕ) (B : List Packet) :
    ValidSchedule cap B [] [] := by
  simp [ValidSchedule]

@[simp]
theorem not_validSchedule_nil_cons (cap : ℕ) (B post : List Packet) (posts : List (List Packet)) :
    ¬ ValidSchedule cap B [] (post :: posts) := by
  simp [ValidSchedule]

@[simp]
theorem not_validSchedule_cons_nil (cap : ℕ) (B arr : List Packet) (σs : ArrivalSeq) :
    ¬ ValidSchedule cap B (arr :: σs) [] := by
  simp [ValidSchedule]

/-- Step-wise characterization of `ValidSchedule` on nonempty sequences. -/
theorem validSchedule_cons_iff (cap : ℕ) (B arr : List Packet) (σs : ArrivalSeq)
    (post : List Packet) (posts : List (List Packet)) :
    ValidSchedule cap B (arr :: σs) (post :: posts) ↔
      List.Sublist post (B ++ arr) ∧ post.length ≤ cap ∧
        ValidSchedule cap (transmit post).2 σs posts := by
  rfl

/-- Every valid schedule has the same length as its arrival sequence. -/
theorem ValidSchedule.length_eq {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hv : ValidSchedule cap B σ posts) :
    posts.length = σ.length := by
  induction σ generalizing B posts with
  | nil =>
      cases posts with
      | nil => rfl
      | cons _ _ => simp at hv
  | cons arr σs ih =>
      cases posts with
      | nil => simp at hv
      | cons post posts =>
          rw [validSchedule_cons_iff] at hv
          simp [ih hv.2.2]

/-- The sequence of transmitted packets produced by post-arrival buffers `posts`. -/
def scheduleTransmitted : List (List Packet) → List Packet
  | [] => []
  | post :: posts =>
      match (transmit post).1 with
      | none => scheduleTransmitted posts
      | some p => p :: scheduleTransmitted posts

/-- Total transmitted value `v(S)` of a schedule `posts`. -/
def scheduleVal (posts : List (List Packet)) : ℝ :=
  bufVal (scheduleTransmitted posts)

/-- Prefix transmitted value `v(S_{< t})` over the first `t` steps (`0`-indexed steps `< t`). -/
def prefixVal (posts : List (List Packet)) (t : ℕ) : ℝ :=
  scheduleVal (posts.take t)

/-- Suffix transmitted value `v(S_{≥ t})` from step `t` onward (`0`-indexed steps `≥ t`). -/
def suffixVal (posts : List (List Packet)) (t : ℕ) : ℝ :=
  scheduleVal (posts.drop t)

/-- Buffer state remaining at the end of executing `posts` starting from `B`. -/
def scheduleBufAfter : List Packet → List (List Packet) → List Packet
  | B, [] => B
  | _, post :: posts => scheduleBufAfter (transmit post).2 posts

@[simp]
theorem scheduleTransmitted_nil : scheduleTransmitted [] = [] := by rfl

@[simp]
theorem scheduleTransmitted_cons_nil (posts : List (List Packet)) :
    scheduleTransmitted ([] :: posts) = scheduleTransmitted posts := by rfl

@[simp]
theorem scheduleTransmitted_cons_cons (p : Packet) (rest : List Packet)
    (posts : List (List Packet)) :
    scheduleTransmitted ((p :: rest) :: posts) = p :: scheduleTransmitted posts := by rfl

/-- `scheduleTransmitted` distributes over list concatenation. -/
theorem scheduleTransmitted_append (p₁ p₂ : List (List Packet)) :
    scheduleTransmitted (p₁ ++ p₂) = scheduleTransmitted p₁ ++ scheduleTransmitted p₂ := by
  induction p₁ with
  | nil => rfl
  | cons post posts ih =>
      cases post with
      | nil => exact ih
      | cons p rest => simp [ih]

/-- `scheduleVal` equals `bufVal` of the transmitted packet list. -/
theorem scheduleVal_eq_bufVal_transmitted (posts : List (List Packet)) :
    scheduleVal posts = bufVal (scheduleTransmitted posts) := by rfl

/-- `prefixVal` equals `scheduleVal` on the first `t` steps. -/
theorem prefixVal_eq (posts : List (List Packet)) (t : ℕ) :
    prefixVal posts t = scheduleVal (posts.take t) := by rfl

/-- `suffixVal` equals `scheduleVal` from step `t` onward. -/
theorem suffixVal_eq (posts : List (List Packet)) (t : ℕ) :
    suffixVal posts t = scheduleVal (posts.drop t) := by rfl

@[simp]
theorem scheduleVal_nil : scheduleVal [] = 0 := by rfl

/-- Step-wise recurrence for `scheduleVal`. -/
theorem scheduleVal_cons (post : List Packet) (posts : List (List Packet)) :
    scheduleVal (post :: posts) = optionVal (transmit post).1 + scheduleVal posts := by
  cases post with
  | nil => simp [scheduleVal]
  | cons p rest => simp [scheduleVal]

/-- `scheduleVal` is additive over list concatenation. -/
theorem scheduleVal_append (p₁ p₂ : List (List Packet)) :
    scheduleVal (p₁ ++ p₂) = scheduleVal p₁ + scheduleVal p₂ := by
  simp [scheduleVal, scheduleTransmitted_append]

/-- Every schedule has nonnegative total value. -/
theorem scheduleVal_nonneg (posts : List (List Packet)) : 0 ≤ scheduleVal posts :=
  bufVal_nonneg _

/-- Additive partition identity (`main.tex:573`, `main.tex:619`):
`v(S) = v(S_{< t}) + v(S_{≥ t})`. -/
theorem scheduleVal_eq_prefix_add_suffix (posts : List (List Packet)) (t : ℕ) :
    scheduleVal posts = prefixVal posts t + suffixVal posts t := by
  unfold prefixVal suffixVal
  rw [← scheduleVal_append, List.take_append_drop]

@[simp]
theorem scheduleBufAfter_nil (B : List Packet) : scheduleBufAfter B [] = B := by rfl

@[simp]
theorem scheduleBufAfter_cons (B post : List Packet) (posts : List (List Packet)) :
    scheduleBufAfter B (post :: posts) = scheduleBufAfter (transmit post).2 posts := by rfl

/-- `scheduleBufAfter` composes over concatenated schedule segments. -/
theorem scheduleBufAfter_append (B : List Packet) (p₁ p₂ : List (List Packet)) :
    scheduleBufAfter B (p₁ ++ p₂) = scheduleBufAfter (scheduleBufAfter B p₁) p₂ := by
  induction p₁ generalizing B with
  | nil => rfl
  | cons post posts ih => exact ih (transmit post).2

/-- Concatenation of two matching valid schedules is valid. -/
theorem ValidSchedule.append {cap : ℕ} {B : List Packet} {σ₁ σ₂ : ArrivalSeq}
    {p₁ p₂ : List (List Packet)} (h₁ : ValidSchedule cap B σ₁ p₁)
    (h₂ : ValidSchedule cap (scheduleBufAfter B p₁) σ₂ p₂) :
    ValidSchedule cap B (σ₁ ++ σ₂) (p₁ ++ p₂) := by
  induction σ₁ generalizing B p₁ with
  | nil =>
      cases p₁ with
      | nil => simpa using h₂
      | cons _ _ => simp at h₁
  | cons arr σs ih =>
      cases p₁ with
      | nil => simp at h₁
      | cons post posts =>
          rw [validSchedule_cons_iff] at h₁
          exact (validSchedule_cons_iff _ _ _ _ _ _).mpr ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩

/-- Any prefix of a valid schedule is valid on the corresponding prefix of arrivals. -/
theorem ValidSchedule.take {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hv : ValidSchedule cap B σ posts) (t : ℕ) :
    ValidSchedule cap B (σ.take t) (posts.take t) := by
  induction t generalizing B σ posts with
  | zero => simp
  | succ t ih =>
      cases σ with
      | nil =>
          cases posts with
          | nil => simp
          | cons _ _ => simp at hv
      | cons arr σs =>
          cases posts with
          | nil => simp at hv
          | cons post posts =>
              rw [validSchedule_cons_iff] at hv
              exact (validSchedule_cons_iff _ _ _ _ _ _).mpr ⟨hv.1, hv.2.1, ih hv.2.2⟩

/-- Any suffix of a valid schedule is valid starting from the intermediate buffer state. -/
theorem ValidSchedule.drop {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hv : ValidSchedule cap B σ posts) (t : ℕ) :
    ValidSchedule cap (scheduleBufAfter B (posts.take t)) (σ.drop t) (posts.drop t) := by
  induction t generalizing B σ posts with
  | zero => simpa using hv
  | succ t ih =>
      cases σ with
      | nil =>
          cases posts with
          | nil => simp
          | cons _ _ => simp at hv
      | cons arr σs =>
          cases posts with
          | nil => simp at hv
          | cons post posts =>
              rw [validSchedule_cons_iff] at hv
              exact ih hv.2.2

/-- Every post-arrival buffer in a valid schedule has length at most `cap`. -/
theorem ValidSchedule.forall_length_le {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hv : ValidSchedule cap B σ posts) :
    ∀ p ∈ posts, p.length ≤ cap := by
  induction σ generalizing B posts with
  | nil =>
      cases posts with
      | nil => intro _ hp; cases hp
      | cons _ _ => simp at hv
  | cons arr σs ih =>
      cases posts with
      | nil => simp at hv
      | cons post posts =>
          rw [validSchedule_cons_iff] at hv
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hv.2.1
          · exact ih hv.2.2 p hmem

/-- The final buffer of a valid schedule respects capacity `cap`. -/
theorem ValidSchedule.bufAfter_length_le {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hB : B.length ≤ cap) (hv : ValidSchedule cap B σ posts) :
    (scheduleBufAfter B posts).length ≤ cap := by
  induction σ generalizing B posts with
  | nil =>
      cases posts with
      | nil => exact hB
      | cons _ _ => simp at hv
  | cons arr σs ih =>
      cases posts with
      | nil => simp at hv
      | cons post posts =>
          rw [validSchedule_cons_iff] at hv
          exact ih (B := (transmit post).2) (posts := posts)
            ((transmit_snd_length_le post).trans hv.2.1) hv.2.2

/-- Transmitted packets followed by remaining buffered packets form a sublist of
`B ++ σ.flatten`. -/
theorem ValidSchedule.transmitted_sublist_initial_append {cap : ℕ} {B : List Packet}
    {σ : ArrivalSeq} {posts : List (List Packet)} (hv : ValidSchedule cap B σ posts) :
    List.Sublist (scheduleTransmitted posts ++ scheduleBufAfter B posts) (B ++ σ.flatten) := by
  induction σ generalizing B posts with
  | nil =>
      cases posts with
      | nil => simp
      | cons _ _ => simp at hv
  | cons arr σs ih =>
      cases posts with
      | nil => simp at hv
      | cons post posts =>
          rw [validSchedule_cons_iff] at hv
          have hrest := ih hv.2.2
          cases post with
          | nil =>
              have hsub : List.Sublist ([] ++ σs.flatten) ((B ++ arr) ++ σs.flatten) :=
                List.Sublist.append (List.nil_sublist _) (List.Sublist.refl _)
              simpa [List.append_assoc] using hrest.trans hsub
          | cons p rest =>
              have h1 : List.Sublist
                  (p :: (scheduleTransmitted posts ++ scheduleBufAfter rest posts))
                  (p :: (rest ++ σs.flatten)) := List.Sublist.cons_cons p hrest
              have h2 : List.Sublist ((p :: rest) ++ σs.flatten) ((B ++ arr) ++ σs.flatten) :=
                List.Sublist.append hv.1 (List.Sublist.refl _)
              simpa [List.append_assoc] using h1.trans h2

/-- When `σ` has distinct packet IDs, a valid schedule transmits each packet at most once. -/
theorem ValidSchedule.transmitted_nodup {cap : ℕ} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hdist : HasDistinctPackets σ)
    (hv : ValidSchedule cap [] σ posts) :
    (scheduleTransmitted posts).Nodup := by
  have hsub : List.Sublist (scheduleTransmitted posts) σ.flatten := by
    have h := hv.transmitted_sublist_initial_append
    simp only [List.nil_append] at h
    exact (List.sublist_append_left _ _).trans h
  exact (hasDistinctPackets_nodup hdist).sublist hsub

/-- During `k` consecutive empty arrival steps, buffer length shrinks by at least `k`. -/
theorem ValidSchedule.empty_arrivals_bufAfter_length {cap : ℕ} {B : List Packet}
    {k : ℕ} {posts : List (List Packet)}
    (hv : ValidSchedule cap B (List.replicate k []) posts) :
    (scheduleBufAfter B posts).length ≤ B.length - k := by
  induction k generalizing B posts with
  | zero =>
      cases posts with
      | nil => simp
      | cons _ _ => simp at hv
  | succ k ih =>
      cases posts with
      | nil =>
          rw [List.replicate_succ] at hv
          simp at hv
      | cons post posts =>
          rw [List.replicate_succ, validSchedule_cons_iff] at hv
          have hsub : List.Sublist post B := by simpa using hv.1
          have hlen_post : post.length ≤ B.length := hsub.length_le
          have hnext : (transmit post).2.length ≤ B.length - 1 := by
            cases post with
            | nil => simp
            | cons p rest =>
                simp only [transmit_cons, List.length_cons] at hlen_post ⊢
                omega
          have hrec := ih hv.2.2
          simp only [scheduleBufAfter_cons]
          omega

/-- Any valid schedule on a flushed arrival sequence finishes with an empty buffer. -/
theorem ValidSchedule.flushed_bufAfter_nil {cap : ℕ} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hfl : IsFlushed cap σ)
    (hv : ValidSchedule cap [] σ posts) :
    scheduleBufAfter [] posts = [] := by
  rcases hfl with ⟨core, rfl⟩
  have h1 := hv.take core.length
  have h2 := hv.drop core.length
  rw [List.take_left' (by simp)] at h1
  rw [List.drop_left' (by simp)] at h2
  have hbuf : (scheduleBufAfter [] (posts.take core.length)).length ≤ cap :=
    h1.bufAfter_length_le (Nat.zero_le cap)
  have hfin := h2.empty_arrivals_bufAfter_length
  have hzero : (scheduleBufAfter (scheduleBufAfter [] (posts.take core.length))
      (posts.drop core.length)).length = 0 := by omega
  rw [← scheduleBufAfter_append, List.take_append_drop] at hzero
  exact List.eq_nil_of_length_eq_zero hzero

/-- The all-empty schedule (dropping all packets) is always valid. -/
theorem ValidSchedule.replicate_nil (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) :
    ValidSchedule cap B σ (List.replicate σ.length []) := by
  induction σ generalizing B with
  | nil => simp
  | cons arr σs ih =>
      exact (validSchedule_cons_iff _ _ _ _ _ _).mpr ⟨List.nil_sublist _, Nat.zero_le cap, ih []⟩

/-! ### Finite Enumeration and Existence of Offline Optimal Schedules (`OPT`) -/

/-- Finite list of all valid preemptive FIFO schedules starting from buffer `B` on `σ`. -/
def validSchedulesList (cap : ℕ) : List Packet → ArrivalSeq → List (List (List Packet))
  | _, [] => [[]]
  | B, arr :: σs =>
      ((B ++ arr).sublists.filter (fun post ↦ decide (post.length ≤ cap))).flatMap
        (fun post ↦ (validSchedulesList cap (transmit post).2 σs).map (post :: ·))

/-- Membership in `validSchedulesList cap B σ` is equivalent to `ValidSchedule cap B σ`. -/
theorem mem_validSchedulesList_iff {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} :
    posts ∈ validSchedulesList cap B σ ↔ ValidSchedule cap B σ posts := by
  induction σ generalizing B posts with
  | nil =>
      cases posts with
      | nil => simp [validSchedulesList, ValidSchedule]
      | cons _ _ => simp [validSchedulesList, ValidSchedule]
  | cons arr σs ih =>
      cases posts with
      | nil =>
          simp [validSchedulesList, ValidSchedule]
      | cons post posts =>
          simp only [validSchedulesList, List.mem_flatMap, List.mem_filter, List.mem_sublists,
            decide_eq_true_eq, List.mem_map, List.cons.injEq, ValidSchedule]
          constructor
          · rintro ⟨post', ⟨hsub, hlen⟩, posts', hmem, rfl, rfl⟩
            exact ⟨hsub, hlen, ih.mp hmem⟩
          · rintro ⟨hsub, hlen, hrest⟩
            exact ⟨post, ⟨hsub, hlen⟩, posts, ih.mpr hrest, rfl, rfl⟩

/-- Auxiliary fold maximizing `scheduleVal` with an accumulator `best`. -/
noncomputable def argmaxScheduleAux :
    List (List Packet) → List (List (List Packet)) → List (List Packet)
  | best, [] => best
  | best, s :: ss =>
      if scheduleVal best ≤ scheduleVal s then argmaxScheduleAux s ss
      else argmaxScheduleAux best ss

private theorem argmaxScheduleAux_mem {best : List (List Packet)} {l : List (List (List Packet))} :
    argmaxScheduleAux best l = best ∨ argmaxScheduleAux best l ∈ l := by
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons s ss ih =>
      simp only [argmaxScheduleAux]
      split_ifs
      · rcases ih (best := s) with h | h
        · rw [h]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem s h)
      · rcases ih (best := best) with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem s h)

private theorem le_scheduleVal_argmaxScheduleAux {best : List (List Packet)}
    {l : List (List (List Packet))} :
    scheduleVal best ≤ scheduleVal (argmaxScheduleAux best l) ∧
      ∀ s ∈ l, scheduleVal s ≤ scheduleVal (argmaxScheduleAux best l) := by
  induction l generalizing best with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons a ss ih =>
      simp only [argmaxScheduleAux]
      split_ifs with hle
      · rcases ih (best := a) with ⟨ha, hss⟩
        refine ⟨hle.trans ha, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact ha
        · exact hss s hmem
      · rcases ih (best := best) with ⟨hb, hss⟩
        refine ⟨hb, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · linarith
        · exact hss s hmem

/-- Select a schedule maximizing `scheduleVal` from a list of schedules. -/
noncomputable def argmaxSchedule : List (List (List Packet)) → List (List Packet)
  | [] => []
  | s :: ss => argmaxScheduleAux s ss

private theorem argmaxSchedule_mem {l : List (List (List Packet))} (hne : l ≠ []) :
    argmaxSchedule l ∈ l := by
  cases l with
  | nil => contradiction
  | cons s ss =>
      simp only [argmaxSchedule]
      rcases argmaxScheduleAux_mem (best := s) (l := ss) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem s h

private theorem le_scheduleVal_argmaxSchedule {l : List (List (List Packet))}
    {s : List (List Packet)} (hs : s ∈ l) :
    scheduleVal s ≤ scheduleVal (argmaxSchedule l) := by
  cases l with
  | nil => cases hs
  | cons a ss =>
      simp only [argmaxSchedule]
      have haux := le_scheduleVal_argmaxScheduleAux (best := a) (l := ss)
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact haux.1
      · exact haux.2 s hmem

/-- Canonical offline optimal schedule `OPT(B, σ)` for capacity `cap`, initial buffer `B`, and
arrival sequence `σ`. -/
noncomputable def optSchedule (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) : List (List Packet) :=
  argmaxSchedule (validSchedulesList cap B σ)

/-- Offline optimal transmitted value `v(OPT(B, σ))`. -/
noncomputable def optVal (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) : ℝ :=
  scheduleVal (optSchedule cap B σ)

/-- The canonical offline optimal schedule is valid. -/
theorem optSchedule_valid (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) :
    ValidSchedule cap B σ (optSchedule cap B σ) := by
  have hrep : List.replicate σ.length [] ∈ validSchedulesList cap B σ :=
    mem_validSchedulesList_iff.mpr (ValidSchedule.replicate_nil cap B σ)
  have hne : validSchedulesList cap B σ ≠ [] := List.ne_nil_of_mem hrep
  exact mem_validSchedulesList_iff.mp (argmaxSchedule_mem hne)

/-- `optVal cap B σ` is achieved by `optSchedule cap B σ`. -/
theorem optVal_eq_scheduleVal (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) :
    optVal cap B σ = scheduleVal (optSchedule cap B σ) := by rfl

/-- Every valid schedule has value at most `optVal cap B σ`. -/
theorem scheduleVal_le_optVal {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hv : ValidSchedule cap B σ posts) :
    scheduleVal posts ≤ optVal cap B σ :=
  le_scheduleVal_argmaxSchedule (mem_validSchedulesList_iff.mpr hv)

/-- Optimal value is always nonnegative. -/
theorem optVal_nonneg (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) :
    0 ≤ optVal cap B σ :=
  scheduleVal_nonneg _

@[simp]
theorem optVal_nil (cap : ℕ) (B : List Packet) : optVal cap B [] = 0 := by
  have hv := optSchedule_valid cap B []
  cases h : optSchedule cap B [] with
  | nil => simp [optVal, h]
  | cons _ _ =>
      rw [h] at hv
      simp at hv

/-- An offline optimal schedule oracle for buffer capacity `cap`, assigning to each input
sequence `σ` a valid optimal schedule starting from the empty buffer. -/
structure OptOracle (cap : ℕ) where
  /-- Selected optimal schedule `OPT(σ)`. -/
  schedule : ArrivalSeq → List (List Packet)
  /-- The selected schedule is valid starting from the empty buffer. -/
  valid : ∀ σ, ValidSchedule cap [] σ (schedule σ)
  /-- The selected schedule achieves `optVal cap [] σ`. -/
  optimal : ∀ σ, scheduleVal (schedule σ) = optVal cap [] σ

/-- Canonical inhabited optimal-schedule oracle. -/
noncomputable def canonicalOptOracle (cap : ℕ) : OptOracle cap where
  schedule := optSchedule cap []
  valid := optSchedule_valid cap []
  optimal := fun _ ↦ rfl

/-! ### Online and Learning-Augmented Algorithms -/

/-- A deterministic online algorithm for preemptive FIFO buffer management with capacity `cap`
and arbitrary internal auxiliary memory `Mem`. -/
structure OnlineAlg (cap : ℕ) where
  /-- Auxiliary internal memory state of the algorithm. -/
  Mem : Type
  /-- Initial auxiliary memory when starting from an empty buffer. -/
  initMem : Mem
  /-- Per-step transition from `(mem, buf, arr)` to `(mem', postBuf)`. -/
  step : Mem → List Packet → List Packet → Mem × List Packet
  /-- Every post-arrival buffer preserves FIFO order as a sublist of `buf ++ arr`. -/
  sublist_step : ∀ m buf arr, List.Sublist (step m buf arr).2 (buf ++ arr)
  /-- Every post-arrival buffer respects the buffer capacity `cap`. -/
  length_step : ∀ m buf arr, buf.length ≤ cap → (step m buf arr).2.length ≤ cap

/-- Execute an online algorithm `A` starting from `(m, buf)` on `σ`, returning the resulting
memory, final buffer, and list of post-arrival buffers. -/
def OnlineAlg.runAux {cap : ℕ} (A : OnlineAlg cap) :
    A.Mem → List Packet → ArrivalSeq → A.Mem × List Packet × List (List Packet)
  | m, buf, [] => (m, buf, [])
  | m, buf, arr :: σs =>
      let res := A.step m buf arr
      let tail := A.runAux res.1 (transmit res.2).2 σs
      (tail.1, tail.2.1, res.2 :: tail.2.2)

/-- Schedule produced by `A` starting from `(m, buf)` on `σ`. -/
def OnlineAlg.runFrom {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf : List Packet)
    (σ : ArrivalSeq) : List (List Packet) :=
  (A.runAux m buf σ).2.2

/-- Schedule produced by `A` starting from the empty buffer on `σ`. -/
def OnlineAlg.run {cap : ℕ} (A : OnlineAlg cap) (σ : ArrivalSeq) : List (List Packet) :=
  A.runFrom A.initMem [] σ

@[simp]
theorem OnlineAlg.runAux_nil {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf : List Packet) :
    A.runAux m buf [] = (m, buf, []) := by rfl

/-- Step equation for `OnlineAlg.runAux`. -/
theorem OnlineAlg.runAux_cons {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf arr : List Packet)
    (σs : ArrivalSeq) :
    let res := A.step m buf arr
    let tail := A.runAux res.1 (transmit res.2).2 σs
    A.runAux m buf (arr :: σs) = (tail.1, tail.2.1, res.2 :: tail.2.2) := by rfl

@[simp]
theorem OnlineAlg.runFrom_nil {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf : List Packet) :
    A.runFrom m buf [] = [] := by rfl

/-- Step equation for `OnlineAlg.runFrom`. -/
theorem OnlineAlg.runFrom_cons {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf arr : List Packet)
    (σs : ArrivalSeq) :
    let res := A.step m buf arr
    A.runFrom m buf (arr :: σs) = res.2 :: A.runFrom res.1 (transmit res.2).2 σs := by rfl

/-- `OnlineAlg.runFrom` projects the schedule component of `OnlineAlg.runAux`. -/
theorem OnlineAlg.runFrom_eq_runAux {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf : List Packet)
    (σ : ArrivalSeq) : A.runFrom m buf σ = (A.runAux m buf σ).2.2 := by rfl

/-- `OnlineAlg.run` starts from `(A.initMem, [])`. -/
theorem OnlineAlg.run_eq_runFrom {cap : ℕ} (A : OnlineAlg cap) (σ : ArrivalSeq) :
    A.run σ = A.runFrom A.initMem [] σ := by rfl

/-- `OnlineAlg.runFrom` produces a valid schedule when the initial buffer fits in `cap`. -/
theorem OnlineAlg.runFrom_valid {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf : List Packet)
    (hbuf : buf.length ≤ cap) (σ : ArrivalSeq) :
    ValidSchedule cap buf σ (A.runFrom m buf σ) := by
  induction σ generalizing m buf with
  | nil => simp [OnlineAlg.runFrom, OnlineAlg.runAux]
  | cons arr σs ih =>
      simp only [OnlineAlg.runFrom, OnlineAlg.runAux, ValidSchedule]
      have hlen : (A.step m buf arr).2.length ≤ cap := A.length_step m buf arr hbuf
      refine ⟨A.sublist_step m buf arr, hlen, ?_⟩
      exact ih (A.step m buf arr).1 (transmit (A.step m buf arr).2).2
        ((transmit_snd_length_le _).trans hlen)

/-- `OnlineAlg.run` always produces a valid schedule starting from the empty buffer. -/
theorem OnlineAlg.run_valid {cap : ℕ} (A : OnlineAlg cap) (σ : ArrivalSeq) :
    ValidSchedule cap [] σ (A.run σ) :=
  A.runFrom_valid A.initMem [] (Nat.zero_le cap) σ

/-- Composition of `OnlineAlg.runAux` over concatenated arrival sequences. -/
theorem OnlineAlg.runAux_append {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf : List Packet)
    (σ₁ σ₂ : ArrivalSeq) :
    let r₁ := A.runAux m buf σ₁
    let r₂ := A.runAux r₁.1 r₁.2.1 σ₂
    A.runAux m buf (σ₁ ++ σ₂) = (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2) := by
  induction σ₁ generalizing m buf with
  | nil => simp [OnlineAlg.runAux]
  | cons arr σs ih =>
      simp only [List.cons_append, OnlineAlg.runAux]
      have h := ih (A.step m buf arr).1 (transmit (A.step m buf arr).2).2
      simp only [h]

/-- The final buffer returned by `OnlineAlg.runAux` matches `scheduleBufAfter`. -/
theorem OnlineAlg.runAux_bufAfter {cap : ℕ} (A : OnlineAlg cap) (m : A.Mem) (buf : List Packet)
    (σ : ArrivalSeq) :
    (A.runAux m buf σ).2.1 = scheduleBufAfter buf (A.runFrom m buf σ) := by
  induction σ generalizing m buf with
  | nil => rfl
  | cons arr σs ih =>
      simp only [OnlineAlg.runFrom, OnlineAlg.runAux, scheduleBufAfter_cons]
      exact ih (A.step m buf arr).1 (transmit (A.step m buf arr).2).2

/-- A learning-augmented online algorithm taking true arrivals `σ` and predicted arrivals `σhat`
and producing a valid preemptive FIFO schedule on `σ`. -/
structure LearningAugmentedAlg (cap : ℕ) where
  /-- Resulting schedule `ALG(σ, σ̂)` on true input `σ` with prediction `σ̂`. -/
  run : ArrivalSeq → ArrivalSeq → List (List Packet)
  /-- The produced schedule is always valid starting from the empty buffer on `σ`. -/
  valid : ∀ σ σhat, ValidSchedule cap [] σ (run σ σhat)

/-! ### Output-Based Prediction Error (`main.tex:815-856`) -/

/-- Set of packets transmitted by `opt.schedule σ`. -/
noncomputable def optPacketSet {cap : ℕ} (opt : OptOracle cap) (σ : ArrivalSeq) : Finset Packet :=
  by
    classical
    exact (scheduleTransmitted (opt.schedule σ)).toFinset

/-- False positive error component `D(σ̂, σ) = ∑_{q ∈ OPT(σ̂) \ OPT(σ)} v(q)`
(`main.tex:834-836`, `remark:prediction error components`). -/
noncomputable def falsePositives {cap : ℕ} (opt : OptOracle cap)
    (σ σhat : ArrivalSeq) : ℝ := by
  classical
  exact ∑ q ∈ optPacketSet opt σhat \ optPacketSet opt σ, (q.val : ℝ)

/-- False negative error component `D(σ, σ̂) = ∑_{q' ∈ OPT(σ) \ OPT(σ̂)} v(q')`
(`main.tex:836-838`, `remark:prediction error components`). -/
noncomputable def falseNegatives {cap : ℕ} (opt : OptOracle cap)
    (σ σhat : ArrivalSeq) : ℝ := by
  classical
  exact ∑ q ∈ optPacketSet opt σ \ optPacketSet opt σhat, (q.val : ℝ)

/-- Output-based prediction error (`def:prediction error`, `main.tex:822-840`):
`η(σ, σ̂) = ∑_{p ∈ OPT(σ̂) ∆ OPT(σ)} v(p)`, using Mathlib's `symmDiff`
(`def:symmetric difference`, `main.tex:815-821`). -/
noncomputable def predictionError {cap : ℕ} (opt : OptOracle cap)
    (σ σhat : ArrivalSeq) : ℝ := by
  classical
  exact ∑ p ∈ symmDiff (optPacketSet opt σhat) (optPacketSet opt σ), (p.val : ℝ)

/-- Exact decomposition `η(σ, σ̂) = D(σ̂, σ) + D(σ, σ̂)` (`main.tex:832-838`). -/
theorem predictionError_eq_add {cap : ℕ} (opt : OptOracle cap) (σ σhat : ArrivalSeq) :
    predictionError opt σ σhat = falsePositives opt σ σhat + falseNegatives opt σ σhat := by
  classical
  unfold predictionError falsePositives falseNegatives
  rw [Finset.symmDiff_def]
  have hdisj : Disjoint (optPacketSet opt σhat \ optPacketSet opt σ)
      (optPacketSet opt σ \ optPacketSet opt σhat) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_sdiff] at hp1 hp2
    exact hp1.2 hp2.1
  exact Finset.sum_union hdisj

/-- False positive error component is nonnegative. -/
theorem falsePositives_nonneg {cap : ℕ} (opt : OptOracle cap) (σ σhat : ArrivalSeq) :
    0 ≤ falsePositives opt σ σhat := by
  classical
  exact Finset.sum_nonneg (fun p _ ↦ p.val.coe_nonneg)

/-- False negative error component is nonnegative. -/
theorem falseNegatives_nonneg {cap : ℕ} (opt : OptOracle cap) (σ σhat : ArrivalSeq) :
    0 ≤ falseNegatives opt σ σhat := by
  classical
  exact Finset.sum_nonneg (fun p _ ↦ p.val.coe_nonneg)

/-- Output-based prediction error is always nonnegative. -/
theorem predictionError_nonneg {cap : ℕ} (opt : OptOracle cap) (σ σhat : ArrivalSeq) :
    0 ≤ predictionError opt σ σhat := by
  rw [predictionError_eq_add]
  linarith [falsePositives_nonneg opt σ σhat, falseNegatives_nonneg opt σ σhat]

@[simp]
theorem predictionError_self {cap : ℕ} (opt : OptOracle cap) (σ : ArrivalSeq) :
    predictionError opt σ σ = 0 := by
  classical
  simp [predictionError]

private theorem sum_toFinset_eq_bufVal [DecidableEq Packet] {l : List Packet} (hnd : l.Nodup) :
    ∑ p ∈ l.toFinset, (p.val : ℝ) = bufVal l := by
  induction l with
  | nil => simp [bufVal]
  | cons p ps ih =>
      rw [List.nodup_cons] at hnd
      have hp : p ∉ ps.toFinset := by simpa using hnd.1
      simp only [List.toFinset_cons, Finset.sum_insert hp, bufVal_cons, ih hnd.2]

private theorem finset_sum_eq_inter_add_sdiff [DecidableEq Packet] (A B : Finset Packet) :
    ∑ p ∈ A, (p.val : ℝ) = ∑ p ∈ A ∩ B, (p.val : ℝ) + ∑ p ∈ A \ B, (p.val : ℝ) := by
  have hdisj : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_inter] at h1
    rw [Finset.mem_sdiff] at h2
    exact h2.2 h1.2
  have hunion : A ∩ B ∪ A \ B = A := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_union hdisj, hunion]

/-- Value difference bound via the symmetric-difference decomposition (`main.tex:997-1020`,
`main.tex:1258`): `|v(OPT(σ)) - v(OPT(σ̂))| ≤ η(σ, σ̂)` whenever `σ` and `σ̂` have distinct
packets. -/
theorem abs_optVal_sub_le_predictionError {cap : ℕ} (opt : OptOracle cap)
    {σ σhat : ArrivalSeq} (hσ : HasDistinctPackets σ) (hσhat : HasDistinctPackets σhat) :
    |optVal cap [] σ - optVal cap [] σhat| ≤ predictionError opt σ σhat := by
  classical
  have hnd₁ : (scheduleTransmitted (opt.schedule σ)).Nodup :=
    (opt.valid σ).transmitted_nodup hσ
  have hnd₂ : (scheduleTransmitted (opt.schedule σhat)).Nodup :=
    (opt.valid σhat).transmitted_nodup hσhat
  have hval₁ : optVal cap [] σ = ∑ p ∈ optPacketSet opt σ, (p.val : ℝ) := by
    rw [← opt.optimal σ, scheduleVal, ← sum_toFinset_eq_bufVal hnd₁]
    unfold optPacketSet
    congr 1
  have hval₂ : optVal cap [] σhat = ∑ p ∈ optPacketSet opt σhat, (p.val : ℝ) := by
    rw [← opt.optimal σhat, scheduleVal, ← sum_toFinset_eq_bufVal hnd₂]
    unfold optPacketSet
    congr 1
  set A := optPacketSet opt σ
  set B := optPacketSet opt σhat
  have hA := finset_sum_eq_inter_add_sdiff A B
  have hB := finset_sum_eq_inter_add_sdiff B A
  have hinter : B ∩ A = A ∩ B := Finset.inter_comm B A
  rw [hinter] at hB
  have hsub : optVal cap [] σ - optVal cap [] σhat =
      falseNegatives opt σ σhat - falsePositives opt σ σhat := by
    rw [hval₁, hval₂, hA, hB]
    have hfn : falseNegatives opt σ σhat = ∑ p ∈ A \ B, (p.val : ℝ) := by
      unfold falseNegatives
      congr 1
    have hfp : falsePositives opt σ σhat = ∑ p ∈ B \ A, (p.val : ℝ) := by
      unfold falsePositives
      congr 1
    linarith
  rw [hsub, predictionError_eq_add, abs_le]
  have hfp0 := falsePositives_nonneg opt σ σhat
  have hfn0 := falseNegatives_nonneg opt σ σhat
  constructor <;> linarith

/-! ### Performance Metrics (`main.tex:622-737`) -/

/-- Definition (`def:competitive ratio`, `main.tex:631-643`): an online algorithm `A` is
`c`-competitive with additive constant `k ≥ 0` on flushed sequences. -/
def IsCompetitive (cap : ℕ) (A : OnlineAlg cap) (c k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ σ, IsFlushed cap σ → optVal cap [] σ ≤ c * scheduleVal (A.run σ) + k

/-- Strict `c`-competitiveness (`k = 0`, `main.tex:648`). -/
def IsStrictlyCompetitive (cap : ℕ) (A : OnlineAlg cap) (c : ℝ) : Prop :=
  ∀ σ, IsFlushed cap σ → optVal cap [] σ ≤ c * scheduleVal (A.run σ)

/-- Traditional asymptotic competitive ratio (`def:asymptotic competitive ratio`,
`main.tex:658-666`, LHS of `rmk:asymptotic equivalent formulation`, `main.tex:673`):
`liminf_{v(OPT) → ∞} v(ALG) / v(OPT) ≥ 1 / c`. -/
def IsAsymptoticallyCompetitiveLiminf (cap : ℕ) (A : OnlineAlg cap) (c : ℝ) : Prop :=
  0 < c ∧ ∀ ε > 0, ∃ M : ℝ, ∀ σ, IsFlushed cap σ → M ≤ optVal cap [] σ →
    0 < optVal cap [] σ → 1 / c - ε ≤ scheduleVal (A.run σ) / optVal cap [] σ

/-- Paper's `limsup` asymptotic competitive ratio (`rmk:asymptotic equivalent formulation`,
`main.tex:673`): `limsup_{v(ALG) → ∞} v(OPT) / v(ALG) ≤ c`. -/
def IsAsymptoticallyCompetitiveLimsup (cap : ℕ) (A : OnlineAlg cap) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ σ, IsFlushed cap σ → M ≤ scheduleVal (A.run σ) →
    optVal cap [] σ / scheduleVal (A.run σ) ≤ c + ε

/-- `α`-consistency (`def:learning-augmented properties`, `main.tex:705-710`) over flushed
distinct-packet arrival sequences. -/
def IsConsistent (cap : ℕ) (alg : LearningAugmentedAlg cap) (α : ℝ) : Prop :=
  ∀ σ, IsFlushed cap σ → HasDistinctPackets σ →
    optVal cap [] σ ≤ α * scheduleVal (alg.run σ σ)

/-- Strict `β`-robustness (`def:learning-augmented properties`, `main.tex:713-720`). -/
def IsRobust (cap : ℕ) (alg : LearningAugmentedAlg cap) (β : ℝ) : Prop :=
  ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
    HasDistinctPackets σ → HasDistinctPackets σhat →
    optVal cap [] σ ≤ β * scheduleVal (alg.run σ σhat)

/-- Asymptotic `β`-robustness (`limsup` formulation, `main.tex:673`, `1471`). -/
def IsAsymptoticallyRobustLimsup (cap : ℕ) (alg : LearningAugmentedAlg cap) (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
    HasDistinctPackets σ → HasDistinctPackets σhat →
    M ≤ scheduleVal (alg.run σ σhat) →
    optVal cap [] σ / scheduleVal (alg.run σ σhat) ≤ β + ε

/-- Asymptotic `β`-robustness (`liminf` formulation, `main.tex:664`, `673`). -/
def IsAsymptoticallyRobustLiminf (cap : ℕ) (alg : LearningAugmentedAlg cap) (β : ℝ) : Prop :=
  0 < β ∧ ∀ ε > 0, ∃ M : ℝ, ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
    HasDistinctPackets σ → HasDistinctPackets σhat →
    M ≤ optVal cap [] σ → 0 < optVal cap [] σ →
    1 / β - ε ≤ scheduleVal (alg.run σ σhat) / optVal cap [] σ

/-- Asymptotic `β`-robustness (`limsup` formulation) restricted to uniformly bounded packet
values `v(p) ≤ V`. -/
def IsBoundedAsymptoticallyRobustLimsup (cap : ℕ) (alg : LearningAugmentedAlg cap)
    (V β : ℝ) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ σ σhat, IsFlushed cap σ → BoundedValues V σ →
    M ≤ scheduleVal (alg.run σ σhat) →
    optVal cap [] σ / scheduleVal (alg.run σ σhat) ≤ β + ε

/-- Asymptotic `β`-robustness (`liminf` formulation) restricted to uniformly bounded packet
values `v(p) ≤ V`. -/
def IsBoundedAsymptoticallyRobustLiminf (cap : ℕ) (alg : LearningAugmentedAlg cap)
    (V β : ℝ) : Prop :=
  0 < β ∧ ∀ ε > 0, ∃ M : ℝ, ∀ σ σhat, IsFlushed cap σ → BoundedValues V σ →
    M ≤ optVal cap [] σ → 0 < optVal cap [] σ →
    1 / β - ε ≤ scheduleVal (alg.run σ σhat) / optVal cap [] σ

/-- `η`-smoothness (`def:learning-augmented properties`, `main.tex:721-735`): there exists a
non-decreasing function `f : ℝ → ℝ` with `f 0 = α` and `f η ≤ β` for `η ≥ 0` upper-bounding
`v(OPT(σ)) / v(ALG(σ, σ̂))` by `f(η(σ, σ̂))`. -/
def IsSmooth (cap : ℕ) (opt : OptOracle cap) (alg : LearningAugmentedAlg cap)
    (α β : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Monotone f ∧ f 0 = α ∧ (∀ η, 0 ≤ η → f η ≤ β) ∧
    ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
      HasDistinctPackets σ → HasDistinctPackets σhat →
      0 < scheduleVal (alg.run σ σhat) →
      optVal cap [] σ / scheduleVal (alg.run σ σhat) ≤ f (predictionError opt σ σhat)

/-- Characterization of `IsCompetitive`. -/
theorem isCompetitive_iff {cap : ℕ} {A : OnlineAlg cap} {c k : ℝ} :
    IsCompetitive cap A c k ↔
      0 ≤ k ∧ ∀ σ, IsFlushed cap σ → optVal cap [] σ ≤ c * scheduleVal (A.run σ) + k := by
  rfl

/-- Characterization of `IsStrictlyCompetitive`. -/
theorem isStrictlyCompetitive_iff {cap : ℕ} {A : OnlineAlg cap} {c : ℝ} :
    IsStrictlyCompetitive cap A c ↔
      ∀ σ, IsFlushed cap σ → optVal cap [] σ ≤ c * scheduleVal (A.run σ) := by
  rfl

/-- Every strictly `c`-competitive algorithm is `c`-competitive with additive constant `0`. -/
theorem IsStrictlyCompetitive.toIsCompetitive {cap : ℕ} {A : OnlineAlg cap} {c : ℝ}
    (h : IsStrictlyCompetitive cap A c) : IsCompetitive cap A c 0 :=
  ⟨le_rfl, fun σ hfl ↦ by simpa using h σ hfl⟩

/-- Characterization of `IsAsymptoticallyCompetitiveLiminf`. -/
theorem isAsymptoticallyCompetitiveLiminf_iff {cap : ℕ} {A : OnlineAlg cap} {c : ℝ} :
    IsAsymptoticallyCompetitiveLiminf cap A c ↔
      0 < c ∧ ∀ ε > 0, ∃ M : ℝ, ∀ σ, IsFlushed cap σ → M ≤ optVal cap [] σ →
        0 < optVal cap [] σ → 1 / c - ε ≤ scheduleVal (A.run σ) / optVal cap [] σ := by
  rfl

/-- Characterization of `IsAsymptoticallyCompetitiveLimsup`. -/
theorem isAsymptoticallyCompetitiveLimsup_iff {cap : ℕ} {A : OnlineAlg cap} {c : ℝ} :
    IsAsymptoticallyCompetitiveLimsup cap A c ↔
      ∀ ε > 0, ∃ M > 0, ∀ σ, IsFlushed cap σ → M ≤ scheduleVal (A.run σ) →
        optVal cap [] σ / scheduleVal (A.run σ) ≤ c + ε := by
  rfl

/-- Characterization of `IsConsistent`. -/
theorem isConsistent_iff {cap : ℕ} {alg : LearningAugmentedAlg cap} {α : ℝ} :
    IsConsistent cap alg α ↔
      ∀ σ, IsFlushed cap σ → HasDistinctPackets σ →
        optVal cap [] σ ≤ α * scheduleVal (alg.run σ σ) := by
  rfl

/-- Characterization of `IsRobust`. -/
theorem isRobust_iff {cap : ℕ} {alg : LearningAugmentedAlg cap} {β : ℝ} :
    IsRobust cap alg β ↔
      ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
        HasDistinctPackets σ → HasDistinctPackets σhat →
        optVal cap [] σ ≤ β * scheduleVal (alg.run σ σhat) := by
  rfl

/-- Characterization of `IsAsymptoticallyRobustLimsup`. -/
theorem isAsymptoticallyRobustLimsup_iff {cap : ℕ} {alg : LearningAugmentedAlg cap} {β : ℝ} :
    IsAsymptoticallyRobustLimsup cap alg β ↔
      ∀ ε > 0, ∃ M > 0, ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
        HasDistinctPackets σ → HasDistinctPackets σhat →
        M ≤ scheduleVal (alg.run σ σhat) →
        optVal cap [] σ / scheduleVal (alg.run σ σhat) ≤ β + ε := by
  rfl

/-- Characterization of `IsAsymptoticallyRobustLiminf`. -/
theorem isAsymptoticallyRobustLiminf_iff {cap : ℕ} {alg : LearningAugmentedAlg cap} {β : ℝ} :
    IsAsymptoticallyRobustLiminf cap alg β ↔
      0 < β ∧ ∀ ε > 0, ∃ M : ℝ, ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
        HasDistinctPackets σ → HasDistinctPackets σhat →
        M ≤ optVal cap [] σ → 0 < optVal cap [] σ →
        1 / β - ε ≤ scheduleVal (alg.run σ σhat) / optVal cap [] σ := by
  rfl

/-- Characterization of `IsBoundedAsymptoticallyRobustLimsup`. -/
theorem isBoundedAsymptoticallyRobustLimsup_iff {cap : ℕ} {alg : LearningAugmentedAlg cap}
    {V β : ℝ} :
    IsBoundedAsymptoticallyRobustLimsup cap alg V β ↔
      ∀ ε > 0, ∃ M > 0, ∀ σ σhat, IsFlushed cap σ → BoundedValues V σ →
        M ≤ scheduleVal (alg.run σ σhat) →
        optVal cap [] σ / scheduleVal (alg.run σ σhat) ≤ β + ε := by
  rfl

/-- Characterization of `IsBoundedAsymptoticallyRobustLiminf`. -/
theorem isBoundedAsymptoticallyRobustLiminf_iff {cap : ℕ} {alg : LearningAugmentedAlg cap}
    {V β : ℝ} :
    IsBoundedAsymptoticallyRobustLiminf cap alg V β ↔
      0 < β ∧ ∀ ε > 0, ∃ M : ℝ, ∀ σ σhat, IsFlushed cap σ → BoundedValues V σ →
        M ≤ optVal cap [] σ → 0 < optVal cap [] σ →
        1 / β - ε ≤ scheduleVal (alg.run σ σhat) / optVal cap [] σ := by
  rfl

/-- Characterization of `IsSmooth`. -/
theorem isSmooth_iff {cap : ℕ} {opt : OptOracle cap} {alg : LearningAugmentedAlg cap}
    {α β : ℝ} :
    IsSmooth cap opt alg α β ↔
      ∃ f : ℝ → ℝ, Monotone f ∧ f 0 = α ∧ (∀ η, 0 ≤ η → f η ≤ β) ∧
        ∀ σ σhat, IsFlushed cap σ → IsFlushed cap σhat →
          HasDistinctPackets σ → HasDistinctPackets σhat →
          0 < scheduleVal (alg.run σ σhat) →
          optVal cap [] σ / scheduleVal (alg.run σ σhat) ≤ f (predictionError opt σ σhat) := by
  rfl

end Papers.arxiv_2604_26349

end
