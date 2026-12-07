module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Dijkstra, Benedikt Ahrens,
   "Verification of a DPLL Transition System in Rocq", arXiv:2607.14999,
   https://arxiv.org/abs/2607.14999. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14999.Transition
import Mathlib.Order.RelClasses

/-!
# Termination of the Classical DPLL Transition System

This module formalizes Section 3.3 (`main.tex:795-936`) of
"Verification of a DPLL Transition System in Rocq" (`arXiv:2607.14999`), proving that the
classical DPLL transition relation is terminating (well-founded in the reverse direction).

## Main definitions

* `Papers.arxiv_2607_14999.PrefixLt`: bounded prefix order `PrefixLt_t` on lists of length at
  most `t` (`main.tex:868-873`).
* `Papers.arxiv_2607_14999.numVars`, `segmentLengths`, `scoreBound`, `score`, `scoreTotalBound`,
  `scoreTotal`: segment-score and total-score termination measures (`main.tex:883-896`).
* `Papers.arxiv_2607_14999.TotalLt`, `FailLt`, `StateLtBound`, `StateLt`: state termination
  order `≪_f = FailLt + (PrefixLt_score, TotalLt_score_total)` (`main.tex:897-920`).

## Main results

* `Papers.arxiv_2607_14999.wf_prefix_lt` (`main.tex:877-880`): `PrefixLt t` is well-founded
  for every `t : ℕ`.
* `Papers.arxiv_2607_14999.wf_state_lt` (`main.tex:923-926`): `StateLt f` is well-founded
  for every formula `f`.
* `Papers.arxiv_2607_14999.trans_imp_stateLt`: every transition from a well-formed state
  `m ∥ f` decreases strictly in `StateLt f`.
* `Papers.arxiv_2607_14999.wf_trans` (`theorem:wf_trans`, `main.tex:931-935`): the classical
  DPLL transition relation `Trans` is terminating (`WellFounded (fun s' s ↦ Trans s s')`) on all
  states.
* `Papers.arxiv_2607_14999.example_scores`: verification of the score table (`main.tex:898-909`).
-/

public section

namespace Papers.arxiv_2607_14999

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

/-! ### Bounded prefix order `PrefixLt` (`main.tex:868-880`) -/

/-- Bounded prefix order `PrefixLt_t` on lists of natural numbers of length at most `t`
(`main.tex:868-873`): `xs` is smaller than `ys` iff they have length at most `t`, agree on a
common prefix, and at the first index where they differ `xs` has a smaller entry than `ys`. -/
inductive PrefixLt : ℕ → List ℕ → List ℕ → Prop
  /-- Lists differ at the head, with `a < b` and tails of length at most `t`. -/
  | lt {t a b : ℕ} {xs ys : List ℕ} (hab : a < b) (hxs : xs.length ≤ t) (hys : ys.length ≤ t) :
      PrefixLt (t + 1) (a :: xs) (b :: ys)
  /-- Lists share the same head `a` and their tails satisfy `PrefixLt t`. -/
  | eq {t a : ℕ} {xs ys : List ℕ} (h : PrefixLt t xs ys) :
      PrefixLt (t + 1) (a :: xs) (a :: ys)

/-- Explicit characterization of `PrefixLt t xs ys` via a shared prefix and first differing
position (`main.tex:870-873`). -/
theorem prefixLt_iff (t : ℕ) (xs ys : List ℕ) :
    PrefixLt t xs ys ↔
      xs.length ≤ t ∧ ys.length ≤ t ∧
        ∃ (p : List ℕ) (a b : ℕ) (xs' ys' : List ℕ),
          xs = p ++ a :: xs' ∧ ys = p ++ b :: ys' ∧ a < b := by
  constructor
  · intro h
    induction h with
    | @lt t a b xs ys hab hxs hys =>
      exact ⟨Nat.succ_le_succ hxs, Nat.succ_le_succ hys, [], a, b, xs, ys, rfl, rfl, hab⟩
    | @eq t a xs ys _ ih =>
      obtain ⟨hxs, hys, p, x, y, xs', ys', rfl, rfl, hxy⟩ := ih
      exact ⟨Nat.succ_le_succ hxs, Nat.succ_le_succ hys, a :: p, x, y, xs', ys', rfl, rfl, hxy⟩
  · rintro ⟨hxs, hys, p, a, b, xs', ys', rfl, rfl, hab⟩
    induction p generalizing t with
    | nil =>
      cases t with
      | zero => simp at hxs
      | succ t' =>
        simp only [List.nil_append, List.length_cons] at hxs hys ⊢
        exact PrefixLt.lt hab (Nat.le_of_succ_le_succ hxs) (Nat.le_of_succ_le_succ hys)
    | cons x p ih =>
      cases t with
      | zero => simp at hxs
      | succ t' =>
        simp only [List.cons_append, List.length_cons] at hxs hys ⊢
        exact PrefixLt.eq (ih t' (Nat.le_of_succ_le_succ hxs) (Nat.le_of_succ_le_succ hys))

/-- **Lemma `wf_prefix_lt`** (`main.tex:877-880`): for every `t : ℕ`, `PrefixLt t` is
well-founded. -/
theorem wf_prefix_lt (t : ℕ) : WellFounded (PrefixLt t) := by
  induction t with
  | zero =>
    refine ⟨fun xs ↦ Acc.intro xs fun ys h ↦ ?_⟩
    cases h
  | succ t ih =>
    have hcons : ∀ a : ℕ, ∀ xs : List ℕ, Acc (PrefixLt (t + 1)) (a :: xs) := by
      intro a
      refine Nat.strongRecOn a fun a iha xs ↦ ?_
      refine ih.induction (C := fun xs ↦ Acc (PrefixLt (t + 1)) (a :: xs)) xs fun xs ihxs ↦ ?_
      refine Acc.intro (a :: xs) fun ys hlt ↦ ?_
      cases hlt with
      | lt hab _ _ => exact iha _ hab _
      | eq htail => exact ihxs _ htail
    refine ⟨fun xs ↦ ?_⟩
    cases xs with
    | nil =>
      refine Acc.intro [] fun ys h ↦ ?_
      cases h
    | cons a xs => exact hcons a xs

/-! ### Segment scores and total score (`main.tex:883-896`) -/

/-- Number of distinct atoms occurring in a CNF formula `f`. -/
@[expose] def numVars (f : CNF) : ℕ := f.vars.dedup.length

/-- Lengths of decision-free segments of `m` in newest-first order:
for `m = m₀ l₁ᵈ m₁ ⋯ lₙᵈ mₙ`, returns `[|mₙ|, ..., |m₁|, |m₀|]`. -/
@[expose] def revSegmentLengths : PA → List ℕ
  | [] => [0]
  | e :: rest =>
    if e.decision then
      0 :: revSegmentLengths rest
    else
      match revSegmentLengths rest with
      | [] => [1]
      | k :: ks => (k + 1) :: ks

/-- Lengths of decision-free segments of `m` in oldest-first order:
`[|m₀|, |m₁|, ..., |mₙ|]` for `m = m₀ l₁ᵈ m₁ ⋯ lₙᵈ mₙ`. -/
@[expose] def segmentLengths (m : PA) : List ℕ :=
  (revSegmentLengths m).reverse

/-- Score list with bound `t`: `[t - |m₀|, t - |m₁|, ..., t - |mₙ|]` padded with `t` and
truncated to length `t`. For well-formed `m` with `t = numVars f`, any `(t + 1)`-th entry (when
all `t` literals are decisions) would be `t - 0 = t`, so length `t` matches `main.tex:883-909`. -/
@[expose] def scoreBound (t : ℕ) (m : PA) : List ℕ :=
  ((segmentLengths m).map (t - ·) ++ List.replicate t t).take t

/-- The `score` measure of a partial assignment `m` in a formula `f` (`main.tex:883-891`). -/
@[expose] def score (f : CNF) (m : PA) : List ℕ :=
  scoreBound (numVars f) m

/-- Total-score measure with bound `t`: `t - |m|`. -/
@[expose] def scoreTotalBound (t : ℕ) (m : PA) : ℕ :=
  t - m.length

/-- The `score_total` measure of a partial assignment `m` in a formula `f` (`main.tex:893-896`). -/
@[expose] def scoreTotal (f : CNF) (m : PA) : ℕ :=
  scoreTotalBound (numVars f) m

/-- Standard strict order on natural numbers (`TotalLt`, `main.tex:897`). -/
abbrev TotalLt : ℕ → ℕ → Prop := (· < ·)

/-- `FailLt s₁ s₂` holds iff `s₁ = fail` and `s₂` is a non-fail state (`main.tex:910-911`). -/
def FailLt : State → State → Prop
  | .fail, .state _ _ => True
  | _, _ => False

/-- Lexicographic score order `(PrefixLt_score, TotalLt_score_total)` with bound `t`. -/
def ScoreLtBound (t : ℕ) : State → State → Prop
  | .state m₁ _, .state m₂ _ =>
      Prod.Lex (PrefixLt t) TotalLt
        (scoreBound t m₁, scoreTotalBound t m₁)
        (scoreBound t m₂, scoreTotalBound t m₂)
  | _, _ => False

/-- State order `≪` parameterized by a bound `t : ℕ`: `FailLt + (PrefixLt_t, TotalLt)`. -/
def StateLtBound (t : ℕ) (s₁ s₂ : State) : Prop :=
  FailLt s₁ s₂ ∨ ScoreLtBound t s₁ s₂

/-- State order `≪_f` (`StateLt`, `main.tex:912-920`) for a formula `f`. -/
def StateLt (f : CNF) : State → State → Prop :=
  StateLtBound (numVars f)

/-- `StateLtBound t` is well-founded for every `t : ℕ`. -/
theorem wf_state_lt_bound (t : ℕ) : WellFounded (StateLtBound t) := by
  have hfail : Acc (StateLtBound t) .fail := by
    refine Acc.intro State.fail fun s' h ↦ ?_
    rcases h with h1 | h2
    · cases s' <;> cases h1
    · cases s' <;> cases h2
  have hlex : WellFounded (Prod.Lex (PrefixLt t) TotalLt) :=
    WellFounded.prod_lex (wf_prefix_lt t) Nat.lt_wfRel.wf
  have hstate : ∀ p : List ℕ × ℕ, ∀ m f,
      (scoreBound t m, scoreTotalBound t m) = p → Acc (StateLtBound t) (.state m f) := by
    intro p
    refine hlex.induction
      (C := fun p ↦ ∀ m f, (scoreBound t m, scoreTotalBound t m) = p →
        Acc (StateLtBound t) (.state m f))
      p fun p ih m f hp ↦ ?_
    refine Acc.intro (State.state m f) fun s' hlt ↦ ?_
    rcases hlt with h1 | h2
    · cases s' with
      | fail => exact hfail
      | state _ _ => exact False.elim h1
    · cases s' with
      | fail => exact False.elim h2
      | state m' f' =>
        rw [ScoreLtBound, hp] at h2
        exact ih _ h2 m' f' rfl
  refine ⟨fun s ↦ ?_⟩
  cases s with
  | fail => exact hfail
  | state m f => exact hstate _ m f rfl

/-- **Lemma `wf_state_lt`** (`main.tex:923-926`): for every formula `f`, the relation `≪_f`
(`StateLt f`) is well-founded. -/
theorem wf_state_lt (f : CNF) : WellFounded (StateLt f) :=
  wf_state_lt_bound (numVars f)

/-! ### Segment-length lemmas -/

private theorem revSegmentLengths_ne_nil (m : PA) :
    ∃ k ks, revSegmentLengths m = k :: ks := by
  induction m with
  | nil => exact ⟨0, [], rfl⟩
  | cons e rest ih =>
    obtain ⟨k, ks, hrest⟩ := ih
    simp only [revSegmentLengths]
    cases e.decision
    · simp only [Bool.false_eq_true, ite_false, hrest]
      exact ⟨k + 1, ks, rfl⟩
    · simp only [ite_true]
      exact ⟨0, revSegmentLengths rest, rfl⟩

private theorem revSegmentLengths_addDec (m : PA) (l : Lit) :
    revSegmentLengths (addDec m l) = 0 :: revSegmentLengths m := rfl

private theorem segmentLengths_addDec (m : PA) (l : Lit) :
    segmentLengths (addDec m l) = segmentLengths m ++ [0] := by
  simp [segmentLengths, revSegmentLengths_addDec]

private theorem revSegmentLengths_addProp (m : PA) (l : Lit) {k : ℕ} {ks : List ℕ}
    (h : revSegmentLengths m = k :: ks) :
    revSegmentLengths (addProp m l) = (k + 1) :: ks := by
  rw [addProp_eq_cons]
  simp [revSegmentLengths, h]

private theorem revSegmentLengths_append_of_noDecisions {n r : PA} (hn : NoDecisions n)
    {k : ℕ} {ks : List ℕ} (hr : revSegmentLengths r = k :: ks) :
    revSegmentLengths (n ++ r) = (n.length + k) :: ks := by
  induction n with
  | nil => simpa using hr
  | cons e rest ih =>
    obtain ⟨hd, hrest⟩ := noDecisions_cons_iff.1 hn
    simp only [List.cons_append, revSegmentLengths, hd, Bool.false_eq_true, ite_false,
      ih hrest, List.length_cons]
    congr 1
    omega

private theorem revSegmentLengths_sum_and_length (m : PA) :
    (revSegmentLengths m).sum + (revSegmentLengths m).length = m.length + 1 := by
  induction m with
  | nil => simp [revSegmentLengths]
  | cons e rest ih =>
    obtain ⟨k, ks, hrest⟩ := revSegmentLengths_ne_nil rest
    simp only [revSegmentLengths]
    cases hd : e.decision
    · simp only [Bool.false_eq_true, ite_false, hrest, List.sum_cons, List.length_cons] at ih ⊢
      omega
    · simp only [ite_true, List.sum_cons, List.length_cons]
      omega

private theorem scoreBound_length (t : ℕ) (m : PA) : (scoreBound t m).length = t := by
  simp only [scoreBound, List.length_take, List.length_append, List.length_map,
    List.length_replicate]
  omega

private theorem scoreBound_eq_of_prefix_replace {t a b : ℕ} {p tail₁ tail₂ : List ℕ}
    (hp : p.length < t) (hab : a < b) :
    PrefixLt t
      ((p ++ a :: tail₁ ++ List.replicate t t).take t)
      ((p ++ b :: tail₂ ++ List.replicate t t).take t) := by
  rw [prefixLt_iff]
  have hl₁ : ((p ++ a :: tail₁ ++ List.replicate t t).take t).length ≤ t := List.length_take_le _ _
  have hl₂ : ((p ++ b :: tail₂ ++ List.replicate t t).take t).length ≤ t := List.length_take_le _ _
  obtain ⟨d, hd⟩ : ∃ d, t - p.length = d + 1 := ⟨t - p.length - 1, by omega⟩
  refine ⟨hl₁, hl₂, p, a, b,
    (tail₁ ++ List.replicate t t).take d,
    (tail₂ ++ List.replicate t t).take d, ?_, ?_, hab⟩
  · rw [List.append_assoc, List.cons_append, List.take_append,
      List.take_of_length_le (Nat.le_of_lt hp), hd, List.take_succ_cons]
  · rw [List.append_assoc, List.cons_append, List.take_append,
      List.take_of_length_le (Nat.le_of_lt hp), hd, List.take_succ_cons]

private theorem scoreBound_addDec_eq {t : ℕ} {m : PA} (hlen : m.length < t) (l : Lit) :
    scoreBound t (addDec m l) = scoreBound t m := by
  simp only [scoreBound, segmentLengths_addDec, List.map_append, List.map_cons, List.map_nil,
    Nat.sub_zero, List.append_assoc, List.cons_append, List.nil_append]
  have hseg : (segmentLengths m).length ≤ t := by
    have hsum := revSegmentLengths_sum_and_length m
    simp only [segmentLengths, List.length_reverse]
    omega
  rw [List.take_append, List.take_append]
  have hlen_map : ((segmentLengths m).map (t - ·)).length = (segmentLengths m).length :=
    List.length_map _
  rw [hlen_map]
  congr 1
  have hd : t - (segmentLengths m).length ≤ t := Nat.sub_le t _
  have h1 : (t :: List.replicate t t).take (t - (segmentLengths m).length) =
      List.replicate (t - (segmentLengths m).length) t := by
    rw [← List.replicate_succ, List.take_replicate, Nat.min_eq_left (Nat.le_succ_of_le hd)]
  have h2 : (List.replicate t t).take (t - (segmentLengths m).length) =
      List.replicate (t - (segmentLengths m).length) t := by
    rw [List.take_replicate, Nat.min_eq_left hd]
  rw [h1, h2]

private theorem prefixLt_scoreBound_addProp {t : ℕ} {m : PA} (hlen : m.length < t) (l : Lit) :
    PrefixLt t (scoreBound t (addProp m l)) (scoreBound t m) := by
  obtain ⟨k, ks, hrev⟩ := revSegmentLengths_ne_nil m
  have hsum := revSegmentLengths_sum_and_length m
  rw [hrev, List.sum_cons, List.length_cons] at hsum
  have hk_lt : k < t := by omega
  have hks_lt : ks.length < t := by omega
  have hseg_m : segmentLengths m = ks.reverse ++ [k] := by
    simp [segmentLengths, hrev]
  have hseg_p : segmentLengths (addProp m l) = ks.reverse ++ [k + 1] := by
    simp [segmentLengths, revSegmentLengths_addProp m l hrev]
  simp only [scoreBound, hseg_p, hseg_m, List.map_append, List.map_cons, List.map_nil]
  refine scoreBound_eq_of_prefix_replace (p := ks.reverse.map (t - ·)) ?_ ?_
  · simp [hks_lt]
  · omega

private theorem prefixLt_scoreBound_backtrack {t : ℕ} {m n : PA} {l : Lit}
    (hnodec : NoDecisions n) (hlen : (extendPA (addDec m l) n).length ≤ t) :
    PrefixLt t (scoreBound t (addProp m (neg l))) (scoreBound t (extendPA (addDec m l) n)) := by
  obtain ⟨k, ks, hrev⟩ := revSegmentLengths_ne_nil m
  have hsum := revSegmentLengths_sum_and_length m
  rw [hrev, List.sum_cons, List.length_cons] at hsum
  have hm_lt : m.length < t := by
    rw [length_extendPA, length_addDec] at hlen
    omega
  have hk_lt : k < t := by omega
  have hks_lt : ks.length < t := by omega
  have hrev_ext : revSegmentLengths (extendPA (addDec m l) n) = n.length :: k :: ks := by
    have hdec : revSegmentLengths (addDec m l) = 0 :: k :: ks := by
      rw [revSegmentLengths_addDec, hrev]
    rw [extendPA_eq_append]
    simpa using revSegmentLengths_append_of_noDecisions hnodec hdec
  have hseg_ext : segmentLengths (extendPA (addDec m l) n) = ks.reverse ++ [k, n.length] := by
    simp [segmentLengths, hrev_ext]
  have hseg_bt : segmentLengths (addProp m (neg l)) = ks.reverse ++ [k + 1] := by
    simp [segmentLengths, revSegmentLengths_addProp m (neg l) hrev]
  simp only [scoreBound, hseg_bt, hseg_ext, List.map_append, List.map_cons, List.map_nil]
  refine scoreBound_eq_of_prefix_replace (p := ks.reverse.map (t - ·)) ?_ ?_
  · simp [hks_lt]
  · omega

/-! ### Atom counting and excess bound for general states -/

/-- Number of distinct atoms of `f` currently assigned in `m`. -/
def assignedVarsCount (f : CNF) (m : PA) : ℕ :=
  f.vars.dedup.countP fun v ↦ decide (v ∈ Trail.vars m)

/-- Number of entries of `m` beyond the distinct atoms of `f` (zero whenever `WellFormed m f`). -/
def excessCount (f : CNF) (m : PA) : ℕ :=
  m.length - assignedVarsCount f m

private theorem countP_or_eq_of_nodup {α : Type*} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {x : α} {p : α → Bool} (hpx : p x = false) :
    l.countP (fun v ↦ decide (v = x) || p v) =
      l.countP p + if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons, List.mem_cons]
    by_cases hax : a = x
    · subst hax
      have hnot : a ∉ rest := hnd.1
      have hrest : rest.countP (fun v ↦ decide (v = a) || p v) = rest.countP p := by
        refine List.countP_congr fun v hv ↦ ?_
        have hne : v ≠ a := fun heq ↦ hnot (heq ▸ hv)
        simp [hne]
      simp [hpx, hrest]
    · have hne : decide (a = x) = false := decide_eq_false hax
      simp only [hne, Bool.false_or, ih hnd.2]
      by_cases hx : x ∈ rest
      · cases p a <;> simp [hx, Nat.add_comm]
      · cases p a <;> simp [Ne.symm hax, hx]

private theorem assignedVarsCount_le_numVars (f : CNF) (m : PA) :
    assignedVarsCount f m ≤ numVars f :=
  List.countP_le_length

private theorem assignedVarsCount_cons_of_mem {f : CNF} {m : PA} {e : Entry}
    (hmem : e.var ∈ Trail.vars m) :
    assignedVarsCount f (e :: m) = assignedVarsCount f m := by
  refine List.countP_congr fun v _ ↦ ?_
  have hiff : v ∈ Trail.vars (e :: m) ↔ v ∈ Trail.vars m := by
    simp only [Trail.vars, List.map_cons, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact hmem
      · exact h
    · exact Or.inr
  simp only [hiff]

private theorem assignedVarsCount_cons_of_not_mem {f : CNF} {m : PA} {e : Entry}
    (hnot : e.var ∉ Trail.vars m) :
    assignedVarsCount f (e :: m) =
      assignedVarsCount f m + if e.var ∈ f.vars then 1 else 0 := by
  have heq : assignedVarsCount f (e :: m) =
      f.vars.dedup.countP (fun v ↦ decide (v = e.var) || decide (v ∈ Trail.vars m)) := by
    refine List.countP_congr fun v _ ↦ ?_
    simp [Trail.vars]
  rw [heq, countP_or_eq_of_nodup (List.nodup_dedup f.vars) (decide_eq_false hnot)]
  simp [assignedVarsCount, List.mem_dedup]

private theorem assignedVarsCount_le_length (f : CNF) (m : PA) :
    assignedVarsCount f m ≤ m.length := by
  induction m with
  | nil => simp [assignedVarsCount, Trail.vars]
  | cons e rest ih =>
    by_cases hmem : e.var ∈ Trail.vars rest
    · rw [assignedVarsCount_cons_of_mem hmem, List.length_cons]
      omega
    · rw [assignedVarsCount_cons_of_not_mem hmem, List.length_cons]
      split_ifs <;> omega

private theorem assignedVarsCount_lt_numVars {f : CNF} {m : PA} {v : Atom}
    (hv : v ∈ f.vars) (hnot : v ∉ Trail.vars m) :
    assignedVarsCount f m < numVars f := by
  have hmem : v ∈ f.vars.dedup := List.mem_dedup.2 hv
  have hne : assignedVarsCount f m ≠ numVars f := by
    intro heq
    have hall : ∀ x ∈ f.vars.dedup, decide (x ∈ Trail.vars m) = true :=
      List.countP_eq_length.1 heq
    exact hnot (of_decide_eq_true (hall v hmem))
  have hle := assignedVarsCount_le_numVars f m
  omega

private theorem excessCount_le_cons (f : CNF) (e : Entry) (m : PA) :
    excessCount f m ≤ excessCount f (e :: m) := by
  have hle := assignedVarsCount_le_length f m
  simp only [excessCount, List.length_cons]
  by_cases hmem : e.var ∈ Trail.vars m
  · rw [assignedVarsCount_cons_of_mem hmem]
    omega
  · rw [assignedVarsCount_cons_of_not_mem hmem]
    split_ifs <;> omega

private theorem excessCount_cons_of_fresh {f : CNF} {m : PA} {e : Entry}
    (hf : e.var ∈ f.vars) (hnot : e.var ∉ Trail.vars m) :
    excessCount f (e :: m) = excessCount f m := by
  have hle := assignedVarsCount_le_length f m
  simp only [excessCount, List.length_cons, assignedVarsCount_cons_of_not_mem hnot, hf, ite_true]
  omega

private theorem excessCount_le_append_right (f : CNF) (n r : PA) :
    excessCount f r ≤ excessCount f (n ++ r) := by
  induction n with
  | nil => exact Nat.le_refl _
  | cons e rest ih => exact Nat.le_trans ih (excessCount_le_cons f e (rest ++ r))

private theorem excessCount_of_wellFormed {f : CNF} {m : PA} (hwf : WellFormed m f) :
    excessCount f m = 0 := by
  induction m with
  | nil => simp [excessCount, assignedVarsCount, Trail.vars]
  | cons e rest ih =>
    rcases (wellFormed_iff _ f).1 hwf with ⟨hnd, hbd⟩
    rw [noDuplicates_cons_iff] at hnd
    rw [bounded_cons_iff] at hbd
    rw [excessCount_cons_of_fresh hbd.1 hnd.1]
    exact ih ((wellFormed_iff _ f).2 ⟨hnd.2, hbd.2⟩)

private theorem length_eq_excessCount_add_assignedVarsCount (f : CNF) (m : PA) :
    m.length = excessCount f m + assignedVarsCount f m := by
  have hle := assignedVarsCount_le_length f m
  simp only [excessCount]
  omega

/-! ### Transition decrease and Theorem `wf_trans` (`main.tex:927-935`) -/

private theorem trans_step_bound {m : PA} {f : CNF} {s' : State} {L : ℕ}
    (hL : excessCount f m + numVars f ≤ L) (ht : Trans (.state m f) s') :
    StateLtBound L s' (.state m f) ∧
      (∀ m' f', s' = .state m' f' → excessCount f m' + numVars f ≤ L) := by
  have hmlen : m.length ≤ L := by
    have heq := length_eq_excessCount_add_assignedVarsCount f m
    have hle := assignedVarsCount_le_numVars f m
    omega
  cases ht with
  | @unitPropagate _ _ c l hc hl _ hundef =>
    have hv : l.1 ∈ f.vars := CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
    have hnot : l.1 ∉ Trail.vars m := (lEval_eq_U_iff m l).1 hundef
    have hlt : m.length < L := by
      have heq := length_eq_excessCount_add_assignedVarsCount f m
      have hcnt := assignedVarsCount_lt_numVars hv hnot
      omega
    refine ⟨Or.inr (Prod.Lex.left _ _ (prefixLt_scoreBound_addProp hlt l)), ?_⟩
    intro m' f' hs'
    cases hs'
    rw [addProp_eq_cons, excessCount_cons_of_fresh hv hnot]
    exact hL
  | @decide _ _ l hocc hundef =>
    have hnot : l.1 ∉ Trail.vars m := (lEval_eq_U_iff m l).1 hundef
    have hlt : m.length < L := by
      have heq := length_eq_excessCount_add_assignedVarsCount f m
      have hcnt := assignedVarsCount_lt_numVars hocc hnot
      omega
    have hscore_eq : scoreBound L (addDec m l) = scoreBound L m := scoreBound_addDec_eq hlt l
    have htot_lt : scoreTotalBound L (addDec m l) < scoreTotalBound L m := by
      simp only [scoreTotalBound, length_addDec]
      omega
    refine ⟨Or.inr ?_, ?_⟩
    · rw [ScoreLtBound, hscore_eq]
      exact Prod.Lex.right _ htot_lt
    · intro m' f' hs'
      cases hs'
      rw [addDec_eq_cons, excessCount_cons_of_fresh hocc hnot]
      exact hL
  | fail _ _ _ =>
    exact ⟨Or.inl trivial, fun _ _ hs' ↦ nomatch hs'⟩
  | @backtrack m₁ n _ c l _ _ hnodec =>
    refine ⟨Or.inr (Prod.Lex.left _ _ (prefixLt_scoreBound_backtrack hnodec hmlen)), ?_⟩
    intro m' f' hs'
    cases hs'
    have hvars : Trail.vars (addProp m₁ (neg l)) = Trail.vars (addDec m₁ l) := rfl
    have hcnt : assignedVarsCount f (addProp m₁ (neg l)) = assignedVarsCount f (addDec m₁ l) := by
      simp only [assignedVarsCount, hvars]
    have hex_eq : excessCount f (addProp m₁ (neg l)) = excessCount f (addDec m₁ l) := by
      rw [excessCount, excessCount, hcnt, length_addProp, length_addDec]
    have hex_le : excessCount f (addDec m₁ l) ≤ excessCount f (extendPA (addDec m₁ l) n) :=
      excessCount_le_append_right f n (addDec m₁ l)
    omega
  | @pure _ _ l hocc _ hundef =>
    obtain ⟨c, hc, hl⟩ := (occursInFormula_iff l f).1 hocc
    have hv : l.1 ∈ f.vars := CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
    have hnot : l.1 ∉ Trail.vars m := (lEval_eq_U_iff m l).1 hundef
    have hlt : m.length < L := by
      have heq := length_eq_excessCount_add_assignedVarsCount f m
      have hcnt := assignedVarsCount_lt_numVars hv hnot
      omega
    refine ⟨Or.inr (Prod.Lex.left _ _ (prefixLt_scoreBound_addProp hlt l)), ?_⟩
    intro m' f' hs'
    cases hs'
    rw [addProp_eq_cons, excessCount_cons_of_fresh hv hnot]
    exact hL

/-- Every transition from a well-formed state `m ∥ f` strictly decreases with respect to
`StateLt f` (`≪_f`, `main.tex:927-930`). -/
theorem trans_imp_stateLt {m : PA} {f : CNF} {s' : State}
    (hwf : WellFormed m f) (ht : Trans (.state m f) s') :
    StateLt f s' (.state m f) := by
  have hL : excessCount f m + numVars f ≤ numVars f := by
    rw [excessCount_of_wellFormed hwf, Nat.zero_add]
  exact (trans_step_bound hL ht).1

/-- **Theorem `wf_trans`** (`theorem:wf_trans`, `main.tex:931-935`): the classical DPLL transition
relation `⟹` is terminating (`WellFounded (fun s' s ↦ Trans s s')`), i.e., there is no infinite
sequence of transitions from any state. -/
theorem wf_trans : Relation.Terminating Trans := by
  have hfail : Acc (fun s' s ↦ Trans s s') .fail :=
    Acc.intro .fail fun s' h ↦ (trans_fail_false s' h).elim
  have hstate : ∀ (L : ℕ) (f : CNF) (s : State),
      (∀ m f', s = .state m f' → f' = f ∧ excessCount f m + numVars f ≤ L) →
      Acc (fun s' s ↦ Trans s s') s := by
    intro L f s
    refine (wf_state_lt_bound L).induction
      (C := fun s ↦ (∀ m f', s = .state m f' → f' = f ∧ excessCount f m + numVars f ≤ L) →
        Acc (fun s' s ↦ Trans s s') s)
      s fun s ih hinv ↦ ?_
    refine Acc.intro s fun s' hstep ↦ ?_
    cases s with
    | fail => exact (trans_fail_false s' hstep).elim
    | state m f₀ =>
      obtain ⟨rfl, hL⟩ := hinv m f₀ rfl
      obtain ⟨hlt, hnext⟩ := trans_step_bound hL hstep
      refine ih s' hlt fun m' f' hs' ↦ ?_
      have hf' : f' = f₀ := trans_preserves_cnf (hs' ▸ hstep)
      exact ⟨hf', hnext m' f' hs'⟩
  refine ⟨fun s ↦ ?_⟩
  cases s with
  | fail => exact hfail
  | state m f =>
    exact hstate (excessCount f m + numVars f) f (.state m f) fun m' f' h ↦ by
      cases h
      exact ⟨rfl, Nat.le_refl _⟩

/-! ### Score table example (`main.tex:898-909`) -/

/-- Verification of the termination score example (`main.tex:898-909`) for
`f = x₁ ∧ (¬x₁ ∨ x₂) ∧ (¬x₁ ∨ ¬x₂)` (`t = 2`):
* `∅`: `score = [2, 2]`, `score_total = 2`
* `x₁ᵈ`: `score = [2, 2]`, `score_total = 1`
* `x₁ᵈ x₂`: `score = [2, 1]`, `score_total = 0`
* `¬x₁`: `score = [1, 2]`, `score_total = 1` -/
theorem example_scores :
    let f : CNF := [[posLit 1], [negLit 1, posLit 2], [negLit 1, negLit 2]]
    let m₀ : PA := []
    let m₁ : PA := addDec m₀ (posLit 1)
    let m₂ : PA := addProp m₁ (posLit 2)
    let m₃ : PA := addProp [] (negLit 1)
    numVars f = 2 ∧
      score f m₀ = [2, 2] ∧ scoreTotal f m₀ = 2 ∧
      score f m₁ = [2, 2] ∧ scoreTotal f m₁ = 1 ∧
      score f m₂ = [2, 1] ∧ scoreTotal f m₂ = 0 ∧
      score f m₃ = [1, 2] ∧ scoreTotal f m₃ = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2607_14999
