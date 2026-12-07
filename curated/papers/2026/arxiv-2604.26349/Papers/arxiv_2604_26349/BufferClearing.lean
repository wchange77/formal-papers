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

public import Papers.arxiv_2604_26349.Defs

import Mathlib.Tactic.Linarith

/-!
# Analysis of the Buffer-Clearing Strategy (Proposition 1 and Lemma 1)

Formalizes Section 3.2 (`lem:OPT comparison`, `main.tex:1173-1203`) and Section 4.2
(`prop:empty > buffer`, `main.tex:1327-1354`, and the proof of Lemma 1, `main.tex:1356-1399`) of
`arXiv:2604.26349`, together with prefix/suffix schedule decomposition bounds used in the
robustness analysis.

## Main results

- `Papers.arxiv_2604_26349.opt_empty_ge_future_from_buffer` (`prop:empty > buffer`):
  any schedule starting from an arbitrary initial buffer `B` transmits at most `v(OPT(∅, σ))` in
  packets arriving from the future input `σ`.
- `Papers.arxiv_2604_26349.opt_comparison_lemma` (`lem:OPT comparison`):
  `v(OPT(∅, σ)) - v(B) ≤ v(OPT(B, σ)) ≤ v(OPT(∅, σ)) + v(B)` (with the sharp lower bound
  `v(OPT(∅, σ)) ≤ v(OPT(B, σ))`).
- `Papers.arxiv_2604_26349.onlineAlg_prefix_flush_val_le`: flushing an online algorithm after
  prefix `σ.take t` adds at most the value of the packets residing in its buffer at step `t`.
-/

public section

namespace Papers.arxiv_2604_26349

/-! ### Tagged Decomposition into Initial-Buffer vs. Future-Input Transmissions -/

/-- A tagged preemptive FIFO schedule starting from `(oldBuf, newBuf)` on `σ`, explicitly
recording at each step the split `post = oldPost ++ newPost` between surviving packets originally
from the initial buffer and packets arriving in `σ`. -/
def ValidTaggedSchedule (cap : ℕ) :
    List Packet → List Packet → ArrivalSeq → List (List Packet × List Packet) → Prop
  | _, _, [], [] => True
  | oldBuf, newBuf, arr :: σs, (oldPost, newPost) :: rest =>
      List.Sublist oldPost oldBuf ∧
      List.Sublist newPost (newBuf ++ arr) ∧
      (oldPost ++ newPost).length ≤ cap ∧
      match oldPost with
      | [] => ValidTaggedSchedule cap [] (transmit newPost).2 σs rest
      | _ :: oldRest => ValidTaggedSchedule cap oldRest newPost σs rest
  | _, _, _, _ => False

/-- Underlying untagged schedule obtained by concatenating `oldPost ++ newPost` at each step. -/
def untagSchedule : List (List Packet × List Packet) → List (List Packet)
  | [] => []
  | (oldPost, newPost) :: rest => (oldPost ++ newPost) :: untagSchedule rest

/-- Value transmitted strictly from packets originally residing in the initial buffer `B`. -/
def initialBufferTxVal : List (List Packet × List Packet) → ℝ
  | [] => 0
  | (oldPost, _) :: rest =>
      match oldPost with
      | [] => initialBufferTxVal rest
      | o :: _ => (o.val : ℝ) + initialBufferTxVal rest

/-- Value transmitted strictly from packets arriving in the future input `σ`. -/
def futureInputTxVal : List (List Packet × List Packet) → ℝ
  | [] => 0
  | (oldPost, newPost) :: rest =>
      match oldPost with
      | [] => optionVal (transmit newPost).1 + futureInputTxVal rest
      | _ :: _ => futureInputTxVal rest

/-- Every valid schedule starting from `oldBuf ++ newBuf` admits a faithful tagged decomposition
tracking initial-buffer vs. future-input packets. -/
theorem exists_tagged_decomposition {cap : ℕ} {oldBuf newBuf : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hv : ValidSchedule cap (oldBuf ++ newBuf) σ posts) :
    ∃ tposts : List (List Packet × List Packet),
      ValidTaggedSchedule cap oldBuf newBuf σ tposts ∧ untagSchedule tposts = posts := by
  induction σ generalizing oldBuf newBuf posts with
  | nil =>
      cases posts with
      | nil => exact ⟨[], trivial, rfl⟩
      | cons _ _ => simp at hv
  | cons arr σs ih =>
      cases posts with
      | nil => simp at hv
      | cons post posts =>
          rw [validSchedule_cons_iff] at hv
          have hsub : List.Sublist post (oldBuf ++ (newBuf ++ arr)) := by
            simpa [List.append_assoc] using hv.1
          rcases sublist_append_split hsub with ⟨oldPost, newPost, rfl, hold, hnew⟩
          cases oldPost with
          | nil =>
              have hnext : ValidSchedule cap ([] ++ (transmit newPost).2) σs posts := by
                simpa using hv.2.2
              rcases ih hnext with ⟨trest, htv, huntag⟩
              refine ⟨([], newPost) :: trest, ?_, ?_⟩
              · exact ⟨hold, hnew, hv.2.1, htv⟩
              · simp [untagSchedule, huntag]
          | cons o oldRest =>
              have hnext : ValidSchedule cap (oldRest ++ newPost) σs posts := by
                simpa using hv.2.2
              rcases ih hnext with ⟨trest, htv, huntag⟩
              refine ⟨(o :: oldRest, newPost) :: trest, ?_, ?_⟩
              · exact ⟨hold, hnew, hv.2.1, htv⟩
              · simp [untagSchedule, huntag]

/-- Total value of any tagged schedule splits additively into initial-buffer transmissions and
future-input transmissions (`main.tex:1369`). -/
theorem scheduleVal_untag_eq_add (tposts : List (List Packet × List Packet)) :
    scheduleVal (untagSchedule tposts) =
      initialBufferTxVal tposts + futureInputTxVal tposts := by
  induction tposts with
  | nil => simp [untagSchedule, initialBufferTxVal, futureInputTxVal]
  | cons pair rest ih =>
      rcases pair with ⟨oldPost, newPost⟩
      cases oldPost with
      | nil =>
          simp only [untagSchedule, List.nil_append, scheduleVal_cons,
            initialBufferTxVal, futureInputTxVal]
          linarith [ih]
      | cons o oldRest =>
          simp only [untagSchedule, List.cons_append, scheduleVal_cons,
            transmit_cons, optionVal_some, initialBufferTxVal, futureInputTxVal]
          linarith [ih]

/-- Transmissions originating from the initial buffer `oldBuf` have total value at most
`bufVal oldBuf` (`main.tex:1371`). -/
theorem initialBufferTxVal_le {cap : ℕ} {oldBuf newBuf : List Packet} {σ : ArrivalSeq}
    {tposts : List (List Packet × List Packet)}
    (htv : ValidTaggedSchedule cap oldBuf newBuf σ tposts) :
    initialBufferTxVal tposts ≤ bufVal oldBuf := by
  induction σ generalizing oldBuf newBuf tposts with
  | nil =>
      cases tposts with
      | nil =>
          simp only [initialBufferTxVal]
          exact bufVal_nonneg oldBuf
      | cons _ _ => simp [ValidTaggedSchedule] at htv
  | cons arr σs ih =>
      cases tposts with
      | nil => simp [ValidTaggedSchedule] at htv
      | cons pair rest =>
          rcases pair with ⟨oldPost, newPost⟩
          rcases htv with ⟨hold, _, _, hrest⟩
          cases oldPost with
          | nil =>
              have hle := ih hrest
              simp only [initialBufferTxVal, bufVal_nil] at hle ⊢
              linarith [bufVal_nonneg oldBuf]
          | cons o oldRest =>
              have hle := ih hrest
              have hsub : bufVal (o :: oldRest) ≤ bufVal oldBuf := bufVal_le_of_sublist hold
              simp only [initialBufferTxVal, bufVal_cons] at hsub ⊢
              linarith

private theorem futureInputTxVal_suffix_sim {cap : ℕ} {oldBuf U R : List Packet} {σ : ArrivalSeq}
    {tposts : List (List Packet × List Packet)}
    (htv : ValidTaggedSchedule cap oldBuf (U ++ R) σ tposts) :
    ∃ posts' : List (List Packet),
      ValidSchedule cap R σ posts' ∧
      futureInputTxVal tposts ≤ bufVal U + scheduleVal posts' := by
  induction σ generalizing oldBuf U R tposts with
  | nil =>
      cases tposts with
      | nil =>
          refine ⟨[], validSchedule_nil cap R, ?_⟩
          simp only [futureInputTxVal, scheduleVal_nil, add_zero]
          exact bufVal_nonneg U
      | cons _ _ => simp [ValidTaggedSchedule] at htv
  | cons arr σs ih =>
      cases tposts with
      | nil => simp [ValidTaggedSchedule] at htv
      | cons pair rest =>
          rcases pair with ⟨oldPost, newPost⟩
          rcases htv with ⟨_, hnew, hlen, hrest⟩
          have hnew' : List.Sublist newPost (U ++ (R ++ arr)) := by
            simpa [List.append_assoc] using hnew
          rcases sublist_append_split hnew' with ⟨U', R', rfl, hU', hR'⟩
          have hR'_len : R'.length ≤ cap := by
            simp only [List.length_append] at hlen
            omega
          have hU'_val : bufVal U' ≤ bufVal U := bufVal_le_of_sublist hU'
          cases oldPost with
          | nil =>
              cases U' with
              | nil =>
                  have hnext : ValidTaggedSchedule cap [] ([] ++ (transmit R').2) σs rest := by
                    simpa using hrest
                  rcases ih hnext with ⟨posts', hv', hbound⟩
                  refine ⟨R' :: posts', (validSchedule_cons_iff _ _ _ _ _ _).mpr
                    ⟨hR', hR'_len, hv'⟩, ?_⟩
                  simp only [futureInputTxVal, List.nil_append, scheduleVal_cons]
                  simp only [bufVal_nil, zero_add] at hbound
                  linarith [bufVal_nonneg U]
              | cons u Urest =>
                  cases R' with
                  | nil =>
                      have hnext : ValidTaggedSchedule cap [] (Urest ++ []) σs rest := by
                        simpa using hrest
                      rcases ih hnext with ⟨posts', hv', hbound⟩
                      refine ⟨[] :: posts', (validSchedule_cons_iff _ _ _ _ _ _).mpr
                        ⟨hR', hR'_len, by simpa using hv'⟩, ?_⟩
                      simp only [futureInputTxVal, List.cons_append, transmit_cons, optionVal_some,
                        scheduleVal_cons, transmit_nil, optionVal_none, zero_add]
                      simp only [bufVal_cons] at hU'_val
                      linarith
                  | cons r Rrest =>
                      have hnext :
                          ValidTaggedSchedule cap [] ((Urest ++ [r]) ++ Rrest) σs rest := by
                        simpa [List.append_assoc] using hrest
                      rcases ih hnext with ⟨posts', hv', hbound⟩
                      refine ⟨(r :: Rrest) :: posts', (validSchedule_cons_iff _ _ _ _ _ _).mpr
                        ⟨hR', hR'_len, by simpa using hv'⟩, ?_⟩
                      simp only [futureInputTxVal, List.cons_append, transmit_cons, optionVal_some,
                        scheduleVal_cons]
                      simp only [bufVal_append, bufVal_cons, bufVal_nil, add_zero] at hbound
                      simp only [bufVal_cons] at hU'_val
                      linarith
          | cons o oldRest =>
              cases R' with
              | nil =>
                  have hnext : ValidTaggedSchedule cap oldRest (U' ++ []) σs rest := by
                    simpa using hrest
                  rcases ih hnext with ⟨posts', hv', hbound⟩
                  refine ⟨[] :: posts', (validSchedule_cons_iff _ _ _ _ _ _).mpr
                    ⟨hR', hR'_len, by simpa using hv'⟩, ?_⟩
                  simp only [futureInputTxVal, scheduleVal_cons, transmit_nil, optionVal_none,
                    zero_add]
                  linarith
              | cons r Rrest =>
                  have hnext : ValidTaggedSchedule cap oldRest ((U' ++ [r]) ++ Rrest) σs rest := by
                    simpa [List.append_assoc] using hrest
                  rcases ih hnext with ⟨posts', hv', hbound⟩
                  refine ⟨(r :: Rrest) :: posts', (validSchedule_cons_iff _ _ _ _ _ _).mpr
                    ⟨hR', hR'_len, by simpa using hv'⟩, ?_⟩
                  simp only [futureInputTxVal, scheduleVal_cons, transmit_cons, optionVal_some]
                  simp only [bufVal_append, bufVal_cons, bufVal_nil, add_zero] at hbound
                  linarith

/-! ### Proposition 1 (`prop:empty > buffer`) and Lemma 1 (`lem:OPT comparison`) -/

/-- **Proposition 1 (`prop:empty > buffer`, `main.tex:1327-1354`)**:
For any valid tagged schedule starting from initial buffer `B` on arrival sequence `σ`, the total
value of transmitted packets arriving strictly from the future input `σ` is at most
`v(OPT(∅, σ))`. -/
theorem opt_empty_ge_future_from_buffer {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {tposts : List (List Packet × List Packet)}
    (htv : ValidTaggedSchedule cap B [] σ tposts) :
    futureInputTxVal tposts ≤ optVal cap [] σ := by
  have htv' : ValidTaggedSchedule cap B ([] ++ []) σ tposts := htv
  rcases futureInputTxVal_suffix_sim htv' with ⟨posts', hv', hbound⟩
  have hopt : scheduleVal posts' ≤ optVal cap [] σ := scheduleVal_le_optVal hv'
  simp only [bufVal_nil, zero_add] at hbound
  linarith

/-- Right-hand inequality of Lemma 1 (`main.tex:1357-1373`):
`v(OPT(B, σ)) ≤ v(OPT(∅, σ)) + v(B)`. -/
theorem optVal_le_optVal_empty_add (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) :
    optVal cap B σ ≤ optVal cap [] σ + bufVal B := by
  have hv : ValidSchedule cap (B ++ []) σ (optSchedule cap B σ) := by
    simpa using optSchedule_valid cap B σ
  rcases exists_tagged_decomposition hv with ⟨tposts, htv, huntag⟩
  have hsplit : optVal cap B σ = initialBufferTxVal tposts + futureInputTxVal tposts := by
    rw [optVal_eq_scheduleVal, ← huntag, scheduleVal_untag_eq_add]
  have hold : initialBufferTxVal tposts ≤ bufVal B := initialBufferTxVal_le htv
  have hfut : futureInputTxVal tposts ≤ optVal cap [] σ := opt_empty_ge_future_from_buffer htv
  linarith

/-- Sharp left-hand inequality of Lemma 1 (`main.tex:1382-1397`):
starting from `B` can always immediately discard all packets of `B` at step 1 and execute
`OPT(∅, σ)`, so `v(OPT(∅, σ)) ≤ v(OPT(B, σ))`. -/
theorem optVal_empty_le_optVal (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) :
    optVal cap [] σ ≤ optVal cap B σ := by
  cases σ with
  | nil => simp
  | cons arr σs =>
      have hv := optSchedule_valid cap [] (arr :: σs)
      cases h : optSchedule cap [] (arr :: σs) with
      | nil =>
          rw [h] at hv
          simp at hv
      | cons post posts =>
          rw [h, validSchedule_cons_iff] at hv
          have hvB : ValidSchedule cap B (arr :: σs) (post :: posts) := by
            rw [validSchedule_cons_iff]
            have hsub : List.Sublist post (B ++ arr) := by
              have h1 : List.Sublist post arr := by simpa using hv.1
              exact h1.trans (List.sublist_append_right B arr)
            exact ⟨hsub, hv.2.1, hv.2.2⟩
          have hle := scheduleVal_le_optVal hvB
          rw [optVal_eq_scheduleVal, h]
          exact hle

/-- **Lemma 1 (OPT Comparison Lemma, `lem:OPT comparison`, `main.tex:1173-1203`, proof
`main.tex:1356-1399`)**:
For any initial buffer `B` and empty buffer `B' = ∅`, with `ε = v(B)`:
`v(OPT(∅, σ)) - v(B) ≤ v(OPT(B, σ)) ≤ v(OPT(∅, σ)) + v(B)`. -/
theorem opt_comparison_lemma (cap : ℕ) (B : List Packet) (σ : ArrivalSeq) :
    optVal cap [] σ - bufVal B ≤ optVal cap B σ ∧
      optVal cap B σ ≤ optVal cap [] σ + bufVal B := by
  refine ⟨?_, optVal_le_optVal_empty_add cap B σ⟩
  linarith [optVal_empty_le_optVal cap B σ, bufVal_nonneg B]

/-! ### Prefix, Suffix, and Flushing Bounds for Robustness Analysis -/

/-- Bellman suffix optimality: for any valid schedule `posts` starting from `[]` on `σ`, its
transmitted value from step `t` onward is bounded by `v(OPT(B_t, σ_{≥ t}))`. -/
theorem suffixVal_le_optVal {cap : ℕ} {σ : ArrivalSeq} {posts : List (List Packet)}
    (hv : ValidSchedule cap [] σ posts) (t : ℕ) :
    suffixVal posts t ≤ optVal cap (scheduleBufAfter [] (posts.take t)) (σ.drop t) := by
  rw [suffixVal_eq]
  exact scheduleVal_le_optVal (hv.drop t)

private theorem scheduleVal_replicate_nil (k : ℕ) :
    scheduleVal (List.replicate k []) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, scheduleVal_cons]
      simp [ih]

/-- Prefix value of any valid schedule is bounded by the optimal value on the flushed prefix
`σ.take t ++ replicate cap []`. -/
theorem prefixVal_le_optVal_flushed {cap : ℕ} {σ : ArrivalSeq} {posts : List (List Packet)}
    (hv : ValidSchedule cap [] σ posts) (t : ℕ) :
    prefixVal posts t ≤ optVal cap [] (σ.take t ++ List.replicate cap []) := by
  have h1 : ValidSchedule cap [] (σ.take t) (posts.take t) := hv.take t
  have h2 : ValidSchedule cap (scheduleBufAfter [] (posts.take t)) (List.replicate cap [])
      (List.replicate cap []) := by
    simpa using ValidSchedule.replicate_nil cap (scheduleBufAfter [] (posts.take t))
      (List.replicate cap [])
  have hcomb : ValidSchedule cap [] (σ.take t ++ List.replicate cap [])
      (posts.take t ++ List.replicate cap []) := h1.append h2
  have hle := scheduleVal_le_optVal hcomb
  rw [prefixVal_eq]
  rw [scheduleVal_append, scheduleVal_replicate_nil, add_zero] at hle
  exact hle

/-- Starting from the empty buffer on purely empty arrival steps yields optimal value `0`. -/
theorem optVal_empty_arrivals_eq_zero (cap k : ℕ) :
    optVal cap [] (List.replicate k []) = 0 := by
  have hv := optSchedule_valid cap [] (List.replicate k [])
  have hsub := hv.transmitted_sublist_initial_append
  have hflat : (List.replicate k ([] : List Packet)).flatten = [] := by
    induction k with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ]
  rw [hflat, List.nil_append] at hsub
  have heq : scheduleTransmitted (optSchedule cap [] (List.replicate k [])) ++
      scheduleBufAfter [] (optSchedule cap [] (List.replicate k [])) = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsub.length_le)
  have htx : scheduleTransmitted (optSchedule cap [] (List.replicate k [])) = [] :=
    (List.append_eq_nil_iff.mp heq).1
  rw [optVal_eq_scheduleVal, scheduleVal_eq_bufVal_transmitted, htx, bufVal_nil]

/-- Any valid schedule running from buffer `B` on `k` empty steps transmits total value at most
`bufVal B`. -/
theorem scheduleVal_empty_arrivals_le {cap k : ℕ} {B : List Packet}
    {posts : List (List Packet)} (hv : ValidSchedule cap B (List.replicate k []) posts) :
    scheduleVal posts ≤ bufVal B := by
  have hsub := hv.transmitted_sublist_initial_append
  have hflat : (List.replicate k ([] : List Packet)).flatten = [] := by
    induction k with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ]
  rw [hflat, List.append_nil] at hsub
  have htx : List.Sublist (scheduleTransmitted posts) B :=
    (List.sublist_append_left _ _).trans hsub
  rw [scheduleVal_eq_bufVal_transmitted]
  exact bufVal_le_of_sublist htx

/-- Running an online algorithm `A` on the flushed prefix `σ.take t ++ replicate cap []` yields
at most its prefix value on `σ` plus the value of packets resident in `A`'s buffer at step `t`. -/
theorem onlineAlg_prefix_flush_val_le {cap : ℕ} (A : OnlineAlg cap) (σ : ArrivalSeq) (t : ℕ) :
    scheduleVal (A.run (σ.take t ++ List.replicate cap [])) ≤
      prefixVal (A.run σ) t + bufVal (scheduleBufAfter [] ((A.run σ).take t)) := by
  have hsplit := A.runAux_append A.initMem [] (σ.take t) (List.replicate cap [])
  have hfull := A.runAux_append A.initMem [] (σ.take t) (σ.drop t)
  rw [List.take_append_drop] at hfull
  have hlen_pre : (A.runFrom A.initMem [] (σ.take t)).length = (σ.take t).length :=
    (A.runFrom_valid A.initMem [] (Nat.zero_le cap) (σ.take t)).length_eq
  set r₁ := A.runAux A.initMem [] (σ.take t)
  have hr₁_eq : r₁.2.2 = A.runFrom A.initMem [] (σ.take t) :=
    (A.runFrom_eq_runAux A.initMem [] (σ.take t)).symm
  have htake : (A.run σ).take t = A.runFrom A.initMem [] (σ.take t) := by
    have hrun : A.run σ =
        r₁.2.2 ++ (A.runAux r₁.1 r₁.2.1 (σ.drop t)).2.2 := by
      rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_eq_runAux, hfull]
    rw [hrun]
    by_cases ht : t ≤ σ.length
    · have hlen1 : r₁.2.2.length = t := by
        rw [hr₁_eq, hlen_pre, List.length_take, Nat.min_eq_left ht]
      rw [List.take_left' hlen1, hr₁_eq]
    · have hdrop : σ.drop t = [] := List.drop_eq_nil_of_le (by omega)
      have htake_eq : σ.take t = σ := List.take_of_length_le (by omega)
      simp only [hdrop, OnlineAlg.runAux_nil, List.append_nil]
      rw [List.take_of_length_le, hr₁_eq]
      rw [hr₁_eq, hlen_pre, htake_eq]
      omega
  have hflush_run : A.run (σ.take t ++ List.replicate cap []) =
      r₁.2.2 ++ A.runFrom r₁.1 r₁.2.1 (List.replicate cap []) := by
    rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_eq_runAux, hsplit,
      OnlineAlg.runFrom_eq_runAux]
  have hbuf_eq : r₁.2.1 = scheduleBufAfter [] ((A.run σ).take t) := by
    rw [htake]
    exact A.runAux_bufAfter A.initMem [] (σ.take t)
  have hbuf_len : r₁.2.1.length ≤ cap := by
    rw [hbuf_eq]
    exact ((A.run_valid σ).take t).bufAfter_length_le (Nat.zero_le cap)
  have hval_tail : scheduleVal (A.runFrom r₁.1 r₁.2.1 (List.replicate cap [])) ≤ bufVal r₁.2.1 :=
    scheduleVal_empty_arrivals_le (A.runFrom_valid r₁.1 r₁.2.1 hbuf_len (List.replicate cap []))
  rw [hflush_run, scheduleVal_append, prefixVal_eq, ← hbuf_eq, htake, ← hr₁_eq]
  linarith

/-- Every packet remaining in the buffer of a valid schedule on a `BoundedValues V` sequence has
value at most `V`, so the total buffer value is at most `cap * V`. -/
theorem bufVal_scheduleBufAfter_le_cap_mul {cap : ℕ} {V : ℝ} (hV : 0 ≤ V) {σ : ArrivalSeq}
    (hb : BoundedValues V σ) {posts : List (List Packet)} (hv : ValidSchedule cap [] σ posts) :
    bufVal (scheduleBufAfter [] posts) ≤ (cap : ℝ) * V := by
  have hsub := hv.transmitted_sublist_initial_append
  simp only [List.nil_append] at hsub
  have hbuf_sub : List.Sublist (scheduleBufAfter [] posts) σ.flatten :=
    (List.sublist_append_right _ _).trans hsub
  have hmem : ∀ p ∈ scheduleBufAfter [] posts, (p.val : ℝ) ≤ V := by
    intro p hp
    have hflat : p ∈ σ.flatten := hbuf_sub.subset hp
    rcases List.mem_flatten.mp hflat with ⟨arr, harr, hp_arr⟩
    exact (boundedValues_iff.mp hb) arr harr p hp_arr
  have hlen : (scheduleBufAfter [] posts).length ≤ cap :=
    hv.bufAfter_length_le (Nat.zero_le cap)
  have h1 : bufVal (scheduleBufAfter [] posts) ≤
      ((scheduleBufAfter [] posts).length : ℝ) * V := bufVal_le_length_mul hmem
  have h2 : ((scheduleBufAfter [] posts).length : ℝ) * V ≤ (cap : ℝ) * V := by
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hV
  linarith

end Papers.arxiv_2604_26349

end
