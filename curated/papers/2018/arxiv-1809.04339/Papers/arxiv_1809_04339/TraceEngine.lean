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

public import Papers.arxiv_1809_04339.Defs
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Trace-Order Linearization Engine and Timestamp Stability

This internal support module provides the trace-indexed linearization-point engine and the
timestamp-stability lemma used to prove linearizability of `robinHoodSystem` in
`Papers.arxiv_1809_04339.Linearizability`.

## Main definitions

* `Papers.arxiv_1809_04339.LinCall`: record pairing a linearized `OpCall` with its trace
  invocation, linearization, and optional response step indices.
* `Papers.arxiv_1809_04339.orderedCalls`: linearizes a list of `LinCall`s in strictly increasing
  `linStep` order over `List.range N`.
* `Papers.arxiv_1809_04339.EvalSet`: sequential set-machine evaluation relation matching
  `setStep`.
* `Papers.arxiv_1809_04339.extStates`, `Papers.arxiv_1809_04339.extActor`: single-step trace
  extension helpers.

## Main results

* `Papers.arxiv_1809_04339.evalSet_orderedCalls`: step-wise legality of `orderedCalls`.
* `Papers.arxiv_1809_04339.filter_orderedCalls_proc`: process-subhistory preservation for
  `orderedCalls`.
* `Papers.arxiv_1809_04339.orderedCalls_opIdAt_of_mem`,
  `Papers.arxiv_1809_04339.orderedCalls_length_lt_of_linStep_lt`: real-time precedence order
  preservation for `orderedCalls`.
* `Papers.arxiv_1809_04339.table_eq_of_ts_eq`: **Timestamp Stability Lemma** — matching shard
  timestamps across `[t₁, t₂]` guarantee bucket invariance across the entire interval.
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Trace-Order Linearization Engine -/

/-- A completed or linearized-returning operation recorded along a finite execution trace. -/
structure LinCall (P K : Type u) where
  /-- The linearized operation call `(proc, (), op, res)`. -/
  call : OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)
  /-- Zero-based call index among all operations of `call.proc`. -/
  callIdx : ℕ
  /-- Trace step index at which `call.proc` invoked `call.op`. -/
  invStep : ℕ
  /-- Unique trace step index at which this call linearizes. -/
  linStep : ℕ
  /-- Trace step index at which `call.proc` emitted `.resp`, or `none` if still in `.returning`. -/
  respStep : Option ℕ

/-- Order all linearized calls in `L` by their unique linearization step index in `[0, N)`. -/
def orderedCalls {P K : Type u} (L : List (LinCall P K)) (N : ℕ) :
    List (OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)) :=
  (List.range N).filterMap fun t => (L.find? fun c => decide (c.linStep = t)).map LinCall.call

private theorem find?_eq_some_of_mem_inj {P K : Type u} {L : List (LinCall P K)}
    (hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    {c : LinCall P K} (hmem : c ∈ L) :
    L.find? (fun x => decide (x.linStep = c.linStep)) = some c := by
  induction L with
  | nil => nomatch hmem
  | cons a rest ih =>
    simp only [List.find?]
    by_cases heq : a.linStep = c.linStep
    · simp only [heq, decide_true]
      congr 1
      exact hinj a List.mem_cons_self c hmem heq
    · simp only [heq, decide_false]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact absurd rfl heq
      · exact ih (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y
          (List.mem_cons_of_mem _ hy)) hrest

private theorem find?_eq_none_of_forall_ne {P K : Type u} {L : List (LinCall P K)} {t : ℕ}
    (hne : ∀ c ∈ L, c.linStep ≠ t) :
    L.find? (fun x => decide (x.linStep = t)) = none := by
  rw [List.find?_eq_none]
  intro c hc
  simp [hne c hc]

/-- `orderedCalls` over an empty trace prefix is empty. -/
@[simp]
theorem orderedCalls_zero {P K : Type u} (L : List (LinCall P K)) :
    orderedCalls L 0 = [] := by
  rfl

/-- Appending the unique call linearizing at `c.linStep` extends `orderedCalls` by `[c.call]`. -/
theorem orderedCalls_succ_of_mem {P K : Type u} {L : List (LinCall P K)}
    (hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    {c : LinCall P K} (hmem : c ∈ L) :
    orderedCalls L (c.linStep + 1) = orderedCalls L c.linStep ++ [c.call] := by
  simp only [orderedCalls, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, find?_eq_some_of_mem_inj hinj hmem, Option.map_some]

/-- Advancing past a trace index with no linearizing call leaves `orderedCalls` unchanged. -/
theorem orderedCalls_succ_of_none {P K : Type u} {L : List (LinCall P K)} {t : ℕ}
    (hne : ∀ c ∈ L, c.linStep ≠ t) :
    orderedCalls L (t + 1) = orderedCalls L t := by
  simp only [orderedCalls, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, find?_eq_none_of_forall_ne hne, Option.map_none, List.append_nil]

/-- Evaluate a sequential call list against `setStep` from initial set `s₀` to final set `sOut`. -/
@[expose]
def EvalSet {P K : Type u} [DecidableEq K] :
    Finset K → List (OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)) →
      Finset K → Prop
  | s, [], sOut => s = sOut
  | s, c :: rest, sOut =>
    c.res = (setStep s c.op).2 ∧ EvalSet (setStep s c.op).1 rest sOut

/-- Appending a matching call preserves `EvalSet`. -/
theorem evalSet_snoc {P K : Type u} [DecidableEq K] {s₀ s₁ s₂ : Finset K}
    {cs : List (OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp))}
    (c : OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp))
    (heval : EvalSet s₀ cs s₁) (hstep : setStep s₁ c.op = (s₂, c.res)) :
    EvalSet s₀ (cs ++ [c]) s₂ := by
  induction cs generalizing s₀ with
  | nil => exact heval ▸ ⟨by rw [hstep], congrArg Prod.fst hstep⟩
  | cons a rest ih => exact ⟨heval.1, ih heval.2⟩

/-- Any call list satisfying `EvalSet` expands to an allowed `SeqSpec.evalMachine` history. -/
theorem evalSet_mem_allowed {P K : Type u} [DecidableEq K] {s₀ s₁ : Finset K}
    {cs : List (OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp))}
    (heval : EvalSet s₀ cs s₁) :
    SeqSpec.evalMachine () setStep s₀ (cs.flatMap OpCall.toEvents) := by
  induction cs generalizing s₀ with
  | nil => trivial
  | cons c rest ih =>
    rcases c with ⟨p, ⟨⟩, op, res⟩
    exact ⟨rfl, rfl, rfl, heval.1.symm, ih heval.2⟩

/-- `orderedCalls L k` legally transforms `abs 0` into `abs k` under `setStep`. -/
theorem evalSet_orderedCalls {P K : Type u} [DecidableEq K]
    (L : List (LinCall P K)) (abs : ℕ → Finset K)
    (hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    (hstep : ∀ c ∈ L, setStep (abs c.linStep) c.call.op = (abs (c.linStep + 1), c.call.res))
    (hmut : ∀ t, abs (t + 1) ≠ abs t → ∃ c ∈ L, c.linStep = t) :
    ∀ k, EvalSet (abs 0) (orderedCalls L k) (abs k)
  | 0 => rfl
  | k + 1 => by
    by_cases hex : ∃ c ∈ L, c.linStep = k
    · obtain ⟨c, hc, hlin⟩ := hex
      have ih := evalSet_orderedCalls L abs hinj hstep hmut k
      rw [← hlin] at ih ⊢
      rw [orderedCalls_succ_of_mem hinj hc]
      exact evalSet_snoc c.call ih (hstep c hc)
    · have hne : ∀ c ∈ L, c.linStep ≠ k := fun c hc h => hex ⟨c, hc, h⟩
      have heq : abs (k + 1) = abs k := by
        by_contra hneq
        exact hex (hmut k hneq)
      rw [orderedCalls_succ_of_none hne, heq]
      exact evalSet_orderedCalls L abs hinj hstep hmut k

/-- Filter of `orderedCalls L k` to process `p` equals the calls of `p` in `L` with `linStep < k`,
provided `L`'s `p`-calls are strictly increasing in `linStep`. -/
theorem filter_orderedCalls_proc {P K : Type u} [DecidableEq P]
    (L : List (LinCall P K)) (p : P)
    (hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    (hmono : (L.filter fun c => decide (c.call.proc = p)).Pairwise
      (fun c₁ c₂ => c₁.linStep < c₂.linStep)) :
    ∀ k, (orderedCalls L k).filter (fun c => decide (c.proc = p)) =
      ((L.filter fun c => decide (c.call.proc = p) && decide (c.linStep < k)).map
        LinCall.call) := by
  have hfilt_snoc : ∀ (M : List (LinCall P K)) (k : ℕ),
      M.Pairwise (fun c₁ c₂ => c₁.linStep < c₂.linStep) →
      (M.filter fun c => decide (c.linStep < k + 1)) =
        (M.filter fun c => decide (c.linStep < k)) ++
        (M.filter fun c => decide (c.linStep = k)) := by
    intro M k hpw
    induction M with
    | nil => rfl
    | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
      by_cases hlt : a.linStep < k
      · have hlt1 : a.linStep < k + 1 := by omega
        have hne : a.linStep ≠ k := by omega
        simp only [List.filter_cons, hlt1, hlt, hne, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true, List.cons_append]
        exact congrArg (a :: ·) (ih hrest)
      · by_cases heq : a.linStep = k
        · have hrest_gt :
              ∀ x ∈ rest, ¬ x.linStep < k ∧ ¬ x.linStep < k + 1 ∧ x.linStep ≠ k := by
            intro x hx
            have hax := ha x hx
            omega
          have hf1 : rest.filter (fun c => decide (c.linStep < k + 1)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by simp [(hrest_gt x hx).2.1]
          have hf2 : rest.filter (fun c => decide (c.linStep < k)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by simp [(hrest_gt x hx).1]
          have hf3 : rest.filter (fun c => decide (c.linStep = k)) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by simp [(hrest_gt x hx).2.2]
          simp only [List.filter_cons, heq, Nat.lt_succ_self, lt_irrefl, decide_true, decide_false,
            ↓reduceIte, Bool.false_eq_true, hf1, hf2, hf3, List.nil_append]
        · have hnot1 : ¬ a.linStep < k + 1 := by omega
          simp only [List.filter_cons, hnot1, hlt, heq, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          exact ih hrest
  have hfilt_eq : ∀ (M : List (LinCall P K)) (k : ℕ),
      M.Pairwise (fun c₁ c₂ => c₁.linStep < c₂.linStep) →
      ∀ c ∈ M, c.linStep = k → M.filter (fun x => decide (x.linStep = k)) = [c] := by
    intro M k hpw c hc hck
    induction M with
    | nil => nomatch hc
    | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hc with rfl | hmem
      · have hf : rest.filter (fun x => decide (x.linStep = k)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by have := ha x hx; simp; omega
        simp only [List.filter_cons, hck, decide_true, ↓reduceIte, hf]
      · have hne : a.linStep ≠ k := by have := ha c hmem; omega
        simp only [List.filter_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest hmem
  intro k
  induction k with
  | zero =>
    have hnil : (L.filter fun c => decide (c.call.proc = p) && decide (c.linStep < 0)) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by simp
    rw [orderedCalls_zero, List.filter_nil, hnil, List.map_nil]
  | succ k ih =>
    have hsplit : (L.filter fun c => decide (c.call.proc = p) && decide (c.linStep < k + 1)) =
        ((L.filter fun c => decide (c.call.proc = p)).filter fun c => decide (c.linStep < k)) ++
        ((L.filter fun c => decide (c.call.proc = p)).filter fun c => decide (c.linStep = k)) := by
      rw [← hfilt_snoc _ k hmono, List.filter_filter]
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
    have hlhs_ih : (L.filter fun c => decide (c.call.proc = p) && decide (c.linStep < k)) =
        ((L.filter fun c => decide (c.call.proc = p)).filter fun c => decide (c.linStep < k)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
    by_cases hex : ∃ c ∈ L, c.linStep = k
    · obtain ⟨c, hc, hlin⟩ := hex
      rw [← hlin, orderedCalls_succ_of_mem hinj hc, List.filter_append, hlin, ih, hlhs_ih, hsplit,
        List.map_append]
      congr 1
      by_cases hp : c.call.proc = p
      · have hc_p : c ∈ L.filter (fun x => decide (x.call.proc = p)) :=
          List.mem_filter.mpr ⟨hc, decide_eq_true hp⟩
        rw [hfilt_eq _ k hmono c hc_p hlin]
        simp only [List.filter_cons, hp, decide_true, ↓reduceIte, List.filter_nil, List.map_cons,
          List.map_nil]
      · have hnil : (L.filter fun x => decide (x.call.proc = p)).filter
            (fun x => decide (x.linStep = k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxk
          have hxm := List.mem_filter.mp hx
          have heq := hinj x hxm.1 c hc ((of_decide_eq_true hxk).trans hlin.symm)
          subst heq
          exact hp (of_decide_eq_true hxm.2)
        rw [hnil]
        simp only [List.filter_cons, hp, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.map_nil]
    · have hne : ∀ c ∈ L, c.linStep ≠ k := fun c hc h => hex ⟨c, hc, h⟩
      have hnil : (L.filter fun x => decide (x.call.proc = p)).filter
          (fun x => decide (x.linStep = k)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          simp [hne x (List.mem_filter.mp hx).1]
      rw [orderedCalls_succ_of_none hne, ih, hlhs_ih, hsplit, hnil, List.append_nil]

/-- Position index of a call `c ∈ L` in `orderedCalls L N`, equal to
`(orderedCalls L c.linStep).length`. -/
theorem orderedCalls_opIdAt_of_mem {P K : Type u} [DecidableEq P]
    {L : List (LinCall P K)} {N : ℕ}
    (hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    (hmono : ∀ p, (L.filter fun c => decide (c.call.proc = p)).Pairwise
      (fun c₁ c₂ => c₁.linStep < c₂.linStep))
    (hidx : ∀ p, ((L.filter fun c => decide (c.call.proc = p)).map LinCall.callIdx) =
      List.range (L.filter fun c => decide (c.call.proc = p)).length)
    {c : LinCall P K} (hc : c ∈ L) (hlt : c.linStep < N) :
    ∃ (j : ℕ) (hj : j < (orderedCalls L N).length),
      j = (orderedCalls L c.linStep).length ∧
      opIdAt (orderedCalls L N) j hj = ⟨c.call.proc, c.callIdx⟩ := by
  have hprefix : ∀ m ≤ N, orderedCalls L m <+: orderedCalls L N := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨((List.range (m + d)).drop m).filterMap fun t =>
      (L.find? fun x => decide (x.linStep = t)).map LinCall.call, ?_⟩
    simp only [orderedCalls]
    rw [← List.filterMap_append]
    congr 1
    have htake : (List.range (m + d)).take m = List.range m := by
      rw [List.take_range]; simp
    conv_rhs => rw [← List.take_append_drop m (List.range (m + d)), htake]
  have hpre1 : orderedCalls L (c.linStep + 1) <+: orderedCalls L N := hprefix (c.linStep + 1) hlt
  rw [orderedCalls_succ_of_mem hinj hc] at hpre1
  obtain ⟨tail, htail⟩ := hpre1
  set j := (orderedCalls L c.linStep).length
  have hj : j < (orderedCalls L N).length := by
    rw [← htail, List.length_append, List.length_append, List.length_singleton]
    omega
  refine ⟨j, hj, rfl, ?_⟩
  have hget : (orderedCalls L N)[j] = c.call := by
    have hget? : (orderedCalls L N)[j]? = some c.call := by
      rw [← htail, List.append_assoc, List.getElem?_append_right (le_refl j)]
      simp [j]
    rw [List.getElem?_eq_getElem hj] at hget?
    exact Option.some.inj hget?
  have htake_j : (orderedCalls L N).take j = orderedCalls L c.linStep := by
    rw [← htail, List.append_assoc, List.take_left]
  have hcnt : countProcCalls c.call.proc ((orderedCalls L N).take j) = c.callIdx := by
    rw [htake_j]
    unfold countProcCalls
    rw [filter_orderedCalls_proc L c.call.proc hinj (hmono c.call.proc) c.linStep, List.length_map]
    set Lp := L.filter fun x => decide (x.call.proc = c.call.proc)
    have hc_p : c ∈ Lp := List.mem_filter.mpr ⟨hc, decide_eq_true rfl⟩
    have hfl : (L.filter fun x => decide (x.call.proc = c.call.proc) &&
        decide (x.linStep < c.linStep)) = Lp.filter (fun x => decide (x.linStep < c.linStep)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
    rw [hfl]
    have haux : ∀ (M : List (LinCall P K)) (off : ℕ),
        M.Pairwise (fun c₁ c₂ => c₁.linStep < c₂.linStep) →
        M.map LinCall.callIdx = (List.range M.length).map (· + off) →
        ∀ x ∈ M, (M.filter fun y => decide (y.linStep < x.linStep)).length + off = x.callIdx := by
      intro M
      induction M with
      | nil => intro _ _ _ _ hm; nomatch hm
      | cons a rest ih =>
        intro off hpw hmap x hx
        obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
          Nat.zero_add, List.cons.injEq] at hmap
        have hmap_rest :
            rest.map LinCall.callIdx = (List.range rest.length).map (· + (off + 1)) := by
          rw [hmap.2]
          exact List.map_congr_left fun k _ => by dsimp only [Function.comp_apply]; omega
        rcases List.mem_cons.mp hx with rfl | hmem
        · have hnil : rest.filter (fun y => decide (y.linStep < x.linStep)) = [] :=
            List.filter_eq_nil_iff.mpr fun y hy => by have := ha y hy; simp; omega
          simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
            hnil, List.length_nil, Nat.zero_add, hmap.1]
        · have hlt_ax : a.linStep < x.linStep := ha x hmem
          simp only [List.filter_cons, hlt_ax, decide_true, ↓reduceIte, List.length_cons]
          have hih := ih (off + 1) hrest hmap_rest x hmem
          omega
    have h0 := haux Lp 0 (hmono c.call.proc) (by simpa using hidx c.call.proc) c hc_p
    omega
  ext
  · simp [opIdAt, hget]
  · simp [opIdAt, hget, hcnt]

/-- Strictly earlier `linStep` implies strictly earlier position in `orderedCalls`. -/
theorem orderedCalls_length_lt_of_linStep_lt {P K : Type u}
    {L : List (LinCall P K)}
    (hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    {c₀ c₁ : LinCall P K} (hc₀ : c₀ ∈ L) (hlt : c₀.linStep < c₁.linStep) :
    (orderedCalls L c₀.linStep).length < (orderedCalls L c₁.linStep).length := by
  have hmono : ∀ a b, a ≤ b → (orderedCalls L a).length ≤ (orderedCalls L b).length := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      by_cases hex : ∃ c ∈ L, c.linStep = m
      · obtain ⟨c, hc, hlin⟩ := hex
        rw [← hlin] at ih ⊢
        rw [orderedCalls_succ_of_mem hinj hc, List.length_append, List.length_singleton]
        omega
      · rw [orderedCalls_succ_of_none (fun c hc h => hex ⟨c, hc, h⟩)]
        exact ih
  have hstep :
      (orderedCalls L (c₀.linStep + 1)).length = (orderedCalls L c₀.linStep).length + 1 := by
    rw [orderedCalls_succ_of_mem hinj hc₀, List.length_append, List.length_singleton]
  have hle := hmono (c₀.linStep + 1) c₁.linStep hlt
  omega

/-! ### Timestamp Stability and Trace Position Helpers -/

/-- **Timestamp Stability Lemma**: if shard `shard i` has the same timestamp at `t₁` and `t₂`,
then bucket `i` remained unchanged throughout `[t₁, t₂]`. -/
theorem table_eq_of_ts_eq {P K S : Type u} {n : ℕ} {shard : Fin n → S}
    {N : ℕ} {states : ℕ → RobinHoodState P K S n}
    (hts_mono : ∀ t < N, ∀ sh : S, (states t).timestamps sh ≤ (states (t + 1)).timestamps sh)
    (htab_ts : ∀ t < N, ∀ i : Fin n, (states (t + 1)).table i ≠ (states t).table i →
      (states t).timestamps (shard i) < (states (t + 1)).timestamps (shard i))
    {t₁ t₂ t : ℕ} (h1 : t₁ ≤ t) (h2 : t ≤ t₂) (hN : t₂ ≤ N) (i : Fin n)
    (hts : (states t₁).timestamps (shard i) = (states t₂).timestamps (shard i)) :
    (states t).table i = (states t₁).table i := by
  have hle : ∀ a b, a ≤ b → b ≤ N →
      (states a).timestamps (shard i) ≤ (states b).timestamps (shard i) := by
    intro a b hab hbN
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (ih (by omega)).trans (hts_mono m (by omega) (shard i))
  induction t, h1 using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hlo := hle t₁ m hm (by omega)
    have hhi := hle (m + 1) t₂ h2 hN
    have hstep_le := hts_mono m (by omega) (shard i)
    have htab_eq : (states (m + 1)).table i = (states m).table i := by
      by_contra hne
      have hlt := htab_ts m (by omega) i hne
      omega
    exact htab_eq.trans (ih (by omega))

/-- Monotonicity of history length across arbitrary trace indices `a ≤ b ≤ N`. -/
theorem hist_len_mono {P K S : Type u} {n : ℕ} {N : ℕ}
    {states : ℕ → RobinHoodState P K S n}
    (hmono : ∀ t < N, (states t).history.length ≤ (states (t + 1)).history.length)
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    (states a).history.length ≤ (states b).history.length := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (hmono m (by omega))

/-- Appending events to `H` preserves existing `invPos` indices. -/
theorem invPos_append_of_eq {P : Type u} {Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] {H : History P Op Resp} {e : OpId P} {pos : ℕ}
    (h : History.invPos H e = some pos) (tail : History P Op Resp) :
    History.invPos (H ++ tail) e = some pos := by
  have hsome : (History.nthProcPos e.proc H (2 * e.idx)).isSome = true := by
    simp only [History.invPos] at h
    rw [h]; rfl
  have hlt := (History.nthProcPos_isSome_iff e.proc H (2 * e.idx)).mp hsome
  simpa only [History.invPos] using (History.nthProcPos_append_left tail hlt).trans h

/-- Appending events to `H` preserves existing `respPos` indices. -/
theorem respPos_append_of_eq {P : Type u} {Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] {H : History P Op Resp} {e : OpId P} {pos : ℕ}
    (h : History.respPos H e = some pos) (tail : History P Op Resp) :
    History.respPos (H ++ tail) e = some pos := by
  have hsome : (History.nthProcPos e.proc H (2 * e.idx + 1)).isSome = true := by
    simp only [History.respPos] at h
    rw [h]; rfl
  have hlt := (History.nthProcPos_isSome_iff e.proc H (2 * e.idx + 1)).mp hsome
  simpa only [History.respPos] using (History.nthProcPos_append_left tail hlt).trans h

/-- Appending a single event of another process leaves `respPos` unchanged. -/
theorem respPos_append_of_ne_proc {P : Type u} {Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] {H : History P Op Resp} {e : OpId P} {ev : Event P Op Resp}
    (hne : ev.proc ≠ e.proc) :
    History.respPos (H ++ [ev]) e = History.respPos H e := by
  simp only [History.respPos]
  by_cases hlt : 2 * e.idx + 1 < (History.procSubhistory H e.proc).length
  · exact History.nthProcPos_append_left [ev] hlt
  · have hge : (History.procSubhistory H e.proc).length ≤ 2 * e.idx + 1 := by omega
    rw [History.nthProcPos_append_right H [ev] hge]
    have hnone1 : History.nthProcPos e.proc H (2 * e.idx + 1) = none := by
      cases hh : History.nthProcPos e.proc H (2 * e.idx + 1) with
      | none => rfl
      | some _ =>
        have := (History.nthProcPos_isSome_iff e.proc H (2 * e.idx + 1)).mp (by rw [hh]; rfl)
        omega
    have hnone2 : History.nthProcPos e.proc [ev]
        (2 * e.idx + 1 - (History.procSubhistory H e.proc).length) = none := by
      cases hh : History.nthProcPos e.proc [ev]
          (2 * e.idx + 1 - (History.procSubhistory H e.proc).length) with
      | none => rfl
      | some _ =>
        have hlt2 := (History.nthProcPos_isSome_iff e.proc [ev] _).mp (by rw [hh]; rfl)
        simp only [History.procSubhistory_cons, hne, ↓reduceIte, History.procSubhistory_nil,
          List.length_nil] at hlt2
        omega
    rw [hnone1, hnone2, Option.map_none]

/-- Appending an event `ev` places it at position `H.length` for its process. -/
theorem nthProcPos_append_singleton_self {P : Type u} {Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] (H : History P Op Resp) (ev : Event P Op Resp) :
    History.nthProcPos ev.proc (H ++ [ev]) (History.procSubhistory H ev.proc).length =
      some H.length := by
  rw [History.nthProcPos_append_right H [ev] le_rfl, Nat.sub_self]
  simp only [History.nthProcPos, List.nthFilterPos, decide_true, ↓reduceIte, Option.map_some,
    Nat.zero_add]

/-- Extend a trace state sequence by one transition at index `N + 1`. -/
@[expose]
def extStates {P K S : Type u} {n : ℕ}
    (states : ℕ → RobinHoodState P K S n) (N : ℕ) (s' : RobinHoodState P K S n) :
    ℕ → RobinHoodState P K S n :=
  fun t => if t ≤ N then states t else s'

/-- Extend a trace actor sequence by recording process `p` at step `N`. -/
@[expose]
def extActor {P : Type u} (actor : ℕ → Option P) (N : ℕ) (p : P) : ℕ → Option P :=
  fun t => if t < N then actor t else some p

theorem extStates_le {P K S : Type u} {n : ℕ}
    (states : ℕ → RobinHoodState P K S n) (N : ℕ) (s' : RobinHoodState P K S n)
    {t : ℕ} (ht : t ≤ N) : extStates states N s' t = states t := by
  simp only [extStates, ht, ↓reduceIte]

theorem extStates_succ {P K S : Type u} {n : ℕ}
    (states : ℕ → RobinHoodState P K S n) (N : ℕ) (s' : RobinHoodState P K S n) :
    extStates states N s' (N + 1) = s' := by
  simp only [extStates, show ¬ N + 1 ≤ N by omega, ↓reduceIte]

theorem extActor_lt {P : Type u} (actor : ℕ → Option P) (N : ℕ) (p : P)
    {t : ℕ} (ht : t < N) : extActor actor N p t = actor t := by
  simp only [extActor, ht, ↓reduceIte]

theorem extActor_self {P : Type u} (actor : ℕ → Option P) (N : ℕ) (p : P) :
    extActor actor N p N = some p := by
  simp only [extActor, lt_irrefl, ↓reduceIte]

end Papers.arxiv_1809_04339
