module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2203_11826.HLRA

import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.List.Nodup

/-!
# Register Automaton Mismatch-Detection Branches for PCP Reduction

Constructs and verifies the marker-stream extractors, scanning helpers, and the first four
7-register automaton mismatch branches (`HLRA`) detecting emptiness and duplicate mismatches
between the two halves `u ++ [2] ++ v` of a PCP witness word:

* Marker-stream extractors `extractAfter`, `extractPosPairs`, `extractDomPairs` and cleanliness
  invariants `CleanMarker`, `CleanPos`, `CleanDom`.
* Reusable scanning helpers `otherEdges`, `otherEdges_elim`, `otherEdges_not_mem`,
  `hlra_accepts_sink`, `hlra_accepts_skip_sep`.
* Emptiness and duplicate mismatch branches `topEmptyBotNonemptyBranch`,
  `topNonemptyBotEmptyBranch`, `dupTopBranch`, `dupBotBranch`.
-/

public section

namespace Papers.arxiv_2203_11826

/-! ### Helper for complementary marker edges -/

/-- Emit edges from `p` to `q` with action `act` matching every symbol `d` not in `forbid`
(where `forbid ⊆ {0, 1, 2, 3, 4}`). -/
@[expose] def otherEdges (forbid : List ℕ) (p : ℕ) (act : RegAction) (q : ℕ) :
    List (ℕ × SymGuard × RegAction × ℕ) :=
  ((List.range 5).filterMap fun i =>
    if h : i < 5 ∧ i ∉ forbid then some (p, .eqReg ⟨i, by omega⟩, act, q) else none) ++
  [(p, .nonMarker, act, q)]

/-- Membership characterization for `otherEdges`. -/
lemma mem_otherEdges_iff (forbid : List ℕ) (p q : ℕ) (act : RegAction)
    (e : ℕ × SymGuard × RegAction × ℕ) :
    e ∈ otherEdges forbid p act q ↔
      e.1 = p ∧ e.2.2.1 = act ∧ e.2.2.2 = q ∧
      (e.2.1 = .nonMarker ∨ ∃ (i : ℕ) (hi : i < 5), i ∉ forbid ∧
        e.2.1 = .eqReg ⟨i, by omega⟩) := by
  simp only [otherEdges, List.mem_append, List.mem_filterMap, List.mem_range,
    List.mem_singleton]
  constructor
  · rintro (⟨i, hi, hopt⟩ | rfl)
    · split_ifs at hopt with hcond
      simp only [Option.some.injEq] at hopt
      subst hopt
      exact ⟨rfl, rfl, rfl, Or.inr ⟨i, hi, hcond.2, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · rcases e with ⟨p', g, act', q'⟩
    rintro ⟨rfl, rfl, rfl, rfl | ⟨i, hi, hni, rfl⟩⟩
    · exact Or.inr rfl
    · refine Or.inl ⟨i, hi, ?_⟩
      simp [hi, hni]

/-- Extract source, action, and target equalities from membership in `otherEdges`. -/
lemma otherEdges_elim {forbid : List ℕ} {p p' q q' : ℕ} {g : SymGuard} {act act' : RegAction}
    (h : (p', g, act', q') ∈ otherEdges forbid p act q) :
    p' = p ∧ act' = act ∧ q' = q := by
  have hm := (mem_otherEdges_iff forbid p q act _).mp h
  exact ⟨hm.1, hm.2.1, hm.2.2.1⟩

/-- Existence of a matching guard in `otherEdges` is equivalent to avoiding `forbid`. -/
lemma exists_otherEdges_holds_iff (forbid : List ℕ) (hforbid : ∀ f ∈ forbid, f < 5)
    (p q r₁ r₂ d : ℕ) (act : RegAction) :
    (∃ g, (p, g, act, q) ∈ otherEdges forbid p act q ∧ g.holds r₁ r₂ d) ↔ d ∉ forbid := by
  constructor
  · rintro ⟨g, hmem, hholds⟩
    rcases (mem_otherEdges_iff forbid p q act _).mp hmem with ⟨_, _, _, rfl | ⟨i, hi, hni, rfl⟩⟩
    · intro hmem'
      have h5 : 5 ≤ d := hholds
      have := hforbid d hmem'
      omega
    · have hdi : d = i := by
        simpa [mkAssign7_of_lt5 r₁ r₂ ⟨i, by omega⟩ hi] using hholds
      rwa [hdi]
  · intro hnot
    by_cases h5 : d < 5
    · refine ⟨.eqReg ⟨d, by omega⟩, (mem_otherEdges_iff forbid p q act _).mpr
        ⟨rfl, rfl, rfl, Or.inr ⟨d, h5, hnot, rfl⟩⟩, ?_⟩
      simp [mkAssign7_of_lt5 r₁ r₂ ⟨d, by omega⟩ h5]
    · exact ⟨.nonMarker, (mem_otherEdges_iff forbid p q act _).mpr ⟨rfl, rfl, rfl, Or.inl rfl⟩,
        by simp; omega⟩

/-- Any symbol firing an edge in `otherEdges forbid` is outside `forbid`. -/
lemma otherEdges_not_mem {forbid : List ℕ} (hf : ∀ f ∈ forbid, f < 5)
    {p q r₁ r₂ d : ℕ} {g : SymGuard} {act act' : RegAction} {p' q' : ℕ}
    (h : (p', g, act', q') ∈ otherEdges forbid p act q) (hholds : g.holds r₁ r₂ d) :
    d ∉ forbid := by
  obtain ⟨hp, hact, hq⟩ := otherEdges_elim h
  subst hp; subst hact; subst hq
  exact (exists_otherEdges_holds_iff forbid hf _ _ r₁ r₂ d _).mp ⟨g, h, hholds⟩

/-! ### Marker-stream extractors and cleanliness invariants -/

/-- Extract every element immediately following marker `m` in `u`. -/
@[expose] def extractAfter (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: rest => if x = m then y :: extractAfter m rest else extractAfter m (y :: rest)

/-- `extractAfter` on the empty list. -/
@[simp] theorem extractAfter_nil (m : ℕ) : extractAfter m [] = [] := by rfl

/-- `extractAfter` on a singleton list. -/
@[simp] theorem extractAfter_singleton (m x : ℕ) : extractAfter m [x] = [] := by rfl

/-- `extractAfter` on a list of length at least `2`. -/
@[simp] theorem extractAfter_cons_cons (m x y : ℕ) (rest : List ℕ) :
    extractAfter m (x :: y :: rest) =
      if x = m then y :: extractAfter m rest else extractAfter m (y :: rest) := by rfl

/-- Cleanliness invariant for marker `m` (`m ∈ {3, 4}`): `2` does not appear in `u`, and every
occurrence of `m` is immediately followed by an element `≥ 5`. -/
inductive CleanMarker (m : ℕ) : List ℕ → Prop where
  | nil : CleanMarker m []
  | cons_other {x : ℕ} {u : List ℕ} :
      x ≠ 2 → x ≠ m → CleanMarker m u → CleanMarker m (x :: u)
  | cons_mark {y : ℕ} {u : List ℕ} :
      5 ≤ y → CleanMarker m u → CleanMarker m (m :: y :: u)

/-- Closure of `CleanMarker` under list concatenation. -/
lemma CleanMarker.append {m : ℕ} {u v : List ℕ}
    (hu : CleanMarker m u) (hv : CleanMarker m v) : CleanMarker m (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons_other hx2 hxm _ ih => exact CleanMarker.cons_other hx2 hxm ih
  | cons_mark hy _ ih => exact CleanMarker.cons_mark hy ih

/-- Clean marker streams contain no separator `2`. -/
lemma CleanMarker.not_mem_two {m : ℕ} (hm2 : m ≠ 2) {u : List ℕ} (hu : CleanMarker m u) :
    2 ∉ u := by
  induction hu with
  | nil => simp
  | cons_other hx2 _ _ ih => simp [hx2.symm, ih]
  | cons_mark hy _ ih =>
    intro hm
    rcases List.mem_cons.mp hm with h1 | h2
    · exact hm2 h1.symm
    · rcases List.mem_cons.mp h2 with h3 | h4
      · omega
      · exact ih h4

/-- Skipping a non-marker symbol preserves `extractAfter`. -/
lemma extractAfter_cons_other {m x : ℕ} {u : List ℕ} (hxm : x ≠ m) (hu : CleanMarker m u) :
    extractAfter m (x :: u) = extractAfter m u := by
  cases hu with
  | nil => simp [extractAfter]
  | cons_other _ _ _ => simp [extractAfter, hxm]
  | cons_mark _ _ => simp [extractAfter, hxm]

/-- Additivity of `extractAfter` over clean concatenations. -/
lemma extractAfter_append_of_clean {m : ℕ} {u v : List ℕ} (hu : CleanMarker m u) :
    extractAfter m (u ++ v) = extractAfter m u ++ extractAfter m v := by
  induction hu with
  | nil => rfl
  | @cons_other x u hx2 hxm hcu ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [extractAfter]
      | cons y ys => simp [extractAfter, hxm]
    | cons y ys =>
      simp only [List.cons_append, extractAfter, hxm, ↓reduceIte]
      exact ih
  | @cons_mark y u hy hcu ih =>
    simp only [List.cons_append, extractAfter, ↓reduceIte]
    rw [ih]

/-- Cleanliness invariant for position-bit triples `[4, p, b]` in `u`: `2 ∉ u`, and every `4` is
followed by `p ≥ 5` and `b ∈ {0, 1}`. -/
inductive CleanPos : List ℕ → Prop where
  | nil : CleanPos []
  | cons_other {x : ℕ} {u : List ℕ} :
      x ≠ 2 → x ≠ 4 → CleanPos u → CleanPos (x :: u)
  | cons_pos {p b : ℕ} {u : List ℕ} :
      5 ≤ p → (b = 0 ∨ b = 1) → CleanPos u → CleanPos (4 :: p :: b :: u)

/-- Extract every `(p, b)` pair encoded as `[4, p, enc b]` in `u`. -/
@[expose] def extractPosPairs : List ℕ → List (ℕ × Bool)
  | 4 :: p :: b :: rest => (p, decide (b = 1)) :: extractPosPairs rest
  | _ :: rest => extractPosPairs rest
  | [] => []

/-- `extractPosPairs` on the empty list. -/
@[simp] theorem extractPosPairs_nil : extractPosPairs [] = [] := by rfl

/-- `extractPosPairs` on a `[4, p, b, ...]` triple. -/
@[simp] theorem extractPosPairs_cons_four (p b : ℕ) (rest : List ℕ) :
    extractPosPairs (4 :: p :: b :: rest) = (p, decide (b = 1)) :: extractPosPairs rest := by rfl

/-- Closure of `CleanPos` under list concatenation. -/
lemma CleanPos.append {u v : List ℕ} (hu : CleanPos u) (hv : CleanPos v) : CleanPos (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons_other hx2 hx4 _ ih => exact CleanPos.cons_other hx2 hx4 ih
  | cons_pos hp hb _ ih => exact CleanPos.cons_pos hp hb ih

/-- Clean position streams contain no separator `2`. -/
lemma CleanPos.not_mem_two {u : List ℕ} (hu : CleanPos u) : 2 ∉ u := by
  induction hu with
  | nil => simp
  | cons_other hx2 _ _ ih => simp [hx2.symm, ih]
  | cons_pos hp hb _ ih =>
    intro hm
    rcases List.mem_cons.mp hm with h1 | h2
    · omega
    · rcases List.mem_cons.mp h2 with h3 | h4
      · omega
      · rcases List.mem_cons.mp h4 with h5 | h6
        · omega
        · exact ih h6

/-- Skipping a non-`4` symbol preserves `extractPosPairs`. -/
lemma extractPosPairs_cons_other {x : ℕ} (hx4 : x ≠ 4) (u : List ℕ) :
    extractPosPairs (x :: u) = extractPosPairs u := by
  cases u with
  | nil =>
    match x, hx4 with
    | 4, h => exact False.elim (h rfl)
    | 0, _ | 1, _ | 2, _ | 3, _ | _ + 5, _ => rfl
  | cons a l1 =>
    cases l1 with
    | nil =>
      match x, hx4 with
      | 4, h => exact False.elim (h rfl)
      | 0, _ | 1, _ | 2, _ | 3, _ | _ + 5, _ => rfl
    | cons b l2 =>
      match x, hx4 with
      | 4, h => exact False.elim (h rfl)
      | 0, _ | 1, _ | 2, _ | 3, _ | _ + 5, _ => rfl

/-- Additivity of `extractPosPairs` over clean concatenations. -/
lemma extractPosPairs_append {u v : List ℕ} (hu : CleanPos u) :
    extractPosPairs (u ++ v) = extractPosPairs u ++ extractPosPairs v := by
  induction hu with
  | nil => rfl
  | @cons_other x u _ hx4 _ ih =>
    rw [List.cons_append, extractPosPairs_cons_other hx4, extractPosPairs_cons_other hx4, ih]
  | cons_pos _ _ _ ih =>
    simp only [List.cons_append, extractPosPairs]
    rw [ih]

/-- Cleanliness invariant for domino-index headers `[3, a, 1^r, 0]` (`r < N`) in `u`. -/
inductive CleanDom (N : ℕ) : List ℕ → Prop where
  | nil : CleanDom N []
  | cons_other {x : ℕ} {u : List ℕ} :
      x ≠ 2 → x ≠ 3 → CleanDom N u → CleanDom N (x :: u)
  | cons_dom {a r : ℕ} {u : List ℕ} :
      5 ≤ a → r < N → CleanDom N u → CleanDom N (([3, a] ++ List.replicate r 1 ++ [0]) ++ u)

/-- Extract every `(a, r)` domino header `[3, a, 1^r, 0]` from `u`. -/
@[expose] def extractDomPairs : List ℕ → List (ℕ × ℕ)
  | 3 :: a :: rest => (a, (rest.takeWhile (· == 1)).length) :: extractDomPairs rest
  | _ :: rest => extractDomPairs rest
  | [] => []

/-- `extractDomPairs` on the empty list. -/
@[simp] theorem extractDomPairs_nil : extractDomPairs [] = [] := by rfl

/-- `extractDomPairs` on a `[3, a, ...]` header. -/
@[simp] theorem extractDomPairs_cons_three (a : ℕ) (rest : List ℕ) :
    extractDomPairs (3 :: a :: rest) =
      (a, (rest.takeWhile (· == 1)).length) :: extractDomPairs rest := by rfl

/-- Closure of `CleanDom` under list concatenation. -/
lemma CleanDom.append {N : ℕ} {u v : List ℕ} (hu : CleanDom N u) (hv : CleanDom N v) :
    CleanDom N (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons_other hx2 hx3 _ ih => exact CleanDom.cons_other hx2 hx3 ih
  | cons_dom ha hr _ ih =>
    rw [List.append_assoc]
    exact CleanDom.cons_dom ha hr ih

/-- Clean domino streams contain no separator `2`. -/
lemma CleanDom.not_mem_two {N : ℕ} {u : List ℕ} (hu : CleanDom N u) : 2 ∉ u := by
  induction hu with
  | nil => simp
  | cons_other hx2 _ _ ih => simp [hx2.symm, ih]
  | cons_dom ha _ _ ih =>
    intro hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_replicate,
      or_false] at hm
    rcases hm with (((h1 | h2) | ⟨_, h3⟩) | h4) | h5
    · omega
    · omega
    · omega
    · omega
    · exact ih h5

/-- Skipping a non-`3` symbol preserves `extractDomPairs`. -/
lemma extractDomPairs_cons_other {x : ℕ} (hx3 : x ≠ 3) (u : List ℕ) :
    extractDomPairs (x :: u) = extractDomPairs u := by
  cases u with
  | nil =>
    match x, hx3 with
    | 3, h => exact False.elim (h rfl)
    | 0, _ | 1, _ | 2, _ | _ + 4, _ => rfl
  | cons a l1 =>
    match x, hx3 with
    | 3, h => exact False.elim (h rfl)
    | 0, _ | 1, _ | 2, _ | _ + 4, _ => rfl

/-- Extracting a domino header `[3, a, 1^r, 0]` yields `(a, r)` followed by the tail pairs. -/
lemma extractDomPairs_cons_dom (a r : ℕ) (u : List ℕ) :
    extractDomPairs (([3, a] ++ List.replicate r 1 ++ [0]) ++ u) =
      (a, r) :: extractDomPairs u := by
  have hskip : extractDomPairs (List.replicate r 1 ++ 0 :: u) = extractDomPairs u := by
    induction r with
    | zero => simpa using extractDomPairs_cons_other (by omega : 0 ≠ 3) u
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, extractDomPairs_cons_other (by omega : 1 ≠ 3), ih]
  have htake : (List.replicate r 1 ++ 0 :: u).takeWhile (· == 1) = List.replicate r 1 := by
    induction r with
    | zero => simp
    | succ k ih => simp [List.replicate_succ]
  have hrw : (([3, a] ++ List.replicate r 1 ++ [0]) ++ u) =
      3 :: a :: (List.replicate r 1 ++ 0 :: u) := by
    simp [List.append_assoc]
  rw [hrw]
  simp only [extractDomPairs, htake, List.length_replicate, hskip]

/-- Additivity of `extractDomPairs` over clean concatenations. -/
lemma extractDomPairs_append {N : ℕ} {u v : List ℕ} (hu : CleanDom N u) :
    extractDomPairs (u ++ v) = extractDomPairs u ++ extractDomPairs v := by
  induction hu with
  | nil => rfl
  | @cons_other x u _ hx3 _ ih =>
    rw [List.cons_append, extractDomPairs_cons_other hx3, extractDomPairs_cons_other hx3, ih]
  | @cons_dom a r u _ _ _ ih =>
    rw [List.append_assoc, extractDomPairs_cons_dom, extractDomPairs_cons_dom, ih, List.cons_append]

/-! ### Reusable `HLRA.accepts_nil_iff` scanning lemmas -/

/-- Any accepting self-looping `.any` sink state accepts every suffix. -/
lemma hlra_accepts_sink (H : HLRA) (q : ℕ) (hq : q < H.numStates) (hacc : q ∈ H.acceptStates)
    (hloop : (q, .any, .keep, q) ∈ H.edges) (w : List ℕ) (a b : ℕ) :
    H.Accepts q a b w := by
  induction w generalizing a b with
  | nil => exact ⟨hq, hacc⟩
  | cons d w ih => exact ⟨hq, .any, .keep, q, hloop, trivial, ih _ _⟩

/-- A state whose only outgoing edges are `otherEdges [2] q .keep q` and `(q, .eqReg 2, .keep, q')`
skips any `2`-free prefix `u` and moves to `q'` on `2`. -/
lemma hlra_accepts_skip_sep (H : HLRA) (q q' : ℕ) (hq : q < H.numStates)
    (hsub : ∀ e, e ∈ otherEdges [2] q .keep q → e ∈ H.edges)
    (hsep : (q, .eqReg 2, .keep, q') ∈ H.edges)
    (hout : ∀ g act t, (q, g, act, t) ∈ H.edges →
      (q, g, act, t) ∈ otherEdges [2] q .keep q ∨ (g = .eqReg 2 ∧ act = .keep ∧ t = q'))
    {u v : List ℕ} (hu : 2 ∉ u) (a b : ℕ) :
    H.Accepts q a b (u ++ 2 :: v) ↔ H.Accepts q' a b v := by
  induction u with
  | nil =>
    simp only [List.nil_append]
    constructor
    · rintro ⟨_, g, act, t, hedge, hholds, htail⟩
      rcases hout g act t hedge with hoth | ⟨rfl, rfl, rfl⟩
      · exact False.elim (otherEdges_not_mem (by simp) hoth hholds (by simp))
      · exact htail
    · intro hq'
      exact ⟨hq, .eqReg 2, .keep, q', hsep, rfl, hq'⟩
  | cons x xs ih =>
    have hx2 : x ≠ 2 := fun h => hu (h ▸ List.mem_cons_self)
    have hxs2 : 2 ∉ xs := fun h => hu (List.mem_cons_of_mem _ h)
    rw [List.cons_append]
    constructor
    · rintro ⟨_, g, act, t, hedge, hholds, htail⟩
      rcases hout g act t hedge with hoth | ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, hact, hqt⟩ := otherEdges_elim hoth
        subst hact; subst hqt
        exact (ih hxs2).mp htail
      · exact False.elim (hx2 hholds)
    · intro hq'
      obtain ⟨g, hmem, hholds⟩ :=
        (exists_otherEdges_holds_iff [2] (by simp) q q a b x .keep).mpr (by simpa using hx2)
      exact ⟨hq, g, .keep, q, hsub _ hmem, hholds, (ih hxs2).mpr hq'⟩

/-! ### Branch 1 & 2: Emptiness mismatch branches for marker `m ∈ {3, 4}` -/

/-- Branch accepting `u ++ [2] ++ v` iff `extractAfter m u = [] ∧ extractAfter m v ≠ []`. -/
def topEmptyBotNonemptyBranch (m : Fin 5) : HLRA where
  numStates := 3
  startState := 0
  acceptStates := [2]
  edges :=
    otherEdges [2, m.1] 0 .keep 0 ++
    [(0, .eqReg 2, .keep, 1)] ++
    otherEdges [m.1] 1 .keep 1 ++
    [(1, .eqReg ⟨m.1, by omega⟩, .keep, 2), (2, .any, .keep, 2)]

/-- Branch accepting `u ++ [2] ++ v` iff `extractAfter m u ≠ [] ∧ extractAfter m v = []`. -/
def topNonemptyBotEmptyBranch (m : Fin 5) : HLRA where
  numStates := 3
  startState := 0
  acceptStates := [2]
  edges :=
    otherEdges [2, m.1] 0 .keep 0 ++
    [(0, .eqReg ⟨m.1, by omega⟩, .keep, 1)] ++
    otherEdges [2] 1 .keep 1 ++
    [(1, .eqReg 2, .keep, 2)] ++
    otherEdges [m.1] 2 .keep 2

/-- Well-formedness of `topEmptyBotNonemptyBranch`. -/
lemma topEmptyBotNonemptyBranch_wf (m : Fin 5) : (topEmptyBotNonemptyBranch m).WellFormed := by
  refine ⟨by simp [topEmptyBotNonemptyBranch], fun p g act q he => ?_⟩
  simp only [topEmptyBotNonemptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [topEmptyBotNonemptyBranch]
  · simp [topEmptyBotNonemptyBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [topEmptyBotNonemptyBranch]
  · simp [topEmptyBotNonemptyBranch]
  · simp [topEmptyBotNonemptyBranch]

/-- Well-formedness of `topNonemptyBotEmptyBranch`. -/
lemma topNonemptyBotEmptyBranch_wf (m : Fin 5) : (topNonemptyBotEmptyBranch m).WellFormed := by
  refine ⟨by simp [topNonemptyBotEmptyBranch], fun p g act q he => ?_⟩
  simp only [topNonemptyBotEmptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ | h
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [topNonemptyBotEmptyBranch]
  · simp [topNonemptyBotEmptyBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [topNonemptyBotEmptyBranch]
  · simp [topNonemptyBotEmptyBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [topNonemptyBotEmptyBranch]

/-- Exact specification of `topEmptyBotNonemptyBranch`. -/
lemma topEmptyBotNonemptyBranch_spec (m : Fin 5) (hm2 : m.1 ≠ 2) {u v : List ℕ}
    (hu : CleanMarker m.1 u) (hv : CleanMarker m.1 v) :
    (topEmptyBotNonemptyBranch m).Accepts 0 0 0 (u ++ 2 :: v) ↔
      extractAfter m.1 u = [] ∧ extractAfter m.1 v ≠ [] := by
  set B := topEmptyBotNonemptyBranch m
  have h2m : ∀ f ∈ [2, m.1], f < 5 := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> omega
  have hst2 : ∀ w a b, B.Accepts 2 a b w :=
    hlra_accepts_sink B 2 (by simp [B, topEmptyBotNonemptyBranch])
      (by simp [B, topEmptyBotNonemptyBranch]) (by simp [B, topEmptyBotNonemptyBranch])
  have hst1 : ∀ (w : List ℕ) (a b : ℕ), CleanMarker m.1 w →
      (B.Accepts 1 a b w ↔ extractAfter m.1 w ≠ []) := by
    intro w a b hw
    induction hw generalizing a b with
    | nil => simp [B, topEmptyBotNonemptyBranch, HLRA.accepts_nil_iff, extractAfter]
    | @cons_other x w hx2 hxm hcw ih =>
      rw [extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, topEmptyBotNonemptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | ⟨_, rfl, rfl, rfl⟩ | h
        · have := (otherEdges_elim h).1; omega
        · omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
        · omega
      · intro hne
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 1 1 a b x .keep).mpr (by simpa using hxm)
        exact ⟨by simp [B, topEmptyBotNonemptyBranch], g, .keep, 1,
          by simp [B, topEmptyBotNonemptyBranch, hmem], hholds, (ih a b).mpr hne⟩
    | @cons_mark y w hy hcw _ =>
      simp only [extractAfter, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      exact ⟨by simp [B, topEmptyBotNonemptyBranch], .eqReg ⟨m.1, by omega⟩, .keep, 2,
        by simp [B, topEmptyBotNonemptyBranch],
        by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2], hst2 (y :: w) a b⟩
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔
      extractAfter m.1 u = [] ∧ extractAfter m.1 v ≠ [] := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractAfter, true_and]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, topEmptyBotNonemptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h
        · exact False.elim (otherEdges_not_mem h2m h hholds (by simp))
        · exact (hst1 v a b hv).mp htail
        · have := (otherEdges_elim h).1; omega
        · omega
        · omega
      · intro hne
        exact ⟨by simp [B, topEmptyBotNonemptyBranch], .eqReg 2, .keep, 1,
          by simp [B, topEmptyBotNonemptyBranch], rfl, (hst1 v a b hv).mpr hne⟩
    | @cons_other x u hx2 hxm hcu ih =>
      rw [List.cons_append, extractAfter_cons_other hxm hcu]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, topEmptyBotNonemptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · exact False.elim (hx2 hholds)
        · have := (otherEdges_elim h).1; omega
        · omega
        · omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2, m.1]
          h2m 0 0 a b x .keep).mpr (by simp [hx2, hxm])
        exact ⟨by simp [B, topEmptyBotNonemptyBranch], g, .keep, 0,
          by simp [B, topEmptyBotNonemptyBranch, hmem], hholds, (ih a b).mpr hgoal⟩
    | @cons_mark y u hy hcu _ =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter, ↓reduceIte, reduceCtorEq, false_and, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, topEmptyBotNonemptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h
      · exact otherEdges_not_mem h2m h hholds (by simp)
      · exact hm2 hholds
      · have := (otherEdges_elim h).1; omega
      · omega
      · omega
  exact hst0 0 0

/-- Exact specification of `topNonemptyBotEmptyBranch`. -/
lemma topNonemptyBotEmptyBranch_spec (m : Fin 5) (hm2 : m.1 ≠ 2) {u v : List ℕ}
    (hu : CleanMarker m.1 u) (hv : CleanMarker m.1 v) :
    (topNonemptyBotEmptyBranch m).Accepts 0 0 0 (u ++ 2 :: v) ↔
      extractAfter m.1 u ≠ [] ∧ extractAfter m.1 v = [] := by
  set B := topNonemptyBotEmptyBranch m
  have h2m : ∀ f ∈ [2, m.1], f < 5 := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> omega
  have hst2 : ∀ (w : List ℕ) (a b : ℕ), CleanMarker m.1 w →
      (B.Accepts 2 a b w ↔ extractAfter m.1 w = []) := by
    intro w a b hw
    induction hw generalizing a b with
    | nil => simp [B, topNonemptyBotEmptyBranch, HLRA.accepts_nil_iff, extractAfter]
    | @cons_other x w _ hxm hcw ih =>
      rw [extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        simp only [B, topNonemptyBotEmptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h
        · have := (otherEdges_elim h).1; omega
        · omega
        · have := (otherEdges_elim h).1; omega
        · omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
      · intro hempty
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 2 2 a b x .keep).mpr (by simpa using hxm)
        exact ⟨by simp [B, topNonemptyBotEmptyBranch], g, .keep, 2,
          by simp [B, topNonemptyBotEmptyBranch, hmem], hholds, (ih a b).mpr hempty⟩
    | @cons_mark y w hy hcw _ =>
      simp only [extractAfter, ↓reduceIte, reduceCtorEq, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, topNonemptyBotEmptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | h | h | h | h
      · have := (otherEdges_elim h).1; omega
      · omega
      · have := (otherEdges_elim h).1; omega
      · omega
      · exact otherEdges_not_mem (by simp [m.2]) h hholds (by simp)
  have hst1 : ∀ (w : List ℕ) (a b : ℕ), 2 ∉ w →
      (B.Accepts 1 a b (w ++ 2 :: v) ↔ B.Accepts 2 a b v) := by
    intro w a b hw2
    refine hlra_accepts_skip_sep B 1 2 (by simp [B, topNonemptyBotEmptyBranch])
      (fun e he => by simp [B, topNonemptyBotEmptyBranch, he])
      (by simp [B, topNonemptyBotEmptyBranch]) ?_ hw2 a b
    intro g act t hedge
    simp only [B, topNonemptyBotEmptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc, Prod.mk.injEq] at hedge
    rcases hedge with h | h | h | ⟨_, rfl, rfl, rfl⟩ | h
    · have := (otherEdges_elim h).1; omega
    · omega
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · have := (otherEdges_elim h).1; omega
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔
      extractAfter m.1 u ≠ [] ∧ extractAfter m.1 v = [] := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractAfter, ne_eq, not_true_eq_false, false_and, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, topNonemptyBotEmptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h
      · exact otherEdges_not_mem h2m h hholds (by simp)
      · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
        exact hm2 hholds.symm
      · have := (otherEdges_elim h).1; omega
      · omega
      · have := (otherEdges_elim h).1; omega
    | @cons_other x u hx2 hxm hcu ih =>
      rw [List.cons_append, extractAfter_cons_other hxm hcu]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, topNonemptyBotEmptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
        · have := (otherEdges_elim h).1; omega
        · omega
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2, m.1]
          h2m 0 0 a b x .keep).mpr (by simp [hx2, hxm])
        exact ⟨by simp [B, topNonemptyBotEmptyBranch], g, .keep, 0,
          by simp [B, topNonemptyBotEmptyBranch, hmem], hholds, (ih a b).mpr hgoal⟩
    | @cons_mark y u hy hcu _ =>
      rw [List.cons_append]
      simp only [extractAfter, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      have hyu2 : 2 ∉ y :: u := by
        intro hm; rcases List.mem_cons.mp hm with h1 | h2
        · omega
        · exact hcu.not_mem_two hm2 h2
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, topNonemptyBotEmptyBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h
        · exact False.elim (otherEdges_not_mem h2m h hholds (by simp))
        · exact (hst2 v a b hv).mp ((hst1 (y :: u) a b hyu2).mp htail)
        · have := (otherEdges_elim h).1; omega
        · omega
        · have := (otherEdges_elim h).1; omega
      · intro hv0
        exact ⟨by simp [B, topNonemptyBotEmptyBranch], .eqReg ⟨m.1, by omega⟩, .keep, 1,
          by simp [B, topNonemptyBotEmptyBranch],
          by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
          (hst1 (y :: u) a b hyu2).mpr ((hst2 v a b hv).mpr hv0)⟩
  exact hst0 0 0

/-! ### Branch 3 & 4: Duplicate detection in TOP and BOT for marker `m ∈ {3, 4}` -/

/-- Branch accepting `u ++ [2] ++ v` iff `¬ (extractAfter m u).Nodup`. -/
def dupTopBranch (m : Fin 5) : HLRA where
  numStates := 5
  startState := 0
  acceptStates := [4]
  edges :=
    otherEdges [2, m.1] 0 .keep 0 ++
    [(0, .eqReg ⟨m.1, by omega⟩, .keep, 1),
     (1, .nonMarker, .loadR1, 2),
     (1, .nonMarker, .keep, 0)] ++
    otherEdges [2, m.1] 2 .keep 2 ++
    [(2, .eqReg ⟨m.1, by omega⟩, .keep, 3),
     (3, .eqReg 5, .keep, 4),
     (3, .nonMarker, .keep, 2),
     (4, .any, .keep, 4)]

/-- Branch accepting `u ++ [2] ++ v` iff `¬ (extractAfter m v).Nodup`. -/
def dupBotBranch (m : Fin 5) : HLRA where
  numStates := 6
  startState := 0
  acceptStates := [5]
  edges :=
    otherEdges [2] 0 .keep 0 ++
    [(0, .eqReg 2, .keep, 1)] ++
    otherEdges [m.1] 1 .keep 1 ++
    [(1, .eqReg ⟨m.1, by omega⟩, .keep, 2),
     (2, .nonMarker, .loadR1, 3),
     (2, .nonMarker, .keep, 1)] ++
    otherEdges [m.1] 3 .keep 3 ++
    [(3, .eqReg ⟨m.1, by omega⟩, .keep, 4),
     (4, .eqReg 5, .keep, 5),
     (4, .nonMarker, .keep, 3),
     (5, .any, .keep, 5)]

/-- Well-formedness of `dupTopBranch`. -/
lemma dupTopBranch_wf (m : Fin 5) : (dupTopBranch m).WellFormed := by
  refine ⟨by simp [dupTopBranch], fun p g act q he => ?_⟩
  simp only [dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [dupTopBranch]
  · simp [dupTopBranch]
  · simp [dupTopBranch]
  · simp [dupTopBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [dupTopBranch]
  · simp [dupTopBranch]
  · simp [dupTopBranch]
  · simp [dupTopBranch]
  · simp [dupTopBranch]

/-- Well-formedness of `dupBotBranch`. -/
lemma dupBotBranch_wf (m : Fin 5) : (dupBotBranch m).WellFormed := by
  refine ⟨by simp [dupBotBranch], fun p g act q he => ?_⟩
  simp only [dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [dupBotBranch]
  · simp [dupBotBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [dupBotBranch]
  · simp [dupBotBranch]
  · simp [dupBotBranch]
  · simp [dupBotBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [dupBotBranch]
  · simp [dupBotBranch]
  · simp [dupBotBranch]
  · simp [dupBotBranch]
  · simp [dupBotBranch]

/-- Exact specification of `dupTopBranch`. -/
lemma dupTopBranch_spec (m : Fin 5) (hm2 : m.1 ≠ 2) {u v : List ℕ}
    (hu : CleanMarker m.1 u) :
    (dupTopBranch m).Accepts 0 0 0 (u ++ 2 :: v) ↔ ¬ (extractAfter m.1 u).Nodup := by
  set B := dupTopBranch m
  have h2m : ∀ f ∈ [2, m.1], f < 5 := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> omega
  have hst4 : ∀ w a b, B.Accepts 4 a b w :=
    hlra_accepts_sink B 4 (by simp [B, dupTopBranch]) (by simp [B, dupTopBranch])
      (by simp [B, dupTopBranch])
  have hst2 : ∀ (w : List ℕ) (r₁ b : ℕ), CleanMarker m.1 w →
      (B.Accepts 2 r₁ b (w ++ 2 :: v) ↔ r₁ ∈ extractAfter m.1 w) := by
    intro w r₁ b hw
    induction hw generalizing b with
    | nil =>
      simp only [List.nil_append, extractAfter, List.not_mem_nil, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;> try omega
      · have := (otherEdges_elim h).1; omega
      · exact otherEdges_not_mem h2m h hholds (by simp)
      · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
        exact hm2 hholds.symm
    | @cons_other x w hx2 hxm hcw ih =>
      rw [List.cons_append, extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
      · intro hmem
        obtain ⟨g, hmemE, hholds⟩ := (exists_otherEdges_holds_iff [2, m.1]
          h2m 2 2 r₁ b x .keep).mpr (by simp [hx2, hxm])
        exact ⟨by simp [B, dupTopBranch], g, .keep, 2,
          by simp [B, dupTopBranch, hmemE], hholds, (ih b).mpr hmem⟩
    | @cons_mark y w hy hcw ih =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem h2m h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h <;>
            try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · exact Or.inl (by simpa using hholds2.symm)
          · exact Or.inr ((ih b).mp htail2)
      · rintro (rfl | hmem)
        · exact ⟨by simp [B, dupTopBranch], .eqReg ⟨m.1, by omega⟩, .keep, 3,
            by simp [B, dupTopBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupTopBranch], .eqReg 5, .keep, 4, by simp [B, dupTopBranch],
              by simp, hst4 _ _ _⟩⟩
        · exact ⟨by simp [B, dupTopBranch], .eqReg ⟨m.1, by omega⟩, .keep, 3,
            by simp [B, dupTopBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupTopBranch], .nonMarker, .keep, 2, by simp [B, dupTopBranch],
              hy, (ih b).mpr hmem⟩⟩
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔ ¬ (extractAfter m.1 u).Nodup := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractAfter, List.nodup_nil, not_true_eq_false, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
      · exact otherEdges_not_mem h2m h hholds (by simp)
      · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
        exact hm2 hholds.symm
      · have := (otherEdges_elim h).1; omega
    | @cons_other x u hx2 hxm hcu ih =>
      rw [List.cons_append, extractAfter_cons_other hxm hcu]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
        · have := (otherEdges_elim h).1; omega
      · intro hnot
        obtain ⟨g, hmemE, hholds⟩ := (exists_otherEdges_holds_iff [2, m.1]
          h2m 0 0 a b x .keep).mpr (by simp [hx2, hxm])
        exact ⟨by simp [B, dupTopBranch], g, .keep, 0,
          by simp [B, dupTopBranch, hmemE], hholds, (ih a b).mpr hnot⟩
    | @cons_mark y u hy hcu ih =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter, ↓reduceIte, List.nodup_cons, not_and_or, Classical.not_not]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
        · exact False.elim (otherEdges_not_mem h2m h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          simp only [B, dupTopBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h <;>
            try omega
          · have := (otherEdges_elim h).1; omega
          · exact Or.inl ((hst2 u y b hcu).mp htail2)
          · exact Or.inr ((ih a b).mp htail2)
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · rintro (hmem | hnot)
        · exact ⟨by simp [B, dupTopBranch], .eqReg ⟨m.1, by omega⟩, .keep, 1,
            by simp [B, dupTopBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupTopBranch], .nonMarker, .loadR1, 2, by simp [B, dupTopBranch],
              hy, (hst2 u y b hcu).mpr hmem⟩⟩
        · exact ⟨by simp [B, dupTopBranch], .eqReg ⟨m.1, by omega⟩, .keep, 1,
            by simp [B, dupTopBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupTopBranch], .nonMarker, .keep, 0, by simp [B, dupTopBranch],
              hy, (ih a b).mpr hnot⟩⟩
  exact hst0 0 0

/-- Exact specification of `dupBotBranch`. -/
lemma dupBotBranch_spec (m : Fin 5) (hm2 : m.1 ≠ 2) {u v : List ℕ}
    (hu : CleanMarker m.1 u) (hv : CleanMarker m.1 v) :
    (dupBotBranch m).Accepts 0 0 0 (u ++ 2 :: v) ↔ ¬ (extractAfter m.1 v).Nodup := by
  set B := dupBotBranch m
  have hst5 : ∀ w a b, B.Accepts 5 a b w :=
    hlra_accepts_sink B 5 (by simp [B, dupBotBranch]) (by simp [B, dupBotBranch])
      (by simp [B, dupBotBranch])
  have hst3 : ∀ (w : List ℕ) (r₁ b : ℕ), CleanMarker m.1 w →
      (B.Accepts 3 r₁ b w ↔ r₁ ∈ extractAfter m.1 w) := by
    intro w r₁ b hw
    induction hw generalizing b with
    | nil => simp [B, dupBotBranch, HLRA.accepts_nil_iff, extractAfter]
    | @cons_other x w _ hxm hcw ih =>
      rw [extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;>
          try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
      · intro hmem
        obtain ⟨g, hmemE, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 3 3 r₁ b x .keep).mpr (by simpa using hxm)
        exact ⟨by simp [B, dupBotBranch], g, .keep, 3,
          by simp [B, dupBotBranch, hmemE], hholds, (ih b).mpr hmem⟩
    | @cons_mark y w hy hcw ih =>
      simp only [extractAfter, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;>
          try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem (by simp [m.2]) h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ |
            ⟨_, rfl, rfl, rfl⟩ | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · exact Or.inl (by simpa using hholds2.symm)
          · exact Or.inr ((ih b).mp htail2)
      · rintro (rfl | hmem)
        · exact ⟨by simp [B, dupBotBranch], .eqReg ⟨m.1, by omega⟩, .keep, 4,
            by simp [B, dupBotBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupBotBranch], .eqReg 5, .keep, 5, by simp [B, dupBotBranch],
              by simp, hst5 _ _ _⟩⟩
        · exact ⟨by simp [B, dupBotBranch], .eqReg ⟨m.1, by omega⟩, .keep, 4,
            by simp [B, dupBotBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupBotBranch], .nonMarker, .keep, 3, by simp [B, dupBotBranch],
              hy, (ih b).mpr hmem⟩⟩
  have hst1 : ∀ a b, B.Accepts 1 a b v ↔ ¬ (extractAfter m.1 v).Nodup := by
    intro a b
    induction hv generalizing a b with
    | nil => simp [B, dupBotBranch, HLRA.accepts_nil_iff, extractAfter]
    | @cons_other x w _ hxm hcw ih =>
      rw [extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;>
          try omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
        · have := (otherEdges_elim h).1; omega
      · intro hnot
        obtain ⟨g, hmemE, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 1 1 a b x .keep).mpr (by simpa using hxm)
        exact ⟨by simp [B, dupBotBranch], g, .keep, 1,
          by simp [B, dupBotBranch, hmemE], hholds, (ih a b).mpr hnot⟩
    | @cons_mark y w hy hcw ih =>
      simp only [extractAfter, ↓reduceIte, List.nodup_cons, not_and_or, Classical.not_not]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;>
          try omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem (by simp [m.2]) h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          simp only [B, dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h | h |
            h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · exact Or.inl ((hst3 w y b hcw).mp htail2)
          · exact Or.inr ((ih a b).mp htail2)
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · rintro (hmem | hnot)
        · exact ⟨by simp [B, dupBotBranch], .eqReg ⟨m.1, by omega⟩, .keep, 2,
            by simp [B, dupBotBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupBotBranch], .nonMarker, .loadR1, 3, by simp [B, dupBotBranch],
              hy, (hst3 w y b hcw).mpr hmem⟩⟩
        · exact ⟨by simp [B, dupBotBranch], .eqReg ⟨m.1, by omega⟩, .keep, 2,
            by simp [B, dupBotBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, dupBotBranch], .nonMarker, .keep, 1, by simp [B, dupBotBranch],
              hy, (ih a b).mpr hnot⟩⟩
  have hskip : B.Accepts 0 0 0 (u ++ 2 :: v) ↔ B.Accepts 1 0 0 v := by
    refine hlra_accepts_skip_sep B 0 1 (by simp [B, dupBotBranch])
      (fun e he => by simp [B, dupBotBranch, he]) (by simp [B, dupBotBranch]) ?_
      (hu.not_mem_two hm2) 0 0
    intro g act t hedge
    simp only [B, dupBotBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc, Prod.mk.injEq] at hedge
    rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h <;> try omega
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · have := (otherEdges_elim h).1; omega
    · have := (otherEdges_elim h).1; omega
  rw [hskip, hst1 0 0]

/-- Start state of `topEmptyBotNonemptyBranch m`. -/
@[simp] theorem topEmptyBotNonemptyBranch_startState (m : Fin 5) :
    (topEmptyBotNonemptyBranch m).startState = 0 := by rfl

/-- Start state of `topNonemptyBotEmptyBranch m`. -/
@[simp] theorem topNonemptyBotEmptyBranch_startState (m : Fin 5) :
    (topNonemptyBotEmptyBranch m).startState = 0 := by rfl

/-- Start state of `dupTopBranch m`. -/
@[simp] theorem dupTopBranch_startState (m : Fin 5) :
    (dupTopBranch m).startState = 0 := by rfl

/-- Start state of `dupBotBranch m`. -/
@[simp] theorem dupBotBranch_startState (m : Fin 5) :
    (dupBotBranch m).startState = 0 := by rfl

end Papers.arxiv_2203_11826
