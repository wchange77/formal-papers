module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunther Bidlingmaier, "Greedy
   Minimum-Energy Scheduling", arXiv:2307.00949, https://arxiv.org/abs/2307.00949. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00949.CriticalSets
public import Papers.arxiv_2307_00949.Defs
public import Papers.arxiv_2307_00949.Structure
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Augmented Schedule, Realignment State, and Single-Step Invariants

This file formalizes the augmented schedule `S_aug` and the state transition / single-step
invariant preservation machinery for Algorithm 2 (`alg:real`) of Gunther Bidlingmaier, *Greedy
Minimum-Energy Scheduling* (`arXiv:2307.00949`, `main.tex:491–582, 855–990`):

- Augmented busy pattern `augPattern` (`S_aug`) and Lemma `lemma:augmented` (`lemma_augmented`,
  `main.tex:492–501`).
- Realignment state `RealignState`, `closeValley` (`close`, `main.tex:548–557`), `finishProc`
  (`main.tex:525–526`), and critical processor `critProc` (`k_V`, `main.tex:563–572`).
- Realignment invariant `RealignInv` bundling Invariants 1–2 of Lemma `lemma:invariant`, local
  stair properties, engagement preservation, and auxiliary-slot bounds, together with base case
  (`RealignInv.init`), Invariant 2 → Invariant 3 (`inv3_of_inv2`), and single-step preservation
  theorems (`closeValley_preserves_inv`, `finishProc_preserves_inv`).

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Augmented Schedule `S_aug` and Lemma `lemma:augmented` (`main.tex:491–501`) -/

/-- The augmented busy pattern `S_aug` (`main.tex:492–495`): adds an auxiliary busy slot on
1-indexed processor `k = crit(t)` whenever `k ≥ 2` and `vol(t) = k - 1`. -/
noncomputable def augPattern {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I) :
    Fin I.numProcs → Fin (I.horizon + 1) → Bool :=
  fun p t ↦
    if (pltrSchedule I).busyPattern p t = true then true
    else decide (2 ≤ C.crit t ∧ busyCount (pltrSchedule I).busyPattern t = C.crit t - 1 ∧
      p.val + 1 = C.crit t)

/-- Pointwise evaluation of `augPattern`. -/
theorem augPattern_eq_true_iff {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (p : Fin I.numProcs) (t : Fin (I.horizon + 1)) :
    augPattern C p t = true ↔
      (pltrSchedule I).busyPattern p t = true ∨
        (2 ≤ C.crit t ∧ busyCount (pltrSchedule I).busyPattern t = C.crit t - 1 ∧
          p.val + 1 = C.crit t) := by
  change (if (pltrSchedule I).busyPattern p t = true then true
    else decide (2 ≤ C.crit t ∧ busyCount (pltrSchedule I).busyPattern t = C.crit t - 1 ∧
      p.val + 1 = C.crit t)) = true ↔ _
  cases h : (pltrSchedule I).busyPattern p t <;> simp

/-- `augPattern C` preserves the stair property. -/
theorem hasStairProperty_augPattern {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) :
    HasStairProperty (augPattern C) := by
  have htf := theorem_feasibility I hfeas
  rw [hasStairProperty_iff]
  intro t p₁ p₂ hle hp₂
  rw [augPattern_eq_true_iff] at hp₂ ⊢
  rcases hp₂ with hp₂_pltr | ⟨hc2, hvol, hp2eq⟩
  · exact Or.inl (hasStairProperty_iff.mp htf.2.1 t p₁ p₂ hle hp₂_pltr)
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · left
      exact (htf.2.1.busy_iff_lt_busyCount p₁ t).mpr (by have : p₁.val < p₂.val := hlt; omega)
    · exact Or.inr ⟨hc2, hvol, hp2eq⟩

/-- **Lemma `lemma:augmented`** (`main.tex:496–501`): in `S_aug`, processors `1, ..., crit(t)`
are busy in every time slot `t` with `crit(t) ≥ 2`. -/
theorem lemma_augmented {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {t : Fin (I.horizon + 1)} (hc2 : 2 ≤ C.crit t)
    {p : Fin I.numProcs} (hp : p.val + 1 ≤ C.crit t) :
    augPattern C p t = true := by
  have htf := theorem_feasibility I hfeas
  have hvol_ge := C.crit_sub_one_le_busyCount t
  rw [augPattern_eq_true_iff]
  rcases lt_or_eq_of_le hvol_ge with hgt | heq
  · left
    exact (htf.2.1.busy_iff_lt_busyCount p t).mpr (by omega)
  · rcases lt_or_eq_of_le hp with hlt | hp_eq
    · left
      exact (htf.2.1.busy_iff_lt_busyCount p t).mpr (by omega)
    · exact Or.inr ⟨hc2, heq.symm, hp_eq⟩

/-- Pointwise monotonicity: every busy slot of `S_pltr` remains busy in `S_aug`. -/
theorem busyCount_pltr_le_augPattern {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (t : Fin (I.horizon + 1)) :
    busyCount (pltrSchedule I).busyPattern t ≤ busyCount (augPattern C) t := by
  rw [busyCount_eq_card, busyCount_eq_card]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact (augPattern_eq_true_iff C p t).mpr (Or.inl hp)

/-- `S_aug` adds at most one busy slot per time slot, and only where `vol(t) ≥ 1`, so
`busyCount (augPattern C) t ≤ 2 * busyCount (pltrSchedule I).busyPattern t`. -/
theorem busyCount_augPattern_le_two_mul {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) (t : Fin (I.horizon + 1)) :
    busyCount (augPattern C) t ≤ 2 * busyCount (pltrSchedule I).busyPattern t := by
  have htf := theorem_feasibility I hfeas
  by_cases hcond : 2 ≤ C.crit t ∧ busyCount (pltrSchedule I).busyPattern t = C.crit t - 1
  · have hlt_m : C.crit t - 1 < I.numProcs := by
      have := C.crit_le_numProcs t
      omega
    let pTop : Fin I.numProcs := ⟨C.crit t - 1, hlt_m⟩
    have hsub : (Finset.univ.filter fun p : Fin I.numProcs ↦ augPattern C p t = true) ⊆
        insert pTop (Finset.univ.filter fun p : Fin I.numProcs ↦
          (pltrSchedule I).busyPattern p t = true) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [augPattern_eq_true_iff] at hp
      rcases hp with h1 | ⟨_, _, hp_eq⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1⟩)
      · have hpeq : p = pTop := Fin.ext (by dsimp [pTop]; omega)
        rw [hpeq]
        exact Finset.mem_insert_self _ _
    have hcard := Finset.card_le_card hsub
    have hle := Finset.card_insert_le pTop
      (Finset.univ.filter fun p : Fin I.numProcs ↦ (pltrSchedule I).busyPattern p t = true)
    rw [busyCount_eq_card, busyCount_eq_card]
    have hpos : 1 ≤ (Finset.univ.filter fun p : Fin I.numProcs ↦
        (pltrSchedule I).busyPattern p t = true).card := by
      rw [← busyCount_eq_card]
      omega
    omega
  · have heq : (Finset.univ.filter fun p : Fin I.numProcs ↦ augPattern C p t = true) =
        Finset.univ.filter fun p : Fin I.numProcs ↦ (pltrSchedule I).busyPattern p t = true := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, augPattern_eq_true_iff]
      constructor
      · rintro (h | ⟨h1, h2, _⟩)
        · exact h
        · exact absurd ⟨h1, h2⟩ hcond
      · exact Or.inl
    rw [busyCount_eq_card, busyCount_eq_card, heq]
    omega

/-- Every engagement `t` of processor `p` in `S_aug` satisfies `p.val + 1 ≤ crit(t)`. -/
theorem isEngagement_augPattern_le_crit {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) {p : Fin I.numProcs} {t : Fin (I.horizon + 1)}
    (heng : IsEngagement (augPattern C p) t) :
    p.val + 1 ≤ C.crit t := by
  have ht := (augPattern_eq_true_iff C p t).mp heng.1
  rcases ht with ht_pltr | ⟨_, _, hp_eq⟩
  · have heng_pltr : IsEngagement ((pltrSchedule I).busyPattern p) t := by
      refine ⟨ht_pltr, fun hpos ↦ ?_⟩
      have hprev := heng.2 hpos
      by_contra htrue
      have htrue' : (pltrSchedule I).busyPattern p ⟨t.val - 1, by omega⟩ = true :=
        Bool.eq_true_of_not_eq_false htrue
      have haug := (augPattern_eq_true_iff C p ⟨t.val - 1, by omega⟩).mpr (Or.inl htrue')
      rw [hprev] at haug
      exact absurd haug (by decide)
    exact (C.mem_set_iff_le_crit (Nat.succ_pos p.val) t).mp (C.engagements_mem p t heng_pltr)
  · omega

/-! ### Realignment State, `closeValley`, `finishProc`, and `critProc` -/

/-- State of Algorithm 2 (`alg:real`, `main.tex:519–559`). -/
@[ext]
structure RealignState {J : Type*} (I : Instance J) where
  /-- Current multi-processor busy pattern. -/
  busy : Fin I.numProcs → Fin (I.horizon + 1) → Bool
  /-- Remaining supply `res(V)` for each valley `V`. -/
  sup : TimeInterval I.horizon → ℕ
  /-- Active 1-indexed processor currently being filled (`0` when realignment terminates). -/
  curProc : ℕ
  /-- Valleys closed on each 1-indexed processor `k` so far. -/
  closedOn : ℕ → Finset (TimeInterval I.horizon)

/-- Initial realignment state built from `S_aug` with `res(V) = 2 |J(V)|` and `curProc = m`
(`main.tex:522–523`). -/
noncomputable def RealignState.init {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) : RealignState I where
  busy := augPattern C
  sup V := 2 * (valleyJobs (pltrSchedule I) V).card
  curProc := I.numProcs
  closedOn _ := ∅

/-- Optional valley supply `res(V)` (`0` when `V = none`). -/
def optSup {J : Type*} {I : Instance J} (st : RealignState I) :
    Option (TimeInterval I.horizon) → ℕ
  | none => 0
  | some V => st.sup V

/-- `optSup` on `none` is `0`. -/
theorem optSup_none {J : Type*} {I : Instance J} (st : RealignState I) :
    optSup st none = 0 := by rfl

/-- `optSup` on `some V` is `st.sup V`. -/
theorem optSup_some {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) :
    optSup st (some V) = st.sup V := by rfl

/-- Single-slot update performed by `close(k, V)` (`main.tex:549–556`) for 1-indexed processor `k`
(`1 ≤ k ≤ m`): if processor `k` is idle at `t`, make `k` busy and clear the highest busy
processor strictly below `k` (if any). -/
def closeSlot {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (t : Fin (d + 1)) (p : Fin m) : Bool :=
  let pk : Fin m := ⟨k - 1, by omega⟩
  if b pk t = true then b p t
  else if p = pk then true
  else
    let below : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ q.val < pk.val ∧ b q t = true
    if hne : below.Nonempty then
      if p = below.max' hne then false else b p t
    else b p t

/-- Closing valley `V` on 1-indexed processor `k` (`close(k, V)`, `main.tex:548–557`). -/
def closeValley {J : Type*} {I : Instance J} (st : RealignState I) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon) : RealignState I where
  busy p t := if t ∈ V.toFinset then closeSlot st.busy k hk hkm t p else st.busy p t
  sup := st.sup
  curProc := st.curProc
  closedOn := Function.update st.closedOn k (insert V (st.closedOn k))

/-- Finishing outer iteration `st.curProc` (`main.tex:525–526`): decrement `res(V)` by `1` for
every valley `V` intersecting some valley closed on `st.curProc`, then decrement `curProc`. -/
def finishProc {J : Type*} {I : Instance J} (st : RealignState I) : RealignState I where
  busy := st.busy
  sup V :=
    if ∃ V' ∈ st.closedOn st.curProc, (V'.toFinset ∩ V.toFinset).Nonempty then
      st.sup V - 1
    else st.sup V
  curProc := st.curProc - 1
  closedOn := st.closedOn

/-- Number of outer iterations `j ∈ {1, ..., m}` that have closed a valley containing slot `t`.
-/
def totalClosedAt {J : Type*} {I : Instance J} (st : RealignState I)
    (t : Fin (I.horizon + 1)) : ℕ :=
  ((Finset.Icc 1 I.numProcs).filter fun j ↦ ∃ V' ∈ st.closedOn j, t ∈ V'.toFinset).card

/-- Number of already-finished outer iterations `j > st.curProc` that closed a valley
intersecting `V`. -/
def closedPastCount {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) : ℕ :=
  ((Finset.Icc (st.curProc + 1) I.numProcs).filter fun j ↦
    ∃ W ∈ st.closedOn j, (W.toFinset ∩ V.toFinset).Nonempty).card

/-- Eligibility of 1-indexed processor `k` as critical processor for valley `V` in state `st`
(`main.tex:564–571`). -/
@[expose] def IsEligibleProc {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) (k : ℕ) : Prop :=
  ∃ hk : 1 ≤ k ∧ k ≤ I.numProcs,
    k ≤ st.curProc ∧
    (∀ V' ∈ st.closedOn k, ¬ V.toFinset ⊆ V'.toFinset) ∧
    ∃ B : TimeInterval I.horizon,
      IsBusyInterval (st.busy ⟨k - 1, by omega⟩) B ∧ B.toFinset ⊆ V.toFinset

/-- Decidability of `IsEligibleProc`. -/
instance instDecidableIsEligibleProc {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) (k : ℕ) : Decidable (IsEligibleProc st V k) := by
  unfold IsEligibleProc
  infer_instance

/-- Critical processor `k_V` for valley `V` in state `st` (`main.tex:563–572`): maximum eligible
1-indexed processor, or `0` if none exists. -/
def critProc {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) : ℕ :=
  ((Finset.Icc 1 I.numProcs).filter fun k ↦ IsEligibleProc st V k).sup id

/-- `critProc st V ≤ st.curProc`. -/
theorem critProc_le_curProc {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) :
    critProc st V ≤ st.curProc := by
  change ((Finset.Icc 1 I.numProcs).filter fun k ↦ IsEligibleProc st V k).sup id ≤ st.curProc
  refine Finset.sup_le fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  dsimp only [id]
  exact hk.2.choose_spec.1

/-- `critProc st V ≤ I.numProcs`. -/
theorem critProc_le_numProcs {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) :
    critProc st V ≤ I.numProcs := by
  change ((Finset.Icc 1 I.numProcs).filter fun k ↦ IsEligibleProc st V k).sup id ≤ I.numProcs
  refine Finset.sup_le fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  exact hk.1.2

/-- Every eligible processor `k` satisfies `k ≤ critProc st V`. -/
theorem le_critProc_of_eligible {J : Type*} {I : Instance J} {st : RealignState I}
    {V : TimeInterval I.horizon} {k : ℕ} (helig : IsEligibleProc st V k) :
    k ≤ critProc st V := by
  have ⟨hk1, hkm⟩ := helig.1
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkm⟩, helig⟩)

/-- Whenever `1 ≤ critProc st V`, `critProc st V` itself is eligible for `V`. -/
theorem critProc_eligible_of_pos {J : Type*} {I : Instance J} {st : RealignState I}
    {V : TimeInterval I.horizon} (hpos : 1 ≤ critProc st V) :
    IsEligibleProc st V (critProc st V) := by
  let S : Finset ℕ := (Finset.Icc 1 I.numProcs).filter fun k ↦ IsEligibleProc st V k
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : critProc st V = 0 := by simp [critProc, S, hempty]
    omega
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image S id hne
  have hkeq : k = critProc st V := by
    apply le_antisymm
    · exact Finset.le_sup (f := id) hk_mem
    · unfold critProc
      exact Finset.sup_le fun r hr ↦ hk_max r hr
  rw [← hkeq]
  exact (Finset.mem_filter.mp hk_mem).2

/-- Monotonicity of `critProc` in valley inclusion when no super-valley is closed on the
witnessing processor. -/
theorem critProc_mono_of_unclosed {J : Type*} {I : Instance J} {st : RealignState I}
    {V W : TimeInterval I.horizon} (hVW : V.toFinset ⊆ W.toFinset)
    (huncl : ∀ V' ∈ st.closedOn (critProc st V), ¬ W.toFinset ⊆ V'.toFinset) :
    critProc st V ≤ critProc st W := by
  by_cases h0 : critProc st V = 0
  · omega
  · obtain ⟨hk, hle_cur, _, B, hB, hBV⟩ := critProc_eligible_of_pos (by omega : 1 ≤ critProc st V)
    exact le_critProc_of_eligible ⟨hk, hle_cur, huncl, B, hB, hBV.trans hVW⟩

/-! ### Disjoint-Valley Boundary Separation Lemmas -/

/-- If `U` and `V` are disjoint valleys and `0 < V.lo`, then `V.lo - 1 ∉ U`. -/
theorem not_mem_disjoint_valley_of_pred_lo {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) {U V : TimeInterval I.horizon}
    (hU : C.IsValley U) (hV : C.IsValley V) (hdisj : Disjoint U.toFinset V.toFinset)
    (hpos : 0 < V.lo.val) :
    (⟨V.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉ U.toFinset := by
  intro hmem
  have hlt : U.hi < V.lo := by
    rcases (TimeInterval.disjoint_toFinset_iff).mp hdisj with h1 | h2
    · exact h1
    · have hUlo : U.lo.val ≤ V.lo.val - 1 := ((TimeInterval.mem_toFinset_iff U).mp hmem).1
      have hVhi : V.hi.val < U.lo.val := h2
      have := V.lo_le_hi
      omega
  have hhi_eq : U.hi.val = V.lo.val - 1 := by
    have h1 : V.lo.val - 1 ≤ U.hi.val := ((TimeInterval.mem_toFinset_iff U).mp hmem).2
    have h2 : U.hi.val < V.lo.val := hlt
    omega
  have hU_next := hU.2 (by omega : U.hi.val + 1 ≤ I.horizon)
  have hfin : (⟨U.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) = V.lo :=
    Fin.ext (by dsimp; omega)
  rw [hfin] at hU_next
  have h1 := C.crit_le_critInterval hmem
  have h2 := hV.1 hpos
  have h3 := C.crit_le_critInterval V.lo_mem_toFinset
  omega

/-- If `U` and `V` are disjoint valleys and `V.hi + 1 ≤ d`, then `V.hi + 1 ∉ U`. -/
theorem not_mem_disjoint_valley_of_succ_hi {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) {U V : TimeInterval I.horizon}
    (hU : C.IsValley U) (hV : C.IsValley V) (hdisj : Disjoint U.toFinset V.toFinset)
    (hlt_d : V.hi.val + 1 ≤ I.horizon) :
    (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ U.toFinset := by
  intro hmem
  have hlt : V.hi < U.lo := by
    rcases (TimeInterval.disjoint_toFinset_iff).mp hdisj with h1 | h2
    · have hUhi : V.hi.val + 1 ≤ U.hi.val := ((TimeInterval.mem_toFinset_iff U).mp hmem).2
      have h1' : U.hi.val < V.lo.val := h1
      have := V.lo_le_hi
      omega
    · exact h2
  have hlo_eq : U.lo.val = V.hi.val + 1 := by
    have h1 : U.lo.val ≤ V.hi.val + 1 := ((TimeInterval.mem_toFinset_iff U).mp hmem).1
    have h2 : V.hi.val < U.lo.val := hlt
    omega
  have hU_prev := hU.1 (by omega : 0 < U.lo.val)
  have hfin : (⟨U.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) = V.hi :=
    Fin.ext (by dsimp; omega)
  rw [hfin] at hU_prev
  have h1 := C.crit_le_critInterval hmem
  have h2 := hV.2 hlt_d
  have h3 := C.crit_le_critInterval V.hi_mem_toFinset
  omega

/-! ### Full Realignment Invariant `RealignInv` (`lemma:invariant`) -/

/-- Invariant 1 of Lemma `lemma:invariant` (`main.tex:576`) for a state `st` and every valley `V`
with `crit(V) ≥ 2`. -/
def Invariant1 {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (st : RealignState I) : Prop :=
  ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
    ∀ D : TimeInterval I.horizon, D.toFinset ⊆ V.toFinset → C.IsSection (C.critInterval V) D →
      ∀ δ : ℕ, 1 ≤ δ →
        I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤ (critProc st V : ℝ) - (δ : ℝ) →
        ((C.leftValley (C.critInterval V) D).isSome ∨
          (C.rightValley (C.critInterval V) D).isSome) ∧
        2 * δ ≤ optSup st (C.leftValley (C.critInterval V) D) +
                optSup st (C.rightValley (C.critInterval V) D)

/-- Characterization of `Invariant1`. -/
theorem invariant1_iff {J : Type*} [Fintype J] {I : Instance J} {C : CriticalSetFamily I}
    {st : RealignState I} :
    Invariant1 C st ↔
      ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
        ∀ D : TimeInterval I.horizon, D.toFinset ⊆ V.toFinset →
          C.IsSection (C.critInterval V) D →
          ∀ δ : ℕ, 1 ≤ δ →
            I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤ (critProc st V : ℝ) - (δ : ℝ) →
            ((C.leftValley (C.critInterval V) D).isSome ∨
              (C.rightValley (C.critInterval V) D).isSome) ∧
            2 * δ ≤ optSup st (C.leftValley (C.critInterval V) D) +
                    optSup st (C.rightValley (C.critInterval V) D) := by
  exact Iff.rfl

/-- Invariant 2 of Lemma `lemma:invariant` (`main.tex:578`) for a state `st` and every valley `V`
with `crit(V) ≥ 2`. -/
def Invariant2 {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (st : RealignState I) : Prop :=
  ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
    ∀ t ∈ C.set (C.critInterval V) ∩ V.toFinset,
      ∀ p : Fin I.numProcs, p.val + 1 ≤ critProc st V → st.busy p t = true

/-- Characterization of `Invariant2`. -/
theorem invariant2_iff {J : Type*} [Fintype J] {I : Instance J} {C : CriticalSetFamily I}
    {st : RealignState I} :
    Invariant2 C st ↔
      ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
        ∀ t ∈ C.set (C.critInterval V) ∩ V.toFinset,
          ∀ p : Fin I.numProcs, p.val + 1 ≤ critProc st V → st.busy p t = true := by
  exact Iff.rfl

/-- Invariant 3 of Lemma `lemma:invariant` (`main.tex:580`) for a state `st` and every valley `V`
with `crit(V) ≥ 2`. -/
def Invariant3 {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (st : RealignState I) : Prop :=
  ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
    ∀ hk : 1 ≤ critProc st V,
      ∀ B : TimeInterval I.horizon,
        IsBusyInterval (st.busy ⟨critProc st V - 1,
          lt_of_lt_of_le (by omega) (critProc_le_numProcs st V)⟩) B →
        B.toFinset ⊆ V.toFinset →
        C.critInterval B = C.critInterval V →
        C.IsSection (C.critInterval V) B

/-- Characterization of `Invariant3`. -/
theorem invariant3_iff {J : Type*} [Fintype J] {I : Instance J} {C : CriticalSetFamily I}
    {st : RealignState I} :
    Invariant3 C st ↔
      ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
        ∀ hk : 1 ≤ critProc st V,
          ∀ B : TimeInterval I.horizon,
            IsBusyInterval (st.busy ⟨critProc st V - 1,
              lt_of_lt_of_le (by omega) (critProc_le_numProcs st V)⟩) B →
            B.toFinset ⊆ V.toFinset →
            C.critInterval B = C.critInterval V →
            C.IsSection (C.critInterval V) B := by
  exact Iff.rfl

/-- Complete mid-iteration invariant maintained throughout `alg:real` (`st₀` is the snapshot at
the start of the current outer iteration `st.curProc`). -/
structure RealignInv {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (st₀ st : RealignState I) : Prop where
  /-- Current active processor matches the iteration snapshot `st₀`. -/
  curProc_eq : st.curProc = st₀.curProc
  /-- Active processor is at most `m`. -/
  curProc_le : st.curProc ≤ I.numProcs
  /-- Supplies do not change mid-iteration. -/
  sup_eq : st.sup = st₀.sup
  /-- Upper bound relating remaining supply to past closing iterations. -/
  sup_le_sub : ∀ V : TimeInterval I.horizon, C.IsValley V →
    st.sup V ≤ 2 * (valleyJobs (pltrSchedule I) V).card - closedPastCount st V
  /-- Closed valleys on all processors other than `curProc` match `st₀`. -/
  closedOn_other : ∀ j, j ≠ st.curProc → st.closedOn j = st₀.closedOn j
  /-- No valleys were closed yet on `curProc` at the start of the iteration. -/
  closedOn_init_empty : st₀.closedOn st.curProc = ∅
  /-- Processors strictly below `curProc` (and index `0`) have no closed valleys yet. -/
  closedOn_empty_lt : ∀ j, j < st.curProc → st.closedOn j = ∅
  /-- Index `0` never has closed valleys. -/
  closedOn_zero : st.closedOn 0 = ∅
  /-- Every closed valley is a valley strictly inside `T` with boundary slots of criticality ≥ 2
  and at least one valley job. -/
  closedOn_props : ∀ j, ∀ V' ∈ st.closedOn j,
    C.IsValley V' ∧ 0 < V'.lo.val ∧ V'.hi.val < I.horizon ∧
    (∀ h : 0 < V'.lo.val, 2 ≤ C.crit ⟨V'.lo.val - 1, by omega⟩) ∧
    (∀ h : V'.hi.val + 1 ≤ I.horizon, 2 ≤ C.crit ⟨V'.hi.val + 1, by omega⟩) ∧
    0 < (valleyJobs (pltrSchedule I) V').card
  /-- Distinct valleys closed on the same processor are pairwise disjoint. -/
  closedOn_disjoint : ∀ j, ∀ V₁ ∈ st.closedOn j, ∀ V₂ ∈ st.closedOn j,
    V₁ ≠ V₂ → Disjoint V₁.toFinset V₂.toFinset
  /-- Stair property holds globally on processors strictly below `curProc`. -/
  stair_below : ∀ t (p₁ p₂ : Fin I.numProcs), p₁ ≤ p₂ → p₂.val + 1 < st.curProc →
    st.busy p₂ t = true → st.busy p₁ t = true
  /-- Stair property holds on `1 .. curProc` at every slot not yet covered by `closedOn curProc`.
  -/
  stair_unclosed : ∀ t, (∀ V' ∈ st.closedOn st.curProc, t ∉ V'.toFinset) →
    ∀ (p₁ p₂ : Fin I.numProcs), p₁ ≤ p₂ → p₂.val + 1 ≤ st.curProc →
      st.busy p₂ t = true → st.busy p₁ t = true
  /-- Any processor strictly above `curProc` that is busy at `t` without closing `t` forces
  all processors `1 .. curProc` to be busy at `t`. -/
  busy_above_unclosed : ∀ t (p : Fin I.numProcs),
    st.curProc < p.val + 1 → st.busy p t = true →
    (∀ V' ∈ st.closedOn (p.val + 1), t ∉ V'.toFinset) →
    ∀ q : Fin I.numProcs, q.val + 1 ≤ st.curProc → st.busy q t = true
  /-- Every slot has at least as many busy processors as in `S_pltr`. -/
  busyCount_ge_pltr : ∀ t, busyCount (pltrSchedule I).busyPattern t ≤ busyCount st.busy t
  /-- Every slot has at most `max (busyCount S_aug t) (totalClosedAt st t)` busy processors. -/
  busyCount_le_max : ∀ t, busyCount st.busy t ≤
    max (busyCount (augPattern C) t) (totalClosedAt st t)
  /-- At most `2 * vol(t)` outer iterations have closed a valley containing `t`. -/
  totalClosedAt_le : ∀ t, totalClosedAt st t ≤ 2 * busyCount (pltrSchedule I).busyPattern t
  /-- Every engagement time in `st.busy` was already an engagement time in `S_aug`. -/
  engagements_sub_aug : ∀ t (p : Fin I.numProcs), IsEngagement (st.busy p) t →
    ∃ q : Fin I.numProcs, IsEngagement (augPattern C q) t
  /-- Invariant 1 holds at `st`. -/
  inv1 : Invariant1 C st
  /-- Invariant 2 holds at `st`. -/
  inv2 : Invariant2 C st
  /-- Invariant 1 holds at the iteration-start snapshot `st₀`. -/
  inv1_init : Invariant1 C st₀
  /-- Critical processors never increase during an iteration. -/
  critProc_le_init : ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
    critProc st V ≤ critProc st₀ V
  /-- If any valley closed on `curProc` intersects `V`, then either `critProc st V = 0`,
  `critProc` already dropped below `st₀`, or `critProc st₀ V = curProc`. -/
  critProc_drop_init : ∀ V : TimeInterval I.horizon, C.IsValley V → 2 ≤ C.critInterval V →
    (∃ V' ∈ st.closedOn st.curProc, (V'.toFinset ∩ V.toFinset).Nonempty) →
    critProc st V = 0 ∨ critProc st V < critProc st₀ V ∨ critProc st₀ V = st.curProc

/-- **Invariant 2 implies Invariant 3** (`main.tex:977–990`): holds whenever `Invariant2` holds
and closed valleys on `critProc st V` are valleys (so no closed valley containing a super-valley
can fail to contain `V`). -/
theorem inv3_of_inv2 {J : Type*} [Fintype J] {I : Instance J} {C : CriticalSetFamily I}
    {st : RealignState I} (hinv2 : Invariant2 C st) :
    Invariant3 C st := by
  intro V hV hV2 hk B hB hBV hcritB
  set c := C.critInterval V
  set kV := critProc st V
  let pk : Fin I.numProcs := ⟨kV - 1, lt_of_lt_of_le (by omega) (critProc_le_numProcs st V)⟩
  have hne : (B.toFinset ∩ C.set c).Nonempty := by
    obtain ⟨t, htB, htc⟩ := C.exists_mem_crit_eq_critInterval B
    refine ⟨t, Finset.mem_inter.mpr ⟨htB, ?_⟩⟩
    exact (C.mem_set_iff_le_crit (by omega) t).mpr (by omega)
  refine C.isSection_iff.mpr ⟨hne, fun hBlo hpos hprevC ↦ ?_, fun hBhi hlt_d hnextC ↦ ?_⟩
  · let t : Fin (I.horizon + 1) := ⟨B.lo.val - 1, by omega⟩
    have hprev_false : st.busy pk t = false := hB.2.1 hpos
    by_cases htV : t ∈ V.toFinset
    · have htrue := hinv2 V hV hV2 t (Finset.mem_inter.mpr ⟨hprevC, htV⟩) pk (by dsimp [pk]; omega)
      rw [hprev_false] at htrue
      exact absurd htrue (by decide)
    · -- `t = V.lo - 1`: find super-valley `W ⊇ V` with `crit(W) = crit(t) > c`.
      have hBlo_eq : B.lo = V.lo := by
        have h1 : V.lo ≤ B.lo := ((TimeInterval.mem_toFinset_iff V).mp (hBV B.lo_mem_toFinset)).1
        apply Fin.ext
        by_contra hne_lo
        have hlt : V.lo.val < B.lo.val := lt_of_le_of_ne h1 (Ne.symm hne_lo)
        have h2 : B.lo.val ≤ V.hi.val :=
          ((TimeInterval.mem_toFinset_iff V).mp (hBV B.lo_mem_toFinset)).2
        exact htV ((TimeInterval.mem_toFinset_iff V).mpr
          ⟨show V.lo.val ≤ B.lo.val - 1 by omega, show B.lo.val - 1 ≤ V.hi.val by omega⟩)
      have hposV : 0 < V.lo.val := by rw [← hBlo_eq]; exact hpos
      have ht_eq : t = ⟨V.lo.val - 1, by omega⟩ := Fin.ext (by simp [t, hBlo_eq])
      have hcrit_gt : c < C.crit t := by rw [ht_eq]; exact hV.1 hposV
      obtain ⟨W, ⟨hW, htW, hcritW⟩, _⟩ :=
        C.existsUnique_isValley_supset_same_crit ⟨t, t, le_rfl⟩
      have hcritW_eq : C.critInterval W = C.crit t := by
        rw [hcritW]
        apply le_antisymm
        · refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
          rw [TimeInterval.mem_toFinset_iff] at hs
          have hst : s = t := le_antisymm hs.2 hs.1
          rw [hst]
        · exact C.crit_le_critInterval (TimeInterval.lo_mem_toFinset ⟨t, t, le_rfl⟩)
      have htW_mem : t ∈ W.toFinset := htW (TimeInterval.lo_mem_toFinset ⟨t, t, le_rfl⟩)
      have hVW : V.toFinset ⊆ W.toFinset := by
        have hinter : (V.toFinset ∩ W.toFinset).Nonempty := by
          by_contra hdisj_ne
          have hdisj : Disjoint W.toFinset V.toFinset := by
            rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
            exact Finset.not_nonempty_iff_eq_empty.mp hdisj_ne
          exact not_mem_disjoint_valley_of_pred_lo C hW hV hdisj hposV (ht_eq ▸ htW_mem)
        exact C.subset_isValley_of_inter hW hinter (by omega)
      have hkW_ge : kV ≤ critProc st W := by
        obtain ⟨hk', hle_cur, huncl, B₀, hB₀, hB₀V⟩ := critProc_eligible_of_pos hk
        exact le_critProc_of_eligible ⟨hk', hle_cur,
          fun V' hV' hWV' ↦ huncl V' hV' (hVW.trans hWV'), B₀, hB₀, hB₀V.trans hVW⟩
      have htCW : t ∈ C.set (C.critInterval W) :=
        (C.mem_set_iff_le_crit (by omega) t).mpr (by omega)
      have htrue := hinv2 W hW (by omega) t (Finset.mem_inter.mpr ⟨htCW, htW_mem⟩) pk
        (by dsimp [pk]; omega)
      rw [hprev_false] at htrue
      exact absurd htrue (by decide)
  · let t : Fin (I.horizon + 1) := ⟨B.hi.val + 1, by omega⟩
    have hnext_false : st.busy pk t = false := hB.2.2 hlt_d
    by_cases htV : t ∈ V.toFinset
    · have htrue := hinv2 V hV hV2 t (Finset.mem_inter.mpr ⟨hnextC, htV⟩) pk (by dsimp [pk]; omega)
      rw [hnext_false] at htrue
      exact absurd htrue (by decide)
    · have hBhi_eq : B.hi = V.hi := by
        have h1 : B.hi ≤ V.hi := ((TimeInterval.mem_toFinset_iff V).mp (hBV B.hi_mem_toFinset)).2
        apply Fin.ext
        by_contra hne_hi
        have hlt : B.hi.val < V.hi.val := lt_of_le_of_ne h1 hne_hi
        have h2 : V.lo.val ≤ B.hi.val :=
          ((TimeInterval.mem_toFinset_iff V).mp (hBV B.hi_mem_toFinset)).1
        exact htV ((TimeInterval.mem_toFinset_iff V).mpr
          ⟨show V.lo.val ≤ B.hi.val + 1 by omega, show B.hi.val + 1 ≤ V.hi.val by omega⟩)
      have hltV : V.hi.val + 1 ≤ I.horizon := by rw [← hBhi_eq]; exact hlt_d
      have ht_eq : t = ⟨V.hi.val + 1, by omega⟩ := Fin.ext (by simp [t, hBhi_eq])
      have hcrit_gt : c < C.crit t := by rw [ht_eq]; exact hV.2 hltV
      obtain ⟨W, ⟨hW, htW, hcritW⟩, _⟩ :=
        C.existsUnique_isValley_supset_same_crit ⟨t, t, le_rfl⟩
      have hcritW_eq : C.critInterval W = C.crit t := by
        rw [hcritW]
        apply le_antisymm
        · refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
          rw [TimeInterval.mem_toFinset_iff] at hs
          have hst : s = t := le_antisymm hs.2 hs.1
          rw [hst]
        · exact C.crit_le_critInterval (TimeInterval.lo_mem_toFinset ⟨t, t, le_rfl⟩)
      have htW_mem : t ∈ W.toFinset := htW (TimeInterval.lo_mem_toFinset ⟨t, t, le_rfl⟩)
      have hVW : V.toFinset ⊆ W.toFinset := by
        have hinter : (V.toFinset ∩ W.toFinset).Nonempty := by
          by_contra hdisj_ne
          have hdisj : Disjoint W.toFinset V.toFinset := by
            rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
            exact Finset.not_nonempty_iff_eq_empty.mp hdisj_ne
          exact not_mem_disjoint_valley_of_succ_hi C hW hV hdisj hltV (ht_eq ▸ htW_mem)
        exact C.subset_isValley_of_inter hW hinter (by omega)
      have hkW_ge : kV ≤ critProc st W := by
        obtain ⟨hk', hle_cur, huncl, B₀, hB₀, hB₀V⟩ := critProc_eligible_of_pos hk
        exact le_critProc_of_eligible ⟨hk', hle_cur,
          fun V' hV' hWV' ↦ huncl V' hV' (hVW.trans hWV'), B₀, hB₀, hB₀V.trans hVW⟩
      have htCW : t ∈ C.set (C.critInterval W) :=
        (C.mem_set_iff_le_crit (by omega) t).mpr (by omega)
      have htrue := hinv2 W hW (by omega) t (Finset.mem_inter.mpr ⟨htCW, htW_mem⟩) pk
        (by dsimp [pk]; omega)
      rw [hnext_false] at htrue
      exact absurd htrue (by decide)

/-! ### Base Case (`RealignInv.init`, `main.tex:859–865`) -/

/-- Base case of Lemma `lemma:invariant`: `RealignState.init C` satisfies `RealignInv`. -/
theorem realignInv_init {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) :
    RealignInv C (RealignState.init C) (RealignState.init C) := by
  have hstair := hasStairProperty_augPattern hfeas C
  have hcritProc_le_crit : ∀ V : TimeInterval I.horizon,
      critProc (RealignState.init C) V ≤ C.critInterval V := by
    intro V
    by_cases h0 : critProc (RealignState.init C) V = 0
    · omega
    · obtain ⟨hk, _, _, B, hB, hBV⟩ :=
        critProc_eligible_of_pos (st := RealignState.init C) (V := V) (by omega)
      let pk : Fin I.numProcs := ⟨critProc (RealignState.init C) V - 1, by omega⟩
      have heng : IsEngagement (augPattern C pk) B.lo := ⟨hB.1 B.lo B.lo_mem_toFinset, hB.2.1⟩
      have h1 : pk.val + 1 ≤ C.crit B.lo := isEngagement_augPattern_le_crit C heng
      have h2 : C.crit B.lo ≤ C.critInterval V := C.crit_le_critInterval (hBV B.lo_mem_toFinset)
      dsimp only [pk] at h1
      omega
  have hinv1 : Invariant1 C (RealignState.init C) := by
    intro V _ hV2 D _ hsec δ hδ hdens
    have hk_le := hcritProc_le_crit V
    have hcm : C.critInterval V ≤ maxBusyCount (pltrSchedule I).busyPattern :=
      C.critInterval_le_maxBusyCount V
    have hdens' : I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤
        (C.critInterval V : ℝ) - (δ : ℝ) := by
      have hle_real : (critProc (RealignState.init C) V : ℝ) ≤ (C.critInterval V : ℝ) := by
        exact_mod_cast hk_le
      linarith
    have hval := lemma_valley I hfeas C (by omega) hcm hδ hsec hdens'
    refine ⟨hval.1, ?_⟩
    have hl : optSup (RealignState.init C) (C.leftValley (C.critInterval V) D) =
        2 * optValleyJobsCount (pltrSchedule I) (C.leftValley (C.critInterval V) D) := by
      cases C.leftValley (C.critInterval V) D <;>
        simp [optSup, optValleyJobsCount_none, optValleyJobsCount_some, RealignState.init]
    have hr : optSup (RealignState.init C) (C.rightValley (C.critInterval V) D) =
        2 * optValleyJobsCount (pltrSchedule I) (C.rightValley (C.critInterval V) D) := by
      cases C.rightValley (C.critInterval V) D <;>
        simp [optSup, optValleyJobsCount_none, optValleyJobsCount_some, RealignState.init]
    rw [hl, hr]
    omega
  have hinv2 : Invariant2 C (RealignState.init C) := by
    intro V _ hV2 t ht p hp
    have hk_le := hcritProc_le_crit V
    have ht_crit : C.critInterval V ≤ C.crit t :=
      (C.mem_set_iff_le_crit (by omega) t).mp (Finset.mem_inter.mp ht).1
    exact lemma_augmented hfeas C (by omega) (by omega)
  refine ⟨rfl, le_rfl, rfl, ?_, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, rfl,
    fun _ _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ h ↦ absurd h (Finset.notMem_empty _),
    fun t p₁ p₂ hle _ hp₂ ↦ hasStairProperty_iff.mp hstair t p₁ p₂ hle hp₂,
    fun t _ p₁ p₂ hle _ hp₂ ↦ hasStairProperty_iff.mp hstair t p₁ p₂ hle hp₂,
    fun _ p hgt ↦ absurd hgt (not_lt_of_ge p.isLt),
    fun t ↦ busyCount_pltr_le_augPattern C t,
    fun t ↦ le_max_left _ _,
    fun t ↦ ?_,
    fun t p hp ↦ ⟨p, hp⟩,
    hinv1, hinv2, hinv1, fun _ _ _ ↦ le_rfl,
    fun _ _ _ ⟨_, h, _⟩ ↦ absurd h (Finset.notMem_empty _)⟩
  · intro V _
    have h0 : closedPastCount (RealignState.init C) V = 0 := by
      simp [closedPastCount, RealignState.init]
    rw [h0]
    simp [RealignState.init]
  · have h0 : totalClosedAt (RealignState.init C) t = 0 := by
      simp [totalClosedAt, RealignState.init]
    omega

/-! ### Single-Step Properties of `closeSlot` and `closeValley` -/

/-- `closeSlot` does not modify processors strictly above `k`. -/
theorem closeSlot_of_gt {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (t : Fin (d + 1)) {p : Fin m} (hgt : k < p.val + 1) :
    closeSlot b k hk hkm t p = b p t := by
  dsimp only [closeSlot]
  split_ifs with h1 h2 h3 h4
  · rfl
  · have : p.val = k - 1 := congrArg Fin.val h2
    omega
  · have hmem := Finset.max'_mem _ h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have : p.val = (Finset.max' _ h3).val := congrArg Fin.val h4
    omega
  · rfl
  · rfl

/-- `closeSlot` always leaves processor `k` busy at `t`. -/
theorem closeSlot_self {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (t : Fin (d + 1)) :
    closeSlot b k hk hkm t ⟨k - 1, by omega⟩ = true := by
  dsimp only [closeSlot]
  by_cases h1 : b ⟨k - 1, by omega⟩ t = true
  · rw [ite_eq_left h1]
    exact h1
  · rw [ite_eq_right h1, ite_eq_left rfl]

/-- `closeSlot` is a no-op at `t` if processor `k` is already busy at `t`. -/
theorem closeSlot_of_busy {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) {t : Fin (d + 1)} (hbusy : b ⟨k - 1, by omega⟩ t = true)
    (p : Fin m) :
    closeSlot b k hk hkm t p = b p t := by
  dsimp only [closeSlot]
  rw [ite_eq_left hbusy]

/-- `closeSlot` never sets a processor strictly below `k` from `false` to `true`. -/
theorem closeSlot_le_of_lt {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (t : Fin (d + 1)) {p : Fin m} (hlt : p.val + 1 < k)
    (htrue : closeSlot b k hk hkm t p = true) :
    b p t = true := by
  dsimp only [closeSlot] at htrue
  by_cases h1 : b ⟨k - 1, by omega⟩ t = true
  · rwa [ite_eq_left h1] at htrue
  · rw [ite_eq_right h1] at htrue
    have hne : p ≠ ⟨k - 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne] at htrue
    by_cases h3 : (Finset.univ.filter fun q : Fin m ↦ q.val < k - 1 ∧ b q t = true).Nonempty
    · rw [dite_eq_left h3] at htrue
      by_cases h4 : p = (Finset.univ.filter fun q : Fin m ↦ q.val < k - 1 ∧ b q t = true).max' h3
      · rw [ite_eq_left h4] at htrue
        cases htrue
      · rwa [ite_eq_right h4] at htrue
    · rwa [dite_eq_right h3] at htrue

/-- Under the stair property on `1 .. k` at slot `t`, a processor `p` with `p.val + 1 < k`
survives `closeSlot` iff processor `p.val + 1` (i.e. 1-indexed `p.val + 2 ≤ k`) was busy at `t`
before `closeSlot`. -/
theorem closeSlot_survive_iff_next_busy {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (t : Fin (d + 1))
    (hstair : ∀ p₁ p₂ : Fin m, p₁ ≤ p₂ → p₂.val + 1 ≤ k → b p₂ t = true → b p₁ t = true)
    {p : Fin m} (hlt : p.val + 1 < k) :
    closeSlot b k hk hkm t p = true ↔ b ⟨p.val + 1, by omega⟩ t = true := by
  let pk : Fin m := ⟨k - 1, by omega⟩
  let pnext : Fin m := ⟨p.val + 1, by omega⟩
  have hp_ne : p ≠ pk := fun h ↦ by have := congrArg Fin.val h; dsimp [pk] at this; omega
  have hp_lt_pnext : p ≤ pnext := Nat.le_succ p.val
  let below : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ q.val < k - 1 ∧ b q t = true
  constructor
  · intro hsurv
    dsimp only [closeSlot] at hsurv
    by_cases hbk : b pk t = true
    · exact hstair pnext pk (show p.val + 1 ≤ k - 1 by omega)
        (show (k - 1) + 1 ≤ k by omega) hbk
    · rw [ite_eq_right hbk, ite_eq_right hp_ne] at hsurv
      by_cases hne : below.Nonempty
      · rw [dite_eq_left hne] at hsurv
        by_cases hmax : p = below.max' hne
        · rw [ite_eq_left hmax] at hsurv
          exact absurd hsurv (by decide)
        · rw [ite_eq_right hmax] at hsurv
          have hp_mem : p ∈ below :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega, hsurv⟩
          have hle_max : p ≤ below.max' hne := Finset.le_max' below p hp_mem
          have hlt_max : p < below.max' hne := lt_of_le_of_ne hle_max hmax
          have hmax_mem : below.max' hne ∈ below := Finset.max'_mem below hne
          have hmax_lt : (below.max' hne).val < k - 1 := (Finset.mem_filter.mp hmax_mem).2.1
          have hmax_busy : b (below.max' hne) t = true := (Finset.mem_filter.mp hmax_mem).2.2
          exact hstair pnext (below.max' hne)
            (show p.val + 1 ≤ (below.max' hne).val by
              have : p.val < (below.max' hne).val := hlt_max; omega)
            (by omega) hmax_busy
      · rw [dite_eq_right hne] at hsurv
        exact absurd ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega, hsurv⟩⟩ hne
  · intro hnext_busy
    have hp_busy : b p t = true :=
      hstair p pnext hp_lt_pnext (show (p.val + 1) + 1 ≤ k by omega) hnext_busy
    dsimp only [closeSlot]
    by_cases hbk : b pk t = true
    · rw [ite_eq_left hbk]
      exact hp_busy
    · rw [ite_eq_right hbk, ite_eq_right hp_ne]
      have hnext_lt : pnext.val < k - 1 := by
        by_contra hge
        have heq : pnext = pk := Fin.ext (show p.val + 1 = k - 1 by
          have : ¬ p.val + 1 < k - 1 := hge; omega)
        have hnb : b pnext t = true := hnext_busy
        rw [heq] at hnb
        exact hbk hnb
      have hnext_mem : pnext ∈ below :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ pnext, hnext_lt, hnext_busy⟩
      have hne : below.Nonempty := ⟨pnext, hnext_mem⟩
      rw [dite_eq_left hne]
      have hne_max : p ≠ below.max' hne := by
        intro heq
        have hle : pnext.val ≤ (below.max' hne).val := Finset.le_max' below pnext hnext_mem
        rw [← heq] at hle
        dsimp [pnext] at hle
        omega
      rw [ite_eq_right hne_max]
      exact hp_busy

/-- `closeSlot` preserves the stair property on processors strictly below `k`. -/
theorem closeSlot_stair_below {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (t : Fin (d + 1))
    (hstair : ∀ p₁ p₂ : Fin m, p₁ ≤ p₂ → p₂.val + 1 < k → b p₂ t = true → b p₁ t = true)
    (p₁ p₂ : Fin m) (hle : p₁ ≤ p₂) (hp₂ : p₂.val + 1 < k)
    (htrue : closeSlot b k hk hkm t p₂ = true) :
    closeSlot b k hk hkm t p₁ = true := by
  let pk : Fin m := ⟨k - 1, by omega⟩
  have hp₁_ne : p₁ ≠ pk := fun h ↦ by
    have hval : p₁.val = k - 1 := congrArg Fin.val h
    have : p₁.val ≤ p₂.val := hle
    omega
  have hp₂_ne : p₂ ≠ pk := fun h ↦ by have := congrArg Fin.val h; dsimp [pk] at this; omega
  have hb₂ : b p₂ t = true := closeSlot_le_of_lt hk hkm t hp₂ htrue
  have hb₁ : b p₁ t = true := hstair p₁ p₂ hle hp₂ hb₂
  let below : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ q.val < k - 1 ∧ b q t = true
  dsimp only [closeSlot] at htrue ⊢
  by_cases hbk : b pk t = true
  · rw [ite_eq_left hbk]
    exact hb₁
  · rw [ite_eq_right hbk, ite_eq_right hp₂_ne] at htrue
    rw [ite_eq_right hbk, ite_eq_right hp₁_ne]
    by_cases hne : below.Nonempty
    · rw [dite_eq_left hne] at htrue ⊢
      have hp₂_ne_max : p₂ ≠ below.max' hne := by
        intro hmax
        rw [ite_eq_left hmax] at htrue
        exact absurd htrue (by decide)
      have hp₂_mem : p₂ ∈ below :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, by omega, hb₂⟩
      have hp₁_ne_max : p₁ ≠ below.max' hne := by
        intro hmax
        have hle_max : p₂ ≤ below.max' hne := Finset.le_max' below p₂ hp₂_mem
        rw [← hmax] at hle_max
        exact hp₂_ne_max (le_antisymm (hmax ▸ hle_max) (hmax ▸ hle))
      rw [ite_eq_right hp₁_ne_max]
      exact hb₁
    · rw [dite_eq_right hne]
      exact hb₁

/-- Effect of `closeSlot` on `busyCount` at a single slot `t`:
- never decreases `busyCount`,
- leaves `busyCount` unchanged unless all processors `1 .. k` were idle at `t`,
- in the all-idle-on-`1 .. k` case, increases `busyCount` by `1` (making `k` the unique busy
  processor among `1 .. k`). -/
theorem busyCount_closeSlot {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (t : Fin (d + 1)) :
    let b' : Fin m → Fin (d + 1) → Bool :=
      fun p s ↦ if s = t then closeSlot b k hk hkm t p else b p s
    (busyCount b t ≤ busyCount b' t) ∧
    ((∃ q : Fin m, q.val + 1 ≤ k ∧ b q t = true) → busyCount b' t = busyCount b t) ∧
    ((∀ q : Fin m, q.val + 1 ≤ k → b q t = false) →
      busyCount b' t =
        ((Finset.univ : Finset (Fin m)).filter fun p ↦ k < p.val + 1 ∧ b p t = true).card + 1) := by
  intro b'
  let pk : Fin m := ⟨k - 1, by omega⟩
  have hb'_eq : ∀ p, b' p t = closeSlot b k hk hkm t p := fun p ↦ by simp [b']
  by_cases hbk : b pk t = true
  · have hsame : busyCount b' t = busyCount b t := by
      rw [busyCount_eq_card, busyCount_eq_card]
      congr 1
      ext p
      simp [hb'_eq, closeSlot_of_busy hk hkm hbk]
    refine ⟨le_of_eq hsame.symm, fun _ ↦ hsame, fun hall ↦ ?_⟩
    have := hall pk (by dsimp [pk]; omega)
    rw [hbk] at this
    exact absurd this (by decide)
  · let below : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ q.val < k - 1 ∧ b q t = true
    by_cases hne : below.Nonempty
    · let qMax := below.max' hne
      have hqMax_mem : qMax ∈ below := Finset.max'_mem below hne
      have hqMax_lt : qMax.val < k - 1 := (Finset.mem_filter.mp hqMax_mem).2.1
      have hqMax_busy : b qMax t = true := (Finset.mem_filter.mp hqMax_mem).2.2
      have hqMax_ne : qMax ≠ pk := fun h ↦ by have := congrArg Fin.val h; dsimp [pk] at this; omega
      have hset : (Finset.univ.filter fun p : Fin m ↦ b' p t = true) =
          insert pk ((Finset.univ.filter fun p : Fin m ↦ b p t = true).erase qMax) := by
        ext p
        simp only [hb'_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        dsimp only [closeSlot]
        rw [ite_eq_right hbk]
        by_cases hppk : p = pk
        · rw [hppk, ite_eq_left rfl]
          simp
        · rw [ite_eq_right hppk, dite_eq_left hne]
          by_cases hpq : p = qMax
          · rw [hpq, ite_eq_left rfl]
            simp [hqMax_ne]
          · rw [ite_eq_right hpq]
            simp [hppk, hpq]
      have hcard_eq : busyCount b' t = busyCount b t := by
        rw [busyCount_eq_card, busyCount_eq_card, hset]
        have hnot_mem : pk ∉ (Finset.univ.filter fun p : Fin m ↦ b p t = true).erase qMax := by
          simp [hbk]
        have hq_mem : qMax ∈ Finset.univ.filter fun p : Fin m ↦ b p t = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ qMax, hqMax_busy⟩
        rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_of_mem hq_mem]
        have hpos : 0 < (Finset.univ.filter fun p : Fin m ↦ b p t = true).card :=
          Finset.card_pos.mpr ⟨qMax, hq_mem⟩
        omega
      refine ⟨le_of_eq hcard_eq.symm, fun _ ↦ hcard_eq, fun hall ↦ ?_⟩
      have := hall qMax (by omega)
      rw [hqMax_busy] at this
      exact absurd this (by decide)
    · have hall_false : ∀ q : Fin m, q.val + 1 ≤ k → b q t = false := by
        intro q hqk
        by_cases hqeq : q = pk
        · subst hqeq
          exact Bool.eq_false_iff.mpr hbk
        · by_contra hnot
          have htrue : b q t = true := Bool.eq_true_of_not_eq_false hnot
          have hqlt : q.val < k - 1 := by
            have hne_val : q.val ≠ pk.val := fun h ↦ hqeq (Fin.ext h)
            dsimp [pk] at hne_val
            omega
          exact hne ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqlt, htrue⟩⟩
      have hset : (Finset.univ.filter fun p : Fin m ↦ b' p t = true) =
          insert pk (Finset.univ.filter fun p : Fin m ↦ k < p.val + 1 ∧ b p t = true) := by
        ext p
        simp only [hb'_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        dsimp only [closeSlot]
        rw [ite_eq_right hbk]
        by_cases hppk : p = pk
        · rw [hppk, ite_eq_left rfl]
          simp
        · rw [ite_eq_right hppk, dite_eq_right hne]
          constructor
          · intro hp_true
            right
            refine ⟨?_, hp_true⟩
            by_contra hle
            have hf := hall_false p (by omega)
            rw [hf] at hp_true
            exact absurd hp_true (by decide)
          · rintro (h | ⟨_, hp_true⟩)
            · exact absurd h hppk
            · exact hp_true
      have hnot_mem : pk ∉ Finset.univ.filter fun p : Fin m ↦ k < p.val + 1 ∧ b p t = true := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pk, not_and]
        intro hgt
        omega
      have hcard_eq : busyCount b' t =
          ((Finset.univ : Finset (Fin m)).filter fun p ↦
            k < p.val + 1 ∧ b p t = true).card + 1 := by
        rw [busyCount_eq_card, hset, Finset.card_insert_of_notMem hnot_mem]
      have hcard_b : busyCount b t =
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ k < p.val + 1 ∧ b p t = true).card := by
        rw [busyCount_eq_card]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hp
          refine ⟨?_, hp⟩
          by_contra hle
          have hf := hall_false p (by omega)
          rw [hf] at hp
          exact absurd hp (by decide)
        · exact And.right
      refine ⟨by omega, ?_, fun _ ↦ hcard_eq⟩
      rintro ⟨q, hqk, hqb⟩
      have := hall_false q hqk
      rw [hqb] at this
      exact absurd this (by decide)


/-- Pointwise busy pattern after `closeValley`. -/
theorem closeValley_busy {J : Type*} {I : Instance J} (st : RealignState I) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon)
    (p : Fin I.numProcs) (t : Fin (I.horizon + 1)) :
    (closeValley st k hk hkm V).busy p t =
      if t ∈ V.toFinset then closeSlot st.busy k hk hkm t p else st.busy p t := by rfl

/-- Supply is unchanged by `closeValley`. -/
theorem closeValley_sup {J : Type*} {I : Instance J} (st : RealignState I) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon) :
    (closeValley st k hk hkm V).sup = st.sup := by rfl

/-- Active processor is unchanged by `closeValley`. -/
theorem closeValley_curProc {J : Type*} {I : Instance J} (st : RealignState I) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon) :
    (closeValley st k hk hkm V).curProc = st.curProc := by rfl

/-- Closed-valley table after `closeValley`. -/
theorem closeValley_closedOn {J : Type*} {I : Instance J} (st : RealignState I) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon) :
    (closeValley st k hk hkm V).closedOn =
      Function.update st.closedOn k (insert V (st.closedOn k)) := by rfl

/-- Busy pattern is unchanged by `finishProc`. -/
theorem finishProc_busy {J : Type*} {I : Instance J} (st : RealignState I) :
    (finishProc st).busy = st.busy := by rfl

/-- Closed-valley table is unchanged by `finishProc`. -/
theorem finishProc_closedOn {J : Type*} {I : Instance J} (st : RealignState I) :
    (finishProc st).closedOn = st.closedOn := by rfl

/-- Active processor after `finishProc`. -/
theorem finishProc_curProc {J : Type*} {I : Instance J} (st : RealignState I) :
    (finishProc st).curProc = st.curProc - 1 := by rfl

/-- Supply after `finishProc`. -/
theorem finishProc_sup {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) :
    (finishProc st).sup V =
      if ∃ V' ∈ st.closedOn st.curProc, (V'.toFinset ∩ V.toFinset).Nonempty then
        st.sup V - 1
      else st.sup V := by rfl

/-- Card formula for `totalClosedAt`. -/
theorem totalClosedAt_eq_card {J : Type*} {I : Instance J} (st : RealignState I)
    (t : Fin (I.horizon + 1)) :
    totalClosedAt st t =
      ((Finset.Icc 1 I.numProcs).filter fun j ↦
        ∃ V' ∈ st.closedOn j, t ∈ V'.toFinset).card := by rfl

/-- Card formula for `closedPastCount`. -/
theorem closedPastCount_eq_card {J : Type*} {I : Instance J} (st : RealignState I)
    (V : TimeInterval I.horizon) :
    closedPastCount st V =
      ((Finset.Icc (st.curProc + 1) I.numProcs).filter fun j ↦
        ∃ W ∈ st.closedOn j, (W.toFinset ∩ V.toFinset).Nonempty).card := by rfl

/-- Busy pattern of `RealignState.init`. -/
theorem RealignState.init_busy {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) : (RealignState.init C).busy = augPattern C := by rfl

/-- Initial `curProc` of `RealignState.init`. -/
theorem RealignState.init_curProc {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) : (RealignState.init C).curProc = I.numProcs := by rfl

/-- Initial `closedOn` of `RealignState.init`. -/
theorem RealignState.init_closedOn {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (k : ℕ) : (RealignState.init C).closedOn k = ∅ := by rfl

/-- Initial `sup` of `RealignState.init`. -/
theorem RealignState.init_sup {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (V : TimeInterval I.horizon) :
    (RealignState.init C).sup V = 2 * (valleyJobs (pltrSchedule I) V).card := by rfl

attribute [nolint defsWithUnderscore]
  augPattern RealignState.busy RealignState.sup RealignState.curProc RealignState.closedOn
  RealignState.init optSup closeSlot closeValley finishProc IsEligibleProc
  instDecidableIsEligibleProc critProc totalClosedAt closedPastCount
  Invariant1 Invariant2 Invariant3

end Papers.arxiv_2307_00949

end
