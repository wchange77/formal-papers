module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.ProtocolInv

/-!
# Fast-Path Recovery (Lemmas 1 and 5) and Trace Monotonicity

Proves **Lemma 1** (`fastTask_fastPath_recovery`, `main.tex:485-505`) and **Lemma 5**
(`fastObject_fastPath_recovery`, `main.tex:822-843`), together with ballot-0 vote uniqueness
(`twoB0_unique_of_validTrace`), fast-decision uniqueness (`fastChosen_unique`), and monotonicity
helpers for the Figure 1 protocol.

## Main results

* `fastTask_fastPath_recovery`, `fastObject_fastPath_recovery`: Lemmas 1 and 5.
* `twoB0_unique_of_validTrace`, `fastChosen_unique`: ballot-0 vote and fast-decision uniqueness.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Part 1: Finset Intersection & `chooseProposal` Helpers -/

private theorem card_inter_ge_sub {P : Type*} [Fintype P] [DecidableEq P]
    (A B : Finset P) {a b : ℕ} (ha : a ≤ A.card) (hb : b ≤ B.card) :
    a + b - Fintype.card P ≤ (A ∩ B).card := by
  have hun : (A ∪ B).card ≤ Fintype.card P := Finset.card_le_univ _
  have hiu := Finset.card_union_add_card_inter A B
  omega

/-- Auxiliary lemma `inter_nonempty_of_card_gt` for protocol safety. -/
theorem inter_nonempty_of_card_gt {P : Type*} [Fintype P] [DecidableEq P]
    (A B : Finset P) (h : Fintype.card P < A.card + B.card) : (A ∩ B).Nonempty := by
  have hge := card_inter_ge_sub A B (le_refl A.card) (le_refl B.card)
  exact Finset.card_pos.mp (by omega)

private theorem union_eq_univ_of_card_ge {P : Type*} [Fintype P] [DecidableEq P]
    {A B : Finset P} (h : Fintype.card P ≤ (A ∪ B).card) : A ∪ B = Finset.univ :=
  Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)

/-- Auxiliary lemma `le_maxVBalIn` for protocol safety. -/
theorem le_maxVBalIn {P V : Type*}
    {Q : Finset P} {entry : P → Option (OneBEntry P V)} {q : P} (hq : q ∈ Q)
    {r : OneBEntry P V} (hr : entry q = some r) :
    r.vbal ≤ maxVBalIn Q entry := by
  have hle : (match entry q with | some r' => r'.vbal | none => 0) ≤ maxVBalIn Q entry :=
    Finset.le_sup (f := fun q' => match entry q' with | some r' => r'.vbal | none => 0) hq
  rwa [hr] at hle

/-- Auxiliary lemma `exists_eq_maxVBalIn` for protocol safety. -/
theorem exists_eq_maxVBalIn {P V : Type*}
    {Q : Finset P} {entry : P → Option (OneBEntry P V)} (hpos : 0 < maxVBalIn Q entry) :
    ∃ q ∈ Q, ∃ r, entry q = some r ∧ r.vbal = maxVBalIn Q entry := by
  have hne : Q.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [maxVBalIn_eq_sup, hemp, Finset.sup_empty] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨q, hq, hmax⟩ := Finset.exists_mem_eq_sup Q hne
    (fun q' => match entry q' with | some r' => r'.vbal | none => 0)
  change maxVBalIn Q entry = (match entry q with | some r' => r'.vbal | none => 0) at hmax
  cases hr : entry q with
  | none => rw [hr] at hmax; dsimp only at hmax; omega
  | some r => rw [hr] at hmax; exact ⟨q, hq, r, hr, hmax.symm⟩

private theorem fastVoteCount_eq_card_filter {P V : Type*} [DecidableEq P] [DecidableEq V]
    (Q : Finset P) (entry : P → Option (OneBEntry P V)) (v : V) :
    fastVoteCount Q entry v =
      ((filteredFastSet Q entry).filter fun q =>
        (match entry q with | some r => decide (r.val = some v) | none => false) = true).card :=
  rfl

private theorem fastVoteCount_add_le {P V : Type*} [DecidableEq P] [DecidableEq V]
    (Q : Finset P) (entry : P → Option (OneBEntry P V)) {v w : V} (hne : w ≠ v) :
    fastVoteCount Q entry w + fastVoteCount Q entry v ≤ Q.card := by
  let R := filteredFastSet Q entry
  let Sw := R.filter fun q =>
    (match entry q with | some r => decide (r.val = some w) | none => false) = true
  let Sv := R.filter fun q =>
    (match entry q with | some r => decide (r.val = some v) | none => false) = true
  have hdisj : Disjoint Sw Sv := by
    rw [Finset.disjoint_left]
    intro q hqw hqv
    simp only [Sw, Sv, Finset.mem_filter] at hqw hqv
    cases he : entry q with
    | none => simp [he] at hqw
    | some r =>
      simp only [he, decide_eq_true_eq] at hqw hqv
      have hvw : some w = some v := hqw.2.symm.trans hqv.2
      injection hvw with hvw'
      exact hne hvw'
  have hsub : Sw ∪ Sv ⊆ Q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hw | hv
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  calc fastVoteCount Q entry w + fastVoteCount Q entry v
      = (Sw ∪ Sv).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Q.card := Finset.card_le_card hsub

/-! ### Part 2: Lemmas 1 and 5 (Fast-Path Recovery for Tasks and Objects) -/

/-- Shared structural core of **Lemma 1** (`main.tex:485-505`) and **Lemma 5**
(`main.tex:822-843`): whenever `FastChosen u p v` holds, `Q` is a `1B` quorum of size `n - f`
with no reported decisions and `maxVBalIn = 0`, we have:
1. `n - f - e ≤ fastVoteCount Q entry v` and `v ∈ fastValsIn Q entry`;
2. if `fastVoteCount Q entry v = n - f - e`, then every `w ∈ fastValsIn Q entry` satisfies
   `w = v` (when `isObj = true`) or `w ≤ v` (when `isObj = false`). -/
private theorem fastPath_recovery_core {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {v : V} (hfc : FastChosen u p v)
    {b : ℕ} {Q : Finset P} {entry : P → Option (OneBEntry P V)}
    (hQ_card : Q.card = Fintype.card P - f)
    (hQ_some : ∀ q ∈ Q, (entry q).isSome = true)
    (hentry : ∀ q ∈ Q, ∀ r, entry q = some r → SentOneB u q b r)
    (hdec : decidedValsIn Q entry = ∅) (hmax : maxVBalIn Q entry = 0) :
    Fintype.card P - f - e ≤ fastVoteCount Q entry v ∧
    v ∈ fastValsIn Q entry ∧
    (fastVoteCount Q entry v = Fintype.card P - f - e →
      ∀ w ∈ fastValsIn Q entry, if isObj then w = v else w ≤ v) := by
  let n := Fintype.card P
  let S := FastVoteSet u p v
  have hfc_s := hinv.fastChosen_sound p v hfc
  have hS_card : n - e ≤ S.card := hfc_s.1
  -- First, `p ∉ Q`, otherwise `p`'s `1B` would report `decided = some v`.
  have hp_not_Q : p ∉ Q := by
    intro hpQ
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hQ_some p hpQ)
    have h1b := hinv.oneB_sound p b r (hentry p hpQ r hr)
    have hdec_v : r.decided = some v := h1b.2.2.2.2.2.2.2.2.1 v hfc
    have hv_in : v ∈ decidedValsIn Q entry :=
      mem_decidedValsIn_iff.mpr ⟨p, hpQ, r, hr, hdec_v⟩
    rw [hdec] at hv_in; exact Finset.notMem_empty v hv_in
  -- Every `q ∈ Q ∩ S` is in `filteredFastSet Q entry` and reports `val = some v`.
  let Sv := (filteredFastSet Q entry).filter fun q =>
    (match entry q with | some r => decide (r.val = some v) | none => false) = true
  have hQS_sub : Q ∩ S ⊆ Sv := by
    intro q hq
    obtain ⟨hqQ, hqS⟩ := Finset.mem_inter.mp hq
    have hqp : q ≠ p := fun h => hp_not_Q (h ▸ hqQ)
    have hqS' := (mem_fastVoteSet_iff.mp hqS)
    have h2b : SentTwoB u q 0 v p := hqS'.resolve_left hqp
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hQ_some q hqQ)
    have h1b := hinv.oneB_sound q b r (hentry q hqQ r hr)
    have hr_dec : r.decided = none := by
      cases hd : r.decided with
      | none => rfl
      | some w =>
        have hw_in : w ∈ decidedValsIn Q entry :=
          mem_decidedValsIn_iff.mpr ⟨q, hqQ, r, hr, hd⟩
        rw [hdec] at hw_in; exact False.elim (Finset.notMem_empty w hw_in)
    have hr_vbal : r.vbal = 0 := by
      have hle := le_maxVBalIn hqQ hr; omega
    have hvote := h1b.2.2.2.2.2.2.2.1 v p h2b
    rcases hvote with hdis | hpos | ⟨_, hr_val, hr_pr⟩
    · rw [hr_dec] at hdis; cases hdis
    · omega
    · simp only [Sv, Finset.mem_filter, mem_filteredFastSet_iff]
      exact ⟨⟨hqQ, r, p, hr, hr_pr, hp_not_Q⟩, by simp [hr, hr_val]⟩
  -- Cardinality lower bound `n - f - e ≤ |Q ∩ S| ≤ fastVoteCount Q entry v`.
  have hQS_ge : n - f - e ≤ (Q ∩ S).card := by
    have h1 := card_inter_ge_sub Q S (le_of_eq hQ_card.symm) hS_card
    omega
  have hcnt_ge : n - f - e ≤ fastVoteCount Q entry v :=
    hQS_ge.trans (Finset.card_le_card hQS_sub)
  have hpos_diff : 1 ≤ n - f - e := by omega
  have hv_mem : v ∈ fastValsIn Q entry := by
    have hSv_pos : 0 < Sv.card := by
      have : n - f - e ≤ Sv.card := hcnt_ge
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hSv_pos
    have hq' := Finset.mem_filter.mp hq
    obtain ⟨hqQ, r, pr, hr, hpr, hpr_not⟩ := mem_filteredFastSet_iff.mp hq'.1
    have hr_val : r.val = some v := by simpa [hr] using hq'.2
    exact mem_fastValsIn_iff.mpr ⟨q, hq'.1, r, hr, hr_val⟩
  refine ⟨hcnt_ge, hv_mem, ?_⟩
  intro hcnt_eq w hw
  have hQS_eq : (Q ∩ S).card = n - f - e :=
    le_antisymm ((Finset.card_le_card hQS_sub).trans (le_of_eq hcnt_eq)) hQS_ge
  have hQUS_ge : n ≤ (Q ∪ S).card := by
    have hiu := Finset.card_union_add_card_inter Q S
    omega
  have hQUS_univ : Q ∪ S = Finset.univ := union_eq_univ_of_card_ge hQUS_ge
  -- Pick a witness `q₀ ∈ R` voting `w` with proposer `pr ∉ Q`.
  obtain ⟨q₀, hq₀R, r₀, hr₀, hr₀_val⟩ := mem_fastValsIn_iff.mp hw
  obtain ⟨hq₀Q, r₀', pr, hr₀', hpr, hpr_not_Q⟩ := mem_filteredFastSet_iff.mp hq₀R
  have hr_eq : r₀' = r₀ := Option.some.inj (hr₀'.symm.trans hr₀)
  rcases hr_eq with rfl
  have h1b₀ := hinv.oneB_sound q₀ b r₀' (hentry q₀ hq₀Q r₀' hr₀')
  have hr₀_dec : r₀'.decided = none := by
    cases hd : r₀'.decided with
    | none => rfl
    | some z =>
      have hz : z ∈ decidedValsIn Q entry := mem_decidedValsIn_iff.mpr ⟨q₀, hq₀Q, r₀', hr₀', hd⟩
      rw [hdec] at hz; exact False.elim (Finset.notMem_empty z hz)
  have hr₀_vbal : r₀'.vbal = 0 := by have := le_maxVBalIn hq₀Q hr₀'; omega
  obtain ⟨pr', hpr', h2b₀⟩ := h1b₀.2.2.2.2.2.2.1 hr₀_dec hr₀_vbal w hr₀_val
  have hpr_eq : pr = pr' := Option.some.inj (hpr.symm.trans hpr')
  rcases hpr_eq with rfl
  have hinit_pr : (u.proc pr).initial = some w :=
    hinv.propose_sound pr w (hinv.twoB0_sound q₀ w pr h2b₀).1
  -- Since `Q ∪ S = univ` and `pr ∉ Q`, we have `pr ∈ S = FastVoteSet u p v`.
  have hpr_in_S : pr ∈ S := by
    have hun : pr ∈ Q ∪ S := by rw [hQUS_univ]; exact Finset.mem_univ pr
    exact (Finset.mem_union.mp hun).resolve_left hpr_not_Q
  by_cases hprp : pr = p
  · subst hprp
    have hwv : some w = some v := hinit_pr.symm.trans hfc_s.2.1
    injection hwv with hwv'
    cases isObj <;> simp [hwv']
  · have hpr' := mem_fastVoteSet_iff.mp hpr_in_S
    have h2b_pr : SentTwoB u pr 0 v p := hpr'.resolve_left hprp
    have hguard := (hinv.twoB0_sound pr v p h2b_pr).2.2.2 w hinit_pr
    cases isObj with
    | true => simpa using hguard.symm
    | false => simpa using hguard

/-- **Lemma 1 (`lem:fast-path-rec`, `main.tex:485-505`)**: Fast-path recovery for the consensus
task protocol (`isObj = false`). Under `2 * e + f ≤ |Π|`, `2 * f + 1 ≤ |Π|`, `e ≤ f`, if some
process `p` has fast-decided `v` in state `u`, then on any `1B` quorum `Q` of size `|Π| - f`
with no reported decisions and `maxVBalIn = 0`, `chooseProposal` returns `some v`. -/
theorem fastTask_fastPath_recovery {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    (hef_n : 2 * e + f ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {u : ProtoState P V} (hinv : StateInv false ord f e u)
    {p : P} {v : V} (hfc : FastChosen u p v)
    {b : ℕ} {Q : Finset P} {entry : P → Option (OneBEntry P V)}
    (hQ_card : Q.card = Fintype.card P - f)
    (hQ_some : ∀ q ∈ Q, (entry q).isSome = true)
    (hentry : ∀ q ∈ Q, ∀ r, entry q = some r → SentOneB u q b r)
    (hdec : decidedValsIn Q entry = ∅) (hmax : maxVBalIn Q entry = 0)
    (init kv : Option V) :
    chooseProposal false f e Q entry init kv = some v := by
  obtain ⟨hcnt_ge, hv_mem, htie⟩ :=
    fastPath_recovery_core hf hef hinv hfc hQ_card hQ_some hentry hdec hmax
  rw [chooseProposal_of_maxVBal_zero false f e Q entry init kv (by simp [hdec]) (by omega)]
  dsimp only []
  let gtVals := (fastValsIn Q entry).filter fun w =>
    Fintype.card P - f - e < fastVoteCount Q entry w
  by_cases hgt_v : Fintype.card P - f - e < fastVoteCount Q entry v
  · have hv_in_gt : v ∈ gtVals := Finset.mem_filter.mpr ⟨hv_mem, hgt_v⟩
    have hgt_ne : ((fastValsIn Q entry).filter fun w =>
        Fintype.card P - f - e < fastVoteCount Q entry w).Nonempty := ⟨v, hv_in_gt⟩
    have hgt_eq : gtVals = {v} := by
      ext w
      simp only [gtVals, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hgt_w⟩
        by_contra hne
        have hadd := fastVoteCount_add_le Q entry hne
        omega
      · rintro rfl; exact ⟨hv_mem, hgt_v⟩
    simp only [hgt_ne, ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun w hw => by
        have hw' : w ∈ gtVals := hw
        rw [hgt_eq, Finset.mem_singleton] at hw'
        exact le_of_eq hw'
    · exact Finset.le_max' _ _ hv_in_gt
  · have hcnt_eq : fastVoteCount Q entry v = Fintype.card P - f - e := by omega
    have hgt_empty : ¬ ((fastValsIn Q entry).filter fun w =>
        Fintype.card P - f - e < fastVoteCount Q entry w).Nonempty := by
      rintro ⟨w, hw⟩
      have hw' := Finset.mem_filter.mp hw
      have hne : w ≠ v := by intro h; subst h; omega
      have hadd := fastVoteCount_add_le Q entry hne
      omega
    simp only [hgt_empty, ↓reduceDIte]
    let eqVals := (fastValsIn Q entry).filter fun w =>
      fastVoteCount Q entry w = Fintype.card P - f - e
    have hv_in_eq : v ∈ eqVals := Finset.mem_filter.mpr ⟨hv_mem, hcnt_eq⟩
    have heq_ne : ((fastValsIn Q entry).filter fun w =>
        fastVoteCount Q entry w = Fintype.card P - f - e).Nonempty := ⟨v, hv_in_eq⟩
    simp only [heq_ne, ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun w hw => by
        simpa using htie hcnt_eq w (Finset.mem_filter.mp hw).1
    · exact Finset.le_max' _ _ hv_in_eq

/-- **Lemma 5 (`lem:fast-path-rec-obj`, `main.tex:822-843`)**: Fast-path recovery for the consensus
object protocol (`isObj = true`). Under the strictly tighter threshold `2 * e + f - 1 ≤ |Π|`,
`2 * f + 1 ≤ |Π|`, `e ≤ f`, any fast-path object decision for `v` is recovered by `chooseProposal`
on any `1B` quorum of size `|Π| - f` with no reported decisions and `maxVBalIn = 0`. -/
theorem fastObject_fastPath_recovery {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    (hef_n : 2 * e + f - 1 ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {u : ProtoState P V} (hinv : StateInv true ord f e u)
    {p : P} {v : V} (hfc : FastChosen u p v)
    {b : ℕ} {Q : Finset P} {entry : P → Option (OneBEntry P V)}
    (hQ_card : Q.card = Fintype.card P - f)
    (hQ_some : ∀ q ∈ Q, (entry q).isSome = true)
    (hentry : ∀ q ∈ Q, ∀ r, entry q = some r → SentOneB u q b r)
    (hdec : decidedValsIn Q entry = ∅) (hmax : maxVBalIn Q entry = 0)
    (init kv : Option V) :
    chooseProposal true f e Q entry init kv = some v := by
  obtain ⟨hcnt_ge, hv_mem, htie⟩ :=
    fastPath_recovery_core hf hef hinv hfc hQ_card hQ_some hentry hdec hmax
  rw [chooseProposal_of_maxVBal_zero true f e Q entry init kv (by simp [hdec]) (by omega)]
  dsimp only []
  let gtVals := (fastValsIn Q entry).filter fun w =>
    Fintype.card P - f - e < fastVoteCount Q entry w
  by_cases hgt_v : Fintype.card P - f - e < fastVoteCount Q entry v
  · have hv_in_gt : v ∈ gtVals := Finset.mem_filter.mpr ⟨hv_mem, hgt_v⟩
    have hgt_ne : gtVals.Nonempty := ⟨v, hv_in_gt⟩
    have hgt_eq : gtVals = {v} := by
      ext w
      simp only [gtVals, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hgt_w⟩
        by_contra hne
        have hadd := fastVoteCount_add_le Q entry hne
        omega
      · rintro rfl; exact ⟨hv_mem, hgt_v⟩
    have hgt_ne' : ((fastValsIn Q entry).filter fun w =>
        Fintype.card P - f - e < fastVoteCount Q entry w).Nonempty := hgt_ne
    simp only [hgt_ne', ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun w hw => by
        have hw' : w ∈ gtVals := hw
        rw [hgt_eq, Finset.mem_singleton] at hw'
        exact le_of_eq hw'
    · exact Finset.le_max' _ _ hv_in_gt
  · have hcnt_eq : fastVoteCount Q entry v = Fintype.card P - f - e := by omega
    -- In the object protocol, `fastVoteCount v = n - f - e` forces EVERY `w ∈ fastValsIn` to `v`!
    have hall_v : ∀ w ∈ fastValsIn Q entry, w = v := fun w hw => by
      simpa using htie hcnt_eq w hw
    have hgt_empty : ¬ ((fastValsIn Q entry).filter fun w =>
        Fintype.card P - f - e < fastVoteCount Q entry w).Nonempty := by
      rintro ⟨w, hw⟩
      have hw' := Finset.mem_filter.mp hw
      have hwv := hall_v w hw'.1
      subst hwv; omega
    simp only [hgt_empty, ↓reduceDIte]
    let eqVals := (fastValsIn Q entry).filter fun w =>
      fastVoteCount Q entry w = Fintype.card P - f - e
    have hv_in_eq : v ∈ eqVals := Finset.mem_filter.mpr ⟨hv_mem, hcnt_eq⟩
    have heq_ne : ((fastValsIn Q entry).filter fun w =>
        fastVoteCount Q entry w = Fintype.card P - f - e).Nonempty := ⟨v, hv_in_eq⟩
    have heq_eq : eqVals = {v} := by
      ext w
      simp only [eqVals, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hw => hall_v w hw.1, fun h => h ▸ ⟨hv_mem, hcnt_eq⟩⟩
    simp only [heq_ne, ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun w hw => by
        have hw' : w ∈ eqVals := hw
        rw [heq_eq, Finset.mem_singleton] at hw'
        exact le_of_eq hw'
    · exact Finset.le_max' _ _ hv_in_eq

/-! ### Part 3: Ballot-0 Uniqueness, Monotonicity, and Lemma 4 (`proto_lock_invariant`) -/

/-- Along any valid trace starting with empty `sent`, each process `q` emits at most one
ballot-0 vote `2B(0, w)` (uniqueness of both value `w` and destination `r`). -/
theorem twoB0_unique_of_validTrace {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u₀ : ProtoState P V} (hinv0 : StateInv isObj ord f e u₀) (hsent0 : u₀.sent = [])
    {tr : List (ProtoAct P V)} (hv : ValidTrace isObj ord Δ f e u₀ tr) :
    ∀ q w₁ w₂ r₁ r₂,
      SentTwoB (runTrace isObj ord Δ f e u₀ tr) q 0 w₁ r₁ →
      SentTwoB (runTrace isObj ord Δ f e u₀ tr) q 0 w₂ r₂ →
      w₁ = w₂ ∧ r₁ = r₂ := by
  -- Prove the inductive property directly by induction on `tr`.
  suffices ∀ (u : ProtoState P V), StateInv isObj ord f e u →
      (∀ q w₁ w₂ r₁ r₂, SentTwoB u q 0 w₁ r₁ → SentTwoB u q 0 w₂ r₂ → w₁ = w₂ ∧ r₁ = r₂) →
      ∀ (tr' : List (ProtoAct P V)), ValidTrace isObj ord Δ f e u tr' →
      ∀ q w₁ w₂ r₁ r₂,
        SentTwoB (runTrace isObj ord Δ f e u tr') q 0 w₁ r₁ →
        SentTwoB (runTrace isObj ord Δ f e u tr') q 0 w₂ r₂ →
        w₁ = w₂ ∧ r₁ = r₂ by
    exact this u₀ hinv0 (fun _ _ _ _ _ ⟨_, hm, _⟩ => by rw [hsent0] at hm; cases hm) tr hv
  intro u hinv hu tr'
  induction tr' generalizing u with
  | nil => exact fun _ => hu
  | cons a rest ih =>
    intro htr'
    refine ih _ (stateInv_step hinv htr'.1) ?_ htr'.2
    intro q w₁ w₂ r₁ r₂ h1 h2
    -- Only `.recv p t src (.propose v)` with `(u.proc p).val = none` emits any `.twoB 0 _`.
    have hno_twoB0_out : ∀ {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V}
        {fv : Option V}, (∀ pair ∈ out.outgoing, ∀ w, pair.2 ≠ .twoB 0 w) →
        ∀ q' w' r', SentTwoB (applyProtoOut u p t out fv) q' 0 w' r' → SentTwoB u q' 0 w' r' := by
      intro p t out fv hno q' w' r' ⟨pkt, hm, a1, a2, a3⟩
      rcases List.mem_append.mp hm with h_old | h_new
      · exact ⟨pkt, h_old, a1, a2, a3⟩
      · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h_new
        exact False.elim (hno _ ho w' a3)
    cases a with
    | tick p t =>
      have hno : ∀ pair ∈ (fastOnTick isObj ord Δ e p t (u.proc p)).outgoing,
          ∀ w, pair.2 ≠ .twoB 0 w := by
        intro pair hp w
        by_cases hstart : !isObj ∧ !(u.proc p).started
        · have hobj : isObj = false := by cases isObj <;> simp at hstart ⊢
          have hst : (u.proc p).started = false := by
            cases h : (u.proc p).started <;> simp [h] at hstart ⊢
          subst hobj
          rw [fastOnTick_task_not_started ord Δ e p t (u.proc p) hst] at hp
          cases hi : (u.proc p).initial with
          | none => simp [hi] at hp
          | some v =>
            rw [hi] at hp; dsimp only [] at hp; split_ifs at hp
            · rcases List.mem_append.mp hp with h1' | h2'
              · rw [((mem_broadcastOthers_iff ord p _ _).mp h1').2]; intro h; cases h
              · rw [((mem_broadcastOthers_iff ord p _ _).mp h2').2]; intro h; cases h
            · rw [((mem_broadcastOthers_iff ord p _ _).mp hp).2]; intro h; cases h
        · rw [fastOnTick_of_not_start isObj ord Δ e p t (u.proc p) hstart] at hp
          split_ifs at hp
          · rcases List.mem_append.mp hp with h1' | h2'
            · rw [((mem_broadcastOthers_iff ord p _ _).mp h1').2]; intro h; cases h
            · rw [(mem_broadcastAll_iff ord _ _).mp h2']; intro h; cases h
          · rw [((mem_broadcastOthers_iff ord p _ _).mp hp).2]; intro h; cases h
          · cases hp
      exact hu q w₁ w₂ r₁ r₂ (hno_twoB0_out hno q w₁ r₁ h1) (hno_twoB0_out hno q w₂ r₂ h2)
    | propose p t v =>
      have hno : ∀ pair ∈ (fastOnPropose ord e p t v (u.proc p)).outgoing,
          ∀ w, pair.2 ≠ .twoB 0 w := by
        intro pair hp w
        cases hv : (u.proc p).val with
        | none =>
          rw [fastOnPropose_of_val_none ord e p t v (u.proc p) hv] at hp
          split_ifs at hp
          · rcases List.mem_append.mp hp with h12 | h3'
            · rcases List.mem_append.mp h12 with h1' | h2'
              · rw [((mem_broadcastOthers_iff ord p _ _).mp h1').2]; intro h; cases h
              · rw [((mem_broadcastOthers_iff ord p _ _).mp h2').2]; intro h; cases h
            · rw [((mem_broadcastOthers_iff ord p _ _).mp h3').2]; intro h; cases h
          · rcases List.mem_append.mp hp with h1' | h2'
            · rw [((mem_broadcastOthers_iff ord p _ _).mp h1').2]; intro h; cases h
            · rw [((mem_broadcastOthers_iff ord p _ _).mp h2').2]; intro h; cases h
        | some v0 =>
          rw [fastOnPropose_of_val_some ord e p t v v0 (u.proc p) hv] at hp
          rw [((mem_broadcastOthers_iff ord p _ _).mp hp).2]; intro h; cases h
      have h1' : SentTwoB u q 0 w₁ r₁ := by
        obtain ⟨pkt, hm, a1, a2, a3⟩ := h1
        rcases List.mem_append.mp hm with h_old | h_new
        · exact ⟨pkt, h_old, a1, a2, a3⟩
        · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h_new
          exact False.elim (hno _ ho w₁ a3)
      have h2' : SentTwoB u q 0 w₂ r₂ := by
        obtain ⟨pkt, hm, a1, a2, a3⟩ := h2
        rcases List.mem_append.mp hm with h_old | h_new
        · exact ⟨pkt, h_old, a1, a2, a3⟩
        · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h_new
          exact False.elim (hno _ ho w₂ a3)
      exact hu q w₁ w₂ r₁ r₂ h1' h2'
    | recv p t src msg =>
      cases msg with
      | propose v =>
        rw [sentTwoB_iff, stepProto_recv] at h1 h2
        dsimp only [] at h1 h2
        rw [fastOnRecv_propose] at h1 h2
        dsimp only [] at h1 h2
        rw [applyProtoOut_sent] at h1 h2
        split_ifs at h1 h2
        all_goals
          first
          | (rename_i hcond
             have hval_none : (u.proc p).val = none := Option.isNone_iff_eq_none.mp hcond.2.1
             obtain ⟨pkt1, hm1, s1, d1, b1⟩ := h1
             obtain ⟨pkt2, hm2, s2, d2, b2⟩ := h2
             rcases List.mem_append.mp hm1 with h1o | h1n <;>
               rcases List.mem_append.mp hm2 with h2o | h2n
             · exact hu q w₁ w₂ r₁ r₂ ⟨pkt1, h1o, s1, d1, b1⟩ ⟨pkt2, h2o, s2, d2, b2⟩
             · obtain ⟨hs2, _, ho2⟩ := mem_mkTimedPackets_iff.mp h2n
               have hqp : q = p := s2.symm.trans hs2
               have hv_some := (hinv.twoB0_sound q w₁ r₁ ⟨pkt1, h1o, s1, d1, b1⟩).2.1
               rw [hqp, hval_none] at hv_some; cases hv_some
             · obtain ⟨hs1, _, ho1⟩ := mem_mkTimedPackets_iff.mp h1n
               have hqp : q = p := s1.symm.trans hs1
               have hv_some := (hinv.twoB0_sound q w₂ r₂ ⟨pkt2, h2o, s2, d2, b2⟩).2.1
               rw [hqp, hval_none] at hv_some; cases hv_some
             · obtain ⟨_, _, ho1⟩ := mem_mkTimedPackets_iff.mp h1n
               obtain ⟨_, _, ho2⟩ := mem_mkTimedPackets_iff.mp h2n
               dsimp only [] at ho1 ho2
               simp only [List.mem_singleton, Prod.mk.injEq] at ho1 ho2
               rw [b1] at ho1; rw [b2] at ho2
               injection ho1.2 with _ hw1; injection ho2.2 with _ hw2
               exact ⟨hw1.trans hw2.symm, (d1.symm.trans ho1.1).trans (ho2.1.symm.trans d2)⟩)
          | (obtain ⟨pkt1, hm1, s1, d1, b1⟩ := h1
             obtain ⟨pkt2, hm2, s2, d2, b2⟩ := h2
             rcases List.mem_append.mp hm1 with h1o | h1n
             · rcases List.mem_append.mp hm2 with h2o | h2n
               · exact hu q w₁ w₂ r₁ r₂ ⟨pkt1, h1o, s1, d1, b1⟩ ⟨pkt2, h2o, s2, d2, b2⟩
               · obtain ⟨_, _, ho2⟩ := mem_mkTimedPackets_iff.mp h2n; cases ho2
             · obtain ⟨_, _, ho1⟩ := mem_mkTimedPackets_iff.mp h1n; cases ho1)
      | twoB b v =>
        have hno : ∀ pair ∈ (fastOnRecv isObj ord f e p t src (.twoB b v) (u.proc p)).outgoing,
            ∀ w, pair.2 ≠ .twoB 0 w := by
          intro pair hp w; rw [fastOnRecv_twoB] at hp; dsimp only [] at hp
          split_ifs at hp
          · rw [((mem_broadcastOthers_iff ord p _ _).mp hp).2]; intro h; cases h
          · cases hp
        exact hu q w₁ w₂ r₁ r₂ (hno_twoB0_out hno q w₁ r₁ h1) (hno_twoB0_out hno q w₂ r₂ h2)
      | decide v =>
        have hno : ∀ pair ∈ (fastOnRecv isObj ord f e p t src (.decide v) (u.proc p)).outgoing,
            ∀ w, pair.2 ≠ .twoB 0 w := by
          intro pair hp w; rw [fastOnRecv_decide] at hp
          split_ifs at hp
          · rw [((mem_broadcastOthers_iff ord p _ _).mp hp).2]; intro h; cases h
          · cases hp
        exact hu q w₁ w₂ r₁ r₂ (hno_twoB0_out hno q w₁ r₁ h1) (hno_twoB0_out hno q w₂ r₂ h2)
      | oneA b =>
        have hno : ∀ pair ∈ (fastOnRecv isObj ord f e p t src (.oneA b) (u.proc p)).outgoing,
            ∀ w, pair.2 ≠ .twoB 0 w := by
          intro pair hp w; rw [fastOnRecv_oneA] at hp
          split_ifs at hp
          · simp only [List.mem_singleton] at hp; rw [hp]; intro h; cases h
          · cases hp
        exact hu q w₁ w₂ r₁ r₂ (hno_twoB0_out hno q w₁ r₁ h1) (hno_twoB0_out hno q w₂ r₂ h2)
      | oneB b vb vl pr dc =>
        have hno : ∀ pair ∈ (fastOnRecv isObj ord f e p t src (.oneB b vb vl pr dc)
            (u.proc p)).outgoing, ∀ w, pair.2 ≠ .twoB 0 w := by
          intro pair hp w; rw [fastOnRecv_oneB] at hp; dsimp only [] at hp
          split_ifs at hp <;>
            first
            | cases hp
            | (split at hp
               · rw [(mem_broadcastAll_iff ord _ _).mp hp]; intro h; cases h
               · cases hp)
        exact hu q w₁ w₂ r₁ r₂ (hno_twoB0_out hno q w₁ r₁ h1) (hno_twoB0_out hno q w₂ r₂ h2)
      | twoA b v =>
        have hno : ∀ pair ∈ (fastOnRecv isObj ord f e p t src (.twoA b v) (u.proc p)).outgoing,
            ∀ w, pair.2 ≠ .twoB 0 w := by
          intro pair hp w; rw [fastOnRecv_twoA] at hp
          split_ifs at hp with hc
          · simp only [List.mem_singleton] at hp; rw [hp]
            intro h; injection h with hb0; omega
          · cases hp
        exact hu q w₁ w₂ r₁ r₂ (hno_twoB0_out hno q w₁ r₁ h1) (hno_twoB0_out hno q w₂ r₂ h2)
      | heartbeat ts =>
        exact hu q w₁ w₂ r₁ r₂
          (hno_twoB0_out (fun _ hp => by cases hp) q w₁ r₁ h1)
          (hno_twoB0_out (fun _ hp => by cases hp) q w₂ r₂ h2)
      | wakeup v =>
        exact hu q w₁ w₂ r₁ r₂
          (hno_twoB0_out (fun _ hp => by cases hp) q w₁ r₁ h1)
          (hno_twoB0_out (fun _ hp => by cases hp) q w₂ r₂ h2)

/-- At most one value can ever be fast-decided under `2 * f + 1 ≤ |Π|` and `e ≤ f`. -/
theorem fastChosen_unique {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    (h2b0_uniq : ∀ q w₁ w₂ r₁ r₂, SentTwoB u q 0 w₁ r₁ → SentTwoB u q 0 w₂ r₂ →
      w₁ = w₂ ∧ r₁ = r₂)
    {p₁ p₂ : P} {v₁ v₂ : V} (h1 : FastChosen u p₁ v₁) (h2 : FastChosen u p₂ v₂) :
    v₁ = v₂ := by
  have hs1 := hinv.fastChosen_sound p₁ v₁ h1
  have hs2 := hinv.fastChosen_sound p₂ v₂ h2
  have hne : (FastVoteSet u p₁ v₁ ∩ FastVoteSet u p₂ v₂).Nonempty :=
    inter_nonempty_of_card_gt _ _ (by omega)
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hq1, hq2⟩ := Finset.mem_inter.mp hq
  have hq1' := mem_fastVoteSet_iff.mp hq1
  have hq2' := mem_fastVoteSet_iff.mp hq2
  rcases hq1' with rfl | hb1 <;> rcases hq2' with rfl | hb2
  · have : some v₁ = some v₂ := h1.symm.trans h2; injection this
  · exact (hs1.2.2.2.2 v₂ p₂ hb2).symm
  · exact hs2.2.2.2.2 v₁ p₁ hb1
  · exact (h2b0_uniq q v₁ v₂ p₁ p₂ hb1 hb2).1

/-- Monotonicity of `sent` along a single protocol step. -/
theorem stepProto_sent_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) (a : ProtoAct P V) :
    ∀ pkt ∈ u.sent, pkt ∈ (stepProto isObj ord Δ f e u a).sent := by
  cases a <;> intro pkt hm <;> exact List.mem_append_left _ hm

/-- Monotonicity of `sent` along a trace. -/
theorem runTrace_sent_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) (tr : List (ProtoAct P V)) :
    ∀ pkt ∈ u.sent, pkt ∈ (runTrace isObj ord Δ f e u tr).sent := by
  induction tr generalizing u with
  | nil => intro _ hm; exact hm
  | cons a rest ih =>
    intro pkt hm
    exact ih _ pkt (stepProto_sent_mono isObj ord Δ f e u a pkt hm)

/-- Monotonicity of `fastDecided` along a single protocol step (given `StateInv`). -/
theorem stepProto_fastDecided_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u) (a : ProtoAct P V)
    {q : P} {v : V} (hfc : FastChosen u q v) :
    FastChosen (stepProto isObj ord Δ f e u a) q v := by
  have hdec : (u.proc q).decided = some v := (hinv.fastChosen_sound q v hfc).2.2.2.1
  have hnot_none : (u.proc q).decided.isNone = false := by simp [hdec]
  have hne_pres : ∀ (u0 : ProtoState P V) (p : P) (t : ℕ) (out) (fv : Option V),
      q ≠ p → u0.fastDecided q = some v → (applyProtoOut u0 p t out fv).fastDecided q = some v := by
    intro u0 p t out fv hqp h0
    cases fv <;> simp [hqp, h0]
  cases a with
  | tick p t =>
    by_cases hqp : q = p
    · subst hqp
      have hfv : (if (!isObj) = true ∧ (!(u.proc q).started) = true ∧ (u.proc q).bal = 0 ∧
          (u.proc q).val.isNone = true ∧ (u.proc q).decided.isNone = true ∧
          Fintype.card P - e ≤ 1 then (u.proc q).initial else none) = none :=
        ite_eq_right_iff.mpr fun h => by rw [hnot_none] at h; cases h.2.2.2.2.1
      change (applyProtoOut u q t _ _).fastDecided q = some v
      rw [hfv]; exact hfc
    · exact hne_pres u p t _ _ hqp hfc
  | propose p t w =>
    by_cases hqp : q = p
    · subst hqp
      have hfv : (if (u.proc q).val.isNone = true ∧ (u.proc q).bal = 0 ∧
          (u.proc q).decided.isNone = true ∧ Fintype.card P - e ≤ 1 then some w else none) =
          none :=
        ite_eq_right_iff.mpr fun h => by rw [hnot_none] at h; cases h.2.2.1
      change (applyProtoOut _ q t _ _).fastDecided q = some v
      rw [hfv]; exact hfc
    · exact hne_pres _ p t _ _ hqp hfc
  | recv p t src msg =>
    by_cases hqp : q = p
    · subst hqp
      cases msg with
      | twoB b w =>
        cases b with
        | zero =>
          rw [fastChosen_iff, stepProto_recv, applyProtoOut_fastDecided]
          dsimp only []
          simp only [hnot_none, Bool.false_eq_true, false_and, ↓reduceIte]
          exact hfc
        | succ _ => exact hfc
      | _ => exact hfc
    · exact hne_pres u p t _ _ hqp hfc

/-- Monotonicity of `fastDecided` along any valid trace. -/
theorem runTrace_fastDecided_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {tr : List (ProtoAct P V)} (hv : ValidTrace isObj ord Δ f e u tr)
    {q : P} {v : V} (hfc : FastChosen u q v) :
    FastChosen (runTrace isObj ord Δ f e u tr) q v := by
  induction tr generalizing u with
  | nil => exact hfc
  | cons a rest ih =>
    exact ih (stateInv_step hinv hv.1) hv.2 (stepProto_fastDecided_mono hinv a hfc)

/-- Combined chosen predicate at ballot `b` (`b = 0`: fast decision; `b > 0`: slow `2B` quorum). -/
@[expose] def ChosenAt {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (f : ℕ) (u : ProtoState P V) (b : ℕ) (v : V) : Prop :=
  if b = 0 then ∃ p, FastChosen u p v else SlowChosen f u b v

theorem chosenAt_zero {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {f : ℕ} {u : ProtoState P V} {v : V} :
    ChosenAt f u 0 v ↔ ∃ p, FastChosen u p v := by
  simp [ChosenAt]

theorem chosenAt_of_pos {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {f b : ℕ} {u : ProtoState P V} {v : V} (hb : 0 < b) :
    ChosenAt f u b v ↔ SlowChosen f u b v := by
  simp [ChosenAt, Nat.ne_of_gt hb]

theorem chosenAt_of_ne_zero {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {f b : ℕ} {u : ProtoState P V} {v : V} (hb : b ≠ 0) :
    ChosenAt f u b v ↔ SlowChosen f u b v := by
  simp [ChosenAt, hb]

/-- Auxiliary lemma `slowChosen_mono` for protocol safety. -/
theorem slowChosen_mono {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {f b : ℕ} {v : V} {u u' : ProtoState P V}
    (hsub : ∀ pkt ∈ u.sent, pkt ∈ u'.sent) (hs : SlowChosen f u b v) :
    SlowChosen f u' b v := by
  refine ⟨hs.1, hs.2.trans (Finset.card_le_card ?_)⟩
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hq ⊢
  obtain ⟨pkt, hm, h1, h2⟩ := hq
  exact ⟨pkt, hsub pkt hm, h1, h2⟩

/-- Auxiliary lemma `slowChosen_sentTwoA` for protocol safety. -/
theorem slowChosen_sentTwoA {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e b : ℕ} {v : V}
    (hf : 2 * f + 1 ≤ Fintype.card P)
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    (hs : SlowChosen f u b v) : SentTwoA u b v := by
  have hpos : 0 < (Finset.univ.filter fun q =>
      decide (∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.body = .twoB b v)).card := by
    have := hs.2; omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hq
  obtain ⟨pkt, hm, hsrc, hbody⟩ := hq
  exact (hinv.twoB_pos_sound q b v pkt.pkt.dest hs.1 ⟨pkt, hm, hsrc, rfl, hbody⟩).1

end Papers.arxiv_2505_03627
