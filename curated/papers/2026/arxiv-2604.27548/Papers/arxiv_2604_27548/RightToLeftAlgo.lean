module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Köppl, Gregory Kucherov, "Smallest
   suffixient set maintenance in near-real-time", arXiv:2604.27548,
   https://arxiv.org/abs/2604.27548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27548.WeinerAlgo
public import Papers.arxiv_2604_27548.RightToLeft
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# Online Near-Real-Time Right-to-Left SRE & SSS Maintenance (Theorem 8)

This module formalizes **Theorem 8** (`main.tex` lines 483–485) of arXiv:2604.27548 as a
compositional `Cslib.DataStructure.Module` maintaining the set of supermaximal right extensions
(SREs), the rightmost smallest suffixient set (SSS) via a growable bit vector (Brodnik et al.
1999), and the suffixient-set cardinality `χ(w)` under online right-to-left character prepending.

## Main definitions

* `rtlSuffixientSpec`, `rtlSuffixientModule`, `rtlSuffixientFullModule`: specification and
  end-to-end verified module reducing right-to-left SRE and rightmost-SSS maintenance to
  `coloredPredSpec`, `dynamicLCASpec`, `bitVectorSpec`, and `regSpec`.
* `rtlStepBound`: exact worst-case per-letter cost bound
  `12 * T_CP (4 * (n + 1)) + 11 * T_LCA + 4 * T_BV + 2 * T_reg`.

## Main results

* `rtlRep_init`: initial invariant for `[sent]`.
* `rtlSuffixient_chargeBound`, `rtlSuffixientFull_chargeBound`: exact worst-case primitive cost
  bounds.
* `theorem_right_to_left_bound`: compositional `Bound` for any primitive realization `R`.
* `theorem_right_to_left_isBigO_mortensen`: `O((log log n)^2)` worst-case time per letter for
  general integer alphabets.
* `theorem_right_to_left_isBigO_giyoraKaplan`: `O(log log n)` worst-case time per letter when
  `σ = O(log^{1/4} n)`.
* `theorem_right_to_left_canonical_witness`: unconditional non-vacuous concrete realization via
  `canonicalImpl`.
-/

namespace Papers.arxiv_2604_27548

open Cslib.DataStructure

public section

universe u

section RightToLeftAlgorithm

variable {α : Type u} [DecidableEq α]

/-! ### Helper lemmas for O(1) coordinate computation and bit-vector queries -/

private theorem mem_rightmostSSS_iff_dist {w : List α} {i : ℕ} :
    i ∈ rightmostSSS w ↔ i < w.length ∧ (w.length - 1 - i) ∈ rightmostSSSDists w := by
  rw [rightmostSSS_eq_image_rightmostSSSDists]
  constructor
  · intro hi
    obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hi
    rw [rightmostSSSDists_eq_image] at hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
    obtain ⟨k, _, hocc, _, hdk⟩ := rightmostEndDist_eq_sub (by simp : p.1 ++ [p.2] ≠ []) hinf
    have hklt : k < w.length := hocc.lt_length
    have hle : rightmostEndDist w (p.1 ++ [p.2]) ≤ w.length - 1 := by rw [hdk]; omega
    have hi_lt : i < w.length := by rw [← hdeq]; omega
    have hsub : w.length - 1 - i = rightmostEndDist w (p.1 ++ [p.2]) := by rw [← hdeq]; omega
    exact ⟨hi_lt, hsub ▸ (rightmostSSSDists_eq_image w ▸ hd)⟩
  · rintro ⟨hilt, hd⟩
    refine Finset.mem_image.mpr ⟨w.length - 1 - i, hd, ?_⟩
    omega

private theorem rightmostEndDist_lt_length_of_mem_sre {w : List α} {p : List α × α}
    (hp : p ∈ sreFinset w) : rightmostEndDist w (p.1 ++ [p.2]) < w.length := by
  have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
  obtain ⟨k, _, hocc, _, hdk⟩ := rightmostEndDist_eq_sub (by simp : p.1 ++ [p.2] ≠ []) hinf
  have hklt := hocc.lt_length
  rw [hdk]; omega

private theorem rightmostEndDist_singleton_not_mem {w : List α} {x : α} (hnot : x ∉ w) :
    rightmostEndDist (x :: w) [x] = w.length := by
  have hinf : [x] <:+: (x :: w) := ⟨[], w, rfl⟩
  obtain ⟨i, _, hi_occ, hi_max, hdi⟩ := rightmostEndDist_eq_sub (by simp) hinf
  have hi0 : i = 0 := by
    by_contra hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hlt := hi_occ.lt_length
    obtain ⟨p, hp⟩ := (occursEndingAt_iff.mp hi_occ).2
    have hlen_p : p.length = m + 1 := by
      have h1 := congrArg List.length hp
      simp only [List.length_take, List.length_append, List.length_singleton] at h1
      omega
    have hidx_lt : m + 1 < (p ++ [x]).length := by
      rw [List.length_append, List.length_singleton, hlen_p]; omega
    have hidx : (p ++ [x])[m + 1]'hidx_lt = x := by
      rw [List.getElem_append_right (by omega)]
      have hsub : m + 1 - p.length = 0 := by omega
      simp [hsub]
    have h2 := congrArg (fun l => l[m + 1]?) hp
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem hidx_lt, hidx] at h2
    have hget : (x :: w)[m + 1]'hlt = x := Option.some.inj h2.symm
    have hx_w : x ∈ w := by
      have : w[m]'(by simp only [List.length_cons] at hlt; omega) = x := by
        simpa using hget
      rw [← this]
      exact List.getElem_mem _
    exact hnot hx_w
  rw [hdi, hi0, List.length_cons]
  omega

private theorem rightmostEndDist_gamma_y {w a : List α} {sent x y : α}
    (hw : HasUniqueSentinel w sent) (ha : IsLowestWLinkAncestor w x a) (hy : (a ++ [y]) <+: w) :
    rightmostEndDist (x :: w) ((x :: a) ++ [y]) = w.length - (a.length + 1) := by
  have hpref_xw : ((x :: a) ++ [y]) <+: (x :: w) := by
    obtain ⟨r, hr⟩ := hy
    exact ⟨r, by simpa [List.cons_append] using congrArg (x :: ·) hr⟩
  have hinf_xw : ((x :: a) ++ [y]) <:+: (x :: w) := hpref_xw.isInfix
  have hnot_w : ¬ ((x :: a) ++ [y]) <:+: w := by
    intro hinf_w
    have hsub := (ha.longest_prefix hw).2 (a ++ [y]) hy hinf_w
    have hlen := hsub.length_le
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  obtain ⟨i, _, hi_occ, hi_max, hdi⟩ := rightmostEndDist_eq_sub (by simp) hinf_xw
  have hocc0 : OccursEndingAt ((x :: a) ++ [y]) (x :: w) (a.length + 1) := by
    rw [occursEndingAt_iff]
    refine ⟨by have := hpref_xw.length_le; simp at this ⊢; omega, ?_⟩
    obtain ⟨r, hr⟩ := hpref_xw
    have htake : (x :: w).take (a.length + 1 + 1) = (x :: a) ++ [y] := by
      rw [← hr, List.take_left']
      simp
    rw [htake]
  have hge : a.length + 1 ≤ i := hi_max _ hocc0
  have hle : i ≤ a.length + 1 := by
    by_contra hgt
    obtain ⟨hlen, hstart⟩ := (occursEndingAt_iff_occursStartingAt (by simp)).mp hi_occ
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by simp; omega :
      i + 1 - ((x :: a) ++ [y]).length ≠ 0)
    obtain ⟨hb, hp⟩ := occursStartingAt_iff.mp hstart
    rw [hm, List.drop_succ_cons] at hp
    exact hnot_w (hp.isInfix.trans (List.drop_suffix m w).isInfix)
  have hi_eq : i = a.length + 1 := le_antisymm hle hge
  rw [hdi, hi_eq, List.length_cons]
  omega

omit [DecidableEq α] in
private theorem getD_next_char_prefix {w a : List α} {sent y : α} (hy : (a ++ [y]) <+: w) :
    w.getD a.length sent = y := by
  obtain ⟨r, hr⟩ := hy
  have hlt : a.length < w.length := by
    have := congrArg List.length hr
    simp only [List.length_append, List.length_singleton] at this
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hget : ((a ++ [y]) ++ r)[a.length]'(by simp) = y := by
    simp
  simpa [hr] using hget

omit [DecidableEq α] in
private theorem isClosestDescendant_gamma_z {w a β : List α} {sent x : α}
    (hsoft : HasSoftWLink w a x) (hcd : IsClosestDescendant w (x :: a) β) :
    let z := β.getD (a.length + 1) sent
    ((x :: a) ++ [z]) <+: β ∧
    ((x :: a) ++ [z]) <:+: w ∧
    IsClosestDescendant w ((x :: a) ++ [z]) β := by
  obtain ⟨hβ_node, hxa_β, hmin, hocc⟩ := isClosestDescendant_iff.mp hcd
  have hne : x :: a ≠ β := fun heq => (hasSoftWLink_iff.mp hsoft).2 (heq ▸ hβ_node)
  obtain ⟨r, hr⟩ := hxa_β
  cases r with
  | nil => exact absurd (by simpa using hr) hne
  | cons z r' =>
    have hpref_z : ((x :: a) ++ [z]) <+: β := ⟨r', by simpa [List.append_assoc] using hr⟩
    have hz_eq : β.getD (a.length + 1) sent = z := by
      simpa using getD_next_char_prefix (sent := sent) hpref_z
    dsimp only
    rw [hz_eq]
    refine ⟨hpref_z, hpref_z.isInfix.trans hβ_node.isInfix, isClosestDescendant_iff.mpr ?_⟩
    refine ⟨hβ_node, hpref_z, fun u hu hpref_u =>
        hmin u hu ((List.prefix_append (x :: a) [z]).trans hpref_u), fun i => ?_⟩
    constructor
    · intro h1
      obtain ⟨hb, hp⟩ := occursStartingAt_iff.mp h1
      exact (hocc i).mp (occursStartingAt_iff.mpr
        ⟨by simp at hb ⊢; omega, (List.prefix_append (x :: a) [z]).trans hp⟩)
    · intro h2
      obtain ⟨hb, hp⟩ := occursStartingAt_iff.mp h2
      exact occursStartingAt_iff.mpr ⟨by have := hpref_z.length_le; omega, hpref_z.trans hp⟩

omit [DecidableEq α] in
private theorem len_ge_two_of_lowestWLinkAnc {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a) :
    2 ≤ w.length := by
  have hx_mem : x ∈ w := ((hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp ha).2.2.1).2).subset
    List.mem_cons_self
  have hsent_mem : sent ∈ w := List.mem_of_getLast? (hasUniqueSentinel_iff.mp hw).1
  by_contra hlt
  have hlen1 : w.length = 1 := by
    have := List.length_pos_of_ne_nil hw.ne_nil; omega
  cases w with
  | nil => exact hw.ne_nil rfl
  | cons b tl =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx_mem hsent_mem
      exact hx (hx_mem.trans hsent_mem.symm)
    | cons _ _ => simp at hlen1

private theorem sreFinset_singleton_eq_empty (sent : α) :
    sreFinset [sent] = ∅ := by
  ext p
  simp only [mem_sreFinset_iff, Finset.notMem_empty, iff_false]
  intro hsre
  obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp
    (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).1
  have hu_nil : p.1 = [] := by
    have := h1.length_le
    simp only [List.length_append, List.length_singleton] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hu_nil, List.nil_append] at h1 h2
  exact hne ((List.mem_singleton.mp (h1.subset List.mem_cons_self)).trans
    (List.mem_singleton.mp (h2.subset List.mem_cons_self)).symm)

private theorem sreFinset_pair_eq {sent x : α} (hx : x ≠ sent) :
    sreFinset [x, sent] = {([], x), ([], sent)} := by
  ext p
  simp only [mem_sreFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  exact (lem_righttoleft_singleton hx).2 p

omit [DecidableEq α] in
private theorem hasUniqueSentinel_singleton (sent : α) : HasUniqueSentinel [sent] sent :=
  hasUniqueSentinel_iff.mpr ⟨by simp, by simp⟩

private theorem rightmostSSSDists_pair {sent x : α} (hx : x ≠ sent) :
    rightmostSSSDists [x, sent] = {1, 0} := by
  have hsent : HasUniqueSentinel [x, sent] sent := (hasUniqueSentinel_singleton sent).cons hx
  have h1 : rightmostEndDist [x, sent] [x] = 1 := by
    simpa using rightmostEndDist_singleton_not_mem (w := [sent]) (x := x) (by simp [hx])
  have h2 : rightmostEndDist [x, sent] [sent] = 0 :=
    rightmostEndDist_leaf hsent (by simp) (List.suffix_cons x [sent])
  rw [rightmostSSSDists_eq_image, sreFinset_pair_eq hx, Finset.image_insert, Finset.image_singleton]
  simp only [List.nil_append, h1, h2]

private theorem sreFinset_cons_not_mem {w : List α} {sent x : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (hnot : x ∉ w) :
    sreFinset (x :: w) = insert ([], x) (sreFinset w) ∧
    rightmostSSSDists (x :: w) = insert w.length (rightmostSSSDists w) ∧
    w.length ∉ rightmostSSSDists w := by
  obtain ⟨_, _, hiff⟩ := lem_righttoleft_not_mem hw hlen hx hnot
  have hset : sreFinset (x :: w) = insert ([], x) (sreFinset w) := by
    ext p; simp only [mem_sreFinset_iff, Finset.mem_insert, hiff]
  have hnot_len : w.length ∉ rightmostSSSDists w := by
    rw [rightmostSSSDists_eq_image]
    intro hm
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hm
    have hlt := rightmostEndDist_lt_length_of_mem_sre hp
    omega
  have hdists : rightmostSSSDists (x :: w) = insert w.length (rightmostSSSDists w) := by
    rw [rightmostSSSDists_eq_image, rightmostSSSDists_eq_image, hset, Finset.image_insert]
    simp only [List.nil_append, rightmostEndDist_singleton_not_mem hnot]
    congr 1
    refine Finset.image_congr fun p hp => ?_
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
    exact rightmostEndDist_cons_eq (by simp) hinf
  exact ⟨hset, hdists, hnot_len⟩

/-! ### Abstract specification for Right-to-Left SRE & SSS Maintenance -/

/-- Operations for online right-to-left SRE and rightmost-SSS maintenance (Theorem 8). -/
inductive RTLOp (α : Type u) : Type u where
  /-- Prepend character `x ≠ sent` to the current sentinel-terminated string `w`. -/
  | prepend (x : α)
  /-- Membership query for the current SRE set `S_r(w)`. -/
  | isSRE (u : List α) (c : α)
  /-- Membership query for the rightmost smallest suffixient set `rightmostSSS w`. -/
  | hasRightmostSSS (i : ℕ)
  /-- Query the suffixient-set cardinality `χ(w)`. -/
  | queryChi

/-- Result type for each `RTLOp`. -/
@[expose] def RTLResult (α : Type u) : RTLOp α → Type u
  | .prepend _ => PUnit.{u + 1}
  | .isSRE _ _ => ULift.{u} Bool
  | .hasRightmostSSS _ => ULift.{u} Bool
  | .queryChi => ULift.{u} ℕ

/-- Mathematical transition function for `rtlSuffixientSpec`. -/
@[expose] noncomputable def rtlStep (w : List α) : (o : RTLOp α) → List α × RTLResult α o
  | .prepend x => (x :: w, .unit)
  | .isSRE u c => (w, ⟨decide ((u, c) ∈ sreFinset w)⟩)
  | .hasRightmostSSS i => (w, ⟨decide (i ∈ rightmostSSS w)⟩)
  | .queryChi => (w, ⟨chi w⟩)

/-- Admissibility precondition for `rtlSuffixientSpec`. -/
@[expose] def rtlValid (sent : α) (w : List α) : RTLOp α → Prop
  | .prepend x => HasUniqueSentinel w sent ∧ x ≠ sent
  | .isSRE _ _ => HasUniqueSentinel w sent
  | .hasRightmostSSS _ => HasUniqueSentinel w sent
  | .queryChi => HasUniqueSentinel w sent

end RightToLeftAlgorithm

/-- Deterministic specification of online right-to-left SRE and rightmost-SSS maintenance
(**Theorem 8**, `main.tex` lines 483–485). -/
noncomputable abbrev rtlSuffixientSpec (α : Type u) [DecidableEq α] (sent : α) :
    StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn (rtlStep (α := α)) (rtlValid sent)

/-! ### Metadata register, representation invariant, and compositional module -/

/-- `O(1)`-updated node and SRE metadata register for right-to-left maintenance (Section 4.1). -/
structure RTLMeta (α : Type u) where
  /-- Current sentinel-terminated string `w`. -/
  word : List α
  /-- Stored rightmost end-distance `rightmostEndDist w u` for nonempty nodes `u ∈ ST(w)`. -/
  dist : List α → ℕ
  /-- Current set of SREs `sreFinset w`. -/
  sres : Finset (List α × α)
  /-- Stored rightmost end-distance `rightmostEndDist w (u ++ [c])` for each `(u, c) ∈ sres`. -/
  sreDist : List α × α → ℕ

/-- Lower specification for `rtlSuffixientModule`:
`fringeColoredAncestorSpec (List α) α × (bitVectorSpec × regSpec (RTLMeta α))`. -/
noncomputable abbrev rtlLowerSpec (α : Type u) [DecidableEq α] : StateTransitionSpec.{u, u, u} :=
  product (fringeColoredAncestorSpec (List α) α)
    (product bitVectorSpec.{u} (regSpec (RTLMeta α)))

section RightToLeftAlgorithm

variable {α : Type u} [DecidableEq α]

/-- Representation invariant linking `w` to the Weiner fringe structure, rightmost-SSS bit vector,
and node/SRE coordinate register. -/
def rtlRep (w : List α)
    (e : FringeState (List α) α × (BitVecState.{u} × RTLMeta α)) : Prop :=
  IsSuffixTreeRTree w e.1.tree ∧
  (∀ u c, e.1.exp u c = true ↔ HasHardWLink w u c) ∧
  e.2.1.bits = rightmostSSSDists w ∧
  e.2.2.word = w ∧
  e.2.2.sres = sreFinset w ∧
  (∀ u, IsSTNode w u → u ≠ [] → e.2.2.dist u = rightmostEndDist w u) ∧
  (∀ p ∈ sreFinset w, e.2.2.sreDist p = rightmostEndDist w (p.1 ++ [p.2]))

/-- Initial metadata register for the single-sentinel string `[sent]`. -/
@[expose] def rtlInitMeta (sent : α) : RTLMeta α :=
  ⟨[sent], fun _ => 0, ∅, fun _ => 0⟩

/-- Initial representation invariant holds for `[sent]`. -/
theorem rtlRep_init (sent : α) :
    rtlRep [sent] (⟨weinerInitTree sent, weinerInitExp sent⟩, ⟨∅⟩, rtlInitMeta sent) := by
  have hwr := weinerRep_iff.mp (weinerRep_init sent)
  have hne : sreFinset [sent] = ∅ := sreFinset_singleton_eq_empty sent
  refine ⟨hwr.1, hwr.2.1, ?_, rfl, hne.symm, ?_, ?_⟩
  · rw [rightmostSSSDists_eq_image, hne]; rfl
  · intro u hu hne_u
    rcases isSTNode_iff.mp hu with rfl | hrm | ⟨_, hsuf⟩
    · exact absurd rfl hne_u
    · exfalso
      obtain ⟨c₁, c₂, hne_c, h1, h2⟩ := isRightMaximal_iff.mp hrm
      have hlen1 := h1.length_le
      simp only [List.length_append, List.length_singleton] at hlen1
      exact hne_u (List.eq_nil_of_length_eq_zero (by omega))
    · have hu_eq : u = [sent] := by
        obtain ⟨p, hp⟩ := hsuf
        cases p with
        | nil => simpa using hp
        | cons _ _ =>
          have h1 := congrArg List.length hp
          have h2 := List.length_pos_of_ne_nil hne_u
          simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
      subst hu_eq
      exact (rightmostEndDist_leaf (hasUniqueSentinel_singleton sent)
        (by simp) (List.suffix_refl [sent])).symm
  · intro p hp; rw [hne] at hp; exact (Finset.notMem_empty p hp).elim

private def maybeFlipBit {β : Type u} (cond : Bool) (pos : ℕ)
    (k : (rtlLowerSpec α).Client β) : (rtlLowerSpec α).Client β :=
  match cond with
  | true => .liftBind (.inr (.inl (.flipBit pos))) fun _ => k
  | false => k

private def flipIfBits (cond : Bool) (pos : ℕ) (bv : BitVecState.{u}) : BitVecState.{u} :=
  match cond with
  | true => { bits := if pos ∈ bv.bits then bv.bits.erase pos else insert pos bv.bits }
  | false => bv

private theorem flipIfBits_true (pos : ℕ) (bv : BitVecState.{u}) :
    (flipIfBits true pos bv).bits =
      if pos ∈ bv.bits then bv.bits.erase pos else insert pos bv.bits := rfl

private theorem flipIfBits_false (pos : ℕ) (bv : BitVecState.{u}) :
    (flipIfBits false pos bv).bits = bv.bits := rfl

private theorem maybeFlipBit_valid {β : Type u} (cond : Bool) (pos : ℕ)
    (k : (rtlLowerSpec α).Client β) (fr : FringeState (List α) α) (bv : BitVecState.{u})
    (m : RTLMeta α)
    (hk : (rtlLowerSpec α).ValidHistory (fr, flipIfBits cond pos bv, m)
      ((rtlLowerSpec α).clientHistory (fr, flipIfBits cond pos bv, m) k)) :
    (rtlLowerSpec α).ValidHistory (fr, bv, m)
      ((rtlLowerSpec α).clientHistory (fr, bv, m) (maybeFlipBit cond pos k)) := by
  cases cond with
  | false => exact hk
  | true =>
    simp only [maybeFlipBit, flipIfBits, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, bitVecStep_flipBit] at hk ⊢
    exact ⟨trivial, hk⟩

private theorem maybeFlipBit_run {β : Type u} (cond : Bool) (pos : ℕ)
    (k : (rtlLowerSpec α).Client β) (fr : FringeState (List α) α) (bv : BitVecState.{u})
    (m : RTLMeta α) :
    ((rtlLowerSpec α).runClient (fr, bv, m) (maybeFlipBit cond pos k)).1 =
      ((rtlLowerSpec α).runClient (fr, flipIfBits cond pos bv, m) k).1 ∧
    ((rtlLowerSpec α).runClient (fr, bv, m) (maybeFlipBit cond pos k)).2.1 =
      ((rtlLowerSpec α).runClient (fr, flipIfBits cond pos bv, m) k).2.1 := by
  cases cond <;> exact ⟨rfl, rfl⟩

private theorem maybeFlipBit_cost_le {β : Type u} (T_CP : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ)
    (cond : Bool) (pos : ℕ) (k : (rtlLowerSpec α).Client β)
    (fr : FringeState (List α) α) (bv : BitVecState.{u}) (m : RTLMeta α) :
    (rtlLowerSpec α).totalCost
      (prodCharge (fringeCharge T_CP T_LCA) (prodCharge (bitVecCharge T_BV) (regCharge T_reg)))
      (fr, bv, m) ((rtlLowerSpec α).clientHistory (fr, bv, m) (maybeFlipBit cond pos k)) ≤
    T_BV + (rtlLowerSpec α).totalCost
      (prodCharge (fringeCharge T_CP T_LCA) (prodCharge (bitVecCharge T_BV) (regCharge T_reg)))
      (fr, flipIfBits cond pos bv, m)
      ((rtlLowerSpec α).clientHistory (fr, flipIfBits cond pos bv, m) k) := by
  cases cond with
  | false =>
    dsimp only [maybeFlipBit, flipIfBits]
    omega
  | true =>
    simp only [maybeFlipBit, flipIfBits, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.totalCost, bitVecStep_flipBit]
    rw [prodCharge_inr, prodCharge_inl]
    simp only [bitVecCharge_flipBit]
    omega

/-- Method implementations of `rtlSuffixientSpec` over `rtlLowerSpec` (Section 4.1, Lemma 7,
and bit-vector maintenance via `flipBit`). -/
def rtlMethods (sent : α) : Methods (rtlSuffixientSpec α sent) (rtlLowerSpec α)
  | .prepend x =>
    .liftBind (.inr (.inr .get)) fun m =>
    .liftBind (.inl (.lowestColoredAnc m.word x)) fun a? =>
      match a? with
      | none =>
        .liftBind (.inl (.insertLeaf [] (x :: m.word))) fun _ =>
        .liftBind (.inl (.addColor m.word x)) fun _ =>
          match decide (m.word.length = 1) with
          | true =>
            .liftBind (.inr (.inl (.flipBit 1))) fun _ =>
            .liftBind (.inr (.inl (.flipBit 0))) fun _ =>
            .liftBind (.inr (.inr (.set {
              word := x :: m.word
              dist := fun u => if u = x :: m.word then 0 else m.dist u
              sres := {([], x), ([], sent)}
              sreDist := fun p => if p = ([], x) then 1 else if p = ([], sent) then 0 else 0
            }))) fun _ => .pure .unit
          | false =>
            .liftBind (.inr (.inl (.flipBit m.word.length))) fun _ =>
            .liftBind (.inr (.inr (.set {
              word := x :: m.word
              dist := fun u => if u = x :: m.word then 0 else m.dist u
              sres := insert ([], x) m.sres
              sreDist := fun p => if p = ([], x) then m.word.length else m.sreDist p
            }))) fun _ => .pure .unit
      | some a =>
        let y := m.word.getD a.length sent
        let dNewY := m.word.length - (a.length + 1)
        .liftBind (.inl (.hasColor a x)) fun isHard =>
          match isHard.down with
          | true =>
            .liftBind (.inl (.insertLeaf (x :: a) (x :: m.word))) fun _ =>
            .liftBind (.inl (.addColor m.word x)) fun _ =>
            maybeFlipBit (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) (
            .liftBind (.inr (.inl (.flipBit dNewY))) fun _ =>
            .liftBind (.inr (.inr (.set {
              word := x :: m.word
              dist := fun u => if u = x :: m.word then 0 else m.dist u
              sres := insert (x :: a, y) (m.sres.erase (a, y))
              sreDist := fun p => if p = (x :: a, y) then dNewY else m.sreDist p
            }))) fun _ => .pure .unit)
          | false =>
            .liftBind (.inl (.firstColoredDesc a x)) fun v? =>
              match v? with
              | none => .pure .unit
              | some v =>
                let β := x :: v
                let z := β.getD (a.length + 1) sent
                let dGamma := m.dist β + (β.length - (a.length + 1))
                let dNewZ := m.dist β + (β.length - (a.length + 2))
                .liftBind (.inl (.splitEdge β (x :: a))) fun _ =>
                .liftBind (.inl (.insertLeaf (x :: a) (x :: m.word))) fun _ =>
                .liftBind (.inl (.addColor a x)) fun _ =>
                .liftBind (.inl (.addColor m.word x)) fun _ =>
                maybeFlipBit (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) (
                maybeFlipBit (decide ((a, z) ∈ m.sres)) (m.sreDist (a, z)) (
                .liftBind (.inr (.inl (.flipBit dNewZ))) fun _ =>
                .liftBind (.inr (.inl (.flipBit dNewY))) fun _ =>
                .liftBind (.inr (.inr (.set {
                  word := x :: m.word
                  dist := fun u =>
                    if u = x :: m.word then 0
                    else if u = x :: a then dGamma
                    else m.dist u
                  sres := insert (x :: a, y) (insert (x :: a, z)
                    ((m.sres.erase (a, y)).erase (a, z)))
                  sreDist := fun p =>
                    if p = (x :: a, y) then dNewY
                    else if p = (x :: a, z) then dNewZ
                    else m.sreDist p
                }))) fun _ => .pure .unit))
  | .isSRE u c =>
    .liftBind (.inr (.inr .get)) fun m => .pure ⟨decide ((u, c) ∈ m.sres)⟩
  | .hasRightmostSSS i =>
    .liftBind (.inr (.inr .get)) fun m =>
      match decide (i < m.word.length) with
      | true => .liftBind (.inr (.inl (.getBit (m.word.length - 1 - i)))) fun b => .pure b
      | false => .pure ⟨false⟩
  | .queryChi =>
    .liftBind (.inr (.inl .countOnes)) fun n => .pure n

private theorem rtl_runClient_get {β : Type u} (fr : FringeState (List α) α)
    (bv : BitVecState.{u}) (m : RTLMeta α)
    (k : (rtlLowerSpec α).signature.B (.inr (.inr .get)) → (rtlLowerSpec α).Client β) :
    (rtlLowerSpec α).runClient (fr, bv, m) (.liftBind (.inr (.inr .get)) k) =
      let res := (rtlLowerSpec α).runClient (fr, bv, m) (k m)
      (res.1, res.2.1, .inr (.inr .get) :: res.2.2) := rfl

private theorem rtl_soft_wlink_spec {w a : List α} {sent x : α}
    {fr : FringeState (List α) α} (hw : HasUniqueSentinel w sent)
    (ht : IsSuffixTreeRTree w fr.tree)
    (hexp : ∀ u c, fr.exp u c = true ↔ HasHardWLink w u c)
    (ha : IsLowestWLinkAncestor w x a) (hhard_b : fr.exp a x = false) :
    HasSoftWLink w a x ∧
    ∃ v, RTree.eulerSuccAt fr.tree.eulerTour fr.exp (RTree.entryIdx fr.tree a) x = some v ∧
      IsClosestDescendant w (x :: a) (x :: v) := by
  have hnot_hard : ¬ HasHardWLink w a x := fun hh =>
    Bool.false_ne_true (hhard_b ▸ (hexp a x).mpr hh)
  have hsoft : HasSoftWLink w a x := hasSoftWLink_iff.mpr
    ⟨(isLowestWLinkAncestor_iff.mp ha).2.2.1, fun hnode =>
      hnot_hard (hasHardWLink_iff.mpr ⟨(isLowestWLinkAncestor_iff.mp ha).1, hnode⟩)⟩
  exact ⟨hsoft, softWLink_firstColoredDesc_spec hw ht hexp hsoft⟩

private theorem rtlRep_valid (sent : α) {w : List α}
    {e : FringeState (List α) α × (BitVecState.{u} × RTLMeta α)}
    (o : RTLOp α) (hr : rtlRep w e) (hv : rtlValid sent w o) :
    (rtlLowerSpec α).ValidHistory e
      ((rtlLowerSpec α).clientHistory e (rtlMethods sent o)) := by
  rcases e with ⟨fr, bv, m⟩
  obtain ⟨ht, hexp, hbits, hword, hsres, hdist, hsreDist⟩ := hr
  have hexp_eq := exp_eq_decide_hardWLink hexp
  cases o with
  | prepend x =>
    obtain ⟨hw, hx⟩ := hv
    have hw_node : IsSTNode w w := isSTNode_of_suffix hw.ne_nil (List.suffix_refl w)
    have hw_mem : w ∈ fr.tree.nodes := (ht.mem_nodes_iff w).mpr hw_node
    have hnot_col := not_isColored_word_hardWLink (x := x) hw ht hexp
    have heul : RTree.lowestAncOpt fr.tree w
        (RTree.eulerPred fr.tree fr.exp w x) (RTree.eulerSucc fr.tree fr.exp w x) =
        weinerLowestWLinkAnc w x := by
      rw [hexp_eq]; exact weinerLowestWLinkAnc_eq_euler hw ht
    dsimp only [rtlMethods, StateTransitionSpec.clientHistory]
    rw [rtl_runClient_get]
    simp only [StateTransitionSpec.runClient, fringeStep_lowestColoredAnc]
    rw [hword, heul]
    cases ha? : weinerLowestWLinkAnc w x with
    | none =>
      have hnil_mem : [] ∈ fr.tree.nodes := (ht.mem_nodes_iff []).mpr (isSTNode_nil w)
      have hfresh : (x :: w) ∉ fr.tree.nodes := by
        rw [ht.mem_nodes_iff]; intro h; have := h.isInfix.length_le; simp at this
      cases decide (w.length = 1) <;>
        simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.runClient,
          fringeValid_lowestColoredAnc, fringeValid_insertLeaf,
          ht.nodup, hw_mem, hnot_col, hnil_mem, hfresh]
    | some a =>
      have ha := weinerRep_lowest_of_some ha?
      have ha_node : IsSTNode w a := (isLowestWLinkAncestor_iff.mp ha).1
      have ha_mem : a ∈ fr.tree.nodes := (ht.mem_nodes_iff a).mpr ha_node
      have hfresh : (x :: w) ∉ fr.tree.nodes := by
        rw [ht.mem_nodes_iff]; intro h; have := h.isInfix.length_le; simp at this
      simp only [StateTransitionSpec.runClient, fringeStep_hasColor]
      cases hhard_b : fr.exp a x with
      | true =>
        have hhard : HasHardWLink w a x := (hexp a x).mp hhard_b
        have hga_mem : (x :: a) ∈ fr.tree.nodes :=
          (ht.mem_nodes_iff (x :: a)).mpr (hasHardWLink_iff.mp hhard).2
        simp only [StateTransitionSpec.ValidHistory, StateTransitionSpec.runClient,
          regStep_get, fringeStep_lowestColoredAnc, fringeStep_hasColor, fringeStep_insertLeaf,
          fringeStep_addColor, fringeValid_lowestColoredAnc, fringeValid_hasColor,
          fringeValid_insertLeaf, fringeValid_addColor]
        refine ⟨trivial, ⟨ht.nodup, hw_mem, hnot_col⟩, trivial, ⟨ht.nodup, hga_mem, hfresh⟩,
          trivial, ?_⟩
        refine maybeFlipBit_valid _ _ _ _ _ _ ?_
        simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
          StateTransitionSpec.runClient]
      | false =>
        obtain ⟨hsoft, v, hv_succ, hcd⟩ := rtl_soft_wlink_spec hw ht hexp ha hhard_b
        have hxv_mem : (x :: v) ∈ fr.tree.nodes :=
          (ht.mem_nodes_iff (x :: v)).mpr (isClosestDescendant_iff.mp hcd).1
        have hga_fresh : (x :: a) ∉ fr.tree.nodes := by
          rw [ht.mem_nodes_iff]; exact (hasSoftWLink_iff.mp hsoft).2
        have hsp1 := RTree.splitEdge_spec ht.nodup hxv_mem hga_fresh
        have hga_mem1 : (x :: a) ∈ (fr.tree.splitEdge (x :: v) (x :: a)).nodes :=
          (hsp1.2.1 (x :: a)).mpr (Or.inr rfl)
        have hfresh1 : (x :: w) ∉ (fr.tree.splitEdge (x :: v) (x :: a)).nodes := by
          rw [hsp1.2.1, ht.mem_nodes_iff]
          rintro (h | h)
          · have := h.isInfix.length_le; simp at this
          · have := congrArg List.length h
            have hlt := (ha.longest_prefix hw).1
            simp only [List.length_cons] at this; omega
        simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
        rw [hv_succ]
        simp only [StateTransitionSpec.ValidHistory, StateTransitionSpec.runClient,
          regStep_get, fringeStep_lowestColoredAnc, fringeStep_hasColor,
          fringeStep_firstColoredDesc, fringeStep_splitEdge, fringeStep_insertLeaf,
          fringeStep_addColor, fringeValid_lowestColoredAnc, fringeValid_hasColor,
          fringeValid_firstColoredDesc, fringeValid_splitEdge, fringeValid_insertLeaf,
          fringeValid_addColor]
        refine ⟨trivial, ⟨ht.nodup, hw_mem, hnot_col⟩, trivial, ⟨ht.nodup, ha_mem⟩,
          ⟨ht.nodup, hxv_mem, hga_fresh⟩, ⟨hsp1.1, hga_mem1, hfresh1⟩, trivial, trivial, ?_⟩
        refine maybeFlipBit_valid _ _ _ _ _ _ (maybeFlipBit_valid _ _ _ _ _ _ ?_)
        simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
          StateTransitionSpec.runClient]
  | isSRE u c =>
    dsimp only [rtlMethods, StateTransitionSpec.clientHistory]
    rw [rtl_runClient_get]
    simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.runClient]
  | hasRightmostSSS i =>
    dsimp only [rtlMethods, StateTransitionSpec.clientHistory]
    rw [rtl_runClient_get]
    cases decide (i < m.word.length) <;>
      simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.runClient]
  | queryChi =>
    simp only [rtlMethods, StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, bitVecStep_countOnes]
    exact ⟨trivial, trivial⟩

private theorem rtlRep_step (sent : α) {w : List α}
    {e : FringeState (List α) α × (BitVecState.{u} × RTLMeta α)}
    (o : RTLOp α) (hr : rtlRep w e) (hv : rtlValid sent w o) :
    (rtlLowerSpec α).clientResult e (rtlMethods sent o) = (rtlStep w o).2 ∧
    rtlRep (rtlStep w o).1 ((rtlLowerSpec α).clientState e (rtlMethods sent o)) := by
  rcases e with ⟨fr, bv, m⟩
  obtain ⟨ht, hexp, hbits, hword, hsres, hdist, hsreDist⟩ := hr
  have hexp_eq := exp_eq_decide_hardWLink hexp
  cases o with
  | prepend x =>
    obtain ⟨hw, hx⟩ := hv
    have heul : RTree.lowestAncOpt fr.tree w
        (RTree.eulerPred fr.tree fr.exp w x) (RTree.eulerSucc fr.tree fr.exp w x) =
        weinerLowestWLinkAnc w x := by
      rw [hexp_eq]; exact weinerLowestWLinkAnc_eq_euler hw ht
    dsimp only [rtlMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState]
    rw [rtl_runClient_get]
    simp only [StateTransitionSpec.runClient, fringeStep_lowestColoredAnc, rtlStep, rtlRep]
    rw [hword, heul]
    cases ha? : weinerLowestWLinkAnc w x with
    | none =>
      have hnot_mem := weinerRep_not_mem_of_none hw ha?
      have htree' := ht.weiner_not_mem hnot_mem
      have hexp' : ∀ u c, (if u = w ∧ c = x then true else fr.exp u c) = true ↔
          HasHardWLink (x :: w) u c := by
        intro u c
        simp only [weiner_step_hasHardWLink_not_mem_iff hnot_mem]
        by_cases huc : u = w ∧ c = x
        · simp [huc]
        · simp [huc, hexp u c]
      have hdist' : ∀ u, IsSTNode (x :: w) u → u ≠ [] →
          (if u = x :: w then 0 else m.dist u) = rightmostEndDist (x :: w) u := by
        intro u hu hne_u
        by_cases huxw : u = x :: w
        · subst huxw
          simp only [↓reduceIte]
          exact (rightmostEndDist_leaf (hw.cons hx) (by simp) (List.suffix_refl (x :: w))).symm
        · simp only [huxw, ↓reduceIte]
          have hu_w : IsSTNode w u :=
            ((weiner_step_isSTNode_of_not_mem_iff hnot_mem).mp hu).resolve_right huxw
          rw [hdist u hu_w hne_u, rightmostEndDist_cons_eq hne_u hu_w.isInfix]
      cases hlen1 : decide (w.length = 1) with
      | true =>
        have hw_len1 : w.length = 1 := of_decide_eq_true hlen1
        have hw_eq : w = [sent] := by
          cases w with
          | nil => exact (hw.ne_nil rfl).elim
          | cons b tl =>
            cases tl with
            | nil =>
              have h1 := (hasUniqueSentinel_iff.mp hw).1
              simp only [List.getLast?_singleton, Option.some.injEq] at h1
              rw [h1]
            | cons _ _ => simp at hw_len1
        have hbits_empty : bv.bits = ∅ := by
          rw [hbits, hw_eq, rightmostSSSDists_eq_image, sreFinset_singleton_eq_empty,
            Finset.image_empty]
        simp only [StateTransitionSpec.runClient,
          fringeStep_insertLeaf, fringeStep_addColor, bitVecStep_flipBit, regStep_set]
        refine ⟨rfl, htree', hexp', ?_, trivial, ?_, hdist', ?_⟩
        · rw [hbits_empty, hw_eq, rightmostSSSDists_pair hx]
          decide
        · rw [hw_eq, sreFinset_pair_eq hx]
        · intro p hp
          rw [hw_eq, sreFinset_pair_eq hx] at hp
          rcases Finset.mem_insert.mp hp with rfl | hp1
          · simp only [↓reduceIte, hw_eq, List.nil_append]
            have h1 := rightmostEndDist_singleton_not_mem (w := [sent]) (x := x) (by simp [hx])
            simpa using h1.symm
          · rw [Finset.mem_singleton] at hp1; subst hp1
            have hne_pair : (([], sent) : List α × α) ≠ ([], x) :=
              fun h => hx (Prod.mk.inj h).2.symm
            simp only [hne_pair, ↓reduceIte, hw_eq, List.nil_append]
            exact (rightmostEndDist_leaf ((hasUniqueSentinel_singleton sent).cons hx)
              (by simp) (List.suffix_cons x [sent])).symm
      | false =>
        have hlen2 : 2 ≤ w.length := by
          have h1 : w.length ≠ 1 := of_decide_eq_false hlen1
          have h0 := List.length_pos_of_ne_nil hw.ne_nil
          omega
        obtain ⟨hsres', hdists', hnot_len⟩ := sreFinset_cons_not_mem hw hlen2 hx hnot_mem
        simp only [StateTransitionSpec.runClient,
          fringeStep_insertLeaf, fringeStep_addColor, bitVecStep_flipBit, regStep_set]
        refine ⟨rfl, htree', hexp', ?_, trivial, ?_, hdist', ?_⟩
        · rw [hbits, ite_eq_right_iff.mpr (fun h => (hnot_len h).elim), hdists']
        · rw [hsres, hsres']
        · intro p hp
          rw [hsres'] at hp
          by_cases hpx : p = ([], x)
          · subst hpx
            simp only [↓reduceIte, List.nil_append]
            exact (rightmostEndDist_singleton_not_mem hnot_mem).symm
          · simp only [hpx, ↓reduceIte]
            have hp_w : p ∈ sreFinset w := (Finset.mem_insert.mp hp).resolve_left hpx
            have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp_w)).1).2
            rw [hsreDist p hp_w, rightmostEndDist_cons_eq (by simp) hinf]
    | some a =>
      have ha := weinerRep_lowest_of_some ha?
      have ha_node : IsSTNode w a := (isLowestWLinkAncestor_iff.mp ha).1
      have hlen2 : 2 ≤ w.length := len_ge_two_of_lowestWLinkAnc hw hx ha
      obtain ⟨y', hy'⟩ := exists_next_char_of_isLowestWLinkAncestor hw ha
      have hy_eq : w.getD a.length sent = y' := getD_next_char_prefix hy'
      set y := w.getD a.length sent
      have hy : (a ++ [y]) <+: w := hy_eq.symm ▸ hy'
      have hdNewY : w.length - (a.length + 1) = rightmostEndDist (x :: w) ((x :: a) ++ [y]) :=
        (rightmostEndDist_gamma_y hw ha hy).symm
      simp only [StateTransitionSpec.runClient, fringeStep_hasColor]
      cases hhard_b : fr.exp a x with
      | true =>
        have hhard : HasHardWLink w a x := (hexp a x).mp hhard_b
        have htree' := ht.weiner_hard hw hx ha hhard
        have hexp' : ∀ u c, (if u = w ∧ c = x then true else fr.exp u c) = true ↔
            HasHardWLink (x :: w) u c := by
          intro u c
          simp only [weiner_step_hasHardWLink_hard_iff hw hx ha hhard]
          by_cases huc : u = w ∧ c = x
          · simp [huc]
          · simp [huc, hexp u c]
        obtain ⟨hsres', _, _⟩ := sreFinset_cons_hard hw hlen2 hx ha hy hhard
        obtain ⟨hmem_old, hnot_new, hdists'⟩ :=
          rightmostSSSDists_hard_update hw hlen2 hx ha hy hhard
        simp only [StateTransitionSpec.runClient, fringeStep_insertLeaf, fringeStep_addColor]
        rw [(maybeFlipBit_run (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) _ _ _ _).1,
          (maybeFlipBit_run (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) _ _ _ _).2]
        have hB1 : (flipIfBits (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) bv).bits =
            if (a, y) ∈ sreFinset w then
              (rightmostSSSDists w).erase (rightmostEndDist w (a ++ [y]))
            else rightmostSSSDists w := by
          by_cases hay : (a, y) ∈ sreFinset w
          · have hay_m : (a, y) ∈ m.sres := hsres.symm ▸ hay
            rw [decide_eq_true hay_m, flipIfBits_true, hsreDist (a, y) hay, hbits]
            simp only [hay, hmem_old hay, ↓reduceIte]
          · have hay_m : (a, y) ∉ m.sres := fun h => hay (hsres ▸ h)
            rw [decide_eq_false hay_m, flipIfBits_false, hbits]
            simp only [hay, ↓reduceIte]
        simp only [StateTransitionSpec.runClient, bitVecStep_flipBit, regStep_set]
        refine ⟨rfl, htree', hexp', ?_, trivial, ?_, ?_, ?_⟩
        · rw [hB1, hdNewY]
          simp only [hnot_new, ↓reduceIte, hdists']
        · rw [hsres, hsres']
        · intro u hu hne_u
          by_cases huxw : u = x :: w
          · subst huxw
            simp only [↓reduceIte]
            exact (rightmostEndDist_leaf (hw.cons hx) (by simp) (List.suffix_refl (x :: w))).symm
          · simp only [huxw, ↓reduceIte]
            have hu_w : IsSTNode w u := by
              rcases (weiner_step_isSTNode_iff hw hx ha).mp hu with h1 | h2 | h3
              · exact h1
              · exact absurd h2 huxw
              · rw [h3]; exact (hasHardWLink_iff.mp hhard).2
            rw [hdist u hu_w hne_u, rightmostEndDist_cons_eq hne_u hu_w.isInfix]
        · intro p hp
          rw [hsres'] at hp
          by_cases hnew : p = (x :: a, y)
          · subst hnew
            change (if (x :: a, y) = (x :: a, y) then _ else _) = _
            simp only [↓reduceIte]; exact hdNewY
          · change (if p = (x :: a, y) then _ else _) = _
            simp only [hnew, ↓reduceIte]
            have hp_w : p ∈ sreFinset w :=
              Finset.mem_of_mem_erase ((Finset.mem_insert.mp hp).resolve_left hnew)
            have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp_w)).1).2
            rw [hsreDist p hp_w, rightmostEndDist_cons_eq (by simp) hinf]
      | false =>
        obtain ⟨hsoft, v, hv_succ, hcd⟩ := rtl_soft_wlink_spec hw ht hexp ha hhard_b
        obtain ⟨hpref_z, hgaz_inf, hcd_z⟩ := isClosestDescendant_gamma_z (sent := sent) hsoft hcd
        set β := x :: v
        set z := β.getD (a.length + 1) sent
        obtain ⟨z', _, _, hz'_uniq, _, _, _, _, _, _, _⟩ :=
          lem_righttoleft_soft hw hlen2 hx ha hy hsoft
        obtain ⟨z₁, hzy₁, hgaz₁, hsres₁, _, _⟩ := sreFinset_cons_soft hw hlen2 hx ha hy hsoft
        obtain ⟨z₂, hzy₂, hgaz₂, hneYZ, hnotY, hnotZ, hdists₂⟩ :=
          rightmostSSSDists_soft_update hw hlen2 hx ha hy hsoft
        have hz_eq1 : z = z₁ := (hz'_uniq z hgaz_inf).trans (hz'_uniq z₁ hgaz₁).symm
        have hz_eq2 : z = z₂ := (hz'_uniq z hgaz_inf).trans (hz'_uniq z₂ hgaz₂).symm
        have hzy : z ≠ y := hz_eq1 ▸ hzy₁
        have hsres' : sreFinset (x :: w) =
            insert (x :: a, y) (insert (x :: a, z) (((sreFinset w).erase (a, y)).erase (a, z))) :=
          hz_eq1 ▸ hsres₁
        have hβ_node : IsSTNode w β := (isClosestDescendant_iff.mp hcd).1
        have hβ_dist : m.dist β = rightmostEndDist w β := hdist β hβ_node (List.cons_ne_nil x v)
        have hdGamma : m.dist β + (β.length - (a.length + 1)) =
            rightmostEndDist (x :: w) (x :: a) := by
          rw [hβ_dist, rightmostEndDist_cons_eq (List.cons_ne_nil x a)
            ((hasWLink_iff.mp (hasSoftWLink_iff.mp hsoft).1).2)]
          exact (rightmostEndDist_of_isClosestDescendant (List.cons_ne_nil x a) hcd).symm
        have hdNewZ : m.dist β + (β.length - (a.length + 2)) =
            rightmostEndDist (x :: w) ((x :: a) ++ [z]) := by
          rw [hβ_dist, rightmostEndDist_cons_eq (by simp) hgaz_inf]
          simpa using (rightmostEndDist_of_isClosestDescendant (by simp) hcd_z).symm
        simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
        rw [hv_succ]
        simp only [StateTransitionSpec.runClient,
          fringeStep_splitEdge, fringeStep_insertLeaf, fringeStep_addColor]
        rw [(maybeFlipBit_run (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) _ _ _ _).1,
          (maybeFlipBit_run (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) _ _ _ _).2]
        rw [(maybeFlipBit_run (decide ((a, z) ∈ m.sres)) (m.sreDist (a, z)) _ _ _ _).1,
          (maybeFlipBit_run (decide ((a, z) ∈ m.sres)) (m.sreDist (a, z)) _ _ _ _).2]
        have hB1 : (flipIfBits (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) bv).bits =
            if (a, y) ∈ sreFinset w then
              (rightmostSSSDists w).erase (rightmostEndDist w (a ++ [y]))
            else rightmostSSSDists w := by
          by_cases hay : (a, y) ∈ sreFinset w
          · have hay_m : (a, y) ∈ m.sres := hsres.symm ▸ hay
            have hmem_y : rightmostEndDist w (a ++ [y]) ∈ rightmostSSSDists w := by
              rw [rightmostSSSDists_eq_image]; exact Finset.mem_image_of_mem _ hay
            rw [decide_eq_true hay_m, flipIfBits_true, hsreDist (a, y) hay, hbits]
            simp only [hay, hmem_y, ↓reduceIte]
          · have hay_m : (a, y) ∉ m.sres := fun h => hay (hsres ▸ h)
            rw [decide_eq_false hay_m, flipIfBits_false, hbits]
            simp only [hay, ↓reduceIte]
        have hB2 : (flipIfBits (decide ((a, z) ∈ m.sres)) (m.sreDist (a, z))
            (flipIfBits (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) bv)).bits =
            let B₁ := if (a, y) ∈ sreFinset w then
              (rightmostSSSDists w).erase (rightmostEndDist w (a ++ [y]))
            else rightmostSSSDists w
            if (a, z) ∈ sreFinset w then B₁.erase (rightmostEndDist w (a ++ [z])) else B₁ := by
          by_cases haz : (a, z) ∈ sreFinset w
          · have haz_m : (a, z) ∈ m.sres := hsres.symm ▸ haz
            have hmem_z_w : rightmostEndDist w (a ++ [z]) ∈ rightmostSSSDists w := by
              rw [rightmostSSSDists_eq_image]; exact Finset.mem_image_of_mem _ haz
            have hmem_z_B1 : rightmostEndDist w (a ++ [z]) ∈
                (if (a, y) ∈ sreFinset w then
                  (rightmostSSSDists w).erase (rightmostEndDist w (a ++ [y]))
                else rightmostSSSDists w) := by
              by_cases hay : (a, y) ∈ sreFinset w
              · simp only [hay, ↓reduceIte, Finset.mem_erase]
                refine ⟨fun heq => hzy (Prod.mk.inj
                  (rightmostEndDist_injOn_sre w haz hay heq)).2, hmem_z_w⟩
              · simp only [hay, ↓reduceIte]; exact hmem_z_w
            rw [decide_eq_true haz_m, flipIfBits_true, hsreDist (a, z) haz, hB1]
            simp only [haz, hmem_z_B1, ↓reduceIte]
          · have haz_m : (a, z) ∉ m.sres := fun h => haz (hsres ▸ h)
            rw [decide_eq_false haz_m, flipIfBits_false, hB1]
            simp only [haz, ↓reduceIte]
        have htree' := ht.weiner_soft hw hx ha hsoft hcd
        have hexp' : ∀ u c, (if u = w ∧ c = x then true
            else if u = a ∧ c = x then true else fr.exp u c) = true ↔
            HasHardWLink (x :: w) u c := by
          intro u c
          simp only [weiner_step_hasHardWLink_soft_iff hw hx ha hsoft]
          by_cases h1 : u = w ∧ c = x
          · simp [h1]
          · by_cases h2 : u = a ∧ c = x
            · simp [h2]
            · simp [h1, h2, hexp u c]
        simp only [StateTransitionSpec.runClient, bitVecStep_flipBit, regStep_set]
        refine ⟨rfl, htree', hexp', ?_, trivial, ?_, ?_, ?_⟩
        · rw [hB2, hdNewZ, hdNewY]
          subst hz_eq2
          have hnot_Y_ins : rightmostEndDist (x :: w) ((x :: a) ++ [y]) ∉
              insert (rightmostEndDist (x :: w) ((x :: a) ++ [z]))
                (let B₁ := if (a, y) ∈ sreFinset w then
                    (rightmostSSSDists w).erase (rightmostEndDist w (a ++ [y]))
                  else rightmostSSSDists w
                  if (a, z) ∈ sreFinset w then B₁.erase (rightmostEndDist w (a ++ [z]))
                  else B₁) := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hneYZ, hnotY⟩
          simp only [hnotZ, hnot_Y_ins, ↓reduceIte, hdists₂]
        · rw [hsres, hsres']
        · intro u hu hne_u
          by_cases huxw : u = x :: w
          · subst huxw
            simp only [↓reduceIte]
            exact (rightmostEndDist_leaf (hw.cons hx) (by simp) (List.suffix_refl (x :: w))).symm
          · by_cases huga : u = x :: a
            · subst huga
              simp only [huxw, ↓reduceIte]
              exact hdGamma
            · simp only [huxw, huga, ↓reduceIte]
              have hu_w : IsSTNode w u := by
                rcases (weiner_step_isSTNode_iff hw hx ha).mp hu with h1 | h2 | h3
                · exact h1
                · exact absurd h2 huxw
                · exact absurd h3 huga
              rw [hdist u hu_w hne_u, rightmostEndDist_cons_eq hne_u hu_w.isInfix]
        · intro p hp
          rw [hsres'] at hp
          by_cases hpy : p = (x :: a, y)
          · subst hpy
            change (if (x :: a, y) = (x :: a, y) then _ else _) = _
            simp only [↓reduceIte]; exact hdNewY
          · by_cases hpz : p = (x :: a, z)
            · subst hpz
              change (if (x :: a, z) = (x :: a, y) then _
                else if (x :: a, z) = (x :: a, z) then _ else _) = _
              simp only [hpy, ↓reduceIte]; exact hdNewZ
            · change (if p = (x :: a, y) then _ else if p = (x :: a, z) then _ else _) = _
              simp only [hpy, hpz, ↓reduceIte]
              have hp_w : p ∈ sreFinset w :=
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                  ((Finset.mem_insert.mp ((Finset.mem_insert.mp hp).resolve_left hpy)).resolve_left
                    hpz))
              have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp_w)).1).2
              rw [hsreDist p hp_w, rightmostEndDist_cons_eq (by simp) hinf]
  | isSRE u c =>
    dsimp only [rtlMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState]
    rw [rtl_runClient_get]
    simp only [StateTransitionSpec.runClient, rtlStep, rtlRep]
    exact ⟨by rw [hsres], ht, hexp, hbits, hword, hsres, hdist, hsreDist⟩
  | hasRightmostSSS i =>
    dsimp only [rtlMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState]
    rw [rtl_runClient_get]
    simp only [rtlStep, rtlRep]
    rw [hword]
    cases hilt : decide (i < w.length) with
    | true =>
      have hlt : i < w.length := of_decide_eq_true hilt
      simp only [StateTransitionSpec.runClient, bitVecStep_getBit]
      refine ⟨congrArg ULift.up ?_, ht, hexp, hbits, hword, hsres, hdist, hsreDist⟩
      rw [hbits, decide_eq_decide]
      exact ⟨fun hd => mem_rightmostSSS_iff_dist.mpr ⟨hlt, hd⟩,
        fun hi => (mem_rightmostSSS_iff_dist.mp hi).2⟩
    | false =>
      have hnlt : ¬ i < w.length := of_decide_eq_false hilt
      simp only [StateTransitionSpec.runClient]
      refine ⟨congrArg ULift.up ?_, ht, hexp, hbits, hword, hsres, hdist, hsreDist⟩
      symm
      rw [decide_eq_false_iff_not]
      intro hi
      exact hnlt (mem_rightmostSSS_iff_dist.mp hi).1
  | queryChi =>
    simp only [rtlMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient, bitVecStep_countOnes, rtlStep, rtlRep]
    exact ⟨by rw [hbits, card_rightmostSSSDists], ht, hexp, hbits, hword, hsres, hdist, hsreDist⟩

/-- Verified compositional module implementing right-to-left SRE and rightmost-SSS maintenance
over `rtlLowerSpec` (**Theorem 8**, Section 4.1). -/
noncomputable def rtlSuffixientModule (sent : α) :
    Module (rtlSuffixientSpec α sent) (rtlLowerSpec α) :=
  Module.ofFn (rtlMethods sent) rtlRep (rtlRep_valid sent) (rtlRep_step sent)

/-- Exact worst-case per-step primitive cost bound for online right-to-left SRE and rightmost-SSS
maintenance (**Theorem 8**): at string length `n`, at most `12` colored-predecessor calls on a
list of length `≤ 4 * (n + 1)`, `11` dynamic LCA calls, `4` bit-vector calls, and `2` register
accesses. -/
def rtlStepBound (T_CP : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ) (n : ℕ) : ℕ :=
  12 * T_CP (4 * (n + 1)) + 11 * T_LCA + 4 * T_BV + 2 * T_reg

/-- Exact `Module.ChargeBound` for `rtlSuffixientModule`. -/
theorem rtlSuffixient_chargeBound (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_BV T_reg : ℕ) :
    (rtlSuffixientModule sent).ChargeBound
      (prodCharge (fringeCharge T_CP T_LCA) (prodCharge (bitVecCharge T_BV) (regCharge T_reg)))
      (fun w _ => rtlStepBound T_CP T_LCA T_BV T_reg w.length) := by
  apply Module.ChargeBound.ofFn
  intro w e o hr hv
  rcases e with ⟨fr, bv, m⟩
  dsimp only [rtlSuffixientModule, Module.ofFn, rtlRep] at hr
  obtain ⟨ht, hexp, hbits, hword, hsres, hdist, hsreDist⟩ := hr
  have hexp_eq := exp_eq_decide_hardWLink hexp
  cases o with
  | prepend x =>
    obtain ⟨hw, hx⟩ := hv
    have hlen_et : fr.tree.eulerTour.length ≤ 4 * w.length := ht.eulerTour_length_le hw
    have heul : RTree.lowestAncOpt fr.tree w
        (RTree.eulerPred fr.tree fr.exp w x) (RTree.eulerSucc fr.tree fr.exp w x) =
        weinerLowestWLinkAnc w x := by
      rw [hexp_eq]; exact weinerLowestWLinkAnc_eq_euler hw ht
    dsimp only [rtlSuffixientModule, Module.ofFn, rtlMethods, StateTransitionSpec.clientHistory]
    rw [rtl_runClient_get]
    simp only [StateTransitionSpec.runClient, fringeStep_lowestColoredAnc, rtlStepBound]
    rw [hword, heul]
    cases ha? : weinerLowestWLinkAnc w x with
    | none =>
      have hnil_mem : [] ∈ fr.tree.nodes := (ht.mem_nodes_iff []).mpr (isSTNode_nil w)
      have het1 : (fr.tree.insertLeaf [] (x :: w)).eulerTour.length =
          fr.tree.eulerTour.length + 2 := by
        rw [RTree.insertLeaf_eulerTour ht.nodup hnil_mem, length_insertAt, length_insertAt]
      have h1 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
      have h2 := hmono (show fr.tree.eulerTour.length + 1 ≤ 4 * (w.length + 1) by omega)
      have h3 := hmono (show fr.tree.eulerTour.length + 2 ≤ 4 * (w.length + 1) by omega)
      cases decide (w.length = 1) <;>
      · simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
          regStep_get, regStep_set, bitVecStep_flipBit, fringeStep_lowestColoredAnc,
          fringeStep_insertLeaf, fringeStep_addColor]
        repeat first | rw [prodCharge_inl] | rw [prodCharge_inr]
        simp only [regCharge_get, regCharge_set, bitVecCharge_flipBit,
          fringeCharge_lowestColoredAnc, fringeCharge_insertLeaf, fringeCharge_addColor]
        rw [het1]
        omega
    | some a =>
      have ha := weinerRep_lowest_of_some ha?
      simp only [StateTransitionSpec.runClient, fringeStep_hasColor]
      cases hhard_b : fr.exp a x with
      | true =>
        have hhard : HasHardWLink w a x := (hexp a x).mp hhard_b
        have hga_mem : (x :: a) ∈ fr.tree.nodes :=
          (ht.mem_nodes_iff (x :: a)).mpr (hasHardWLink_iff.mp hhard).2
        have het1 : (fr.tree.insertLeaf (x :: a) (x :: w)).eulerTour.length =
            fr.tree.eulerTour.length + 2 := by
          rw [RTree.insertLeaf_eulerTour ht.nodup hga_mem, length_insertAt, length_insertAt]
        have h1 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
        have h2 := hmono (show fr.tree.eulerTour.length + 1 ≤ 4 * (w.length + 1) by omega)
        have h3 := hmono (show fr.tree.eulerTour.length + 2 ≤ 4 * (w.length + 1) by omega)
        simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
          regStep_get, fringeStep_lowestColoredAnc, fringeStep_hasColor, fringeStep_insertLeaf,
          fringeStep_addColor, RTLResult]
        repeat first | rw [prodCharge_inl] | rw [prodCharge_inr]
        simp only [regCharge_get, fringeCharge_lowestColoredAnc, fringeCharge_hasColor,
          fringeCharge_insertLeaf, fringeCharge_addColor]
        have hflip := maybeFlipBit_cost_le (α := α) (β := PUnit.{u + 1}) T_CP T_LCA T_BV T_reg
          (decide ((a, w.getD a.length sent) ∈ m.sres)) (m.sreDist (a, w.getD a.length sent))
          (.liftBind (.inr (.inl (.flipBit (w.length - (a.length + 1))))) fun _ =>
           .liftBind (.inr (.inr (.set {
             word := x :: w
             dist := fun u => if u = x :: w then 0 else m.dist u
             sres := insert (x :: a, w.getD a.length sent)
               (m.sres.erase (a, w.getD a.length sent))
             sreDist := fun p => if p = (x :: a, w.getD a.length sent)
               then w.length - (a.length + 1) else m.sreDist p }))) fun _ => .pure PUnit.unit)
          ({ tree := fr.tree.insertLeaf (x :: a) (x :: w),
             exp := fun u d => if u = w ∧ d = x then true else fr.exp u d }) bv m
        simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.totalCost, bitVecStep_flipBit, regStep_set] at hflip
        repeat first | rw [prodCharge_inl] at hflip | rw [prodCharge_inr] at hflip
        simp only [bitVecCharge_flipBit, regCharge_set] at hflip
        rw [het1]
        omega
      | false =>
        obtain ⟨hsoft, v, hv_succ, hcd⟩ := rtl_soft_wlink_spec hw ht hexp ha hhard_b
        have hxv_mem : (x :: v) ∈ fr.tree.nodes :=
          (ht.mem_nodes_iff (x :: v)).mpr (isClosestDescendant_iff.mp hcd).1
        have hga_fresh : (x :: a) ∉ fr.tree.nodes := by
          rw [ht.mem_nodes_iff]; exact (hasSoftWLink_iff.mp hsoft).2
        have hsp1 := RTree.splitEdge_spec ht.nodup hxv_mem hga_fresh
        have hga_mem1 : (x :: a) ∈ (fr.tree.splitEdge (x :: v) (x :: a)).nodes :=
          (hsp1.2.1 (x :: a)).mpr (Or.inr rfl)
        have het1 : (fr.tree.splitEdge (x :: v) (x :: a)).eulerTour.length =
            fr.tree.eulerTour.length + 2 := by
          rw [RTree.splitEdge_eulerTour ht.nodup hxv_mem, length_insertAt, length_insertAt]
        have het2 :
            ((fr.tree.splitEdge (x :: v) (x :: a)).insertLeaf (x :: a) (x :: w)).eulerTour.length =
            fr.tree.eulerTour.length + 4 := by
          rw [RTree.insertLeaf_eulerTour hsp1.1 hga_mem1, length_insertAt, length_insertAt, het1]
        have h0 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
        have h1 := hmono (show fr.tree.eulerTour.length + 1 ≤ 4 * (w.length + 1) by omega)
        have h3 := hmono (show fr.tree.eulerTour.length + 2 + 1 ≤ 4 * (w.length + 1) by omega)
        have h4 := hmono (show fr.tree.eulerTour.length + 4 ≤ 4 * (w.length + 1) by omega)
        simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
        rw [hv_succ]
        simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
          regStep_get, fringeStep_lowestColoredAnc, fringeStep_hasColor,
          fringeStep_firstColoredDesc, fringeStep_splitEdge, fringeStep_insertLeaf,
          fringeStep_addColor, RTLResult]
        repeat first | rw [prodCharge_inl] | rw [prodCharge_inr]
        simp only [regCharge_get, fringeCharge_lowestColoredAnc, fringeCharge_hasColor,
          fringeCharge_firstColoredDesc, fringeCharge_splitEdge, fringeCharge_insertLeaf,
          fringeCharge_addColor]
        let fr' : FringeState (List α) α :=
          { tree := (fr.tree.splitEdge (x :: v) (x :: a)).insertLeaf (x :: a) (x :: w),
            exp := fun u d => if u = w ∧ d = x then true
              else if u = a ∧ d = x then true else fr.exp u d }
        let y := w.getD a.length sent
        let z := (x :: v).getD (a.length + 1) sent
        let bv1 := flipIfBits (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y)) bv
        let k_end : (rtlLowerSpec α).Client PUnit.{u + 1} :=
          .liftBind (.inr (.inl (.flipBit (m.dist (x :: v) + ((x :: v).length - (a.length + 2))))))
            fun _ =>
          .liftBind (.inr (.inl (.flipBit (w.length - (a.length + 1))))) fun _ =>
          .liftBind (.inr (.inr (.set {
            word := x :: w
            dist := fun u => if u = x :: w then 0
              else if u = x :: a then m.dist (x :: v) + ((x :: v).length - (a.length + 1))
              else m.dist u
            sres := insert (x :: a, y) (insert (x :: a, z) ((m.sres.erase (a, y)).erase (a, z)))
            sreDist := fun p => if p = (x :: a, y) then w.length - (a.length + 1)
              else if p = (x :: a, z) then m.dist (x :: v) + ((x :: v).length - (a.length + 2))
              else m.sreDist p }))) fun _ => .pure PUnit.unit
        have hfl1 := maybeFlipBit_cost_le (α := α) T_CP T_LCA T_BV T_reg
          (decide ((a, y) ∈ m.sres)) (m.sreDist (a, y))
          (maybeFlipBit (decide ((a, z) ∈ m.sres)) (m.sreDist (a, z)) k_end) fr' bv m
        have hfl2 := maybeFlipBit_cost_le (α := α) T_CP T_LCA T_BV T_reg
          (decide ((a, z) ∈ m.sres)) (m.sreDist (a, z)) k_end fr' bv1 m
        simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.totalCost, bitVecStep_flipBit, regStep_set, k_end,
          fr', y, z, bv1] at hfl1 hfl2
        repeat first | rw [prodCharge_inl] at hfl2 | rw [prodCharge_inr] at hfl2
        simp only [bitVecCharge_flipBit, regCharge_set] at hfl2
        rw [het1, het2]
        omega
  | isSRE u c =>
    dsimp only [rtlSuffixientModule, Module.ofFn, rtlMethods, StateTransitionSpec.clientHistory]
    rw [rtl_runClient_get]
    simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
      regStep_get, rtlStepBound]
    rw [prodCharge_inr, prodCharge_inr]
    simp only [regCharge_get]
    omega
  | hasRightmostSSS i =>
    dsimp only [rtlSuffixientModule, Module.ofFn, rtlMethods, StateTransitionSpec.clientHistory]
    rw [rtl_runClient_get]
    simp only [rtlStepBound]
    cases decide (i < m.word.length) with
    | true =>
      simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
        regStep_get, bitVecStep_getBit]
      rw [prodCharge_inr, prodCharge_inr, prodCharge_inr, prodCharge_inl]
      simp only [regCharge_get, bitVecCharge_getBit]
      omega
    | false =>
      simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost, regStep_get]
      rw [prodCharge_inr, prodCharge_inr]
      simp only [regCharge_get]
      omega
  | queryChi =>
    simp only [rtlSuffixientModule, Module.ofFn, rtlMethods, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.totalCost, bitVecStep_countOnes,
      rtlStepBound]
    rw [prodCharge_inr, prodCharge_inl]
    simp only [bitVecCharge_countOnes]
    omega

/-! ### Composed end-to-end Theorem 8 and asymptotic bounds -/

end RightToLeftAlgorithm

/-- Primitive backend specification for **Theorem 8**:
`(coloredPredSpec (List α) α × dynamicLCASpec (List α)) × (bitVectorSpec × regSpec (RTLMeta α))`.
-/
noncomputable abbrev rtlPrimitiveSpec (α : Type u) [DecidableEq α] :
    StateTransitionSpec.{u, u, u} :=
  product (product (coloredPredSpec (List α) α) (dynamicLCASpec (List α)))
    (product bitVectorSpec.{u} (regSpec (RTLMeta α)))

section RightToLeftAlgorithm

variable {α : Type u} [DecidableEq α]

/-- Composed end-to-end verified module for **Theorem 8**, reducing online right-to-left SRE and
rightmost-SSS maintenance directly to `coloredPredSpec`, `dynamicLCASpec`, `bitVectorSpec`, and
`regSpec`. -/
noncomputable def rtlSuffixientFullModule (sent : α) :
    Module (rtlSuffixientSpec α sent) (rtlPrimitiveSpec α) :=
  (rtlSuffixientModule sent).comp
    (moduleProd fringeColoredAncestorModule
      (Module.id (product bitVectorSpec.{u} (regSpec (RTLMeta α)))))

/-- Primitive charge on `rtlPrimitiveSpec`. -/
noncomputable def rtlPrimitiveCharge (T_CP : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ) :
    (rtlPrimitiveSpec α).State → (rtlPrimitiveSpec α).Op → ℕ :=
  prodCharge (prodCharge (coloredPredCharge T_CP) (dynamicLCACharge T_LCA))
    (prodCharge (bitVecCharge T_BV) (regCharge T_reg))

/-- Composed end-to-end `Module.ChargeBound` for **Theorem 8**. -/
theorem rtlSuffixientFull_chargeBound (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_BV T_reg : ℕ) :
    (rtlSuffixientFullModule sent).ChargeBound
      (rtlPrimitiveCharge T_CP T_LCA T_BV T_reg)
      (fun w _ => rtlStepBound T_CP T_LCA T_BV T_reg w.length) :=
  Module.ChargeBound.comp (rtlSuffixient_chargeBound sent hmono T_LCA T_BV T_reg)
    (chargeBound_prod (fringeColoredAncestor_chargeBound hmono T_LCA)
      (chargeBound_id (product bitVectorSpec.{u} (regSpec (RTLMeta α)))
        (prodCharge (bitVecCharge T_BV) (regCharge T_reg))))

/-- **Theorem 8** (`main.tex` lines 483–485, compositional realization): given any realization `R`
of `rtlPrimitiveSpec` with monotone colored-predecessor bound `T_CP` and constant dynamic LCA,
bit-vector, and register bounds `T_LCA`, `T_BV`, `T_reg`, `(rtlSuffixientFullModule sent).realize R`
maintains the SRE set, rightmost SSS, and `χ(w)` online from right to left in worst-case cost
`≤ 12 * T_CP (4 * (w.length + 1)) + 11 * T_LCA + 4 * T_BV + 2 * T_reg` per operation. -/
theorem theorem_right_to_left_bound (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_BV T_reg : ℕ) {C τ : Type u} {exec : Execution (rtlPrimitiveSpec α) C τ}
    (R : StateTransitionImpl (rtlPrimitiveSpec α) exec) {weight : τ → ℕ}
    (hB : Bound R weight (rtlPrimitiveCharge T_CP T_LCA T_BV T_reg)) :
    Bound ((rtlSuffixientFullModule sent).realize R) (total weight)
      (fun w _ => rtlStepBound T_CP T_LCA T_BV T_reg w.length) :=
  Module.ChargeBound.realize (rtlSuffixientFull_chargeBound sent hmono T_LCA T_BV T_reg) R hB

omit [DecidableEq α] in
/-- **Theorem 8** (general integer alphabet via Theorem 3 / Mortensen 2006):
`O((log log n)^2)` worst-case time per letter. -/
theorem theorem_right_to_left_isBigO_mortensen {T_CP : ℕ → ℕ} (T_LCA T_BV T_reg : ℕ)
    (hCP : (fun m : ℕ => (T_CP m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => (Real.log (Real.log (m : ℝ))) ^ 2)) :
    (fun n : ℕ => (rtlStepBound T_CP T_LCA T_BV T_reg n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have hcomp : (fun n : ℕ => (T_CP (4 * n + 4) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) :=
    (isBigO_comp_linear hCP 4 4 (by omega)).trans (isBigO_log_log_sq_linear 4 4 (by omega))
  have hmul := hcomp.const_mul_left 12
  have hconst := isBigO_const_log_log_sq ((11 * T_LCA + 4 * T_BV + 2 * T_reg : ℕ) : ℝ)
  have hsum := hmul.add hconst
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  simp only [rtlStepBound, Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

omit [DecidableEq α] in
/-- **Theorem 8** (small alphabet `σ = O(log^{1/4} n)` via Theorem 4 / Giyora–Kaplan 2009):
`O(log log n)` worst-case time per letter. -/
theorem theorem_right_to_left_isBigO_giyoraKaplan {T_CP : ℕ → ℕ} (T_LCA T_BV T_reg : ℕ)
    (hCP : (fun m : ℕ => (T_CP m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => Real.log (Real.log (m : ℝ)))) :
    (fun n : ℕ => (rtlStepBound T_CP T_LCA T_BV T_reg n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  have hcomp : (fun n : ℕ => (T_CP (4 * n + 4) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) :=
    (isBigO_comp_linear hCP 4 4 (by omega)).trans (isBigO_log_log_linear 4 4 (by omega))
  have hmul := hcomp.const_mul_left 12
  have hconst := isBigO_const_log_log ((11 * T_LCA + 4 * T_BV + 2 * T_reg : ℕ) : ℝ)
  have hsum := hmul.add hconst
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  simp only [rtlStepBound, Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Unconditional concrete non-vacuity witness for **Theorem 8** on `canonicalImpl`: for any
sentinel `sent` and monotone `T_CP`, the realized implementation satisfies the exact `Bound` and
admits a valid initial state representing `[sent]`. -/
theorem theorem_right_to_left_canonical_witness (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_BV T_reg : ℕ) :
    Bound ((rtlSuffixientFullModule sent).realize
        (canonicalImpl (rtlPrimitiveSpec α) (rtlPrimitiveCharge T_CP T_LCA T_BV T_reg)))
      (total ULift.down)
      (fun w _ => rtlStepBound T_CP T_LCA T_BV T_reg w.length) ∧
    ∃ e, (rtlSuffixientFullModule sent).rep [sent] e := by
  refine ⟨theorem_right_to_left_bound sent hmono T_LCA T_BV T_reg
      (canonicalImpl (rtlPrimitiveSpec α) (rtlPrimitiveCharge T_CP T_LCA T_BV T_reg))
      (bound_canonicalImpl (rtlPrimitiveSpec α) (rtlPrimitiveCharge T_CP T_LCA T_BV T_reg)), ?_⟩
  refine ⟨((⟨(weinerInitTree sent).eulerTour, weinerInitExp sent⟩, weinerInitTree sent),
      ⟨∅⟩, rtlInitMeta sent),
    (⟨weinerInitTree sent, weinerInitExp sent⟩, ⟨∅⟩, rtlInitMeta sent),
    rtlRep_init sent, ?_⟩
  rw [moduleProd_rep_iff, fringeColoredAncestorModule_rep_iff, fringeRep_iff]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

end RightToLeftAlgorithm

end

end Papers.arxiv_2604_27548
