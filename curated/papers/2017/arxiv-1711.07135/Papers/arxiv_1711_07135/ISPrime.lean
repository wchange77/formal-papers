module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susumu Nishimura, "Schlegel Diagram and
   Optimizable Immediate Snapshot Protocol", arXiv:1711.07135, https://arxiv.org/abs/1711.07135.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_07135.ReadWrite

import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count

/-!
# Multi-Round Immediate Snapshot Protocol `IS'`, Lemma 3.3, and Theorem 3.4

Formalizes the multi-round execution semantics of `IS'(n)` (Algorithm 2) and `IS(n)`
(Algorithm 1), Lemma 3.3, wait-free termination at `d = 0`,
Theorem 3.4, the bridge to
`Cslib.Distributed.SetAgreement.IsImmediateSnapshot`, and the solo-step extension lemma
used in Section 4.2, following Section 3.2 of Susumu Nishimura, *Schlegel Diagram and
Optimizable Immediate Snapshot Protocol* (`arXiv:1711.07135`,
`main.tex`, lines 1177--1282).

## Main definitions

* `Papers.arxiv_1711_07135.ISPrimeExec`: multi-round asynchronous SWMR executions of `IS'(n)`
  and `IS(n)` across the `n + 1` register arrays `mem_n, ..., mem_0`.
* `Papers.arxiv_1711_07135.roundSigma`, `Papers.arxiv_1711_07135.roundTau`,
  `Papers.arxiv_1711_07135.isPrimeOutputs`, `Papers.arxiv_1711_07135.ISPrimeExec.outputOf?`.

## Main results

* `Papers.arxiv_1711_07135.is_equiv_isPrime`: exact round-by-round equivalence between
  Algorithm 1 (`IS`) and Algorithm 2 (`IS'`) (`main.tex`, line 1144).
* `Papers.arxiv_1711_07135.roundSchlegel_dim`,
  `Papers.arxiv_1711_07135.roundSchlegel_decids`,
  `Papers.arxiv_1711_07135.roundSchlegel_simplex`: **Lemma 3.3**
  (`\label{lem:roundSchlegel}`, parts (i)--(iii)).
* `Papers.arxiv_1711_07135.isPrime_waitFree_roundZero`: wait-free termination at `d = 0`.
* `Papers.arxiv_1711_07135.th_ISprotocol`: **Theorem 3.4**:
  outputs of non-faulty processes executing `IS'(n)` belong to `Ch σ`.
* `Papers.arxiv_1711_07135.isPrimeOutputs_isImmediateSnapshot`: bridge to
  `Cslib.Distributed.SetAgreement.IsImmediateSnapshot` on crash-free executions.
* `Papers.arxiv_1711_07135.ISPrimeExec.exists_soloStep`: solo-round trace extension preserving
  all other processes' completions and collected views.
-/

public section

namespace Papers.arxiv_1711_07135

open Finset
open Cslib.Distributed.SetAgreement
open PreAbstractSimplicialComplex

/-! ### Multi-round execution of `IS'(n)` (Algorithm 2), Lemma 3.3, and Theorem 3.4 -/

section MultiRoundISPrime

/-- An asynchronous crash-fault execution of the multi-round protocol `IS'(n)` (Algorithm 2,
`main.tex`, lines 1119--1140) by `n + 1` processes `P` across the `n + 1` shared-memory arrays
`mem_n, ..., mem_0`.

Processes run asynchronously across arbitrary rounds (`events : List (Fin (n + 1) × RWEvent P)`):
each round `d` has a well-formed SWMR trace projected from `events`, and a process `p` may enter
round `d < n` only if `p` completed round `d + 1` with `|view| ≠ d + 2` (i.e., `WOScan(d + 1)`
returned `Sum.inl (inp p)`). -/
structure ISPrimeExec (P V : Type*) [Fintype P] [DecidableEq P] [DecidableEq V]
    (n : ℕ) (inp : P → V) where
  /-- Global interleaved sequence of `(round, atomic SWMR event)` steps. -/
  events : List (Fin (n + 1) × RWEvent P)
  /-- Each process writes at most once to each array `mem_d`. -/
  write_once : ∀ (d : Fin (n + 1)) (p : P),
    (events.filterMap fun re => if re.1 = d then some re.2 else none).count (RWEvent.write p) ≤ 1
  /-- Within each array `mem_d`, every collect read by `p` occurs strictly after `p`'s write. -/
  write_before_read : ∀ (d : Fin (n + 1)) (p q : P) (tr₁ tr₂ : List (RWEvent P)),
    (events.filterMap fun re => if re.1 = d then some re.2 else none) =
      tr₁ ++ RWEvent.read p q :: tr₂ → RWEvent.write p ∈ tr₁
  /-- Sequential control-flow invariant of `IS'`: a process `p` takes steps in `mem_d` (for
  `d + 1 ≤ n`) only if `p` completed `WOScan(d + 1)` and did not witness `d + 2` values. -/
  enter_round : ∀ (d : ℕ) (hd : d + 1 ≤ n) (e : RWEvent P),
    (⟨d, by omega⟩, e) ∈ events →
      let trPrev := events.filterMap fun re =>
        if re.1 = ⟨d + 1, by omega⟩ then some re.2 else none
      RWEvent.write e.actor ∈ trPrev ∧
      (∀ q : P, RWEvent.read e.actor q ∈ trPrev) ∧
      ((rwRun inp trPrev).collected e.actor).card ≠ d + 2

/-- Projection of the global multi-round trace onto array `mem_d`. -/
def ISPrimeExec.projEvents {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) :
    List (RWEvent P) :=
  E.events.filterMap fun re => if re.1 = d then some re.2 else none

/-- Processes that completed `WOScan(d)` in `E`. -/
def ISPrimeExec.roundCompleted {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) : Finset P :=
  Finset.univ.filter fun p =>
    RWEvent.write p ∈ E.projEvents d ∧ ∀ q : P, RWEvent.read p q ∈ E.projEvents d

/-- View collected by process `p` in array `mem_d`. -/
def ISPrimeExec.roundView {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) (p : P) : Finset V :=
  (rwRun inp (E.projEvents d)).collected p

/-- Participating process set `A_d` eligible for round `d` (`A_n = univ`; for `d < n`, those
processes that completed round `d + 1` with `|view| ≠ d + 2`, i.e., returned `Sum.inl (inp p)`). -/
def ISPrimeExec.roundParticipants {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) : Finset P :=
  if h : d.1 + 1 ≤ n then
    (E.roundCompleted ⟨d.1 + 1, by omega⟩).filter fun p =>
      (E.roundView ⟨d.1 + 1, by omega⟩ p).card ≠ d.1 + 2
  else
    Finset.univ

/-- Package the projected trace of round `d` as a `WOScanTrace` over `E.roundParticipants d`. -/
def ISPrimeExec.roundTrace {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) :
    WOScanTrace P (E.roundParticipants d) where
  events := E.projEvents d
  only_participants e he := by
    simp only [ISPrimeExec.projEvents, List.mem_filterMap] at he
    obtain ⟨⟨r, e'⟩, hmem, hif⟩ := he
    split_ifs at hif with hr
    · have heq_e : e' = e := Option.some.inj hif
      subst heq_e
      subst hr
      simp only [ISPrimeExec.roundParticipants]
      split_ifs with hlt
      · obtain ⟨hwr, hrd, hne⟩ := E.enter_round r.1 hlt e' hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, hrd⟩, hne⟩
      · exact Finset.mem_univ _
  write_once := E.write_once d
  write_before_read := E.write_before_read d

/-- Result returned by `WOScan(d)` for process `p` in `E`. -/
def ISPrimeExec.roundResult {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) (p : P) :
    V ⊕ StepView P V :=
  woscanResult inp d.1 (E.roundTrace d) p

/-- Processes completing round `d` in `E.roundTrace d` coincide with `E.roundCompleted d`. -/
theorem ISPrimeExec.roundTrace_completed {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) :
    (E.roundTrace d).completed = E.roundCompleted d := by
  ext p
  rw [WOScanTrace.mem_completed_iff]
  simp only [ISPrimeExec.roundCompleted, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · rintro ⟨hwr, hrd⟩
    exact ⟨(E.roundTrace d).only_participants (.write p) hwr, hwr, hrd⟩

/-- Process `p` decides in round `d` iff `p` completed `WOScan(d)` and `|view| = d + 1`. -/
def ISPrimeExec.decidedAt {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) (p : P) : Prop :=
  p ∈ E.roundCompleted d ∧ (E.roundView d p).card = d.1 + 1

/-- Semantic characterization of `ISPrimeExec.decidedAt`. -/
theorem ISPrimeExec.decidedAt_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : Fin (n + 1)} {p : P} :
    E.decidedAt d p ↔ p ∈ E.roundCompleted d ∧ (E.roundView d p).card = d.1 + 1 :=
  Iff.rfl

/-- Membership in `E.projEvents d` is equivalent to `(d, e) ∈ E.events`. -/
theorem ISPrimeExec.mem_projEvents_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : Fin (n + 1)} {e : RWEvent P} :
    e ∈ E.projEvents d ↔ (d, e) ∈ E.events := by
  simp only [ISPrimeExec.projEvents, List.mem_filterMap]
  constructor
  · rintro ⟨⟨d', e'⟩, hmem, hif⟩
    split_ifs at hif with hd'
    subst hd'
    cases Option.some.inj hif
    exact hmem
  · intro hmem
    exact ⟨(d, e), hmem, by simp⟩

/-- Explicit formula for `E.projEvents d`. -/
theorem ISPrimeExec.projEvents_eq {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) :
    E.projEvents d = E.events.filterMap (fun re => if re.1 = d then some re.2 else none) := by
  rfl

/-- Semantic characterization of `E.roundCompleted d`. -/
theorem ISPrimeExec.mem_roundCompleted_iff {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : Fin (n + 1)} {p : P} :
    p ∈ E.roundCompleted d ↔
      RWEvent.write p ∈ E.projEvents d ∧ ∀ q : P, RWEvent.read p q ∈ E.projEvents d := by
  simp [ISPrimeExec.roundCompleted]

/-- Semantic characterization of `E.roundView d p`. -/
theorem ISPrimeExec.roundView_eq_collected {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) (p : P) :
    E.roundView d p = (rwRun inp (E.projEvents d)).collected p := by
  rfl

/-- Every process completing round `d` performed `RWEvent.write p` in round `d`. -/
theorem ISPrimeExec.mem_roundCompleted_write {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : Fin (n + 1)} {p : P}
    (hp : p ∈ E.roundCompleted d) :
    (d, RWEvent.write p) ∈ E.events :=
  E.mem_projEvents_iff.mp (Finset.mem_filter.mp hp).2.1

/-- Every process completing round `d` observes its own input `inp p` in `E.roundView d p`. -/
theorem ISPrimeExec.self_mem_roundView_of_completed {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : Fin (n + 1)} {p : P}
    (hp : p ∈ E.roundCompleted d) :
    inp p ∈ E.roundView d p :=
  self_mem_collected_of_completed inp (E.roundTrace d)
    ((E.roundTrace_completed d).symm ▸ hp)

/-- Every process is eligible in the initial round `d = n`. -/
theorem ISPrimeExec.mem_roundParticipants_top {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (p : P) :
    p ∈ E.roundParticipants ⟨n, Nat.lt_succ_self n⟩ := by
  simp [ISPrimeExec.roundParticipants]

/-- Characterization of `E.roundParticipants d` for rounds `d < n`. -/
theorem ISPrimeExec.mem_roundParticipants_of_lt {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : Fin (n + 1)}
    (hd : d.1 + 1 ≤ n) {p : P} :
    p ∈ E.roundParticipants d ↔
      p ∈ E.roundCompleted ⟨d.1 + 1, by omega⟩ ∧
        (E.roundView ⟨d.1 + 1, by omega⟩ p).card ≠ d.1 + 2 := by
  simp [ISPrimeExec.roundParticipants, hd]

/-- Every process decides in **at most one** round of `IS'(n)`. -/
theorem ISPrimeExec.decidedAt_unique {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d₁ d₂ : Fin (n + 1)} {p : P}
    (h₁ : E.decidedAt d₁ p) (h₂ : E.decidedAt d₂ p) : d₁ = d₂ := by
  have hno_higher : ∀ (d k : ℕ) (hd : d ≤ n) (hk : d < k) (hkn : k ≤ n),
      p ∈ E.roundCompleted ⟨d, by omega⟩ → ¬ E.decidedAt ⟨k, by omega⟩ p := by
    intro d k hd hk hkn
    induction hdiff : k - d generalizing d with
    | zero => omega
    | succ m ih =>
      intro hpComp hdec
      have hd1 : d + 1 ≤ n := by omega
      have hwr_d : RWEvent.write p ∈ E.projEvents ⟨d, by omega⟩ :=
        (Finset.mem_filter.mp hpComp).2.1
      have hpart : p ∈ E.roundParticipants ⟨d, by omega⟩ :=
        (E.roundTrace ⟨d, by omega⟩).only_participants (.write p) hwr_d
      simp only [ISPrimeExec.roundParticipants, hd1, ↓reduceDIte, Finset.mem_filter] at hpart
      by_cases heq : d + 1 = k
      · subst heq
        exact hpart.2 hdec.2
      · exact ih (d + 1) hd1 (by omega) (by omega) hpart.1 hdec
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hno_higher d₁.1 d₂.1 (by omega) hlt (by omega) h₁.1 h₂
  · exact hno_higher d₂.1 d₁.1 (by omega) hgt (by omega) h₂.1 h₁

/-- **Equivalence of Algorithm 1 (`IS(n)`) and Algorithm 2 (`IS'(n)`)** (`main.tex`, line 1144):
at every round `d`, process `p` decides in `IS'(n)` (i.e. `WOScan(d)` returns `u ≠ v_p`) iff
process `p` decides in `IS(n)` (i.e. `WScan(d)` observes `|view| = d + 1`), and both return the
exact same `(p, view)`. -/
theorem is_equiv_isPrime {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) (p : P) :
    (E.roundResult d p ≠ Sum.inl (inp p) ↔ (E.roundView d p).card = d.1 + 1) ∧
    ((E.roundView d p).card = d.1 + 1 →
      E.roundResult d p = Sum.inr ⟨p, E.roundView d p⟩) := by
  have h := wscan_equiv_woscan inp d.1 (E.roundTrace d) p
  have hseen : (wscanResult inp (E.roundTrace d) p).seen = E.roundView d p := wscanResult_seen _ _ _
  have hproc : (wscanResult inp (E.roundTrace d) p).proc = p := wscanResult_proc _ _ _
  have hwscan : wscanResult inp (E.roundTrace d) p = ⟨p, E.roundView d p⟩ :=
    StepView.ext hproc hseen
  simpa only [ISPrimeExec.roundResult, hwscan] using h

/-- The set `σ_d` of Lemma 3.3 (`main.tex`, lines 1181--1185):
* for `d ≤ n`, the set of results successfully returned by `WOScan(d)`;
* for `d = n + 1`, the initial simplex `σ_{n+1} = {v_0, ..., v_n}` (embedded via `Sum.inl`). -/
def roundSigma {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : ℕ) :
    Finset (V ⊕ StepView P V) :=
  if h : d ≤ n then
    woscanOutputs inp d (E.roundTrace ⟨d, by omega⟩)
  else
    (Finset.univ.image inp).image Sum.inl

/-- The set `τ_d` of Lemma 3.3 (`main.tex`, lines 1183--1185):
the set of values returned (decided) by a call `IS'(k)` for some `k ≥ d` (with `d ≤ k ≤ n`);
in particular `τ_{n+1} = ∅`. -/
def roundTau {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : ℕ) :
    Finset (V ⊕ StepView P V) :=
  ((Finset.univ : Finset (Fin (n + 1))).filter fun k => d ≤ k.1).biUnion fun k =>
    (roundSigma E k.1).filter fun x => x.isRight = true

theorem roundSigma_top {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) :
    roundSigma E (n + 1) = (Finset.univ.image inp).image Sum.inl := by
  simp [roundSigma]

theorem roundTau_top {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) :
    roundTau E (n + 1) = ∅ := by
  ext x
  simp only [roundTau, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro k hk
  omega

/-- Every `Sum.inl` element in `roundSigma E d` belongs to `roundSigma E (n + 1)`, while every
`Sum.inr` element lies outside `roundSigma E (n + 1)`. -/
private theorem roundSigma_sdiff_top {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : ℕ} (hd : d ≤ n) :
    roundSigma E d \ roundSigma E (n + 1) =
      (roundSigma E d).filter fun x => x.isRight = true := by
  ext (v | w)
  · simp only [Finset.mem_sdiff, roundSigma_top, Finset.mem_image, Finset.mem_univ, true_and,
      Sum.inl.injEq, exists_eq_right, Finset.mem_filter, Sum.isRight_inl, Bool.false_eq_true,
      and_false, iff_false, not_and, not_not]
    intro hv
    simp only [roundSigma, hd, ↓reduceDIte, mem_woscanOutputs_iff] at hv
    obtain ⟨p, _, hres⟩ := hv
    exact ⟨p, (woscanResult_eq_inl_iff.mp hres).2⟩
  · simp [roundSigma_top]

/-- The `Sum.inl` intersection `roundSigma E d ∩ roundSigma E (n + 1)` coincides with
`(roundSigma E d).toLeft.image Sum.inl`. -/
private theorem roundSigma_inter_top {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : ℕ} (hd : d ≤ n) :
    roundSigma E d ∩ roundSigma E (n + 1) = (roundSigma E d).toLeft.image Sum.inl := by
  ext (v | w)
  · simp only [Finset.mem_inter, roundSigma_top, Finset.mem_image, Finset.mem_univ, true_and,
      Sum.inl.injEq, exists_eq_right, Finset.mem_toLeft, and_iff_left_iff_imp]
    intro hv
    simp only [roundSigma, hd, ↓reduceDIte, mem_woscanOutputs_iff] at hv
    obtain ⟨p, _, hres⟩ := hv
    exact ⟨p, (woscanResult_eq_inl_iff.mp hres).2⟩
  · simp [roundSigma_top]

/-- Every element of `roundTau E d` is a `Sum.inr` vertex (decided `StepView`). -/
theorem isRight_of_mem_roundTau {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : ℕ} {x : V ⊕ StepView P V}
    (hx : x ∈ roundTau E d) : x.isRight = true := by
  simp only [roundTau, Finset.mem_biUnion, Finset.mem_filter] at hx
  obtain ⟨_, -, -, hr⟩ := hx
  exact hr

/-- For `d + 1 ≤ n`, `(E.roundParticipants d).image inp = (roundSigma E (d + 1)).toLeft`. -/
private theorem roundParticipants_image_eq_toLeft {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : ℕ} (hd : d + 1 ≤ n) :
    (E.roundParticipants ⟨d, by omega⟩).image inp = (roundSigma E (d + 1)).toLeft := by
  have hpart : ∀ p, p ∈ E.roundParticipants ⟨d, by omega⟩ ↔
      p ∈ E.roundCompleted ⟨d + 1, by omega⟩ ∧ (E.roundView ⟨d + 1, by omega⟩ p).card ≠ d + 2 := by
    intro p
    simp [ISPrimeExec.roundParticipants, hd]
  ext v
  simp only [Finset.mem_image, hpart, Finset.mem_toLeft, roundSigma, hd, ↓reduceDIte,
    mem_woscanOutputs_iff]
  constructor
  · rintro ⟨p, ⟨hpComp, hcard⟩, rfl⟩
    refine ⟨p, (E.roundTrace_completed ⟨d + 1, by omega⟩).symm ▸ hpComp, ?_⟩
    exact woscanResult_eq_inl_iff.mpr ⟨hcard, rfl⟩
  · rintro ⟨p, hpComp, hres⟩
    obtain ⟨hcard, hv⟩ := woscanResult_eq_inl_iff.mp hres
    exact ⟨p, ⟨(E.roundTrace_completed ⟨d + 1, by omega⟩) ▸ hpComp, hcard⟩, hv⟩

/-- Injective input helper from `∀ p, color (inp p) = p`. -/
private theorem inp_injective_of_color {P V : Type*} {color : V → P} {inp : P → V}
    (hcol : ∀ p : P, color (inp p) = p) : Function.Injective inp :=
  fun p₁ p₂ h => by
    have := congrArg color h
    rwa [hcol p₁, hcol p₂] at this

/-- **Lemma 3.3(i)** (`\label{lem:rSch:dim}`, `main.tex`, line 1207):
for every `d` (`0 ≤ d ≤ n + 1`), `dim(σ_d ∩ σ_{n+1}) < d` (equivalently
`(σ_d ∩ σ_{n+1}).card ≤ d`). -/
theorem roundSchlegel_dim {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ p : P, color (inp p) = p)
    (E : ISPrimeExec P V n inp) :
    ∀ {d : ℕ}, d ≤ n + 1 →
      dimension (simplex (roundSigma E d ∩ roundSigma E (n + 1))) < (d : WithBot ℕ∞) := by
  have hinj := inp_injective_of_color hcol
  suffices hcard_bound : ∀ m : ℕ, m ≤ n + 1 →
      (roundSigma E (n + 1 - m) ∩ roundSigma E (n + 1)).card ≤ n + 1 - m by
    intro d hd
    rw [dimension_simplex_lt_iff]
    have h := hcard_bound (n + 1 - d) (by omega)
    have heq : n + 1 - (n + 1 - d) = d := by omega
    rwa [heq] at h
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.sub_zero, Finset.inter_self, roundSigma_top]
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, hcardP]
  | succ m ih =>
    set d := n + 1 - (m + 1) with hd_def
    have hd_le : d ≤ n := by omega
    have hpart_le : (E.roundParticipants ⟨d, by omega⟩).card ≤ d + 1 := by
      by_cases hdn : d + 1 ≤ n
      · have hsucc : d + 1 = n + 1 - m := by omega
        have hih := ih (by omega)
        rw [← hsucc, roundSigma_inter_top E hdn,
          Finset.card_image_of_injective _ Sum.inl_injective] at hih
        rw [← Finset.card_image_of_injective _ hinj,
          roundParticipants_image_eq_toLeft E hdn]
        exact hih
      · have hd_eq_n : d = n := by omega
        simp only [ISPrimeExec.roundParticipants, hdn, ↓reduceDIte, Finset.card_univ, hcardP]
        omega
    rw [roundSigma_inter_top E hd_le, Finset.card_image_of_injective _ Sum.inl_injective]
    simp only [roundSigma, hd_le, ↓reduceDIte]
    exact card_toLeft_woscanOutputs_le (fun p _ => hcol p) hpart_le (E.roundTrace ⟨d, by omega⟩)

/-- **Lemma 3.3(ii)** (`\label{lem:rSch:decids}`, `main.tex`, lines 1222--1223):
for every `d` (`0 ≤ d ≤ n`), `τ_d = τ_{d+1} * (σ_d \ σ_{n+1})` (disjoint union) and
`τ_d ∩ σ_{n+1} = ∅`. -/
theorem roundSchlegel_decids {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : ℕ} (hd : d ≤ n) :
    roundTau E d = roundTau E (d + 1) ∪ (roundSigma E d \ roundSigma E (n + 1)) ∧
    Disjoint (roundTau E (d + 1)) (roundSigma E d \ roundSigma E (n + 1)) ∧
    Disjoint (roundTau E d) (roundSigma E (n + 1)) := by
  have hsdiff : roundSigma E d \ roundSigma E (n + 1) =
      (roundSigma E d).filter fun x => x.isRight = true :=
    roundSigma_sdiff_top E hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hsdiff]
    ext x
    simp only [roundTau, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨k, hdk, hx, hxr⟩
      by_cases heq : k.1 = d
      · right
        exact ⟨heq ▸ hx, hxr⟩
      · left
        exact ⟨k, by omega, hx, hxr⟩
    · rintro (⟨k, hdk, hx, hxr⟩ | ⟨hx, hxr⟩)
      · exact ⟨k, by omega, hx, hxr⟩
      · exact ⟨⟨d, by omega⟩, le_rfl, hx, hxr⟩
  · rw [hsdiff, Finset.disjoint_left]
    intro x hxTau hxSig
    simp only [roundTau, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxTau
    obtain ⟨k, hdk, hxk, _⟩ := hxTau
    obtain ⟨hxd, hxr⟩ := Finset.mem_filter.mp hxSig
    rcases x with v | w
    · simp at hxr
    · have hk_le : k.1 ≤ n := by omega
      simp only [roundSigma, hk_le, hd, ↓reduceDIte, mem_woscanOutputs_iff,
        E.roundTrace_completed] at hxk hxd
      obtain ⟨p₁, hp₁, hres₁⟩ := hxk
      obtain ⟨p₂, hp₂, hres₂⟩ := hxd
      obtain ⟨h1, hw1⟩ := woscanResult_eq_inr_iff.mp hres₁
      obtain ⟨h2, hw2⟩ := woscanResult_eq_inr_iff.mp hres₂
      have hp12 : p₁ = p₂ := congrArg StepView.proc (hw1.trans hw2.symm)
      subst hp12
      have heq := E.decidedAt_unique ⟨hp₁, h1⟩ ⟨hp₂, h2⟩
      have : k.1 = d := congrArg Fin.val heq
      omega
  · rw [Finset.disjoint_left]
    intro x hxTau hxTop
    have hxr := isRight_of_mem_roundTau E hxTau
    rw [roundSigma_top] at hxTop
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxTop
    simp at hxr

/-- Disjointness of `τ_{d+1}` and `σ_d` (ensuring `τ_{d+1} * σ_d` is a genuine join). -/
theorem roundTau_succ_disjoint_roundSigma {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : ℕ} (hd : d ≤ n) :
    Disjoint (roundTau E (d + 1)) (roundSigma E d) := by
  have hdec := roundSchlegel_decids E hd
  rw [Finset.disjoint_left]
  intro x hxTau hxSig
  have hxr := isRight_of_mem_roundTau E hxTau
  have hxSdiff : x ∈ roundSigma E d \ roundSigma E (n + 1) := by
    rw [roundSigma_sdiff_top E hd]
    exact Finset.mem_filter.mpr ⟨hxSig, hxr⟩
  exact Finset.disjoint_left.mp hdec.2.1 hxTau hxSdiff

/-- **Lemma 3.3(iii)** (`\label{lem:rSch:simplex}`, `main.tex`, line 1226):
for every `d` (`0 ≤ d ≤ n`), `τ_{d+1} * σ_d` belongs to `Sch^{cls σ_{n+1}}_{d, n} σ_{n+1}`
(whenever nonempty; `∅` is the `(-1)`-simplex). -/
theorem roundSchlegel_simplex {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ p : P, color (inp p) = p)
    (E : ISPrimeExec P V n inp) :
    ∀ {d : ℕ}, d ≤ n →
      (roundTau E (d + 1) ∪ roundSigma E d).Nonempty →
        roundTau E (d + 1) ∪ roundSigma E d ∈
          schlegelIter color (simplex (Finset.univ.image inp)) d n
            ((simplex (Finset.univ.image inp)).map Sum.inl) := by
  have hinj := inp_injective_of_color hcol
  let σ₀ : Finset V := Finset.univ.image inp
  let C := simplex σ₀
  suffices ∀ m : ℕ, m ≤ n →
      (roundTau E (n - m + 1) ∪ roundSigma E (n - m)).Nonempty →
        roundTau E (n - m + 1) ∪ roundSigma E (n - m) ∈
          schlegelIter color C (n - m) n (C.map Sum.inl) by
    intro d hd hne
    have h := this (n - d) (by omega)
    have heq : n - (n - d) = d := by omega
    rw [heq] at h
    exact h hne
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.sub_zero, roundTau_top, Finset.empty_union]
    intro hne
    rw [schlegelIter_self, mem_schlegelStep_iff]
    have hσ₀_ne : σ₀.Nonempty := by
      have hpos : 0 < (Finset.univ : Finset P).card := by rw [Finset.card_univ, hcardP]; omega
      exact (Finset.card_pos.mp hpos).image inp
    have hpart_n : E.roundParticipants ⟨n, by omega⟩ = Finset.univ := by
      simp [ISPrimeExec.roundParticipants]
    have hpart_img : (E.roundParticipants ⟨n, by omega⟩).image inp = σ₀ := by
      rw [hpart_n]
    have hσ_mem : roundSigma E n ∈ schlegelSimplex color n σ₀ := by
      simp only [roundSigma, le_refl, ↓reduceDIte] at hne ⊢
      have hw := woscan_mem_schlegelSimplex_le (fun p _ => hcol p)
        (by rw [hpart_n, Finset.card_univ, hcardP]) (E.roundTrace ⟨n, by omega⟩) hne
      rwa [hpart_img] at hw
    refine ⟨hne, σ₀, ∅, roundSigma E n, ?_, Or.inr (self_mem_simplex.mpr hσ₀_ne),
      Or.inr hσ_mem, ?_⟩
    · refine mem_map_iff.mpr ⟨σ₀, self_mem_simplex.mpr hσ₀_ne, ?_⟩
      ext (v | w) <;> simp
    · ext (v | w) <;> simp
  | succ m ih =>
    set d := n - (m + 1) with hd_def
    have hd_le : d ≤ n := by omega
    have hd1_le : d + 1 ≤ n := by omega
    have hsucc : d + 1 = n - m := by omega
    intro hne
    rw [schlegelIter_eq_step color C hd_le, mem_schlegelStep_iff]
    let σPrev : Finset V := (roundSigma E (d + 1)).toLeft
    let τPrev : Finset (StepView P V) := (roundTau E (d + 1)).toRight
    have hτPrev_eq : (∅ : Finset V).disjSum τPrev = roundTau E (d + 1) := by
      ext (v | w)
      · simp only [Finset.inl_mem_disjSum, Finset.notMem_empty, false_iff]
        intro hv
        have := isRight_of_mem_roundTau E hv
        simp at this
      · simp [τPrev]
    have hprev_eq : σPrev.disjSum τPrev = roundTau E (d + 2) ∪ roundSigma E (d + 1) := by
      have hdec := (roundSchlegel_decids E hd1_le).1
      have hsdiff := roundSigma_sdiff_top E hd1_le
      ext (v | w)
      · simp only [σPrev, Finset.inl_mem_disjSum, Finset.mem_toLeft, Finset.mem_union]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exfalso
            have := isRight_of_mem_roundTau E h
            simp at this
          · exact h
      · simp only [τPrev, Finset.inr_mem_disjSum, Finset.mem_toRight, hdec, hsdiff,
          Finset.mem_union, Finset.mem_filter, Sum.isRight_inr, and_true]
    have hpart_eq : (E.roundParticipants ⟨d, by omega⟩).image inp = σPrev :=
      roundParticipants_image_eq_toLeft E hd1_le
    have hprev_ne : (roundTau E (d + 2) ∪ roundSigma E (d + 1)).Nonempty := by
      rw [← hprev_eq]
      obtain ⟨x, hx⟩ := hne
      rcases Finset.mem_union.mp hx with hxTau | hxSig
      · rcases x with v | w
        · exfalso
          have := isRight_of_mem_roundTau E hxTau
          simp at this
        · exact ⟨Sum.inr w, Finset.inr_mem_disjSum.mpr (Finset.mem_toRight.mpr hxTau)⟩
      · simp only [roundSigma, hd_le, ↓reduceDIte, mem_woscanOutputs_iff] at hxSig
        obtain ⟨p, hpComp, -⟩ := hxSig
        have hpPart : p ∈ E.roundParticipants ⟨d, by omega⟩ :=
          (E.roundTrace ⟨d, by omega⟩).completed_subset hpComp
        have hvp : inp p ∈ σPrev := hpart_eq ▸ Finset.mem_image_of_mem inp hpPart
        exact ⟨Sum.inl (inp p), Finset.inl_mem_disjSum.mpr hvp⟩
    have hprev_mem : σPrev.disjSum τPrev ∈ schlegelIter color C (d + 1) n (C.map Sum.inl) := by
      have hsucc2 : d + 2 = n - m + 1 := by omega
      have hprev_ne' : (roundTau E (n - m + 1) ∪ roundSigma E (n - m)).Nonempty := by
        rwa [← hsucc2, ← hsucc]
      rw [hprev_eq, hsucc2, hsucc]
      exact ih (by omega) hprev_ne'
    have hσPrev_sub : σPrev ⊆ σ₀ :=
      hpart_eq ▸ Finset.image_subset_image (Finset.subset_univ _)
    have hσPrev_inC : σPrev = ∅ ∨ σPrev ∈ C := by
      rcases σPrev.eq_empty_or_nonempty with h0 | hne'
      · exact Or.inl h0
      · exact Or.inr (mem_simplex.mpr ⟨hne', hσPrev_sub⟩)
    have hσPrev_card : (E.roundParticipants ⟨d, by omega⟩).card ≤ d + 1 := by
      have hdim := roundSchlegel_dim hcardP hcol E (d := d + 1) (by omega)
      rw [dimension_simplex_lt_iff, roundSigma_inter_top E hd1_le,
        Finset.card_image_of_injective _ Sum.inl_injective] at hdim
      rw [← Finset.card_image_of_injective _ hinj, roundParticipants_image_eq_toLeft E hd1_le]
      exact hdim
    have hσd_mem : roundSigma E d = ∅ ∨ roundSigma E d ∈ schlegelSimplex color d σPrev := by
      rcases (roundSigma E d).eq_empty_or_nonempty with h0 | hne'
      · exact Or.inl h0
      · right
        simp only [roundSigma, hd_le, ↓reduceDIte] at hne' ⊢
        have hw := woscan_mem_schlegelSimplex_le (fun p _ => hcol p) hσPrev_card
          (E.roundTrace ⟨d, by omega⟩) hne'
        rwa [hpart_eq] at hw
    refine ⟨hne, σPrev, τPrev, roundSigma E d, hprev_mem, hσPrev_inC, hσd_mem, ?_⟩
    rw [hτPrev_eq, Finset.union_comm]

/-- Wait-free termination at `d = 0`: no process can return `Sum.inl (inp p)` from `WOScan(0)`,
so every non-faulty process reaching round `0` decides `Sum.inr ⟨p, {inp p}⟩`. -/
theorem isPrime_waitFree_roundZero {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ p : P, color (inp p) = p)
    (E : ISPrimeExec P V n inp) :
    (roundSigma E 0).toLeft = ∅ ∧
    ∀ p ∈ E.roundCompleted ⟨0, Nat.zero_lt_succ n⟩,
      E.roundResult ⟨0, Nat.zero_lt_succ n⟩ p = Sum.inr ⟨p, {inp p}⟩ := by
  have hdim0 := roundSchlegel_dim hcardP hcol E (d := 0) (Nat.zero_le _)
  rw [dimension_simplex_lt_iff, roundSigma_inter_top E (Nat.zero_le n),
    Finset.card_image_of_injective _ Sum.inl_injective, Nat.le_zero, Finset.card_eq_zero] at hdim0
  refine ⟨hdim0, fun p hp => ?_⟩
  have hp_mem : E.roundResult ⟨0, Nat.zero_lt_succ n⟩ p ∈ roundSigma E 0 := by
    simp only [roundSigma, Nat.zero_le, ↓reduceDIte, mem_woscanOutputs_iff, E.roundTrace_completed]
    exact ⟨p, hp, rfl⟩
  have hnotL : E.roundResult ⟨0, Nat.zero_lt_succ n⟩ p ≠ Sum.inl (inp p) := by
    intro hEq
    have hv : inp p ∈ (roundSigma E 0).toLeft := Finset.mem_toLeft.mpr (hEq ▸ hp_mem)
    rw [hdim0] at hv
    exact Finset.notMem_empty _ hv
  have hcard1 : (E.roundView ⟨0, Nat.zero_lt_succ n⟩ p).card = 1 :=
    (is_equiv_isPrime E ⟨0, Nat.zero_lt_succ n⟩ p).1.mp hnotL
  have hself : inp p ∈ E.roundView ⟨0, Nat.zero_lt_succ n⟩ p :=
    self_mem_collected_of_completed inp (E.roundTrace ⟨0, Nat.zero_lt_succ n⟩)
      ((E.roundTrace_completed ⟨0, Nat.zero_lt_succ n⟩).symm ▸ hp)
  have hview_eq : E.roundView ⟨0, Nat.zero_lt_succ n⟩ p = {inp p} := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
    rw [hv] at hself ⊢
    rw [Finset.mem_singleton.mp hself]
  have hres := (is_equiv_isPrime E ⟨0, Nat.zero_lt_succ n⟩ p).2 hcard1
  rwa [hview_eq] at hres

/-- The set `τ` of `StepView` results returned by all non-faulty processes in an execution `E`
of `IS'(n)`. -/
def isPrimeOutputs {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) : Finset (StepView P V) :=
  (roundTau E 0).toRight

/-- `isPrimeOutputs E` embedded via `Sum.inr` equals `τ_1 ∪ σ_0`. -/
theorem image_inr_isPrimeOutputs {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ p : P, color (inp p) = p)
    (E : ISPrimeExec P V n inp) :
    (isPrimeOutputs E).image Sum.inr = roundTau E 1 ∪ roundSigma E 0 := by
  have hL0 := (isPrime_waitFree_roundZero hcardP hcol E).1
  have hdec0 := (roundSchlegel_decids E (Nat.zero_le n)).1
  have hsdiff0 := roundSigma_sdiff_top E (Nat.zero_le n)
  have hsig0_right : ((roundSigma E 0).filter fun x => x.isRight = true) = roundSigma E 0 := by
    ext (v | w)
    · simp only [Finset.mem_filter, Sum.isRight_inl, Bool.false_eq_true, and_false, false_iff]
      intro hv
      have : v ∈ (roundSigma E 0).toLeft := Finset.mem_toLeft.mpr hv
      rw [hL0] at this
      exact Finset.notMem_empty v this
    · simp
  rw [hsdiff0, hsig0_right] at hdec0
  rw [← hdec0]
  ext (v | w)
  · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
    intro hv
    have := isRight_of_mem_roundTau E hv
    simp at this
  · simp [isPrimeOutputs]

/-- **Theorem 3.4** (`\label{th:ISprotocol}`, `main.tex`, lines 1262--1268):
suppose `n + 1` processes executed `IS'(n)` with chromatic initial input simplex
`σ = Finset.univ.image inp` (`color (inp p) = p`). If `τ = isPrimeOutputs E` is the set of
results returned by non-faulty processes, then `τ ∈ Ch σ` (whenever `τ` is nonempty; `∅` is
the `(-1)`-simplex). -/
theorem th_ISprotocol {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ p : P, color (inp p) = p)
    (E : ISPrimeExec P V n inp) :
    (isPrimeOutputs E).Nonempty →
      isPrimeOutputs E ∈ chromaticSubdiv color (simplex (Finset.univ.image inp)) := by
  intro hne
  have hinj := inp_injective_of_color hcol
  let σ := Finset.univ.image inp
  have hσ_card : σ.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcardP]
  have hpure : IsPure (simplex σ) n := isPure_simplex hσ_card
  have hchr : IsChromaticComplex color (simplex σ) := by
    refine isChromaticComplex_simplex_iff.mpr
      (isChromaticSimplex_iff.mpr fun v₁ hv₁ v₂ hv₂ hce => ?_)
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hv₂
    rw [hcol p₁, hcol p₂] at hce
    rw [hce]
  have hmem := roundSchlegel_simplex hcardP hcol E (d := 0) (Nat.zero_le n)
    (image_inr_isPrimeOutputs hcardP hcol E ▸ hne.image Sum.inr)
  rw [← image_inr_isPrimeOutputs hcardP hcol E, chromaticSubdiv_eq_schlegelIter hpure hchr,
    PreAbstractSimplicialComplex.image_mem_map_iff Sum.inr_injective] at hmem
  exact hmem

/-- Every crash-free execution of `IS'(n)` (where every process `p : P` decides in some round)
produces a snapshot assignment satisfying `Cslib.Distributed.SetAgreement.IsImmediateSnapshot`
(and hence corresponds to a unique `ISSchedule`). -/
theorem isPrimeOutputs_isImmediateSnapshot {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ p : P, color (inp p) = p)
    (E : ISPrimeExec P V n inp)
    (hfull : ∀ p : P, ∃ w ∈ isPrimeOutputs E, w.proc = p) :
    IsImmediateSnapshot (simplexSnapshot color (isPrimeOutputs E)) := by
  have hne : (isPrimeOutputs E).Nonempty := by
    have hpos : 0 < (Finset.univ : Finset P).card := by rw [Finset.card_univ, hcardP]; omega
    obtain ⟨p, _⟩ := Finset.card_pos.mp hpos
    obtain ⟨w, hw, _⟩ := hfull p
    exact ⟨w, hw⟩
  have hch := th_ISprotocol hcardP hcol E hne
  have hcol_img : (Finset.univ.image inp).image color = Finset.univ := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨inp p, ⟨p, rfl⟩, hcol p⟩
  have hfull_eq : (isPrimeOutputs E).image StepView.proc = (Finset.univ.image inp).image color := by
    rw [hcol_img]
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hfull p
  have hisOn := isImmediateSnapshotOn_of_mem_chromaticSubdiv hch hfull_eq
  rw [hcol_img] at hisOn
  exact isImmediateSnapshotOn_univ_iff.mp hisOn

/-! ### Per-process output extraction and solo-step extension lemma -/

/-- The unique `StepView` returned by process `p` in `E` if `p` decided in some round, or `none`
otherwise. -/
noncomputable def ISPrimeExec.outputOf? {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (p : P) : Option (StepView P V) :=
  @dite _ (∃ d : Fin (n + 1), E.decidedAt d p) (Classical.dec _)
    (fun h => some ⟨p, E.roundView h.choose p⟩)
    (fun _ => none)

theorem ISPrimeExec.outputOf?_eq_some_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {p : P} {w : StepView P V} :
    E.outputOf? p = some w ↔ ∃ d : Fin (n + 1), E.decidedAt d p ∧ w = ⟨p, E.roundView d p⟩ := by
  classical
  unfold ISPrimeExec.outputOf?
  split_ifs with h
  · constructor
    · intro heq
      exact ⟨h.choose, h.choose_spec, (Option.some.inj heq).symm⟩
    · rintro ⟨d, hd, rfl⟩
      have heq : d = h.choose := E.decidedAt_unique hd h.choose_spec
      subst heq
      rfl
  · constructor
    · intro h0; cases h0
    · rintro ⟨d, hd, _⟩; exact absurd ⟨d, hd⟩ h

/-- Membership of `w` in `isPrimeOutputs E` is equivalent to `E.outputOf? w.proc = some w`. -/
theorem mem_isPrimeOutputs_iff_outputOf? {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {w : StepView P V} :
    w ∈ isPrimeOutputs E ↔ E.outputOf? w.proc = some w := by
  rw [E.outputOf?_eq_some_iff]
  simp only [isPrimeOutputs, Finset.mem_toRight, roundTau, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, Nat.zero_le, true_and, Sum.isRight_inr, and_true]
  constructor
  · rintro ⟨d, hd⟩
    have hd_le : d.1 ≤ n := by omega
    simp only [roundSigma, hd_le, ↓reduceDIte, mem_woscanOutputs_iff,
      E.roundTrace_completed] at hd
    obtain ⟨p, hpComp, hres⟩ := hd
    obtain ⟨hcard, hw⟩ := woscanResult_eq_inr_iff.mp hres
    have hp : w.proc = p := by rw [← hw]
    rw [hp]
    exact ⟨d, ⟨hpComp, hcard⟩, hw.symm⟩
  · rintro ⟨d, ⟨hpComp, hcard⟩, hw⟩
    refine ⟨d, ?_⟩
    have hd_le : d.1 ≤ n := by omega
    simp only [roundSigma, hd_le, ↓reduceDIte, mem_woscanOutputs_iff,
      E.roundTrace_completed]
    refine ⟨w.proc, hpComp, woscanResult_eq_inr_iff.mpr ⟨hcard, hw.symm⟩⟩

/-- Every value `v` observed in `E.roundView d p` was written in round `d` by some process `q`
with `inp q = v`. -/
theorem ISPrimeExec.mem_roundView_imp_exists_write {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) {d : Fin (n + 1)} {p : P}
    {v : V} (hv : v ∈ E.roundView d p) :
    ∃ q : P, (d, RWEvent.write q) ∈ E.events ∧ inp q = v := by
  obtain ⟨q, tr₁, tr₂, htr, hwr, hq⟩ := (mem_collected_rwRun_iff inp (E.projEvents d) p v).mp hv
  have hmemProj : RWEvent.write q ∈ E.projEvents d := by
    rw [htr]
    exact List.mem_append_left _ hwr
  simp only [ISPrimeExec.projEvents, List.mem_filterMap] at hmemProj
  obtain ⟨⟨d', e⟩, hmemE, hif⟩ := hmemProj
  split_ifs at hif with hd'
  subst hd'
  cases Option.some.inj hif
  exact ⟨q, hmemE, hq⟩

/-- Re-indexing `ISPrimeExec` along an input map `inp₂` that agrees with `inp₁` on every process
that performs an event in `E` preserves all traces, completions, views, and outputs. -/
def ISPrimeExec.castInput {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp₁ inp₂ : P → V} (E : ISPrimeExec P V n inp₁)
    (hagree : ∀ d : Fin (n + 1), ∀ e : RWEvent P, (d, e) ∈ E.events → inp₁ e.actor = inp₂ e.actor) :
    ISPrimeExec P V n inp₂ where
  events := E.events
  write_once := E.write_once
  write_before_read := E.write_before_read
  enter_round := fun d hd e he => by
    obtain ⟨hwr, hrd, hcard⟩ := E.enter_round d hd e he
    have hcolEq : (rwRun inp₂ (E.projEvents ⟨d + 1, by omega⟩)).collected e.actor =
        (rwRun inp₁ (E.projEvents ⟨d + 1, by omega⟩)).collected e.actor := by
      ext v
      simp only [mem_collected_rwRun_iff]
      constructor <;> rintro ⟨q, tr₁, tr₂, htr, hwrq, hv⟩
      · have hqmem : RWEvent.write q ∈ E.projEvents ⟨d + 1, by omega⟩ :=
          htr ▸ List.mem_append_left _ hwrq
        simp only [ISPrimeExec.projEvents, List.mem_filterMap] at hqmem
        obtain ⟨⟨d', e'⟩, hmem', hif⟩ := hqmem
        split_ifs at hif with hd'
        subst hd'
        cases Option.some.inj hif
        exact ⟨q, tr₁, tr₂, htr, hwrq, (hagree _ (.write q) hmem').trans hv⟩
      · have hqmem : RWEvent.write q ∈ E.projEvents ⟨d + 1, by omega⟩ :=
          htr ▸ List.mem_append_left _ hwrq
        simp only [ISPrimeExec.projEvents, List.mem_filterMap] at hqmem
        obtain ⟨⟨d', e'⟩, hmem', hif⟩ := hqmem
        split_ifs at hif with hd'
        subst hd'
        cases Option.some.inj hif
        exact ⟨q, tr₁, tr₂, htr, hwrq, (hagree _ (.write q) hmem').symm.trans hv⟩
    refine ⟨hwr, hrd, ?_⟩
    change ((rwRun inp₂ (E.projEvents ⟨d + 1, by omega⟩)).collected e.actor).card ≠ d + 2
    rw [hcolEq]
    exact hcard

theorem ISPrimeExec.castInput_events {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp₁ inp₂ : P → V} (E : ISPrimeExec P V n inp₁)
    (hagree : ∀ d : Fin (n + 1), ∀ e : RWEvent P, (d, e) ∈ E.events → inp₁ e.actor = inp₂ e.actor) :
    (E.castInput hagree).events = E.events := by
  rfl

theorem ISPrimeExec.castInput_roundCompleted {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp₁ inp₂ : P → V} (E : ISPrimeExec P V n inp₁)
    (hagree : ∀ d : Fin (n + 1), ∀ e : RWEvent P, (d, e) ∈ E.events → inp₁ e.actor = inp₂ e.actor)
    (d : Fin (n + 1)) :
    (E.castInput hagree).roundCompleted d = E.roundCompleted d := by
  rfl

theorem ISPrimeExec.castInput_roundView {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp₁ inp₂ : P → V} (E : ISPrimeExec P V n inp₁)
    (hagree : ∀ d : Fin (n + 1), ∀ e : RWEvent P, (d, e) ∈ E.events → inp₁ e.actor = inp₂ e.actor)
    (d : Fin (n + 1)) (p : P) :
    (E.castInput hagree).roundView d p = E.roundView d p := by
  have hproj : (E.castInput hagree).projEvents d = E.projEvents d := rfl
  ext v
  simp only [ISPrimeExec.roundView, hproj, mem_collected_rwRun_iff]
  constructor <;> rintro ⟨q, tr₁, tr₂, htr, hwrq, hv⟩
  · have hqmem : RWEvent.write q ∈ E.projEvents d := htr ▸ List.mem_append_left _ hwrq
    simp only [ISPrimeExec.projEvents, List.mem_filterMap] at hqmem
    obtain ⟨⟨d', e'⟩, hmem', hif⟩ := hqmem
    split_ifs at hif with hd'
    subst hd'
    cases Option.some.inj hif
    exact ⟨q, tr₁, tr₂, htr, hwrq, (hagree _ (.write q) hmem').trans hv⟩
  · have hqmem : RWEvent.write q ∈ E.projEvents d := htr ▸ List.mem_append_left _ hwrq
    simp only [ISPrimeExec.projEvents, List.mem_filterMap] at hqmem
    obtain ⟨⟨d', e'⟩, hmem', hif⟩ := hqmem
    split_ifs at hif with hd'
    subst hd'
    cases Option.some.inj hif
    exact ⟨q, tr₁, tr₂, htr, hwrq, (hagree _ (.write q) hmem').symm.trans hv⟩

theorem ISPrimeExec.castInput_outputOf? {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp₁ inp₂ : P → V} (E : ISPrimeExec P V n inp₁)
    (hagree : ∀ d : Fin (n + 1), ∀ e : RWEvent P, (d, e) ∈ E.events → inp₁ e.actor = inp₂ e.actor)
    (p : P) :
    (E.castInput hagree).outputOf? p = E.outputOf? p := by
  cases h : E.outputOf? p with
  | none =>
    by_contra hne
    cases h' : (E.castInput hagree).outputOf? p with
    | none => exact hne h'
    | some w =>
      obtain ⟨d, ⟨hc, hcard⟩, hw⟩ := (E.castInput hagree).outputOf?_eq_some_iff.mp h'
      rw [E.castInput_roundCompleted hagree d] at hc
      rw [E.castInput_roundView hagree d p] at hcard hw
      have hsome : E.outputOf? p = some w := E.outputOf?_eq_some_iff.mpr ⟨d, ⟨hc, hcard⟩, hw⟩
      rw [h] at hsome
      cases hsome
  | some w =>
    obtain ⟨d, ⟨hc, hcard⟩, hw⟩ := E.outputOf?_eq_some_iff.mp h
    rw [← E.castInput_roundCompleted hagree d] at hc
    rw [← E.castInput_roundView hagree d p] at hcard hw
    exact (E.castInput hagree).outputOf?_eq_some_iff.mpr ⟨d, ⟨hc, hcard⟩, hw⟩

/-- Appending a solo round `d` (`write p` followed by reading every register `q : P`) for a
process `p` that is eligible at round `d` (`p ∈ E.roundParticipants d`) and has taken no steps in
round `d` produces a valid `ISPrimeExec` preserving every other process's round completions and
collected views, adding only `p`-events, while making `p` complete round `d` and observe `inp p`. -/
theorem ISPrimeExec.exists_soloStep {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp : P → V} (E : ISPrimeExec P V n inp) (d : Fin (n + 1)) (p : P)
    (helig : p ∈ E.roundParticipants d)
    (hfresh : ∀ e ∈ E.projEvents d, e.actor ≠ p) :
    ∃ E' : ISPrimeExec P V n inp,
      (∀ d' : Fin (n + 1), d' ≠ d → E'.projEvents d' = E.projEvents d') ∧
      (∀ d' : Fin (n + 1), ∀ e : RWEvent P, (d', e) ∈ E'.events →
        (d', e) ∈ E.events ∨ e.actor = p) ∧
      (∀ q : P, q ≠ p → ∀ d' : Fin (n + 1),
        (q ∈ E'.roundCompleted d' ↔ q ∈ E.roundCompleted d') ∧
        (E'.roundView d' q = E.roundView d' q)) ∧
      p ∈ E'.roundCompleted d ∧
      inp p ∈ E'.roundView d p := by
  let allP : List P := (Finset.univ : Finset P).toList
  let soloTail : List (RWEvent P) := RWEvent.write p :: allP.map (RWEvent.read p)
  let soloEvs : List (Fin (n + 1) × RWEvent P) := soloTail.map (d, ·)
  have hsolo_actor : ∀ e ∈ soloTail, e.actor = p := by
    intro e he
    simp only [soloTail, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hproj_ne : ∀ d' : Fin (n + 1), d' ≠ d →
      (E.events ++ soloEvs).filterMap (fun re => if re.1 = d' then some re.2 else none) =
        E.projEvents d' := by
    intro d' hd'
    rw [List.filterMap_append]
    have hsolo : soloEvs.filterMap (fun re => if re.1 = d' then some re.2 else none) = [] := by
      simp [soloEvs, hd'.symm]
    rw [hsolo, List.append_nil]
    rfl
  have hproj_eq :
      (E.events ++ soloEvs).filterMap (fun re => if re.1 = d then some re.2 else none) =
        E.projEvents d ++ soloTail := by
    rw [List.filterMap_append]
    have hsolo : soloEvs.filterMap (fun re => if re.1 = d then some re.2 else none) =
        soloTail := by
      simp [soloEvs, List.filterMap_map]
    rw [hsolo]
    rfl
  let E' : ISPrimeExec P V n inp :=
    { events := E.events ++ soloEvs
      write_once := fun d' r => by
        by_cases hd' : d' = d
        · rcases hd' with rfl
          rw [hproj_eq, List.count_append, List.count_cons]
          have hnoRead : (allP.map (RWEvent.read p)).count (RWEvent.write r) = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            obtain ⟨_, _, h0⟩ := List.mem_map.mp hmem
            cases h0
          rw [hnoRead]
          by_cases hrp : r = p
          · subst hrp
            have h0 : (E.projEvents d').count (RWEvent.write r) = 0 := by
              rw [List.count_eq_zero]
              intro hmem
              exact hfresh (.write r) hmem rfl
            simp [h0]
          · simp only [RWEvent.write.injEq, Ne.symm hrp, beq_iff_eq, ↓reduceIte, add_zero]
            exact E.write_once d' r
        · rw [hproj_ne d' hd']
          exact E.write_once d' r
      write_before_read := fun d' r s tr₁ tr₂ hEq => by
        by_cases hd' : d' = d
        · rcases hd' with rfl
          rw [hproj_eq] at hEq
          by_cases hrp : r = p
          · subst hrp
            by_cases hlen : tr₁.length ≤ (E.projEvents d').length
            · exfalso
              rcases Nat.lt_or_eq_of_le hlen with hlt | heqlen
              · have hget := congrArg (fun l => l[tr₁.length]?) hEq
                have hR : (tr₁ ++ RWEvent.read r s :: tr₂)[tr₁.length]? =
                    some (RWEvent.read r s) := by simp
                rw [List.getElem?_append_left hlt, hR] at hget
                exact hfresh (.read r s) (List.mem_of_getElem? hget) rfl
              · have hget := congrArg (fun l => l[tr₁.length]?) hEq
                have hR : (tr₁ ++ RWEvent.read r s :: tr₂)[tr₁.length]? =
                    some (RWEvent.read r s) := by simp
                have hL : (E.projEvents d' ++ soloTail)[tr₁.length]? = some (RWEvent.write r) := by
                  rw [List.getElem?_append_right (by omega), heqlen, Nat.sub_self]
                  rfl
                rw [hL, hR] at hget
                cases hget
            · have hgt : (E.projEvents d').length < tr₁.length := Nat.lt_of_not_ge hlen
              have hget := congrArg (fun l => l[(E.projEvents d').length]?) hEq
              have hL : (E.projEvents d' ++ soloTail)[(E.projEvents d').length]? =
                  some (RWEvent.write r) := by
                rw [List.getElem?_append_right le_rfl, Nat.sub_self]
                rfl
              rw [hL, List.getElem?_append_left hgt] at hget
              exact List.mem_of_getElem? hget.symm
          · have hnotin : RWEvent.read r s ∉ soloTail := fun hm =>
              hrp (hsolo_actor (.read r s) hm)
            have hlt : tr₁.length < (E.projEvents d').length := by
              by_contra hge
              have hle : (E.projEvents d').length ≤ tr₁.length := Nat.le_of_not_lt hge
              have hget := congrArg (fun l => l[tr₁.length]?) hEq
              have hR : (tr₁ ++ RWEvent.read r s :: tr₂)[tr₁.length]? =
                  some (RWEvent.read r s) := by simp
              rw [List.getElem?_append_right hle, hR] at hget
              exact hnotin (List.mem_of_getElem? hget)
            have hsplit : E.projEvents d' =
                tr₁ ++ RWEvent.read r s :: (E.projEvents d').drop (tr₁.length + 1) := by
              have htake : (E.projEvents d').take tr₁.length = tr₁ := by
                have ht := congrArg (List.take tr₁.length) hEq
                rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_left] at ht
                exact ht
              have hget : (E.projEvents d')[tr₁.length]? = some (RWEvent.read r s) := by
                have hg := congrArg (fun l => l[tr₁.length]?) hEq
                rw [List.getElem?_append_left hlt] at hg
                simpa using hg
              have hcons : (E.projEvents d').drop tr₁.length =
                  RWEvent.read r s :: (E.projEvents d').drop (tr₁.length + 1) := by
                rw [List.drop_eq_getElem_cons hlt]
                congr 1
                have hsome := (List.getElem?_eq_getElem hlt).symm.trans hget
                exact Option.some.inj hsome
              conv_lhs => rw [← List.take_append_drop tr₁.length (E.projEvents d')]
              rw [htake, hcons]
            exact E.write_before_read d' r s tr₁ _ hsplit
        · rw [hproj_ne d' hd'] at hEq
          exact E.write_before_read d' r s tr₁ tr₂ hEq
      enter_round := fun r hr e he => by
        by_cases hprev_eq : (⟨r + 1, by omega⟩ : Fin (n + 1)) = d
        · have hr_ne_d : (⟨r, by omega⟩ : Fin (n + 1)) ≠ d := by
            intro h
            have hval := congrArg Fin.val (hprev_eq.trans h.symm)
            simp at hval
          have heE : (⟨r, by omega⟩, e) ∈ E.events := by
            rcases List.mem_append.mp he with h | h
            · exact h
            · exfalso
              obtain ⟨_, _, h0⟩ := List.mem_map.mp h
              exact hr_ne_d (Prod.mk.inj h0).1.symm
          obtain ⟨hwr, hrd, hcard⟩ := E.enter_round r hr e heE
          have hactor_ne : e.actor ≠ p := hfresh (.write e.actor) (hprev_eq ▸ hwr)
          rw [hprev_eq, hproj_eq]
          refine ⟨List.mem_append_left _ (hprev_eq ▸ hwr),
            fun q => List.mem_append_left _ (hprev_eq ▸ hrd q), ?_⟩
          rw [collected_append_of_ne_actor inp (E.projEvents d) soloTail
            (fun e' he' => (hsolo_actor e' he').symm ▸ hactor_ne.symm)]
          exact hprev_eq ▸ hcard
        · rw [hproj_ne ⟨r + 1, by omega⟩ hprev_eq]
          rcases List.mem_append.mp he with hE | hS
          · exact E.enter_round r hr e hE
          · obtain ⟨e', he'S, hpair⟩ := List.mem_map.mp hS
            have hrd : d = ⟨r, by omega⟩ := (Prod.mk.inj hpair).1
            have heeq : e' = e := (Prod.mk.inj hpair).2
            have hact : e.actor = p := heeq ▸ hsolo_actor e' he'S
            rw [hact]
            have helig' := helig
            rw [hrd] at helig'
            simp only [ISPrimeExec.roundParticipants, hr, ↓reduceDIte, Finset.mem_filter,
              ISPrimeExec.roundCompleted, Finset.mem_univ, true_and] at helig'
            exact ⟨helig'.1.1, helig'.1.2, helig'.2⟩ }
  have hpComp : p ∈ E'.roundCompleted d := by
    simp only [ISPrimeExec.roundCompleted, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show E'.projEvents d = E.projEvents d ++ soloTail from hproj_eq]
    refine ⟨by simp [soloTail], fun q => ?_⟩
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩))
  refine ⟨E', hproj_ne, ?_, ?_, hpComp, ?_⟩
  · intro d' e he'
    rcases List.mem_append.mp he' with hE | hS
    · exact Or.inl hE
    · right
      obtain ⟨e', he'S, hpair⟩ := List.mem_map.mp hS
      exact (Prod.mk.inj hpair).2 ▸ hsolo_actor e' he'S
  · intro q hqp d'
    by_cases hd' : d' = d
    · rcases hd' with rfl
      have hprojE' : E'.projEvents d' = E.projEvents d' ++ soloTail := hproj_eq
      constructor
      · simp only [ISPrimeExec.roundCompleted, Finset.mem_filter, Finset.mem_univ, true_and,
          hprojE', List.mem_append]
        have hnoW : RWEvent.write q ∉ soloTail := fun h => hqp (hsolo_actor (.write q) h)
        have hnoR : ∀ s, RWEvent.read q s ∉ soloTail := fun s h =>
          hqp (hsolo_actor (.read q s) h)
        simp [hnoW, hnoR]
      · change (rwRun inp (E'.projEvents d')).collected q =
            (rwRun inp (E.projEvents d')).collected q
        rw [hprojE']
        exact collected_append_of_ne_actor inp (E.projEvents d') soloTail
          (fun e' he' => (hsolo_actor e' he').symm ▸ hqp.symm)
    · have hp_eq := hproj_ne d' hd'
      constructor
      · simp only [ISPrimeExec.roundCompleted, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show E'.projEvents d' = E.projEvents d' from hp_eq]
      · change (rwRun inp (E'.projEvents d')).collected q =
            (rwRun inp (E.projEvents d')).collected q
        rw [show E'.projEvents d' = E.projEvents d' from hp_eq]
  · exact self_mem_collected_of_completed inp (E'.roundTrace d)
      ((E'.roundTrace_completed d).symm ▸ hpComp)

/-- Running solo rounds for a single eligible fresh process `p` from round `d₀` down to `0`
always terminates with a valid `ISPrimeExec` in which `p` produces a snapshot `w` with
`w.proc = p`, `inp p ∈ w.seen`, and `w.seen.card ≤ d₀ + 1`, while leaving every other process's
completions and collected views completely unchanged and adding only `p`-events. -/
theorem ISPrimeExec.exists_finishFrom {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ q : P, color (inp q) = q)
    (p : P) :
    ∀ (d₀ : ℕ) (hd₀ : d₀ ≤ n),
    ∀ (E : ISPrimeExec P V n inp),
      p ∈ E.roundParticipants ⟨d₀, by omega⟩ →
      (∀ d' : Fin (n + 1), d'.1 ≤ d₀ → ∀ e ∈ E.projEvents d', e.actor ≠ p) →
      ∃ (E' : ISPrimeExec P V n inp) (w : StepView P V),
        E'.outputOf? p = some w ∧
        w.proc = p ∧
        inp p ∈ w.seen ∧
        w.seen.card ≤ d₀ + 1 ∧
        (∀ d' : Fin (n + 1), ∀ e : RWEvent P, (d', e) ∈ E'.events →
          (d', e) ∈ E.events ∨ e.actor = p) ∧
        (∀ q : P, q ≠ p → ∀ d' : Fin (n + 1),
          (q ∈ E'.roundCompleted d' ↔ q ∈ E.roundCompleted d') ∧
          (E'.roundView d' q = E.roundView d' q)) := by
  intro d₀
  induction d₀ with
  | zero =>
    intro hd₀ E helig hfresh
    obtain ⟨E₁, -, hevs, hother, hpComp, hself⟩ :=
      E.exists_soloStep ⟨0, by omega⟩ p helig (hfresh ⟨0, by omega⟩ le_rfl)
    have hres0 := (isPrime_waitFree_roundZero hcardP hcol E₁).2 p hpComp
    have hcard0 : (E₁.roundView ⟨0, by omega⟩ p).card = 1 :=
      (woscanResult_eq_inr_iff.mp hres0).1
    have hdec : E₁.decidedAt ⟨0, by omega⟩ p := ⟨hpComp, hcard0⟩
    refine ⟨E₁, ⟨p, E₁.roundView ⟨0, by omega⟩ p⟩,
      E₁.outputOf?_eq_some_iff.mpr ⟨⟨0, by omega⟩, hdec, rfl⟩,
      rfl, hself, ?_, hevs, hother⟩
    exact le_of_eq hdec.2
  | succ d ih =>
    intro hd₀ E helig hfresh
    obtain ⟨E₁, hproj_ne, hevs₁, hother₁, hpComp, hself⟩ :=
      E.exists_soloStep ⟨d + 1, by omega⟩ p helig (hfresh ⟨d + 1, by omega⟩ le_rfl)
    by_cases hcard : (E₁.roundView ⟨d + 1, by omega⟩ p).card = d + 2
    · have hdec : E₁.decidedAt ⟨d + 1, by omega⟩ p := ⟨hpComp, hcard⟩
      refine ⟨E₁, ⟨p, E₁.roundView ⟨d + 1, by omega⟩ p⟩,
        E₁.outputOf?_eq_some_iff.mpr ⟨⟨d + 1, by omega⟩, hdec, rfl⟩,
        rfl, hself, ?_, hevs₁, hother₁⟩
      exact le_of_eq hcard
    · have helig_next : p ∈ E₁.roundParticipants ⟨d, by omega⟩ := by
        simp only [ISPrimeExec.roundParticipants, hd₀, ↓reduceDIte, Finset.mem_filter]
        exact ⟨hpComp, hcard⟩
      have hfresh_next : ∀ d' : Fin (n + 1), d'.1 ≤ d → ∀ e ∈ E₁.projEvents d', e.actor ≠ p := by
        intro d' hd' e he
        have hne : d' ≠ ⟨d + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h
          simp at this
          omega
        rw [hproj_ne d' hne] at he
        exact hfresh d' (by omega) e he
      obtain ⟨E₂, w, hout, hproc, hseen, hwcard, hevs₂, hother₂⟩ :=
        ih (by omega) E₁ helig_next hfresh_next
      refine ⟨E₂, w, hout, hproc, hseen, by omega, ?_, ?_⟩
      · intro d' e he₂
        rcases hevs₂ d' e he₂ with he₁ | hact
        · exact hevs₁ d' e he₁
        · exact Or.inr hact
      · intro q hqp d'
        exact ⟨(hother₂ q hqp d').1.trans (hother₁ q hqp d').1,
          (hother₂ q hqp d').2.trans (hother₁ q hqp d').2⟩

end MultiRoundISPrime

end Papers.arxiv_1711_07135
