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

public import Papers.arxiv_1711_07135.Descendants
public import Papers.arxiv_1711_07135.ISPrime
import Mathlib.Data.Finset.Card

/-!
# Iterated Immediate Snapshot Protocol and Algorithm 4 Optimization Soundness

This module formalizes Algorithms 3 and 4 and Theorem 4.1 of Nishimura's *"Schlegel Diagram and
Optimizable Immediate Snapshot Protocol"* (`arXiv:1711.07135`, `main.tex`, lines 1297--1663):

1. **Algorithm 3 (`algo:IIS`) and Theorem 4.1 (`th:IIS`)**: `IISExec` models a `K`-iteration
   asynchronous read/write execution chaining `K` multi-round `IS'` protocols (`ISPrimeExec`),
   passing each non-faulty process's `StepView` output from iteration `k` as its input to
   iteration `k + 1`. `th_IIS` proves unconditionally that the decided outputs lie in
   `δ(Ch^K σ)`, yielding the sufficiency direction (`iis_solves_coloredTask`) of the
   Asynchronous Computability Theorem.
2. **Algorithm 4 (`algo:IISgenopt`) soundness**: `OptIISExec` models executions in which any
   process reaching `(k, d)` with `δ(π⁻¹(v_p)) = {u}` returns `u` immediately without further
   shared-memory operations. `optIIS_sound` proves soundness by constructively extending every
   early-deciding process's partial trace via `ISPrimeExec.exists_finishFrom` to an unoptimized
   `IISExec` execution and applying `th_IIS`.

## References

* Susumu Nishimura, *"Schlegel Diagram and Optimizable Immediate Snapshot Protocol"*,
  `arXiv:1711.07135`, Section 4.
-/

namespace Papers.arxiv_1711_07135

open Finset PreAbstractSimplicialComplex
open Cslib.Distributed.SetAgreement

public section

section IteratedProtocol

universe u

/-- Fallback vertex of color `p` at subdivision level `k`, used only as a typing placeholder in
`stageInput` for processes that crashed in an earlier iteration and therefore take zero steps
in iteration `k`. -/
def fallbackVertex {P V : Type u} (inp : P → V) (p : P) : (k : ℕ) → IterChVertex P V k
  | 0 => inp p
  | k + 1 => ⟨p, {fallbackVertex inp p k}⟩

theorem iterChColor_fallbackVertex {P V : Type u} {color : V → P} {inp : P → V}
    (hcol : ∀ q : P, color (inp q) = q) (p : P) :
    ∀ k : ℕ, iterChColor color (fallbackVertex inp p k) = p
  | 0 => hcol p
  | _ + 1 => rfl

/-- An asynchronous read/write execution of Algorithm 3 (`IIS(1, n)`, `main.tex`, lines 1317--1340)
over `K` iterations for `n + 1` processes starting from private inputs `inp : P → V`.

Each iteration `k : Fin K` (0-indexed, corresponding to `k + 1` in the paper) runs an `IS'`
multi-round immediate-snapshot execution `stage k` on `mem_{k, n}, ..., mem_{k, 0}` with input
map `stageInput k`. Process `p` enters iteration `k + 1` only after completing iteration `k`,
with `stageInput (k + 1) p` equal to its `StepView` output from `stage k`. -/
structure IISExec (P V : Type u) [Fintype P] [DecidableEq P] [DecidableEq V]
    (n K : ℕ) (inp : P → V) where
  /-- Input vertex supplied to iteration `k` (`0 ≤ k < K`). -/
  stageInput : (k : Fin K) → P → IterChVertex P V k.1
  /-- The `IS'` execution of iteration `k`. -/
  stage : (k : Fin K) → ISPrimeExec P (IterChVertex P V k.1) n (stageInput k)
  /-- At iteration `0`, every process begins with its initial private input `inp p`. -/
  input_zero : ∀ (h0 : 0 < K) (p : P), stageInput ⟨0, h0⟩ p = inp p
  /-- Whenever process `p` finishes iteration `k` with output `w`, its input to iteration `k + 1`
  is `w`. -/
  input_succ_of_decided : ∀ (k : ℕ) (hk : k + 1 < K) (p : P) (w : IterChVertex P V (k + 1)),
    (stage ⟨k, by omega⟩).outputOf? p = some w → stageInput ⟨k + 1, hk⟩ p = w
  /-- Only processes that completed iteration `k` may take any step in iteration `k + 1`. -/
  stage_active : ∀ (k : ℕ) (hk : k + 1 < K) (d : Fin (n + 1)) (e : RWEvent P),
    (d, e) ∈ (stage ⟨k + 1, hk⟩).events → ((stage ⟨k, by omega⟩).outputOf? e.actor).isSome
  /-- Every process's input vertex at iteration `k + 1` carries process color `p`. -/
  stageInput_proc : ∀ (k : ℕ) (hk : k + 1 < K) (p : P), (stageInput ⟨k + 1, hk⟩ p).proc = p

/-- Every process's input vertex at iteration `k : Fin K` has color `p`. -/
theorem IISExec.stageInput_color {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {color : V → P} {inp : P → V} (hcol : ∀ q : P, color (inp q) = q)
    (E : IISExec P V n K inp) (k : Fin K) (p : P) :
    iterChColor color (E.stageInput k p) = p := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [E.input_zero hk p]
    exact hcol p
  | succ k' =>
    exact E.stageInput_proc k' hk p

/-- The set of vertices produced by processes that complete the first `k` iterations of `E`
(`0 ≤ k ≤ K`). For `k = 0`, this is the input simplex `univ.image inp`; for `k = j + 1`, this is
`isPrimeOutputs (E.stage ⟨j, _⟩)`. -/
def IISExec.stageOutputs {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) :
    (k : ℕ) → k ≤ K → Finset (IterChVertex P V k)
  | 0, _ => Finset.univ.image inp
  | j + 1, hj => isPrimeOutputs (E.stage ⟨j, by omega⟩)

theorem IISExec.stageOutputs_succ {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) (j : ℕ) (hj : j + 1 ≤ K) :
    E.stageOutputs (j + 1) hj = isPrimeOutputs (E.stage ⟨j, by omega⟩) := by
  rfl

/-- Final `Ch^K`-vertices produced by all non-faulty processes in `E`. -/
def IISExec.outputs {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) : Finset (IterChVertex P V K) :=
  E.stageOutputs K le_rfl

/-- Unfolding lemma for `IISExec.outputs` at `K`. -/
theorem IISExec.outputs_eq_stageOutputs {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) :
    E.outputs = E.stageOutputs K le_rfl := by
  rfl

/-- Per-process final `Ch^K`-vertex produced by `E` (`some (inp p)` when `K = 0`, or the output
of the final stage `K - 1` when `K > 0`). -/
noncomputable def IISExec.outputOf? {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) (p : P) :
    Option (IterChVertex P V K) :=
  match K, E with
  | 0, _ => some (inp p)
  | K' + 1, E => (E.stage ⟨K', Nat.lt_succ_self K'⟩).outputOf? p

/-- Unfolding lemma for `IISExec.outputOf?` at `K' + 1`. -/
theorem IISExec.outputOf?_succ {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K' : ℕ} {inp : P → V} (E : IISExec P V n (K' + 1) inp) (p : P) :
    E.outputOf? p = (E.stage ⟨K', Nat.lt_succ_self K'⟩).outputOf? p := by
  rfl

/-- Set of final outputs returned by non-faulty processes under decision map `δ`. -/
def IISExec.decidedOutputs {P V VOut : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq VOut] {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp)
    (δ : IterChVertex P V K → VOut) : Finset VOut :=
  E.outputs.image δ

theorem IISExec.decidedOutputs_eq {P V VOut : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq VOut] {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp)
    (δ : IterChVertex P V K → VOut) :
    E.decidedOutputs δ = E.outputs.image δ := by
  rfl

/-- Current local vertex `v_p : IterChVertex P V k` held by process `p` after `k` iterations
(`0 ≤ k ≤ K`), defaulting to `fallbackVertex inp p k` if `p` crashed before completing iteration
`k`. -/
noncomputable def IISExec.vertexAt {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) :
    (k : ℕ) → k ≤ K → P → IterChVertex P V k
  | 0, _, p => inp p
  | j + 1, hj, p =>
    match (E.stage ⟨j, by omega⟩).outputOf? p with
    | some w => w
    | none => fallbackVertex inp p (j + 1)

theorem IISExec.vertexAt_zero {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) (p : P) :
    E.vertexAt 0 (Nat.zero_le K) p = inp p := by
  rfl

theorem IISExec.vertexAt_succ_of_outputOf? {P V : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) {j : ℕ}
    (hj : j + 1 ≤ K) {p : P} {w : IterChVertex P V (j + 1)}
    (hw : (E.stage ⟨j, by omega⟩).outputOf? p = some w) :
    E.vertexAt (j + 1) hj p = w := by
  simp [IISExec.vertexAt, hw]

theorem IISExec.stageInput_eq_vertexAt_of_reached {P V : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n K : ℕ} {inp : P → V} (E : IISExec P V n K inp) {k : ℕ}
    (hk : k < K) {p : P}
    (hreach : ∀ (j : ℕ) (hj : k = j + 1), ((E.stage ⟨j, by omega⟩).outputOf? p).isSome) :
    E.stageInput ⟨k, hk⟩ p = E.vertexAt k (Nat.le_of_lt hk) p := by
  cases k with
  | zero =>
    exact E.input_zero hk p
  | succ j =>
    have hsome := hreach j rfl
    cases h : (E.stage ⟨j, by omega⟩).outputOf? p with
    | none => simp [h] at hsome
    | some w =>
      rw [E.input_succ_of_decided j hk p w h, E.vertexAt_succ_of_outputOf? (Nat.le_of_lt hk) h]

theorem IISExec.mem_outputs_iff_outputOf? {P V : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n K : ℕ} {color : V → P} {inp : P → V}
    (hcol : ∀ q : P, color (inp q) = q)
    (E : IISExec P V n K inp) {w : IterChVertex P V K} :
    w ∈ E.outputs ↔ E.outputOf? (iterChColor color w) = some w := by
  cases K with
  | zero =>
    let w' : V := w
    change w' ∈ Finset.univ.image inp ↔ some (inp (color w')) = some w'
    rw [Finset.mem_image, Option.some.injEq]
    constructor
    · rintro ⟨p, -, rfl⟩
      rw [hcol p]
    · intro h
      exact ⟨color w', Finset.mem_univ _, h⟩
  | succ K' =>
    change w ∈ isPrimeOutputs (E.stage ⟨K', Nat.lt_succ_self K'⟩) ↔
      (E.stage ⟨K', Nat.lt_succ_self K'⟩).outputOf? w.proc = some w
    exact mem_isPrimeOutputs_iff_outputOf? (E.stage ⟨K', Nat.lt_succ_self K'⟩)

/-- Every intermediate stage output simplex of `E` lies in `Ch^k (simplex (univ.image inp))`. -/
theorem IISExec.stageOutputs_mem {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ q : P, color (inp q) = q)
    (E : IISExec P V n K inp) :
    ∀ (k : ℕ) (hk : k ≤ K),
      (E.stageOutputs k hk).Nonempty →
      E.stageOutputs k hk ∈ iterChromaticSubdiv color k (simplex (Finset.univ.image inp)) := by
  intro k
  induction k with
  | zero =>
    intro _ hne
    rw [iterChromaticSubdiv_zero]
    exact mem_simplex.mpr ⟨hne, Subset.rfl⟩
  | succ j ih =>
    intro hj hne
    have hstage := th_ISprotocol hcardP (E.stageInput_color hcol ⟨j, by omega⟩)
      (E.stage ⟨j, by omega⟩) hne
    have hcarr_sub :
        chromaticCarrier (E.stageOutputs (j + 1) hj) ⊆ E.stageOutputs j (by omega) := by
      intro v hv
      obtain ⟨w, hw, hvw⟩ := mem_chromaticCarrier_iff.mp hv
      have hw' : w ∈ isPrimeOutputs (E.stage ⟨j, by omega⟩) := hw
      obtain ⟨d, -, hwEq⟩ :=
        (E.stage ⟨j, by omega⟩).outputOf?_eq_some_iff.mp
          ((mem_isPrimeOutputs_iff_outputOf? (E.stage ⟨j, by omega⟩)).mp hw')
      have hv_view : v ∈ (E.stage ⟨j, by omega⟩).roundView d w.proc := by
        rw [hwEq] at hvw
        exact hvw
      obtain ⟨q, hwr, hqv⟩ := (E.stage ⟨j, by omega⟩).mem_roundView_imp_exists_write hv_view
      cases j with
      | zero =>
        rw [E.input_zero (by omega) q] at hqv
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hqv⟩
      | succ j' =>
        have hj' : j' < K := by omega
        have hact : ((E.stage ⟨j', hj'⟩).outputOf? q).isSome = true :=
          E.stage_active j' (by omega) d (.write q) hwr
        cases hprev : (E.stage ⟨j', hj'⟩).outputOf? q with
        | none => simp [hprev] at hact
        | some u =>
          have hu_eq : E.stageInput ⟨j' + 1, by omega⟩ q = u :=
            E.input_succ_of_decided j' (by omega) q u hprev
          have hvu : u = v := hu_eq.symm.trans hqv
          subst hvu
          have hproc : u.proc = q := by
            have := E.stageInput_proc j' (by omega) q
            rwa [hu_eq] at this
          change u ∈ isPrimeOutputs (E.stage ⟨j', hj'⟩)
          rw [mem_isPrimeOutputs_iff_outputOf?, hproc]
          exact hprev
    have hprev_ne : (E.stageOutputs j (by omega)).Nonempty := by
      obtain ⟨w, hw⟩ := hne
      have hw_seen_ne : w.seen.Nonempty := by
        have h1 := ((mem_chromaticSubdiv_iff.mp hstage).2.2.1 w hw).1
        exact (mem_simplex.mp h1).1
      obtain ⟨v, hv⟩ := hw_seen_ne
      exact ⟨v, hcarr_sub (mem_chromaticCarrier_iff.mpr ⟨w, hw, hv⟩)⟩
    have hprev_mem := ih (by omega) hprev_ne
    have hle : simplex (E.stageOutputs j (by omega)) ≤
        iterChromaticSubdiv color j (simplex (Finset.univ.image inp)) :=
      simplex_le_iff.mpr fun _ => hprev_mem
    have hmem_carr : E.stageOutputs (j + 1) hj ∈
        chromaticSubdiv (iterChColor color) (simplex (E.stageOutputs j (by omega))) :=
      (mem_chromaticSubdiv_simplex_iff hstage).mpr hcarr_sub
    rw [iterChromaticSubdiv_succ]
    exact chromaticSubdiv_mono hle hmem_carr

/-- **Theorem 4.1** (`\label{th:IIS}`, `main.tex`, lines 1364--1372):
if `n + 1` processes start with private inputs `inp : P → V` (`σ = univ.image inp`) and execute
Algorithm 3 (`IIS(1, n)`) for `K` iterations with decision map `δ`, then the nonempty simplex `τ`
of values returned by non-faulty processes lies in `δ(Ch^K σ)`. -/
theorem th_IIS {P V VOut : Type u} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq VOut]
    {n K : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ q : P, color (inp q) = q)
    (δ : IterChVertex P V K → VOut)
    (E : IISExec P V n K inp)
    (hne : (E.decidedOutputs δ).Nonempty) :
    E.decidedOutputs δ ∈
      (iterChromaticSubdiv color K (simplex (Finset.univ.image inp))).map δ := by
  have hout_ne : E.outputs.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨w, hw, _⟩ := Finset.mem_image.mp hy
    exact ⟨w, hw⟩
  have hmem := E.stageOutputs_mem hcardP hcol K le_rfl hout_ne
  exact ⟨E.outputs, hmem, rfl⟩

/-- Sufficiency direction of the Asynchronous Computability Theorem (`main.tex`, lines 981--989
and 1300--1308): any decision map `δ : V(Ch^K I) → V(O)` solving a colored task `T` is
implemented wait-freely by Algorithm 3 (`IIS(1, n)`). -/
theorem iis_solves_coloredTask {P VIn VOut : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq VIn] [DecidableEq VOut] {n K : ℕ}
    {T : ColoredTask VIn VOut P n} {δ : IterChVertex P VIn K → VOut}
    (hδ : IsDecisionMap T K δ)
    (hcardP : Fintype.card P = n + 1)
    {inp : P → VIn}
    (hcol : ∀ q : P, T.colorIn (inp q) = q)
    (hσ : Finset.univ.image inp ∈ T.input)
    (E : IISExec P VIn n K inp)
    (hne : (E.decidedOutputs δ).Nonempty) :
    E.decidedOutputs δ ∈ T.carrierMap (Finset.univ.image inp) := by
  have hout_ne : E.outputs.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨w, hw, _⟩ := Finset.mem_image.mp hy
    exact ⟨w, hw⟩
  have hmem := E.stageOutputs_mem hcardP hcol K le_rfl hout_ne
  exact hδ.map_mem_carrier_of_simplex hσ hmem

/-- Every process `p` that produces a final output `w` in `E` completed every intermediate
iteration `j < K`, and its `k`-level parent `π_{K, k}(w)` equals `E.vertexAt k hk p`. -/
theorem IISExec.iterChromaticParentTo_eq_vertexAt {P V : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq V] [Nonempty P] [Nonempty V] {n K : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ q : P, color (inp q) = q)
    (E : IISExec P V n K inp) {p : P} {w : IterChVertex P V K}
    (hout : E.outputOf? p = some w) :
    ∀ (k : ℕ) (hk : k ≤ K),
      (∀ (j : ℕ) (hj : k = j + 1), ((E.stage ⟨j, by omega⟩).outputOf? p).isSome) ∧
      iterChromaticParentTo color k hk w = E.vertexAt k hk p := by
  have hσ_chr : IsChromaticComplex color (simplex (Finset.univ.image inp)) := by
    refine isChromaticComplex_simplex_iff.mpr
      (isChromaticSimplex_iff.mpr fun v₁ hv₁ v₂ hv₂ hce => ?_)
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hv₂
    rw [hcol p₁, hcol p₂] at hce
    rw [hce]
  have hdown : ∀ (m k : ℕ) (hk : k ≤ K), k + m = K →
      (∀ (j : ℕ) (hj : k = j + 1), ((E.stage ⟨j, by omega⟩).outputOf? p).isSome) ∧
      iterChromaticParentTo color k hk w = E.vertexAt k hk p := by
    intro m
    induction m with
    | zero =>
      intro k hk hsum
      have hkEq : k = K := by omega
      subst hkEq
      rw [iterChromaticParentTo_self]
      cases k with
      | zero =>
        refine ⟨fun j hj => by omega, ?_⟩
        change some (inp p) = some w at hout
        exact (Option.some.inj hout).symm
      | succ K' =>
        change (E.stage ⟨K', Nat.lt_succ_self K'⟩).outputOf? p = some w at hout
        refine ⟨fun j hj => ?_, ?_⟩
        · have hjEq : j = K' := by omega
          subst hjEq
          rw [hout]
          exact Option.isSome_some
        · exact (E.vertexAt_succ_of_outputOf? le_rfl hout).symm
    | succ m ih =>
      intro k hk hsum
      have hlt : k < K := by omega
      obtain ⟨hprev_some, hprev_eq⟩ := ih (k + 1) hlt (by omega)
      have hu_some := hprev_some k rfl
      cases hu_eq : (E.stage ⟨k, hlt⟩).outputOf? p with
      | none => simp [hu_eq] at hu_some
      | some u =>
        obtain ⟨d, hdec, huDef⟩ := (E.stage ⟨k, hlt⟩).outputOf?_eq_some_iff.mp hu_eq
        obtain ⟨hpComp, -⟩ := (E.stage ⟨k, hlt⟩).decidedAt_iff.mp hdec
        have hproc : u.proc = p := by rw [huDef]
        have hu_mem : u ∈ isPrimeOutputs (E.stage ⟨k, hlt⟩) :=
          (mem_isPrimeOutputs_iff_outputOf? (E.stage ⟨k, hlt⟩)).mpr (hproc.symm ▸ hu_eq)
        have hstage_mem : isPrimeOutputs (E.stage ⟨k, hlt⟩) ∈
            chromaticSubdiv (iterChColor color)
              (iterChromaticSubdiv color k (simplex (Finset.univ.image inp))) := by
          have h := E.stageOutputs_mem hcardP hcol (k + 1) hlt ⟨u, hu_mem⟩
          rwa [iterChromaticSubdiv_succ] at h
        have hseen_mem : u.seen ∈
            iterChromaticSubdiv color k (simplex (Finset.univ.image inp)) :=
          ((mem_chromaticSubdiv_iff.mp hstage_mem).2.2.1 u hu_mem).1
        have hseen_chr : IsChromaticSimplex (iterChColor color) u.seen :=
          isChromaticComplex_iff.mp (iterChromaticSubdiv_isChromatic hσ_chr k) u.seen hseen_mem
        have hself_in : E.stageInput ⟨k, hlt⟩ p ∈ u.seen := by
          rw [huDef]
          exact (E.stage ⟨k, hlt⟩).self_mem_roundView_of_completed hpComp
        have hpar_u : chromaticParent (iterChColor color) u = E.stageInput ⟨k, hlt⟩ p := by
          refine chromaticParent_eq_of_mem hseen_chr hself_in ?_
          rw [E.stageInput_color hcol ⟨k, hlt⟩ p, huDef]
        have hreach_k : ∀ (j : ℕ) (hj : k = j + 1),
            ((E.stage ⟨j, by omega⟩).outputOf? p).isSome := by
          intro j hj
          have hwr : (d, RWEvent.write p) ∈ (E.stage ⟨k, hlt⟩).events :=
            (E.stage ⟨k, hlt⟩).mem_roundCompleted_write hpComp
          have hwr' : (d, RWEvent.write p) ∈ (E.stage ⟨j + 1, by omega⟩).events := by
            have hfin : (⟨k, hlt⟩ : Fin K) = ⟨j + 1, by omega⟩ := Fin.ext hj
            rwa [← hfin]
          exact E.stage_active j (by omega) d (.write p) hwr'
        have hinp_eq : E.stageInput ⟨k, hlt⟩ p = E.vertexAt k hk p :=
          E.stageInput_eq_vertexAt_of_reached hlt hreach_k
        refine ⟨hreach_k, ?_⟩
        have htrans := iterChromaticParentTo_trans color (Nat.le_succ k) hlt w
        rw [iterChromaticParentTo_succ_of_lt color (Nat.lt_succ_self k),
          iterChromaticParentTo_self] at htrans
        have hpar_succ : iterChromaticParentTo color (k + 1) hlt w = u :=
          hprev_eq.trans (E.vertexAt_succ_of_outputOf? hlt hu_eq)
        rw [← htrans, hpar_succ, hpar_u, hinp_eq]
  intro k hk
  exact hdown (K - k) k hk (Nat.add_sub_of_le hk)

/-! ### Algorithm 4 (`algo:IISgenopt`) and its Soundness via Trace Extension -/

/-- Helper: preserving `roundCompleted` and `roundView` for process `q` preserves
`roundParticipants` for `q`. -/
private theorem roundParticipants_iff_of_eq {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n : ℕ} {inp₁ inp₂ : P → V}
    (E₁ : ISPrimeExec P V n inp₁) (E₂ : ISPrimeExec P V n inp₂) (q : P)
    (hcomp : ∀ r : Fin (n + 1), q ∈ E₁.roundCompleted r ↔ q ∈ E₂.roundCompleted r)
    (hview : ∀ r : Fin (n + 1), E₁.roundView r q = E₂.roundView r q) (d : Fin (n + 1)) :
    q ∈ E₁.roundParticipants d ↔ q ∈ E₂.roundParticipants d := by
  by_cases hd : d.1 + 1 ≤ n
  · rw [E₁.mem_roundParticipants_of_lt hd, E₂.mem_roundParticipants_of_lt hd,
      hcomp ⟨d.1 + 1, by omega⟩, hview ⟨d.1 + 1, by omega⟩]
  · have hdn : d = ⟨n, Nat.lt_succ_self n⟩ := by
      rcases d with ⟨dv, hdv⟩
      dsimp at hd
      exact Fin.ext (by dsimp; omega)
    subst hdn
    exact ⟨fun _ => E₂.mem_roundParticipants_top q, fun _ => E₁.mem_roundParticipants_top q⟩

/-- Helper: preserving `roundCompleted` and `roundView` for process `q` preserves `outputOf? q`. -/
private theorem outputOf?_eq_of_eq {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n : ℕ} {inp₁ inp₂ : P → V}
    (E₁ : ISPrimeExec P V n inp₁) (E₂ : ISPrimeExec P V n inp₂) (q : P)
    (hcomp : ∀ r : Fin (n + 1), q ∈ E₁.roundCompleted r ↔ q ∈ E₂.roundCompleted r)
    (hview : ∀ r : Fin (n + 1), E₁.roundView r q = E₂.roundView r q) :
    E₁.outputOf? q = E₂.outputOf? q := by
  cases h : E₂.outputOf? q with
  | none =>
    by_contra hne
    cases h' : E₁.outputOf? q with
    | none => exact hne h'
    | some w =>
      obtain ⟨d, hdec, hw⟩ := E₁.outputOf?_eq_some_iff.mp h'
      obtain ⟨hc, hcard⟩ := E₁.decidedAt_iff.mp hdec
      have hdec₂ : E₂.decidedAt d q :=
        E₂.decidedAt_iff.mpr ⟨(hcomp d).mp hc, (hview d) ▸ hcard⟩
      have hsome : E₂.outputOf? q = some w :=
        E₂.outputOf?_eq_some_iff.mpr ⟨d, hdec₂, (hview d) ▸ hw⟩
      rw [h] at hsome
      cases hsome
  | some w =>
    obtain ⟨d, hdec, hw⟩ := E₂.outputOf?_eq_some_iff.mp h
    obtain ⟨hc, hcard⟩ := E₂.decidedAt_iff.mp hdec
    have hdec₁ : E₁.decidedAt d q :=
      E₁.decidedAt_iff.mpr ⟨(hcomp d).mpr hc, (hview d).symm ▸ hcard⟩
    exact E₁.outputOf?_eq_some_iff.mpr ⟨d, hdec₁, (hview d).symm ▸ hw⟩

/-- A single-stage replacement of `E.stage k₀` by a solo-extended stage `S'` (adding only
`p`-events and preserving all other processes' states), updating `stageInput (k₀ + 1) p` to `u`
whenever `k₀ + 1 < K` and `p` had zero events in `stage (k₀ + 1)`. -/
private theorem IISExec.exists_stepStage {P V : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    {n K : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ q : P, color (inp q) = q)
    (E : IISExec P V n K inp) (p : P) (k₀ : ℕ) (hk₀ : k₀ < K) (d₀ : ℕ) (hd₀ : d₀ ≤ n)
    (hreach : ∀ (j : ℕ) (hj : k₀ = j + 1), ((E.stage ⟨j, by omega⟩).outputOf? p).isSome)
    (helig : p ∈ (E.stage ⟨k₀, hk₀⟩).roundParticipants ⟨d₀, by omega⟩)
    (hfresh_cur : ∀ d' : Fin (n + 1), d'.1 ≤ d₀ →
      ∀ e ∈ (E.stage ⟨k₀, hk₀⟩).projEvents d', e.actor ≠ p)
    (hfresh_later : ∀ k' : Fin K, k₀ < k'.1 → ∀ d' : Fin (n + 1), ∀ e : RWEvent P,
      (d', e) ∈ (E.stage k').events → e.actor ≠ p) :
    ∃ (E' : IISExec P V n K inp) (u : IterChVertex P V (k₀ + 1)),
      (E'.stage ⟨k₀, hk₀⟩).outputOf? p = some u ∧
      u.proc = p ∧
      u.seen.card ≤ d₀ + 1 ∧
      (∀ k' : Fin K, k'.1 < k₀ → (E'.stage k').outputOf? p = (E.stage k').outputOf? p) ∧
      (∀ k' : Fin K, k₀ < k'.1 → ∀ d' : Fin (n + 1), ∀ e : RWEvent P,
        (d', e) ∈ (E'.stage k').events → e.actor ≠ p) ∧
      (∀ q : P, q ≠ p → ∀ k' : Fin K,
        E'.stageInput k' q = E.stageInput k' q ∧
        (E'.stage k').outputOf? q = (E.stage k').outputOf? q ∧
        (∀ d' : Fin (n + 1),
          (q ∈ (E'.stage k').roundCompleted d' ↔ q ∈ (E.stage k').roundCompleted d') ∧
          (E'.stage k').roundView d' q = (E.stage k').roundView d' q ∧
          (q ∈ (E'.stage k').roundParticipants d' ↔ q ∈ (E.stage k').roundParticipants d'))) ∧
      (∀ k' : Fin K, ∀ d' : Fin (n + 1), ∀ e : RWEvent P,
        (d', e) ∈ (E'.stage k').events → (d', e) ∈ (E.stage k').events ∨ e.actor = p) := by
  obtain ⟨S', u, hu_out, hu_proc, -, hu_card, hS'_evs, hS'_other⟩ :=
    (E.stage ⟨k₀, hk₀⟩).exists_finishFrom hcardP (E.stageInput_color hcol ⟨k₀, hk₀⟩) p
      d₀ hd₀ helig hfresh_cur
  let newInput : (k : Fin K) → P → IterChVertex P V k.1 := fun k =>
    if h : k.1 = k₀ + 1 then
      Function.update (E.stageInput k) p (h ▸ u)
    else
      E.stageInput k
  have hagree : ∀ k : Fin K, ∀ d : Fin (n + 1), ∀ e : RWEvent P,
      (d, e) ∈ (E.stage k).events → E.stageInput k e.actor = newInput k e.actor := by
    intro k d e he
    simp only [newInput]
    split_ifs with hk1
    · have hne : e.actor ≠ p := hfresh_later k (by omega) d e he
      simp [Function.update_of_ne hne]
    · rfl
  let newStage : (k : Fin K) → ISPrimeExec P (IterChVertex P V k.1) n (newInput k) := fun k =>
    if hk0 : k.1 = k₀ then
      have hne1 : ¬ k.1 = k₀ + 1 := by omega
      have hInpEq : newInput k = E.stageInput k := by simp [newInput, hne1]
      have hfin : k = ⟨k₀, hk₀⟩ := Fin.ext hk0
      (hfin ▸ S').castInput (by intro _ _ _; rw [hInpEq])
    else
      (E.stage k).castInput (hagree k)
  have hStage_eq_k0 : newStage ⟨k₀, hk₀⟩ = S'.castInput (by
      intro _ _ _; simp [newInput]) := by
    simp [newStage]
  have hStage_other_ne : ∀ k : Fin K, k.1 ≠ k₀ →
      newStage k = (E.stage k).castInput (hagree k) := by
    intro k hk
    simp [newStage, hk]
  have hStage_out_k0 : (newStage ⟨k₀, hk₀⟩).outputOf? p = some u := by
    rw [hStage_eq_k0, S'.castInput_outputOf?]
    exact hu_out
  have hStage_evs : ∀ k : Fin K, ∀ d e,
      (d, e) ∈ (newStage k).events → (d, e) ∈ (E.stage k).events ∨ e.actor = p := by
    intro k d e he
    by_cases hk : k.1 = k₀
    · have hfin : k = ⟨k₀, hk₀⟩ := Fin.ext hk
      subst hfin
      rw [hStage_eq_k0, S'.castInput_events] at he
      exact hS'_evs d e he
    · rw [hStage_other_ne k hk, (E.stage k).castInput_events] at he
      exact Or.inl he
  have hStage_out_other : ∀ k : Fin K, ∀ q : P, q ≠ p →
      (newStage k).outputOf? q = (E.stage k).outputOf? q := by
    intro k q hqp
    by_cases hk : k.1 = k₀
    · have hfin : k = ⟨k₀, hk₀⟩ := Fin.ext hk
      subst hfin
      rw [hStage_eq_k0, S'.castInput_outputOf?]
      exact outputOf?_eq_of_eq S' (E.stage ⟨k₀, hk₀⟩) q
        (fun r => (hS'_other q hqp r).1) (fun r => (hS'_other q hqp r).2)
    · rw [hStage_other_ne k hk, (E.stage k).castInput_outputOf?]
  have hStage_out_ne_k0 : ∀ k : Fin K, k.1 ≠ k₀ → ∀ q : P,
      (newStage k).outputOf? q = (E.stage k).outputOf? q := by
    intro k hk q
    rw [hStage_other_ne k hk, (E.stage k).castInput_outputOf?]
  let E' : IISExec P V n K inp :=
    { stageInput := newInput
      stage := newStage
      input_zero := fun h0 q => by
        have hne : ¬ (⟨0, h0⟩ : Fin K).1 = k₀ + 1 := by simp
        simp only [newInput, hne, ↓reduceDIte]
        exact E.input_zero h0 q
      input_succ_of_decided := fun k hk q w hw => by
        by_cases hkk0 : k = k₀
        · subst hkk0
          by_cases hqp : q = p
          · subst hqp
            have hw' : (newStage ⟨k, hk₀⟩).outputOf? q = some w := hw
            rw [hStage_out_k0] at hw'
            have hwu : u = w := Option.some.inj hw'
            subst hwu
            simp only [newInput, ↓reduceDIte]
            exact Function.update_self q u (E.stageInput ⟨k + 1, hk⟩)
          · have hneq : (newStage ⟨k, hk₀⟩).outputOf? q = (E.stage ⟨k, hk₀⟩).outputOf? q :=
              hStage_out_other ⟨k, hk₀⟩ q hqp
            have hwE : (E.stage ⟨k, hk₀⟩).outputOf? q = some w := hneq.symm.trans hw
            simp only [newInput, ↓reduceDIte]
            exact (Function.update_of_ne hqp (u : IterChVertex P V (k + 1))
              (E.stageInput ⟨k + 1, hk⟩)).trans (E.input_succ_of_decided k hk q w hwE)
        · have hneq : (newStage ⟨k, by omega⟩).outputOf? q = (E.stage ⟨k, by omega⟩).outputOf? q :=
            hStage_out_ne_k0 ⟨k, by omega⟩ hkk0 q
          have hwE : (E.stage ⟨k, by omega⟩).outputOf? q = some w := hneq.symm.trans hw
          have hne : ¬ (⟨k + 1, hk⟩ : Fin K).1 = k₀ + 1 := by simp [hkk0]
          simp only [newInput, hne, ↓reduceDIte]
          exact E.input_succ_of_decided k hk q w hwE
      stage_active := fun k hk d e he => by
        by_cases hk1 : k + 1 = k₀
        · have hkne : k ≠ k₀ := by omega
          rw [hStage_out_ne_k0 ⟨k, by omega⟩ hkne e.actor]
          rcases hStage_evs ⟨k + 1, hk⟩ d e he with hE | hact
          · exact E.stage_active k hk d e hE
          · rw [hact]
            exact hreach k hk1.symm
        · rw [hStage_other_ne ⟨k + 1, hk⟩ hk1, (E.stage ⟨k + 1, hk⟩).castInput_events] at he
          by_cases hkk0 : k = k₀
          · subst hkk0
            have hlt : k < (⟨k + 1, hk⟩ : Fin K).1 := Nat.lt_succ_self k
            have hne : e.actor ≠ p := hfresh_later ⟨k + 1, hk⟩ hlt d e he
            have hEq := hStage_out_other ⟨k, hk₀⟩ e.actor hne
            change ((newStage ⟨k, hk₀⟩).outputOf? e.actor).isSome = true
            rw [hEq]
            exact E.stage_active k hk d e he
          · rw [hStage_out_ne_k0 ⟨k, by omega⟩ hkk0 e.actor]
            exact E.stage_active k hk d e he
      stageInput_proc := fun k hk q => by
        simp only [newInput]
        split_ifs with hkk0
        · by_cases hqp : q = p
          · subst hqp
            simp only [Function.update_self]
            have hEq : k = k₀ := by omega
            subst hEq
            exact hu_proc
          · simp only [Function.update_of_ne hqp]
            exact E.stageInput_proc k hk q
        · exact E.stageInput_proc k hk q }
  refine ⟨E', u, hStage_out_k0, hu_proc, hu_card, ?_, ?_, ?_, hStage_evs⟩
  · intro k' hk'
    exact hStage_out_ne_k0 k' (by omega) p
  · intro k' hk' d' e he'
    have hne : k'.1 ≠ k₀ := by omega
    rw [show E'.stage k' = (E.stage k').castInput (hagree k') from hStage_other_ne k' hne,
      (E.stage k').castInput_events] at he'
    exact hfresh_later k' hk' d' e he'
  · intro q hqp k'
    refine ⟨?_, hStage_out_other k' q hqp, ?_⟩
    · simp only [E', newInput]
      split_ifs with h
      · exact Function.update_of_ne hqp _ _
      · rfl
    · intro d'
      by_cases hk : k'.1 = k₀
      · have hfin : k' = ⟨k₀, hk₀⟩ := Fin.ext hk
        subst hfin
        have hcomp : ∀ r : Fin (n + 1),
            q ∈ (E'.stage ⟨k₀, hk₀⟩).roundCompleted r ↔
              q ∈ (E.stage ⟨k₀, hk₀⟩).roundCompleted r := by
          intro r
          change q ∈ (newStage ⟨k₀, hk₀⟩).roundCompleted r ↔ _
          rw [hStage_eq_k0, S'.castInput_roundCompleted]
          exact (hS'_other q hqp r).1
        have hview : ∀ r : Fin (n + 1),
            (E'.stage ⟨k₀, hk₀⟩).roundView r q = (E.stage ⟨k₀, hk₀⟩).roundView r q := by
          intro r
          change (newStage ⟨k₀, hk₀⟩).roundView r q = _
          rw [hStage_eq_k0, S'.castInput_roundView]
          exact (hS'_other q hqp r).2
        exact ⟨hcomp d', hview d', roundParticipants_iff_of_eq _ _ q hcomp hview d'⟩
      · have hne : newStage k' = (E.stage k').castInput (hagree k') := hStage_other_ne k' hk
        have hcomp : ∀ r : Fin (n + 1),
            q ∈ (E'.stage k').roundCompleted r ↔ q ∈ (E.stage k').roundCompleted r := by
          intro r
          change q ∈ (newStage k').roundCompleted r ↔ _
          rw [hne, (E.stage k').castInput_roundCompleted]
        have hview : ∀ r : Fin (n + 1),
            (E'.stage k').roundView r q = (E.stage k').roundView r q := by
          intro r
          change (newStage k').roundView r q = _
          rw [hne, (E.stage k').castInput_roundView]
        exact ⟨hcomp d', hview d', roundParticipants_iff_of_eq _ _ q hcomp hview d'⟩

/-- Extending a single paused process `p` from `(k₀, d₀)` all the way through iteration `K - 1`
produces a valid `IISExec` in which `p` finishes with a final output `w` whose `(k₀ + 1)`-level
ancestor (when `k₀ < K`) has view cardinality `≤ d₀ + 1`, while leaving every other process
`q ≠ p` completely untouched. -/
private theorem IISExec.exists_extendProcess {P V : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n K : ℕ} {color : V → P} {inp : P → V}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ q : P, color (inp q) = q)
    (p : P) :
    ∀ (rem : ℕ) (k₀ : ℕ) (hrem : k₀ + rem = K) (d₀ : ℕ) (hd₀ : d₀ ≤ n)
      (E : IISExec P V n K inp),
      (∀ (j : ℕ) (hj : k₀ = j + 1), ((E.stage ⟨j, by omega⟩).outputOf? p).isSome) →
      (∀ (hlt : k₀ < K), p ∈ (E.stage ⟨k₀, hlt⟩).roundParticipants ⟨d₀, by omega⟩) →
      (∀ (hlt : k₀ < K) (d' : Fin (n + 1)), d'.1 ≤ d₀ →
        ∀ e ∈ (E.stage ⟨k₀, hlt⟩).projEvents d', e.actor ≠ p) →
      (∀ k' : Fin K, k₀ < k'.1 → ∀ d' : Fin (n + 1), ∀ e : RWEvent P,
        (d', e) ∈ (E.stage k').events → e.actor ≠ p) →
      ∃ (E' : IISExec P V n K inp) (w : IterChVertex P V K),
        E'.outputOf? p = some w ∧
        (∀ k' : Fin K, k'.1 < k₀ → (E'.stage k').outputOf? p = (E.stage k').outputOf? p) ∧
        (∀ (hlt : k₀ < K), (E'.vertexAt (k₀ + 1) hlt p).seen.card ≤ d₀ + 1) ∧
        (∀ q : P, q ≠ p → ∀ k' : Fin K,
          E'.stageInput k' q = E.stageInput k' q ∧
          (E'.stage k').outputOf? q = (E.stage k').outputOf? q ∧
          (∀ d' : Fin (n + 1),
            (q ∈ (E'.stage k').roundCompleted d' ↔ q ∈ (E.stage k').roundCompleted d') ∧
            (E'.stage k').roundView d' q = (E.stage k').roundView d' q ∧
            (q ∈ (E'.stage k').roundParticipants d' ↔ q ∈ (E.stage k').roundParticipants d'))) ∧
        (∀ k' : Fin K, ∀ d' : Fin (n + 1), ∀ e : RWEvent P,
          (d', e) ∈ (E'.stage k').events → (d', e) ∈ (E.stage k').events ∨ e.actor = p) := by
  intro rem
  induction rem with
  | zero =>
    intro k₀ hrem d₀ _ E hreach _ _ _
    have hkEq : k₀ = K := by omega
    subst hkEq
    have hex : ∃ w, E.outputOf? p = some w := by
      cases k₀ with
      | zero => exact ⟨inp p, rfl⟩
      | succ K' =>
        have hsome := hreach K' rfl
        cases h : (E.stage ⟨K', Nat.lt_succ_self K'⟩).outputOf? p with
        | none => simp [h] at hsome
        | some w => exact ⟨w, h⟩
    obtain ⟨w, hw⟩ := hex
    refine ⟨E, w, hw, fun _ _ => rfl, fun hlt => (lt_irrefl _ hlt).elim, ?_,
      fun _ _ _ he => Or.inl he⟩
    intro q _ k'
    exact ⟨rfl, rfl, fun _ => ⟨Iff.rfl, rfl, Iff.rfl⟩⟩
  | succ r ih =>
    intro k₀ hrem d₀ hd₀ E hreach helig hfresh_cur hfresh_later
    have hk₀ : k₀ < K := by omega
    obtain ⟨E₁, u, hu_out, -, hu_card, hprev₁, hfresh₁, hother₁, hevs₁⟩ :=
      E.exists_stepStage hcardP hcol p k₀ hk₀ d₀ hd₀ hreach (helig hk₀) (hfresh_cur hk₀)
        hfresh_later
    have hreach₁ : ∀ (j : ℕ) (hj : k₀ + 1 = j + 1),
        ((E₁.stage ⟨j, by omega⟩).outputOf? p).isSome := by
      intro j hj
      have hjEq : j = k₀ := by omega
      subst hjEq
      rw [hu_out]
      exact Option.isSome_some
    have helig₁ : ∀ (hlt : k₀ + 1 < K),
        p ∈ (E₁.stage ⟨k₀ + 1, hlt⟩).roundParticipants ⟨n, Nat.lt_succ_self n⟩ :=
      fun hlt => (E₁.stage ⟨k₀ + 1, hlt⟩).mem_roundParticipants_top p
    have hfresh_cur₁ : ∀ (hlt : k₀ + 1 < K) (d' : Fin (n + 1)), d'.1 ≤ n →
        ∀ e ∈ (E₁.stage ⟨k₀ + 1, hlt⟩).projEvents d', e.actor ≠ p := fun hlt d' _ e he =>
      hfresh₁ ⟨k₀ + 1, hlt⟩ (Nat.lt_succ_self k₀) d' e
        ((E₁.stage ⟨k₀ + 1, hlt⟩).mem_projEvents_iff.mp he)
    have hfresh_later₁ : ∀ k' : Fin K, k₀ + 1 < k'.1 → ∀ d' : Fin (n + 1), ∀ e : RWEvent P,
        (d', e) ∈ (E₁.stage k').events → e.actor ≠ p :=
      fun k' hk' d' e he => hfresh₁ k' (by omega) d' e he
    obtain ⟨E₂, w, hw_out, hprev₂, -, hother₂, hevs₂⟩ :=
      ih (k₀ + 1) (by omega) n le_rfl E₁ hreach₁ helig₁ hfresh_cur₁ hfresh_later₁
    have hst_k0_eq : (E₂.stage ⟨k₀, hk₀⟩).outputOf? p = some u :=
      (hprev₂ ⟨k₀, hk₀⟩ (Nat.lt_succ_self k₀)).trans hu_out
    refine ⟨E₂, w, hw_out, fun k' hk' => (hprev₂ k' (by omega)).trans (hprev₁ k' hk'),
      fun _ => ?_, ?_, ?_⟩
    · rw [E₂.vertexAt_succ_of_outputOf? hk₀ hst_k0_eq]
      exact hu_card
    · intro q hqp k'
      obtain ⟨hI₁, hO₁, hR₁⟩ := hother₁ q hqp k'
      obtain ⟨hI₂, hO₂, hR₂⟩ := hother₂ q hqp k'
      refine ⟨hI₂.trans hI₁, hO₂.trans hO₁, fun d' =>
        ⟨(hR₂ d').1.trans (hR₁ d').1, (hR₂ d').2.1.trans (hR₁ d').2.1,
         (hR₂ d').2.2.trans (hR₁ d').2.2⟩⟩
    · intro k' d' e he₂
      rcases hevs₂ k' d' e he₂ with he₁ | hact
      · exact hevs₁ k' d' e he₁
      · exact Or.inr hact

/-- An execution of Algorithm 4 (`algo:IISgenopt`, `main.tex`, lines 1576--1589) with decision
map `δ : IterChVertex P V K → VOut` on input complex `C`.

The shared-memory events performed across all iterations form a valid `IISExec` trace `exec`.
Each process `p ∈ decided` reaches some call `(stopIter p, stopRound p)` with local vertex
`v_p = exec.vertexAt (stopIter p) _ p`, observes that `δ '' descendants color C K (stopIter p)
(stopRound p) _ v_p = {decision p}`, immediately returns `decision p`, and performs no further
shared-memory operations at or after `(stopIter p, stopRound p)`. -/
structure OptIISExec (P V VOut : Type u) [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq VOut] [Nonempty P] [Nonempty V]
    (n K : ℕ) (inp : P → V) (color : V → P)
    (C : PreAbstractSimplicialComplex V) (δ : IterChVertex P V K → VOut) where
  /-- Underlying asynchronous read/write execution of all shared-memory operations actually
  performed before early decisions. -/
  exec : IISExec P V n K inp
  /-- Set of processes that returned a decision (either via early decision or at `k = K`). -/
  decided : Finset P
  /-- Output returned by each decided process. -/
  decision : P → VOut
  /-- Iteration `k_p ≤ K` at which process `p` decided. -/
  stopIter : P → ℕ
  /-- Round `d_p ≤ n` within iteration `k_p` at which process `p` decided. -/
  stopRound : P → ℕ
  /-- Every decided process stops at some iteration `k_p ≤ K`. -/
  stopIter_le : ∀ p ∈ decided, stopIter p ≤ K
  /-- Every decided process stops at some round `d_p ≤ n`. -/
  stopRound_le : ∀ p ∈ decided, stopRound p ≤ n
  /-- Every decided process completed all iterations strictly before `stopIter p`. -/
  reached_prev : ∀ p (hp : p ∈ decided) (j : ℕ) (hj : stopIter p = j + 1),
    ((exec.stage ⟨j, by have := stopIter_le p hp; omega⟩).outputOf? p).isSome
  /-- Every decided process stopping before `K` is eligible at round `stopRound p` of
  iteration `stopIter p`. -/
  reached_round : ∀ p (hp : p ∈ decided) (hlt : stopIter p < K),
    p ∈ (exec.stage ⟨stopIter p, hlt⟩).roundParticipants
      ⟨stopRound p, by have := stopRound_le p hp; omega⟩
  /-- Once process `p` decides at `(stopIter p, stopRound p)`, it performs no shared-memory
  events in rounds `≤ stopRound p` of iteration `stopIter p`. -/
  stopped_cur : ∀ p ∈ decided, ∀ (hlt : stopIter p < K) (d' : Fin (n + 1)),
    d'.1 ≤ stopRound p → ∀ e ∈ (exec.stage ⟨stopIter p, hlt⟩).projEvents d', e.actor ≠ p
  /-- Once process `p` decides at `stopIter p`, it performs no shared-memory events in any
  later iteration `k' > stopIter p`. -/
  stopped_later : ∀ p ∈ decided, ∀ k' : Fin K, stopIter p < k'.1 →
    ∀ d' : Fin (n + 1), ∀ e : RWEvent P, (d', e) ∈ (exec.stage k').events → e.actor ≠ p
  /-- Early-decision guard (`algo:IISgenopt`, `main.tex`, line 1582):
  `δ(π⁻¹(v_p)) = {decision p}` at `(stopIter p, stopRound p)`. -/
  early_guard : ∀ p (hp : p ∈ decided),
    δ '' descendants color C K (stopIter p) (stopRound p) (stopIter_le p hp)
      (exec.vertexAt (stopIter p) (stopIter_le p hp) p) = {decision p}

/-- The simplex of output values returned by all decided processes in an `OptIISExec`. -/
def OptIISExec.outputs {P V VOut : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq VOut] [Nonempty P] [Nonempty V]
    {n K : ℕ} {inp : P → V} {color : V → P}
    {C : PreAbstractSimplicialComplex V} {δ : IterChVertex P V K → VOut}
    (O : OptIISExec P V VOut n K inp color C δ) : Finset VOut :=
  O.decided.image O.decision

theorem OptIISExec.outputs_eq {P V VOut : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq VOut] [Nonempty P] [Nonempty V]
    {n K : ℕ} {inp : P → V} {color : V → P}
    {C : PreAbstractSimplicialComplex V} {δ : IterChVertex P V K → VOut}
    (O : OptIISExec P V VOut n K inp color C δ) :
    O.outputs = O.decided.image O.decision := by
  rfl

/-- Helper: agreeing `outputOf? p` at `k - 1` yields equal `vertexAt k`. -/
private theorem IISExec.vertexAt_eq_of_outputOf?_eq {P V : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq V] {n K : ℕ} {inp : P → V} (E₁ E₂ : IISExec P V n K inp) {p : P} :
    ∀ (k : ℕ) (hk : k ≤ K),
      (∀ (j : ℕ) (hj : k = j + 1),
        (E₁.stage ⟨j, by omega⟩).outputOf? p = (E₂.stage ⟨j, by omega⟩).outputOf? p) →
      E₁.vertexAt k hk p = E₂.vertexAt k hk p
  | 0, _, _ => rfl
  | j + 1, hj, heq => by
    simp only [IISExec.vertexAt, heq j rfl]

/-- **Soundness of Algorithm 4 (`algo:IISgenopt`)**:
any execution of the optimized generic protocol on an input simplex `σ = univ.image inp ∈ C`
produces outputs lying in `δ(Ch^K σ)`. -/
theorem optIIS_sound {P V VOut : Type u} [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq VOut] [Nonempty P] [Nonempty V]
    {n K : ℕ} {color : V → P} {inp : P → V}
    {C : PreAbstractSimplicialComplex V} {δ : IterChVertex P V K → VOut}
    (hcardP : Fintype.card P = n + 1)
    (hcol : ∀ q : P, color (inp q) = q)
    (hσC : Finset.univ.image inp ∈ C)
    (O : OptIISExec P V VOut n K inp color C δ)
    (hne : O.outputs.Nonempty) :
    O.outputs ∈ (iterChromaticSubdiv color K (simplex (Finset.univ.image inp))).map δ := by
  have hleC : simplex (Finset.univ.image inp) ≤ C := simplex_le_iff.mpr fun _ => hσC
  have hsub : ∀ (S : Finset P) (hS : S ⊆ O.decided),
      ∃ E' : IISExec P V n K inp,
        (∀ p (hpS : p ∈ S),
          ∃ w : IterChVertex P V K,
            E'.outputOf? p = some w ∧
            E'.vertexAt (O.stopIter p) (O.stopIter_le p (hS hpS)) p =
              O.exec.vertexAt (O.stopIter p) (O.stopIter_le p (hS hpS)) p ∧
            (∀ hlt : O.stopIter p < K,
              (E'.vertexAt (O.stopIter p + 1) hlt p).seen.card ≤ O.stopRound p + 1)) ∧
        (∀ q : P, q ∉ S → ∀ k' : Fin K,
          E'.stageInput k' q = O.exec.stageInput k' q ∧
          (E'.stage k').outputOf? q = (O.exec.stage k').outputOf? q ∧
          (∀ d' : Fin (n + 1),
            (q ∈ (E'.stage k').roundCompleted d' ↔ q ∈ (O.exec.stage k').roundCompleted d') ∧
            (E'.stage k').roundView d' q = (O.exec.stage k').roundView d' q ∧
            (q ∈ (E'.stage k').roundParticipants d' ↔
              q ∈ (O.exec.stage k').roundParticipants d'))) ∧
        (∀ k' : Fin K, ∀ d' : Fin (n + 1), ∀ e : RWEvent P,
          (d', e) ∈ (E'.stage k').events → (d', e) ∈ (O.exec.stage k').events ∨ e.actor ∈ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨O.exec, fun _ hp => (Finset.notMem_empty _ hp).elim, ?_,
        fun _ _ _ he => Or.inl he⟩
      intro _ _ _
      exact ⟨rfl, rfl, fun _ => ⟨Iff.rfl, rfl, Iff.rfl⟩⟩
    | @insert p S hpNotS ih =>
      intro hsub_ins
      have hpDec : p ∈ O.decided := hsub_ins (Finset.mem_insert_self p S)
      have hSsub : S ⊆ O.decided := fun q hq => hsub_ins (Finset.mem_insert_of_mem hq)
      obtain ⟨E₁, hdone₁, hother₁, hevs₁⟩ := ih hSsub
      have hreach_p : ∀ (j : ℕ) (hj : O.stopIter p = j + 1),
          ((E₁.stage ⟨j, by have := O.stopIter_le p hpDec; omega⟩).outputOf? p).isSome := by
        intro j hj
        rw [(hother₁ p hpNotS ⟨j, by have := O.stopIter_le p hpDec; omega⟩).2.1]
        exact O.reached_prev p hpDec j hj
      have helig_p : ∀ (hlt : O.stopIter p < K),
          p ∈ (E₁.stage ⟨O.stopIter p, hlt⟩).roundParticipants
            ⟨O.stopRound p, by have := O.stopRound_le p hpDec; omega⟩ := by
        intro hlt
        rw [((hother₁ p hpNotS ⟨O.stopIter p, hlt⟩).2.2 _).2.2]
        exact O.reached_round p hpDec hlt
      have hfresh_cur_p : ∀ (hlt : O.stopIter p < K) (d' : Fin (n + 1)), d'.1 ≤ O.stopRound p →
          ∀ e ∈ (E₁.stage ⟨O.stopIter p, hlt⟩).projEvents d', e.actor ≠ p := by
        intro hlt d' hd' e he
        have hmem := (E₁.stage ⟨O.stopIter p, hlt⟩).mem_projEvents_iff.mp he
        rcases hevs₁ ⟨O.stopIter p, hlt⟩ d' e hmem with hO | hS
        · exact O.stopped_cur p hpDec hlt d' hd' e
            ((O.exec.stage ⟨O.stopIter p, hlt⟩).mem_projEvents_iff.mpr hO)
        · exact fun heq => hpNotS (heq ▸ hS)
      have hfresh_later_p : ∀ k' : Fin K, O.stopIter p < k'.1 → ∀ d' : Fin (n + 1),
          ∀ e : RWEvent P, (d', e) ∈ (E₁.stage k').events → e.actor ≠ p := by
        intro k' hk' d' e he
        rcases hevs₁ k' d' e he with hO | hS
        · exact O.stopped_later p hpDec k' hk' d' e hO
        · exact fun heq => hpNotS (heq ▸ hS)
      have hle_p : O.stopIter p ≤ K := O.stopIter_le p hpDec
      obtain ⟨E₂, wp, hwp_out, hprev_p, hcard_p, hother₂, hevs₂⟩ :=
        IISExec.exists_extendProcess hcardP hcol p (K - O.stopIter p) (O.stopIter p)
          (Nat.add_sub_of_le hle_p) (O.stopRound p) (O.stopRound_le p hpDec) E₁
          hreach_p helig_p hfresh_cur_p hfresh_later_p
      have hv_eq_p : E₂.vertexAt (O.stopIter p) hle_p p =
          O.exec.vertexAt (O.stopIter p) hle_p p :=
        IISExec.vertexAt_eq_of_outputOf?_eq E₂ O.exec (O.stopIter p) hle_p fun j hj =>
          (hprev_p ⟨j, by omega⟩ (show j < O.stopIter p by omega)).trans
            (hother₁ p hpNotS ⟨j, by omega⟩).2.1
      refine ⟨E₂, ?_, ?_, ?_⟩
      · intro q hqIns
        rcases Finset.mem_insert.mp hqIns with rfl | hqS
        · exact ⟨wp, hwp_out, hv_eq_p, hcard_p⟩
        · have hqp : q ≠ p := fun h => hpNotS (h ▸ hqS)
          obtain ⟨wq, hwq_out, hwq_v, hwq_card⟩ := hdone₁ q hqS
          have hwq_out₂ : E₂.outputOf? q = some wq := by
            cases K with
            | zero => exact hwq_out
            | succ K' =>
              change (E₂.stage ⟨K', Nat.lt_succ_self K'⟩).outputOf? q = some wq
              rw [(hother₂ q hqp ⟨K', Nat.lt_succ_self K'⟩).2.1]
              exact hwq_out
          have hwq_v₂ : E₂.vertexAt (O.stopIter q) (O.stopIter_le q (hSsub hqS)) q =
              O.exec.vertexAt (O.stopIter q) (O.stopIter_le q (hSsub hqS)) q :=
            (IISExec.vertexAt_eq_of_outputOf?_eq E₂ E₁ (O.stopIter q)
              (O.stopIter_le q (hSsub hqS)) fun j _ =>
                (hother₂ q hqp ⟨j, by have := O.stopIter_le q (hSsub hqS); omega⟩).2.1).trans hwq_v
          refine ⟨wq, hwq_out₂, hwq_v₂, fun hlt => ?_⟩
          have hsame : E₂.vertexAt (O.stopIter q + 1) hlt q =
              E₁.vertexAt (O.stopIter q + 1) hlt q := by
            simp only [IISExec.vertexAt]
            rw [(hother₂ q hqp ⟨O.stopIter q, hlt⟩).2.1]
          rw [hsame]
          exact hwq_card hlt
      · intro q hqNotIns k'
        have hqp : q ≠ p := fun h => hqNotIns (h ▸ Finset.mem_insert_self p S)
        have hqNotS : q ∉ S := fun h => hqNotIns (Finset.mem_insert_of_mem h)
        obtain ⟨hI₁, hO₁, hR₁⟩ := hother₁ q hqNotS k'
        obtain ⟨hI₂, hO₂, hR₂⟩ := hother₂ q hqp k'
        refine ⟨hI₂.trans hI₁, hO₂.trans hO₁, fun d' =>
          ⟨(hR₂ d').1.trans (hR₁ d').1, (hR₂ d').2.1.trans (hR₁ d').2.1,
           (hR₂ d').2.2.trans (hR₁ d').2.2⟩⟩
      · intro k' d' e he₂
        rcases hevs₂ k' d' e he₂ with he₁ | hact
        · rcases hevs₁ k' d' e he₁ with hO | hS
          · exact Or.inl hO
          · exact Or.inr (Finset.mem_insert_of_mem hS)
        · exact Or.inr (hact ▸ Finset.mem_insert_self p S)
  obtain ⟨Efull, hdone, -, -⟩ := hsub O.decided Subset.rfl
  let wOf : P → IterChVertex P V K := fun p =>
    if hp : p ∈ O.decided then (hdone p hp).choose else fallbackVertex inp p K
  have hwOf_spec : ∀ p (hp : p ∈ O.decided),
      Efull.outputOf? p = some (wOf p) ∧
      wOf p ∈ Efull.outputs ∧
      δ (wOf p) = O.decision p := by
    intro p hp
    have hspec := (hdone p hp).choose_spec
    have hwEq : wOf p = (hdone p hp).choose := by simp [wOf, hp]
    rw [hwEq]
    obtain ⟨hout, hv_eq, hcard⟩ := hspec
    set w := (hdone p hp).choose
    have hw_col : iterChColor color w = p := by
      cases K with
      | zero =>
        change some (inp p) = some w at hout
        rw [← Option.some.inj hout, iterChColor_zero_apply, hcol p]
      | succ K' =>
        obtain ⟨d, -, hwDef⟩ :=
          (Efull.stage ⟨K', Nat.lt_succ_self K'⟩).outputOf?_eq_some_iff.mp hout
        rw [hwDef]
        rfl
    have hw_out : w ∈ Efull.outputs :=
      (Efull.mem_outputs_iff_outputOf? hcol).mpr (hw_col.symm ▸ hout)
    have hEfull_mem : Efull.outputs ∈
        iterChromaticSubdiv color K (simplex (Finset.univ.image inp)) :=
      Efull.stageOutputs_mem hcardP hcol K le_rfl ⟨w, hw_out⟩
    have hw_singC : ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C := by
      have hsing := ((iterChromaticSubdiv color K (simplex (Finset.univ.image inp)))
        |>.isRelLowerSet_faces hEfull_mem).2 (Finset.singleton_subset_iff.mpr hw_out)
        (Finset.singleton_nonempty w)
      exact iterChromaticSubdiv_mono color K hleC hsing
    have hw_desc : w ∈ descendants color C K (O.stopIter p) (O.stopRound p)
        (O.stopIter_le p hp) (O.exec.vertexAt (O.stopIter p) (O.stopIter_le p hp) p) := by
      by_cases hlt : O.stopIter p < K
      · rw [mem_descendants_of_lt hlt]
        have hpar_succ := (Efull.iterChromaticParentTo_eq_vertexAt hcardP hcol hout
          (O.stopIter p + 1) hlt).2
        have hpar_cur := (Efull.iterChromaticParentTo_eq_vertexAt hcardP hcol hout
          (O.stopIter p) (Nat.le_of_lt hlt)).2
        have htrans := iterChromaticParentTo_trans color (Nat.le_succ (O.stopIter p)) hlt w
        rw [iterChromaticParentTo_succ_of_lt color (Nat.lt_succ_self (O.stopIter p)),
          iterChromaticParentTo_self] at htrans
        refine ⟨hw_singC, hpar_succ.symm ▸ hcard hlt, ?_⟩
        rw [htrans, hpar_cur, hv_eq]
      · have hkEq : O.stopIter p = K := le_antisymm (O.stopIter_le p hp) (Nat.le_of_not_lt hlt)
        have hpar_cur := (Efull.iterChromaticParentTo_eq_vertexAt hcardP hcol hout
          (O.stopIter p) (O.stopIter_le p hp)).2
        have hmem_eq : ∀ (k : ℕ) (hk : k ≤ K), k = K → ∀ v,
            w ∈ descendants color C K k (O.stopRound p) hk v ↔
              ({w} : Finset (IterChVertex P V K)) ∈ iterChromaticSubdiv color K C ∧
                iterChromaticParentTo color k hk w = v := by
          rintro k _ rfl v
          simpa [iterChromaticParentTo_self] using
            (mem_descendants_of_eq (color := color) (C := C) (K := k)
              (d := O.stopRound p) (v := v) (w := w))
        exact (hmem_eq (O.stopIter p) (O.stopIter_le p hp) hkEq _).mpr
          ⟨hw_singC, hpar_cur.trans hv_eq⟩
    have hδw : δ w = O.decision p := by
      have hmem : δ w ∈ δ '' descendants color C K (O.stopIter p) (O.stopRound p)
          (O.stopIter_le p hp) (O.exec.vertexAt (O.stopIter p) (O.stopIter_le p hp) p) :=
        ⟨w, hw_desc, rfl⟩
      rw [O.early_guard p hp, Set.mem_singleton_iff] at hmem
      exact hmem
    exact ⟨hout, hw_out, hδw⟩
  let S : Finset (IterChVertex P V K) := O.decided.image wOf
  have hdec_ne : O.decided.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨p, hp, _⟩ := Finset.mem_image.mp hy
    exact ⟨p, hp⟩
  have hS_ne : S.Nonempty := hdec_ne.image wOf
  have hS_sub : S ⊆ Efull.outputs := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact (hwOf_spec p hp).2.1
  have hEfull_mem : Efull.outputs ∈
      iterChromaticSubdiv color K (simplex (Finset.univ.image inp)) :=
    Efull.stageOutputs_mem hcardP hcol K le_rfl (hS_ne.mono hS_sub)
  have hS_mem : S ∈ iterChromaticSubdiv color K (simplex (Finset.univ.image inp)) :=
    ((iterChromaticSubdiv color K (simplex (Finset.univ.image inp)))
      |>.isRelLowerSet_faces hEfull_mem).2 hS_sub hS_ne
  have hS_img : S.image δ = O.outputs := by
    ext y
    simp only [S, OptIISExec.outputs, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, ((hwOf_spec p hp).2.2).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨wOf p, ⟨p, hp, rfl⟩, (hwOf_spec p hp).2.2⟩
  exact ⟨S, hS_mem, hS_img⟩

/-- Corollary: any execution of Algorithm 4 (`algo:IISgenopt`) with a valid decision map `δ`
for a colored task `T` produces outputs in `T.carrierMap σ`. -/
theorem optIIS_solves_coloredTask {P VIn VOut : Type u} [Fintype P] [DecidableEq P]
    [DecidableEq VIn] [DecidableEq VOut] [Nonempty P] [Nonempty VIn]
    {n K : ℕ} {T : ColoredTask VIn VOut P n} {δ : IterChVertex P VIn K → VOut}
    (hδ : IsDecisionMap T K δ)
    (hcardP : Fintype.card P = n + 1)
    {inp : P → VIn}
    (hcol : ∀ q : P, T.colorIn (inp q) = q)
    (hσ : Finset.univ.image inp ∈ T.input)
    (O : OptIISExec P VIn VOut n K inp T.colorIn T.input δ)
    (hne : O.outputs.Nonempty) :
    O.outputs ∈ T.carrierMap (Finset.univ.image inp) := by
  obtain ⟨S, hS, hSimg⟩ := optIIS_sound hcardP hcol hσ O hne
  rw [← hSimg]
  exact hδ.map_mem_carrier_of_simplex hσ hS

end IteratedProtocol

end

end Papers.arxiv_1711_07135
