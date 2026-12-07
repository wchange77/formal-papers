module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Automata.SmallProgress
public import Papers.arxiv_2207_09707.Complexity.ExecAutomata
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Executable Small Progress Measures and Büchi Lasso Emptiness Checkers

Provides plain-list executable implementations of:
1. `spmSolveTable` / `spmWinTable`: Jurdziński's Small Progress Measures parity-game solver
   matching `spmSolve` and `FinParityGame.EvenWins`,
2. `buchiLassoCheck`: reachability-based Büchi lasso non-emptiness checker on finite directed
   graphs,

together with exact semantic equivalence proofs and unconditional `ComputableInPolyTime`
certificates in unary `pad` / `n`.

## Main definitions

* `Papers.arxiv_2207_09707.TableParityGame`, `encTableParityGame`: plain-list finite parity game.
* `Papers.arxiv_2207_09707.spmProgTable`, `spmLiftTable`, `spmSolveTable`, `spmWinTable`.
* `Papers.arxiv_2207_09707.reachStep`, `reachFrom`, `stepOnce`, `buchiLassoCheck`.

## Main results

* `Papers.arxiv_2207_09707.spmWinTable_getD_eq_true_iff`: exact winning-region correspondence
  with `FinParityGame.EvenWins` whenever `spmTop n bound ≤ pad` and `n * spmTop n bound ≤ pad`.
* `Papers.arxiv_2207_09707.computableInPolyTime_spmWinTable`: polynomial time in `(G, pad)`.
* `Papers.arxiv_2207_09707.buchiLassoCheck_eq_true_iff`: exact equivalence with existence of an
  infinite accepting path in the finite graph.
* `Papers.arxiv_2207_09707.computableInPolyTime_buchiLassoCheck`: polynomial time in the graph.

## References

* M. Jurdziński, *Small Progress Measures for Solving Parity Games*, STACS 2000, LNCS 1770,
  pp. 290–301, 2000.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

/-! ### Executable Plain-Table Small Progress Measures Solver -/

/-- Plain-list representation of a finite parity game: `(n, ownerEven, prio, edge, bound)`. -/
abbrev TableParityGame : Type := ℕ × List Bool × List ℕ × List (List Bool) × ℕ

/-- Canonical encoding of `TableParityGame` with unary vertex count, priorities, and bound. -/
@[expose] def encTableParityGame : TableParityGame ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair (encList encUnary)
    (encPair (encList encBits) encUnary)))

/-- Capped plain-arithmetic progress operator matching `spmProg`. -/
def spmProgTable (n bound top p x pad : ℕ) : ℕ :=
  if top ≤ x then top
  else
    let k := (p + 1) / 2
    let stride := cappedPow (n + 1) (bound / 2 - k) pad
    if p % 2 = 0 then (x / stride) * stride
    else min top ((x / stride + 1) * stride)

/-- Single synchronous Jurdziński lift pass on a plain-list measure vector `f : List ℕ`. -/
def spmLiftTable (G : TableParityGame) (top pad : ℕ) (f : List ℕ) : List ℕ :=
  (List.range G.1).map fun v =>
    let pv := G.2.2.1.getD v 0
    let row := G.2.2.2.1.getD v []
    if G.2.1.getD v false then
      (List.range G.1).foldl (fun acc u =>
        if row.getD u false then
          min acc (spmProgTable G.1 G.2.2.2.2 top pv (f.getD u 0) pad)
        else acc) top
    else
      (List.range G.1).foldl (fun acc u =>
        if row.getD u false then
          max acc (spmProgTable G.1 G.2.2.2.2 top pv (f.getD u 0) pad)
        else acc) 0

/-- Executable Small Progress Measures fixpoint solver guarded by unary budget `pad`. -/
def spmSolveTable (G : TableParityGame) (pad : ℕ) : List ℕ :=
  let top := cappedPow (G.1 + 1) (G.2.2.2.2 / 2) pad
  let steps := min (G.1 * top) pad
  (spmLiftTable G top pad)^[steps] (List.replicate G.1 0)

/-- Executable Even winning-region bitvector computed by `spmSolveTable`. -/
def spmWinTable (G : TableParityGame) (pad : ℕ) : List Bool :=
  let top := cappedPow (G.1 + 1) (G.2.2.2.2 / 2) pad
  let f := spmSolveTable G pad
  (List.range G.1).map fun v => decide (f.getD v top < top)

private theorem spmProgTable_le_top (n bound top p x pad : ℕ) :
    spmProgTable n bound top p x pad ≤ top := by
  dsimp only [spmProgTable]
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_trans (Nat.div_mul_le_self x _) (Nat.le_of_not_ge h1)
  · exact min_le_left _ _

private theorem spmProgTable_eq {n bound p x pad : ℕ} (htop : spmTop n bound ≤ pad) :
    spmProgTable n bound (spmTop n bound) p x pad = spmProg n bound p x := by
  rw [spmTop_eq] at htop ⊢
  rw [spmProg_eq]
  dsimp only [spmProgTable]
  have hstr_le : (n + 1) ^ (bound / 2 - (p + 1) / 2) ≤ pad :=
    le_trans (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.sub_le _ _)) htop
  rw [cappedPow_eq hstr_le]

private theorem spmLiftTable_length (G : TableParityGame) (top pad : ℕ) (f : List ℕ) :
    (spmLiftTable G top pad f).length = G.1 := by
  simp [spmLiftTable]

private theorem spmLiftTable_elem_le (G : TableParityGame) (top pad : ℕ) (f : List ℕ) :
    ∀ y ∈ spmLiftTable G top pad f, y ≤ top := by
  intro y hy
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
  dsimp only
  split_ifs
  · have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ top →
        l.foldl (fun a u =>
          if (G.2.2.2.1.getD v []).getD u false then
            min a (spmProgTable G.1 G.2.2.2.2 top (G.2.2.1.getD v 0) (f.getD u 0) pad)
          else a) acc ≤ top := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons u l ih =>
        intro acc h; simp only [List.foldl_cons]; apply ih
        split_ifs
        · exact le_trans (min_le_left _ _) h
        · exact h
    exact haux _ _ le_rfl
  · have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ top →
        l.foldl (fun a u =>
          if (G.2.2.2.1.getD v []).getD u false then
            max a (spmProgTable G.1 G.2.2.2.2 top (G.2.2.1.getD v 0) (f.getD u 0) pad)
          else a) acc ≤ top := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons u l ih =>
        intro acc h; simp only [List.foldl_cons]; apply ih
        split_ifs
        · exact max_le h (spmProgTable_le_top _ _ _ _ _ _)
        · exact h
    exact haux _ 0 (Nat.zero_le _)

private theorem foldl_range_eq_finRange {n : ℕ} {β : Type*}
    (g₁ : β → ℕ → β) (g₂ : β → Fin n → β)
    (heq : ∀ (b : β) (u : Fin n), g₁ b u.val = g₂ b u) (init : β) :
    (List.range n).foldl g₁ init = (List.finRange n).foldl g₂ init := by
  have hmap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [← hmap, List.foldl_map]
  have haux : ∀ (l : List (Fin n)) (b : β),
      l.foldl (fun b u => g₁ b u.val) b = l.foldl g₂ b := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons u l ih => intro b; simp only [List.foldl_cons, heq b u]; exact ih _
  exact haux _ _

/-- Exact winning-region correspondence between `spmWinTable G pad` and `G_fin.EvenWins`. -/
theorem spmWinTable_getD_eq_true_iff (G : TableParityGame) (G_fin : FinParityGame G.1) (pad : ℕ)
    (hbound : G_fin.bound = G.2.2.2.2)
    (hown : ∀ v : Fin G.1, G.2.1.getD v.val false = G_fin.ownerEven v)
    (hprio : ∀ v : Fin G.1, G.2.2.1.getD v.val 0 = G_fin.prio v)
    (hedge : ∀ v u : Fin G.1, (G.2.2.2.1.getD v.val []).getD u.val false = G_fin.edge v u)
    (htop_le : spmTop G.1 G_fin.bound ≤ pad)
    (hsteps_le : G.1 * spmTop G.1 G_fin.bound ≤ pad)
    (v : Fin G.1) :
    (spmWinTable G pad).getD v.val false = true ↔ G_fin.EvenWins v := by
  have htop_eq : cappedPow (G.1 + 1) (G.2.2.2.2 / 2) pad = spmTop G.1 G_fin.bound := by
    rw [← hbound]
    exact cappedPow_eq htop_le
  have hsteps_eq : min (G.1 * cappedPow (G.1 + 1) (G.2.2.2.2 / 2) pad) pad =
      G.1 * spmTop G.1 G_fin.bound := by
    rw [htop_eq]; exact min_eq_left hsteps_le
  have hiter : ∀ k,
      (((spmLiftTable G (spmTop G.1 G_fin.bound) pad)^[k] (List.replicate G.1 0)).length = G.1) ∧
      ∀ w : Fin G.1,
        ((spmLiftTable G (spmTop G.1 G_fin.bound) pad)^[k] (List.replicate G.1 0)).getD w.val 0 =
          (spmLift G_fin)^[k] (fun _ => 0) w := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, fun w => ?_⟩
      simp only [Function.iterate_zero_apply]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact w.isLt)]
      simp
    | succ k ih =>
      obtain ⟨_, hmatch⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨spmLiftTable_length _ _ _ _, fun w => ?_⟩
      dsimp only [spmLiftTable]
      rw [spmLift_eq]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact w.isLt),
        Option.getD_some, List.getElem_map, List.getElem_range]
      rw [hown w, hprio w, ← hbound]
      split_ifs
      · refine foldl_range_eq_finRange _ _ (fun acc u => ?_) _
        rw [hedge w u, hmatch u, spmProgTable_eq htop_le]
      · refine foldl_range_eq_finRange _ _ (fun acc u => ?_) _
        rw [hedge w u, hmatch u, spmProgTable_eq htop_le]
  have hlen_f : (spmSolveTable G pad).length = G.1 := by
    dsimp only [spmSolveTable]; rw [htop_eq, min_eq_left hsteps_le]; exact (hiter _).1
  have hget_f : (spmSolveTable G pad).getD v.val (spmTop G.1 G_fin.bound) = spmSolve G_fin v := by
    have h1 := (hiter (G.1 * spmTop G.1 G_fin.bound)).2 v
    have hdef : (spmSolveTable G pad).getD v.val (spmTop G.1 G_fin.bound) =
        (spmSolveTable G pad).getD v.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hdef]
    dsimp only [spmSolveTable]
    rw [spmSolve_eq, htop_eq, min_eq_left hsteps_le]
    exact h1
  dsimp only [spmWinTable]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact v.isLt),
    Option.getD_some, List.getElem_map, List.getElem_range, htop_eq, hget_f, decide_eq_true_eq]
  exact spmSolve_lt_top_iff G_fin v

private theorem computableInPolyTime_bitsGetDFalse :
    ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encUnary) encBool := by
  have h := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary))
    (ComputableInPolyTime.const false)
  convert h using 1
  funext ⟨bs, i⟩
  exact List.getD_eq_getElem?_getD.symm

private theorem computableInPolyTime_spmProgTable :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        spmProgTable p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary)) encUnary := by
  let encA := encPair encUnary encUnary
  let encIn := encPair (encPair encA encA) encA
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hbd : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have htop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hx : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpad : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hk := ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_add' hp (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 2)
  have hh := ComputableInPolyTime.unary_div' hbd (ComputableInPolyTime.const 2)
  have hstr := computableInPolyTime_cappedPow.comp
    ((ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)).prod
      ((ComputableInPolyTime.unary_sub.comp (hh.prod hk)).prod hpad))
  have hq := ComputableInPolyTime.unary_div' hx hstr
  have hev := ComputableInPolyTime.unary_mul.comp (hq.prod hstr)
  have hodd := ComputableInPolyTime.unary_min.comp
    (htop.prod (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_add' hq (ComputableInPolyTime.const 1)).prod hstr)))
  have hraw := (ComputableInPolyTime.unary_le.comp (htop.prod hx)).ite' htop
    ((ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_mod' hp (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)).ite' hev hodd)
  convert hraw using 1
  funext ⟨⟨⟨n, bd⟩, ⟨top, pr⟩⟩, ⟨x, pad⟩⟩
  simp [spmProgTable, Function.comp_apply]

private theorem computableInPolyTime_spmLiftTable :
    ComputableInPolyTime
      (fun p : (TableParityGame × ℕ × ℕ) × List ℕ => spmLiftTable p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encTableParityGame (encPair encUnary encUnary)) (encList encUnary))
      (encList encUnary) := by
  let encPar := encPair encTableParityGame (encPair encUnary encUnary)
  let encIn := encPair encPar (encList encUnary)
  have hG : ComputableInPolyTime (fun p : (TableParityGame × ℕ × ℕ) × List ℕ => p.1.1)
      encIn encTableParityGame :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have htop : ComputableInPolyTime (fun p : (TableParityGame × ℕ × ℕ) × List ℕ => p.1.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hpad : ComputableInPolyTime (fun p : (TableParityGame × ℕ × ℕ) × List ℕ => p.1.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hf : ComputableInPolyTime (fun p : (TableParityGame × ℕ × ℕ) × List ℕ => p.2)
      encIn (encList encUnary) := ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : (TableParityGame × ℕ × ℕ) × List ℕ => p.1.1.1)
      encIn encUnary := (ComputableInPolyTime.fst _ _).comp hG
  unfold spmLiftTable
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
  let encV := encPair encIn encUnary
  have hbase := ComputableInPolyTime.fst encIn encUnary
  have hv := ComputableInPolyTime.snd encIn encUnary
  have hG1 := hG.comp hbase
  have htop1 := htop.comp hbase
  have hpad1 := hpad.comp hbase
  have hf1 := hf.comp hbase
  have hn1 := hn.comp hbase
  have hownBits : ComputableInPolyTime
      (fun q : ((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1.2.1) encV encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hG1)
  have hprios : ComputableInPolyTime
      (fun q : ((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1.2.2.1)
      encV (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hG1))
  have hedges : ComputableInPolyTime
      (fun q : ((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1.2.2.2.1)
      encV (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hG1)))
  have hbd1 : ComputableInPolyTime
      (fun q : ((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1.2.2.2.2) encV encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hG1)))
  have hpv := ComputableInPolyTime.listGetDWithInput hprios hv 0
  have hrow := ComputableInPolyTime.listGetDWithInput hedges hv []
  have hown := computableInPolyTime_bitsGetDFalse.comp (hownBits.prod hv)
  have hprog_of_u : ComputableInPolyTime
      (fun r : ((((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        spmProgTable r.1.1.1.1.1.1 r.1.1.1.1.1.2.2.2.2 r.1.1.1.1.2.1
          (r.1.1.1.1.1.2.2.1.getD r.1.1.2 0) (r.1.1.1.2.getD r.2 0) r.1.1.1.1.2.2)
      (encPair (encPair encV encUnary) encUnary) encUnary := by
    have hq := (ComputableInPolyTime.fst encV encUnary).comp
      (ComputableInPolyTime.fst (encPair encV encUnary) encUnary)
    have hu := ComputableInPolyTime.snd (encPair encV encUnary) encUnary
    exact computableInPolyTime_spmProgTable.comp
      ((((hn1.comp hq).prod (hbd1.comp hq)).prod ((htop1.comp hq).prod (hpv.comp hq))).prod
        ((ComputableInPolyTime.listGetDWithInput (hf1.comp hq) hu 0).prod (hpad1.comp hq)))
  have hhasEdge : ComputableInPolyTime
      (fun r : ((((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        (r.1.1.1.1.1.2.2.2.1.getD r.1.1.2 []).getD r.2 false)
      (encPair (encPair encV encUnary) encUnary) encBool :=
    computableInPolyTime_bitsGetDFalse.comp
      ((hrow.comp ((ComputableInPolyTime.fst encV encUnary).comp
        (ComputableInPolyTime.fst (encPair encV encUnary) encUnary))).prod
        (ComputableInPolyTime.snd (encPair encV encUnary) encUnary))
  have hacc_r : ComputableInPolyTime
      (fun r : ((((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => r.1.2)
      (encPair (encPair encV encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encV encUnary).comp
      (ComputableInPolyTime.fst (encPair encV encUnary) encUnary)
  have hfold_even : ComputableInPolyTime
      (fun q : ((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ =>
        (List.range q.1.1.1.1).foldl (fun acc u =>
          if (q.1.1.1.2.2.2.1.getD q.2 []).getD u false then
            min acc (spmProgTable q.1.1.1.1 q.1.1.1.2.2.2.2 q.1.1.2.1
              (q.1.1.1.2.2.1.getD q.2 0) (q.1.2.getD u 0) q.1.1.2.2)
          else acc) q.1.1.2.1) encV encUnary := by
    refine ComputableInPolyTime.foldlWith (encP := encV) (encA := encUnary) (encB := encUnary)
      (encL := encList encUnary) (par := id)
      (list := fun q => List.range q.1.1.1.1) (init := fun q => q.1.1.2.1)
      (step := fun q acc u =>
        if (q.1.1.1.2.2.2.1.getD q.2 []).getD u false then
          min acc (spmProgTable q.1.1.1.1 q.1.1.1.2.2.2.2 q.1.1.2.1
            (q.1.1.1.2.2.1.getD q.2 0) (q.1.2.getD u 0) q.1.1.2.2)
        else acc)
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn1) htop1
      (hhasEdge.ite' (ComputableInPolyTime.unary_min.comp (hacc_r.prod hprog_of_u)) hacc_r)
      (B := fun q => (encV q).length)
      (PolyBounded.of_forall_le 1 1 fun q => by
        dsimp only [encV]; simp only [one_mul, pow_one]; omega)
      (fun q i _ => ?_)
    have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ q.1.1.2.1 →
        l.foldl (fun a u =>
          if (q.1.1.1.2.2.2.1.getD q.2 []).getD u false then
            min a (spmProgTable q.1.1.1.1 q.1.1.1.2.2.2.2 q.1.1.2.1
              (q.1.1.1.2.2.1.getD q.2 0) (q.1.2.getD u 0) q.1.1.2.2)
          else a) acc ≤ q.1.1.2.1 := by
      intro l; induction l with
      | nil => intro a h; exact h
      | cons u l ih =>
        intro a h; simp only [List.foldl_cons]; apply ih
        split_ifs
        · exact le_trans (min_le_left _ _) h
        · exact h
    have htop_le : q.1.1.2.1 ≤ (encV q).length := by
      dsimp only [encV, encIn, encPar]
      rw [length_encPair, length_encPair, length_encPair, length_encPair]
      simp only [encUnary_apply, List.length_replicate]; omega
    simp only [encUnary_apply, List.length_replicate]
    exact le_trans (hle _ _ le_rfl) htop_le
  have hfold_odd : ComputableInPolyTime
      (fun q : ((TableParityGame × ℕ × ℕ) × List ℕ) × ℕ =>
        (List.range q.1.1.1.1).foldl (fun acc u =>
          if (q.1.1.1.2.2.2.1.getD q.2 []).getD u false then
            max acc (spmProgTable q.1.1.1.1 q.1.1.1.2.2.2.2 q.1.1.2.1
              (q.1.1.1.2.2.1.getD q.2 0) (q.1.2.getD u 0) q.1.1.2.2)
          else acc) 0) encV encUnary := by
    refine ComputableInPolyTime.foldlWith (encP := encV) (encA := encUnary) (encB := encUnary)
      (encL := encList encUnary) (par := id)
      (list := fun q => List.range q.1.1.1.1) (init := fun _ => 0)
      (step := fun q acc u =>
        if (q.1.1.1.2.2.2.1.getD q.2 []).getD u false then
          max acc (spmProgTable q.1.1.1.1 q.1.1.1.2.2.2.2 q.1.1.2.1
            (q.1.1.1.2.2.1.getD q.2 0) (q.1.2.getD u 0) q.1.1.2.2)
        else acc)
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn1)
      (ComputableInPolyTime.const 0)
      (hhasEdge.ite' (ComputableInPolyTime.unary_max.comp (hacc_r.prod hprog_of_u)) hacc_r)
      (B := fun q => (encV q).length)
      (PolyBounded.of_forall_le 1 1 fun q => by
        dsimp only [encV]; simp only [one_mul, pow_one]; omega)
      (fun q i _ => ?_)
    have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ q.1.1.2.1 →
        l.foldl (fun a u =>
          if (q.1.1.1.2.2.2.1.getD q.2 []).getD u false then
            max a (spmProgTable q.1.1.1.1 q.1.1.1.2.2.2.2 q.1.1.2.1
              (q.1.1.1.2.2.1.getD q.2 0) (q.1.2.getD u 0) q.1.1.2.2)
          else a) acc ≤ q.1.1.2.1 := by
      intro l; induction l with
      | nil => intro a h; exact h
      | cons u l ih =>
        intro a h; simp only [List.foldl_cons]; apply ih
        split_ifs
        · exact max_le h (spmProgTable_le_top _ _ _ _ _ _)
        · exact h
    have htop_le : q.1.1.2.1 ≤ (encV q).length := by
      dsimp only [encV, encIn, encPar]
      rw [length_encPair, length_encPair, length_encPair, length_encPair]
      simp only [encUnary_apply, List.length_replicate]; omega
    simp only [encUnary_apply, List.length_replicate]
    exact le_trans (hle _ 0 (Nat.zero_le _)) htop_le
  exact hown.ite' hfold_even hfold_odd

/-- `spmSolveTable` is computable in polynomial time (with `pad` in unary). -/
theorem computableInPolyTime_spmSolveTable :
    ComputableInPolyTime (fun p : TableParityGame × ℕ => spmSolveTable p.1 p.2)
      (encPair encTableParityGame encUnary) (encList encUnary) := by
  let encIn := encPair encTableParityGame encUnary
  have hG : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.1) encIn encTableParityGame :=
    ComputableInPolyTime.fst _ _
  have hpad : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hG
  have hbd : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.1.2.2.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hG)))
  have htop : ComputableInPolyTime
      (fun p : TableParityGame × ℕ => cappedPow (p.1.1 + 1) (p.1.2.2.2.2 / 2) p.2)
      encIn encUnary :=
    computableInPolyTime_cappedPow.comp
      ((ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)).prod
        ((ComputableInPolyTime.unary_div' hbd (ComputableInPolyTime.const 2)).prod hpad))
  have hsteps : ComputableInPolyTime
      (fun p : TableParityGame × ℕ =>
        min (p.1.1 * cappedPow (p.1.1 + 1) (p.1.2.2.2.2 / 2) p.2) p.2) encIn encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_mul.comp (hn.prod htop)).prod hpad)
  have hinit : ComputableInPolyTime (fun p : TableParityGame × ℕ => List.replicate p.1.1 0)
      encIn (encList encUnary) :=
    ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0)
  refine ComputableInPolyTime.iterateWith
    (par := fun p : TableParityGame × ℕ => (p.1, cappedPow (p.1.1 + 1) (p.1.2.2.2.2 / 2) p.2, p.2))
    (count := fun p => min (p.1.1 * cappedPow (p.1.1 + 1) (p.1.2.2.2.2 / 2) p.2) p.2)
    (init := fun p => List.replicate p.1.1 0)
    (step := fun pa f => spmLiftTable pa.1 pa.2.1 pa.2.2 f)
    (hG.prod (htop.prod hpad)) hsteps hinit computableInPolyTime_spmLiftTable
    (bound := fun p => 3 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 3 2 fun _ => by dsimp only [encIn]; exact le_rfl)
    (fun p i _ => ?_)
  set top := cappedPow (p.1.1 + 1) (p.1.2.2.2.2 / 2) p.2
  have htop_le : top ≤ p.2 + 1 := cappedPow_le _ _ _
  have hinv : ∀ k,
      ((spmLiftTable p.1 top p.2)^[k] (List.replicate p.1.1 0)).length = p.1.1 ∧
      ∀ y ∈ (spmLiftTable p.1 top p.2)^[k] (List.replicate p.1.1 0), y ≤ top := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simp, fun y hy => by rw [List.eq_of_mem_replicate hy]; exact Nat.zero_le _⟩
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact ⟨spmLiftTable_length _ _ _ _, spmLiftTable_elem_le _ _ _ _⟩
  obtain ⟨hlen, helem⟩ := hinv i
  have hn_le : p.1.1 ≤ (encIn p).length := by
    dsimp only [encIn, encTableParityGame]
    rw [length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  have hpad_le : p.2 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  have hlist := length_encList_le encUnary ((spmLiftTable p.1 top p.2)^[i] (List.replicate p.1.1 0))
    fun y hy => by
      have hy_le := helem y hy
      simp only [encUnary_apply, List.length_replicate]
      change y ≤ (encIn p).length + 1
      omega
  have h2 : 2 * ((encIn p).length + 1) + 1 ≤ 3 * ((encIn p).length + 1) := by omega
  calc (encList encUnary _).length
      ≤ p.1.1 * (2 * ((encIn p).length + 1) + 1) := by rwa [hlen] at hlist
    _ ≤ ((encIn p).length + 1) * (3 * ((encIn p).length + 1)) := Nat.mul_le_mul (by omega) h2
    _ = 3 * ((encIn p).length + 1) ^ 2 := by rw [sq, Nat.mul_left_comm]

/-- `spmWinTable` is computable in polynomial time (with `pad` in unary). -/
theorem computableInPolyTime_spmWinTable :
    ComputableInPolyTime (fun p : TableParityGame × ℕ => spmWinTable p.1 p.2)
      (encPair encTableParityGame encUnary) encBits := by
  let encIn := encPair encTableParityGame encUnary
  have hG : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.1) encIn encTableParityGame :=
    ComputableInPolyTime.fst _ _
  have hpad : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hG
  have hbd : ComputableInPolyTime (fun p : TableParityGame × ℕ => p.1.2.2.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hG)))
  have htop : ComputableInPolyTime
      (fun p : TableParityGame × ℕ => cappedPow (p.1.1 + 1) (p.1.2.2.2.2 / 2) p.2)
      encIn encUnary :=
    computableInPolyTime_cappedPow.comp
      ((ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)).prod
        ((ComputableInPolyTime.unary_div' hbd (ComputableInPolyTime.const 2)).prod hpad))
  have hf := computableInPolyTime_spmSolveTable
  unfold spmWinTable
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hbase := ComputableInPolyTime.fst encIn encUnary
  have hv := ComputableInPolyTime.snd encIn encUnary
  have htop1 := htop.comp hbase
  have hval : ComputableInPolyTime
      (fun q : (TableParityGame × ℕ) × ℕ =>
        (spmSolveTable q.1.1 q.1.2).getD q.2 (cappedPow (q.1.1.1 + 1) (q.1.1.2.2.2.2 / 2) q.1.2))
      (encPair encIn encUnary) encUnary := by
    have hopt := ComputableInPolyTime.getElem? (encA := encUnary) (encL := encList encUnary)
      (hf.comp hbase) hv
    have h := ComputableInPolyTime.optionGetDWithInput hopt htop1
    convert h using 1
    funext ⟨⟨G, pad⟩, v⟩
    exact List.getD_eq_getElem?_getD.symm
  exact ComputableInPolyTime.unary_lt.comp (hval.prod htop1)

/-! ### Executable Finite-Graph Büchi Lasso Emptiness Checker -/

/-- One breadth-first reachability step in an `n`-vertex graph with adjacency bitmatrix `edge`. -/
def reachStep (n : ℕ) (edge : List (List Bool)) (S : List Bool) : List Bool :=
  (List.range n).map fun v =>
    S.getD v false ||
      (List.range n).any fun u => S.getD u false && (edge.getD u []).getD v false

/-- Vertices reachable in `≤ n` steps from `S` in an `n`-vertex graph. -/
def reachFrom (n : ℕ) (edge : List (List Bool)) (S : List Bool) : List Bool :=
  (reachStep n edge)^[n] S

/-- One-step strict successor image of `S` in an `n`-vertex graph. -/
def stepOnce (n : ℕ) (edge : List (List Bool)) (S : List Bool) : List Bool :=
  (List.range n).map fun v =>
    (List.range n).any fun u => S.getD u false && (edge.getD u []).getD v false

/-- Executable Büchi lasso non-emptiness check: decides whether the finite graph
`(n, init, accept, edge)` admits an infinite path starting in `init` and visiting `accept`
infinitely often. -/
def buchiLassoCheck (n : ℕ) (init accept : List Bool) (edge : List (List Bool)) : Bool :=
  let reachInit := reachFrom n edge init
  (List.range n).any fun v =>
    reachInit.getD v false && accept.getD v false &&
      (reachFrom n edge (stepOnce n edge ((List.range n).map fun u => u == v))).getD v false

private def HasPathOfLen (n : ℕ) (edge : List (List Bool)) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v =>
      ∃ w : Fin n, (edge.getD u.val []).getD w.val false = true ∧ HasPathOfLen n edge k w v

private theorem hasPathOfLen_trans {n : ℕ} {edge : List (List Bool)} {k₁ k₂ : ℕ}
    {u v w : Fin n} (h1 : HasPathOfLen n edge k₁ u v) (h2 : HasPathOfLen n edge k₂ v w) :
    HasPathOfLen n edge (k₁ + k₂) u w := by
  induction k₁ generalizing u with
  | zero => subst h1; simpa using h2
  | succ k₁ ih =>
    obtain ⟨m, hm, hrest⟩ := h1
    rw [Nat.succ_add]
    exact ⟨m, hm, ih hrest⟩

private theorem hasPathOfLen_to_seq {n : ℕ} {edge : List (List Bool)} {k : ℕ} {u v : Fin n}
    (h : HasPathOfLen n edge k u v) :
    ∃ p : ℕ → Fin n, p 0 = u ∧ p k = v ∧
      ∀ t < k, (edge.getD (p t).val []).getD (p (t + 1)).val false = true := by
  induction k generalizing u with
  | zero =>
    subst h
    exact ⟨fun _ => u, rfl, rfl, fun _ ht => by omega⟩
  | succ k ih =>
    obtain ⟨w, hw, hrest⟩ := h
    obtain ⟨p, hp0, hpk, hstep⟩ := ih hrest
    refine ⟨fun t => match t with | 0 => u | t + 1 => p t, rfl, hpk, fun t ht => ?_⟩
    cases t with
    | zero => simpa [hp0] using hw
    | succ t => exact hstep t (by omega)

private theorem hasPathOfLen_of_seq {n : ℕ} {edge : List (List Bool)} (ρ : ℕ → Fin n)
    (hstep : ∀ t, (edge.getD (ρ t).val []).getD (ρ (t + 1)).val false = true)
    (a b : ℕ) (hab : a ≤ b) :
    HasPathOfLen n edge (b - a) (ρ a) (ρ b) := by
  have haux : ∀ d a, HasPathOfLen n edge d (ρ a) (ρ (a + d)) := by
    intro d
    induction d with
    | zero => intro a; rfl
    | succ d ih =>
      intro a
      exact ⟨ρ (a + 1), hstep a, by rw [show a + (d + 1) = (a + 1) + d by omega]; exact ih (a + 1)⟩
  have := haux (b - a) a
  rwa [Nat.add_sub_cancel' hab] at this

private theorem hasPathOfLen_shorten {n : ℕ} {edge : List (List Bool)} {k : ℕ} {u v : Fin n}
    (h : HasPathOfLen n edge k u v) :
    ∃ k' ≤ n, HasPathOfLen n edge k' u v := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkn : k ≤ n
    · exact ⟨k, hkn, h⟩
    · obtain ⟨p, hp0, hpk, hstep⟩ := hasPathOfLen_to_seq h
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (n + 1) => p m.val) hcard
      have hord : ∃ a b : ℕ, a < b ∧ b ≤ n ∧ p a = p b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
        · exact ⟨i.val, j.val, hlt, by omega, heq⟩
        · exact ⟨j.val, i.val, hlt, by omega, heq.symm⟩
      obtain ⟨a, b, hab, hbn, hpab⟩ := hord
      have hseg : ∀ (c d : ℕ), c ≤ d → d ≤ k → HasPathOfLen n edge (d - c) (p c) (p d) := by
        intro c d hcd hdk
        have hsub : ∀ len c, c + len ≤ k → HasPathOfLen n edge len (p c) (p (c + len)) := by
          intro len
          induction len with
          | zero => intro _ _; rfl
          | succ len ihl =>
            intro c hc
            exact ⟨p (c + 1), hstep c (by omega), by
              rw [show c + (len + 1) = (c + 1) + len by omega]; exact ihl (c + 1) (by omega)⟩
        have := hsub (d - c) c (by omega)
        rwa [Nat.add_sub_cancel' hcd] at this
      have h1 : HasPathOfLen n edge a u (p a) := by
        simpa [hp0] using hseg 0 a (Nat.zero_le a) (by omega)
      have h2 : HasPathOfLen n edge (k - b) (p a) v := by
        rw [hpab, ← hpk]
        exact hseg b k (by omega) le_rfl
      exact ih (a + (k - b)) (by omega) (hasPathOfLen_trans h1 h2)

private theorem reachFrom_getD_eq_true_iff (n : ℕ) (edge : List (List Bool)) (S : List Bool)
    (v : Fin n) :
    (reachFrom n edge S).getD v.val false = true ↔
      ∃ k ≤ n, ∃ u : Fin n, S.getD u.val false = true ∧ HasPathOfLen n edge k u v := by
  have hiter : ∀ m (w : Fin n),
      ((reachStep n edge)^[m] S).getD w.val false = true ↔
        ∃ k ≤ m, ∃ u : Fin n, S.getD u.val false = true ∧ HasPathOfLen n edge k u w := by
    intro m
    induction m with
    | zero =>
      intro w
      constructor
      · intro h; exact ⟨0, le_rfl, w, h, rfl⟩
      · rintro ⟨k, hk, u, hu, hpath⟩
        have hk0 : k = 0 := by omega
        subst hk0; rw [← hpath]; exact hu
    | succ m ih =>
      intro w
      rw [Function.iterate_succ_apply']
      dsimp only [reachStep]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact w.isLt),
        Option.getD_some, List.getElem_map, List.getElem_range]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      constructor
      · rintro (hprev | ⟨u, hu, hprev, hedge⟩)
        · obtain ⟨k, hk, u0, hu0, hpath⟩ := (ih w).mp hprev
          exact ⟨k, by omega, u0, hu0, hpath⟩
        · obtain ⟨k, hk, u0, hu0, hpath⟩ := (ih ⟨u, hu⟩).mp hprev
          exact ⟨k + 1, by omega, u0, hu0, hasPathOfLen_trans hpath ⟨w, hedge, rfl⟩⟩
      · rintro ⟨k, hk, u0, hu0, hpath⟩
        by_cases hkm : k ≤ m
        · exact Or.inl ((ih w).mpr ⟨k, hkm, u0, hu0, hpath⟩)
        · have hk_eq : k = m + 1 := by omega
          subst hk_eq
          obtain ⟨p, hp0, hpk, hstep⟩ := hasPathOfLen_to_seq hpath
          have hsub : ∀ len c, c + len ≤ m + 1 → HasPathOfLen n edge len (p c) (p (c + len)) := by
            intro len
            induction len with
            | zero => intro _ _; rfl
            | succ len ihl =>
              intro c hc
              exact ⟨p (c + 1), hstep c (by omega), by
                rw [show c + (len + 1) = (c + 1) + len by omega]; exact ihl (c + 1) (by omega)⟩
          have hpm : HasPathOfLen n edge m u0 (p m) := by
            simpa [hp0] using hsub m 0 (by omega)
          refine Or.inr ⟨(p m).val, (p m).isLt, (ih (p m)).mpr ⟨m, le_rfl, u0, hu0, hpm⟩, ?_⟩
          simpa [hpk] using hstep m (by omega)
  exact hiter n v

/-- Exact equivalence between `buchiLassoCheck` and existence of an infinite accepting run. -/
theorem buchiLassoCheck_eq_true_iff (n : ℕ) (init accept : List Bool) (edge : List (List Bool)) :
    buchiLassoCheck n init accept edge = true ↔
      ∃ ρ : ℕ → Fin n,
        init.getD (ρ 0).val false = true ∧
        (∀ t, (edge.getD (ρ t).val []).getD (ρ (t + 1)).val false = true) ∧
        (∀ N, ∃ t ≥ N, accept.getD (ρ t).val false = true) := by
  dsimp only [buchiLassoCheck]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨v, hv, ⟨hreach, hacc⟩, hcyc⟩
    set vf : Fin n := ⟨v, hv⟩
    obtain ⟨k1, _, u0, hu0, hpath1⟩ := (reachFrom_getD_eq_true_iff n edge init vf).mp hreach
    obtain ⟨k2, _, u1, hu1, hpath2⟩ :=
      (reachFrom_getD_eq_true_iff n edge (stepOnce n edge ((List.range n).map fun u => u == v))
        vf).mp hcyc
    dsimp only [stepOnce] at hu1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact u1.isLt),
      Option.getD_some, List.getElem_map, List.getElem_range] at hu1
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hu1
    obtain ⟨u', hu', heq_u', hvu1⟩ := hu1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hu'),
      Option.getD_some, List.getElem_map, List.getElem_range, beq_iff_eq] at heq_u'
    subst heq_u'
    obtain ⟨p1, hp10, hp1k, hstep1⟩ := hasPathOfLen_to_seq hpath1
    have hcyc_path : HasPathOfLen n edge (k2 + 1) vf vf := ⟨u1, hvu1, hpath2⟩
    obtain ⟨p2, hp20, hp2k, hstep2⟩ := hasPathOfLen_to_seq hcyc_path
    let L := k2 + 1
    have hLpos : 0 < L := Nat.succ_pos k2
    let ρ : ℕ → Fin n := fun t => if t < k1 then p1 t else p2 ((t - k1) % L)
    refine ⟨ρ, ?_, ?_, ?_⟩
    · dsimp only [ρ]
      by_cases hk1 : 0 < k1
      · simp only [hk1, ↓reduceIte, hp10]; exact hu0
      · have hk10 : k1 = 0 := by omega
        subst hk10
        have hp1_eq : u0 = vf := by rw [← hp10, hp1k]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_mod, hp20, ← hp1_eq]
        exact hu0
    · intro t
      dsimp only [ρ]
      by_cases h1 : t + 1 < k1
      · have h0 : t < k1 := by omega
        simp only [h0, h1, ↓reduceIte]
        exact hstep1 t h0
      · by_cases h0 : t < k1
        · have ht_eq : t + 1 = k1 := by omega
          simp only [h0, ↓reduceIte, ht_eq, lt_irrefl, Nat.sub_self, Nat.zero_mod, hp20]
          have := hstep1 t h0
          rwa [ht_eq, hp1k] at this
        · simp only [h0, h1, ↓reduceIte]
          set r := (t - k1) % L
          have hr_lt : r < L := Nat.mod_lt _ hLpos
          have hsub : t + 1 - k1 = (t - k1) + 1 := by omega
          rw [hsub]
          by_cases hwrap : r + 1 < L
          · have hmod : ((t - k1) + 1) % L = r + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt hwrap]
            rw [hmod]
            exact hstep2 r hr_lt
          · have hr_eq : r + 1 = L := by omega
            have hmod : ((t - k1) + 1) % L = 0 := by
              have hdiv := Nat.div_add_mod (t - k1) L
              have : (t - k1) + 1 = L * ((t - k1) / L + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [this, Nat.mul_mod_right]
            rw [hmod, hp20, ← hp2k]
            have := hstep2 r hr_lt
            rwa [hr_eq] at this
    · intro N
      refine ⟨k1 + N * L, ?_, ?_⟩
      · have : N ≤ N * L := Nat.le_mul_of_pos_right N hLpos
        omega
      · dsimp only [ρ]
        have hnot : ¬ k1 + N * L < k1 := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left, hp20]
        exact hacc
  · rintro ⟨ρ, hinit, hstep, hinf⟩
    have hex_seq : ∀ k : ℕ, ∃ f : ℕ → ℕ,
        (∀ i < k, accept.getD (ρ (f i)).val false = true) ∧
        (∀ i j, i < j → j < k → f i < f j) := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => 0, fun _ h => by omega, fun _ _ _ h => by omega⟩
      | succ k ih =>
        obtain ⟨f, hacc, hmono⟩ := ih
        let M := if k = 0 then 0 else f (k - 1) + 1
        obtain ⟨t, ht, hat⟩ := hinf M
        refine ⟨fun i => if i < k then f i else t, fun i hi => ?_, fun i j hij hj => ?_⟩
        · by_cases hik : i < k
          · simp only [hik, ↓reduceIte]; exact hacc i hik
          · simp only [hik, ↓reduceIte]; exact hat
        · by_cases hjk : j < k
          · have hik : i < k := by omega
            simp only [hik, hjk, ↓reduceIte]; exact hmono i j hij hjk
          · have hik : i < k := by omega
            have hje : j = k := by omega
            simp only [hik, show ¬ j < k by omega, ↓reduceIte]
            have hle : f i ≤ f (k - 1) := by
              by_cases hik1 : i = k - 1
              · rw [hik1]
              · exact Nat.le_of_lt (hmono i (k - 1) (by omega) (by omega))
            have hk0 : k ≠ 0 := by omega
            dsimp only [M] at ht
            simp only [hk0, ↓reduceIte] at ht
            omega
    obtain ⟨f, hf_acc, hf_mono⟩ := hex_seq (n + 1)
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (n + 1) => ρ (f m.val)) hcard
    have hord : ∃ a b : ℕ, a < b ∧ b < n + 1 ∧ ρ (f a) = ρ (f b) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact ⟨i.val, j.val, hlt, j.isLt, heq⟩
      · exact ⟨j.val, i.val, hlt, i.isLt, heq.symm⟩
    obtain ⟨a, b, hab, hbn, hreq⟩ := hord
    set vf := ρ (f a)
    have hfa_lt_fb : f a < f b := hf_mono a b hab hbn
    have hreach_v : ∃ k ≤ n, HasPathOfLen n edge k (ρ 0) vf :=
      hasPathOfLen_shorten (hasPathOfLen_of_seq ρ hstep 0 (f a) (Nat.zero_le _))
    have hcyc_v : ∃ k ≤ n, HasPathOfLen n edge k (ρ (f a + 1)) vf := by
      have hp := hasPathOfLen_of_seq ρ hstep (f a + 1) (f b) (by omega)
      rw [← hreq] at hp
      exact hasPathOfLen_shorten hp
    refine ⟨vf.val, vf.isLt, ⟨?_, hf_acc a (by omega)⟩, ?_⟩
    · obtain ⟨k, hk, hp⟩ := hreach_v
      exact (reachFrom_getD_eq_true_iff n edge init vf).mpr ⟨k, hk, ρ 0, hinit, hp⟩
    · obtain ⟨k, hk, hp⟩ := hcyc_v
      refine (reachFrom_getD_eq_true_iff n edge
        (stepOnce n edge ((List.range n).map fun u => u == vf.val)) vf).mpr
        ⟨k, hk, ρ (f a + 1), ?_, hp⟩
      dsimp only [stepOnce]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem
          (by rw [List.length_map, List.length_range]; exact (ρ (f a + 1)).isLt),
        Option.getD_some, List.getElem_map, List.getElem_range]
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      refine ⟨vf.val, vf.isLt, ?_, hstep (f a)⟩
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact vf.isLt),
        Option.getD_some, List.getElem_map, List.getElem_range]
      simp

private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits := by
  let encIn := encPair (encPair encUnary (encList encBits)) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1)
      encIn encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hedge : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => p.1.2) encIn (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hS : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.2)
      encIn encBits := ComputableInPolyTime.snd _ _
  unfold reachStep
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hn) ?_
  let enc1 := encPair encIn encUnary
  have hS1 := hS.comp (ComputableInPolyTime.fst encIn encUnary)
  have hv1 := ComputableInPolyTime.snd encIn encUnary
  have hn1 := hn.comp (ComputableInPolyTime.fst encIn encUnary)
  refine ComputableInPolyTime.bool_or'
    (computableInPolyTime_bitsGetDFalse.comp (hS1.prod hv1)) ?_
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hn1) ?_
  have hbase := (ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst enc1 encUnary)
  have hS2 := hS.comp hbase
  have hedge2 := hedge.comp hbase
  have hv2 := hv1.comp (ComputableInPolyTime.fst enc1 encUnary)
  have hu2 := ComputableInPolyTime.snd enc1 encUnary
  exact ComputableInPolyTime.bool_and'
    (computableInPolyTime_bitsGetDFalse.comp (hS2.prod hu2))
    (computableInPolyTime_bitsGetDFalse.comp
      ((ComputableInPolyTime.listGetDWithInput hedge2 hu2 []).prod hv2))

private theorem computableInPolyTime_reachFrom :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => reachFrom p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits := by
  let encIn := encPair (encPair encUnary (encList encBits)) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1)
      encIn encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.iterateWith
    (par := Prod.fst) (count := fun p => p.1.1) (init := Prod.snd)
    (step := fun pa S => reachStep pa.1 pa.2 S)
    (ComputableInPolyTime.fst _ _) hn (ComputableInPolyTime.snd _ _)
    computableInPolyTime_reachStep
    (bound := fun p => (encIn p).length)
    (PolyBounded.of_forall_le 1 1 fun p => by
      dsimp only [encIn]; simp only [one_mul, pow_one]; omega)
    (fun p i _ => ?_)
  have hn_le : p.1.1 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  have hS_le : p.2.length ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair]; simp only [encBits_apply]; omega
  simp only [encBits_apply]
  cases i with
  | zero => exact hS_le
  | succ i =>
    rw [Function.iterate_succ_apply']
    simp only [reachStep, List.length_map, List.length_range]
    exact hn_le

private theorem computableInPolyTime_stepOnce :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => stepOnce p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits := by
  let encIn := encPair (encPair encUnary (encList encBits)) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1)
      encIn encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hedge : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => p.1.2) encIn (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hS : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.2)
      encIn encBits := ComputableInPolyTime.snd _ _
  unfold stepOnce
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hn) ?_
  let enc1 := encPair encIn encUnary
  have hv1 := ComputableInPolyTime.snd encIn encUnary
  have hn1 := hn.comp (ComputableInPolyTime.fst encIn encUnary)
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hn1) ?_
  have hbase := (ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst enc1 encUnary)
  have hS2 := hS.comp hbase
  have hedge2 := hedge.comp hbase
  have hv2 := hv1.comp (ComputableInPolyTime.fst enc1 encUnary)
  have hu2 := ComputableInPolyTime.snd enc1 encUnary
  exact ComputableInPolyTime.bool_and'
    (computableInPolyTime_bitsGetDFalse.comp (hS2.prod hu2))
    (computableInPolyTime_bitsGetDFalse.comp
      ((ComputableInPolyTime.listGetDWithInput hedge2 hu2 []).prod hv2))

/-- `buchiLassoCheck` is computable in polynomial time. -/
theorem computableInPolyTime_buchiLassoCheck :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List (List Bool) =>
        buchiLassoCheck p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encBits (encPair encBits (encList encBits)))) encBool := by
  let encIn := encPair encUnary (encPair encBits (encPair encBits (encList encBits)))
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List (List Bool) => p.1)
      encIn encUnary := ComputableInPolyTime.fst _ _
  have hinit : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List (List Bool) => p.2.1)
      encIn encBits := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hacc : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List (List Bool) => p.2.2.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hedge : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List (List Bool) => p.2.2.2) encIn (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hreachInit := computableInPolyTime_reachFrom.comp ((hn.prod hedge).prod hinit)
  unfold buchiLassoCheck
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hn) ?_
  let enc1 := encPair encIn encUnary
  have hbase := ComputableInPolyTime.fst encIn encUnary
  have hv := ComputableInPolyTime.snd encIn encUnary
  have hn1 := hn.comp hbase
  have hedge1 := hedge.comp hbase
  have hacc1 := hacc.comp hbase
  have hri1 := hreachInit.comp hbase
  have hsing : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool × List (List Bool)) × ℕ =>
        (List.range q.1.1).map fun u => u == q.2) enc1 encBits :=
    ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hn1)
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd enc1 encUnary)
        (hv.comp (ComputableInPolyTime.fst enc1 encUnary)))
  have hstep := computableInPolyTime_stepOnce.comp ((hn1.prod hedge1).prod hsing)
  have hreachCyc := computableInPolyTime_reachFrom.comp ((hn1.prod hedge1).prod hstep)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (computableInPolyTime_bitsGetDFalse.comp (hri1.prod hv))
      (computableInPolyTime_bitsGetDFalse.comp (hacc1.prod hv)))
    (computableInPolyTime_bitsGetDFalse.comp (hreachCyc.prod hv))

end Papers.arxiv_2207_09707
