module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.Precedence
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Papers.arxiv_2608_29418.BalancedSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Appendix A: Interval-Ordered Chains (`P | ioc, p_j = 1 | C_max`) — Definitions & Gadgets

Formalizes the interval-ordered chains (`P | ioc, p_j = 1 | C_max`) scheduling model
(`arXiv:2608.29418`, Appendix A, `main.tex:759–879`) directly on top of
`Cslib.Algorithms.Lean.Scheduling.Precedence`, together with the variable (`X`), clause (`Y`),
copy (`Z`), and filler (`B`) gadgets of Definitions 3–5 (`main.tex:821–869`) and structural lemmas
(including Lemmas 9–10, `main.tex:881–923`).

## Main definitions

* `IOCChain`, `IOCInstance`, `IOCJob`, `iocPrec`, `IOCDecision`: the `P | ioc, p_j = 1 | C_max`
  model reusing `Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible` and `makespan`.
* `encIOCChain`, `encIOCInstance`: full binary encodings of chains and IOC instances.
* `balancedSATToIOC`: reduction from `BalancedSATInstance` to `IOCInstance` constructing gadgets
  `X`, `Y`, `Z`, `B` with `m = 2n + 2` machines and target makespan `τ = k + 2 + ∑ n_i`.

## Main results

* `ioc_critical_path` (**Lemma 9**): exact critical-path length `τ = k + 2 + ∑ n_i` for every
  well-formed `BalancedSATInstance`.
* `ioc_choice_precedence_constraints` (**Lemma 10**): choice precedence constraints between copy
  gadgets `Z`, clause gadgets `Y`, and overlapping variable gadgets `X`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.Algorithms.Lean.Scheduling.Precedence
  Turing.MultiTapeTM

/-! ### Canonical `P | ioc, p_j = 1 | C_max` model -/

/-- A single chain `S_i` in an interval-ordered chains (`P | ioc, p_j = 1 | C_max`) instance:
`length` unit-time jobs totally ordered within the chain, associated with closed interval
`[left, right]` (`main.tex:760–765`). -/
@[ext]
structure IOCChain where
  /-- Number of unit-time jobs in chain `S_i`. -/
  length : ℕ
  /-- Left endpoint `inf I(S_i)` of the interval representing chain `S_i`. -/
  left : ℤ
  /-- Right endpoint `sup I(S_i)` of the interval representing chain `S_i`. -/
  right : ℤ
  deriving DecidableEq, Repr

/-- An instance of makespan minimization for interval-ordered chains with unit-time jobs
(`P | ioc, p_j = 1 | C_max`, `main.tex:760–765`). -/
@[ext]
structure IOCInstance where
  /-- Chains `S_1, ..., S_ℓ` with their closed interval representations. -/
  chains : List IOCChain
  /-- Number of identical parallel machines `m`. -/
  machines : ℕ
  /-- Target makespan bound `τ`. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Full binary encoding of an `IOCChain` as `(length, (left, right))`. -/
def encIOCChain : IOCChain ↪ List Bool :=
  ⟨fun c ↦ encPair encNat (encPair encIntBin encIntBin) (c.length, (c.left, c.right)),
    fun a b h ↦ by
      have h' := (encPair encNat (encPair encIntBin encIntBin)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- Full binary encoding of an `IOCInstance` as `(chains, (machines, target))`. -/
def encIOCInstance : IOCInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encIOCChain) (encPair encNat encNat)
      (x.chains, (x.machines, x.target)),
    fun a b h ↦ by
      have h' := (encPair (encList encIOCChain) (encPair encNat encNat)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- Constructing an `IOCChain` from its encoded tuple is polynomial-time. -/
theorem computableInPolyTime_iocChain_ofTuple :
    ComputableInPolyTime (fun t : ℕ × ℤ × ℤ ↦ (⟨t.1, t.2.1, t.2.2⟩ : IOCChain))
      (encPair encNat (encPair encIntBin encIntBin)) encIOCChain :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Constructing an `IOCInstance` from its encoded tuple is polynomial-time. -/
theorem computableInPolyTime_iocInstance_ofTuple :
    ComputableInPolyTime (fun t : List IOCChain × ℕ × ℕ ↦ (⟨t.1, t.2.1, t.2.2⟩ : IOCInstance))
      (encPair (encList encIOCChain) (encPair encNat encNat)) encIOCInstance :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- A unit-time job `(i, u)` belonging to chain `S_i` at chain position `u < |S_i|`. -/
abbrev IOCJob (inst : IOCInstance) : Type :=
  Σ i : Fin inst.chains.length, Fin (inst.chains[i]).length

/-- Precedence relation for interval-ordered chains (`main.tex:761–764`): jobs within the same
chain are totally ordered (`a.1 = b.1 ∧ a.2.val < b.2.val`), and every job of chain `S_i` precedes
every job of chain `S_{i'}` iff `sup I(S_i) < inf I(S_{i'})`. -/
def iocPrec (inst : IOCInstance) (a b : IOCJob inst) : Prop :=
  (a.1 = b.1 ∧ a.2.val < b.2.val) ∨ (inst.chains[a.1]).right < (inst.chains[b.1]).left

/-- Characterization of `iocPrec`. -/
theorem iocPrec_iff (inst : IOCInstance) (a b : IOCJob inst) :
    iocPrec inst a b ↔
      (a.1 = b.1 ∧ a.2.val < b.2.val) ∨ (inst.chains[a.1]).right < (inst.chains[b.1]).left :=
  Iff.rfl

/-- Decision version of `P | ioc, p_j = 1 | C_max` (`main.tex:765, 786`): all chains have
nonempty closed intervals (`left ≤ right`), and there exists a feasible unit-time schedule on
`inst.machines` identical machines with makespan at most `inst.target`. -/
def IOCDecision : Set IOCInstance :=
  {inst | (∀ c ∈ inst.chains, c.left ≤ c.right) ∧
    ∃ s : IOCJob inst → ℕ,
      IsFeasible inst.machines (iocPrec inst) (fun _ ↦ 1) s ∧
      makespan (fun _ ↦ 1) s ≤ inst.target}

/-- Membership characterization of `IOCDecision`. -/
theorem mem_iocDecision_iff {inst : IOCInstance} :
    inst ∈ IOCDecision ↔
      (∀ c ∈ inst.chains, c.left ≤ c.right) ∧
      ∃ s : IOCJob inst → ℕ,
        IsFeasible inst.machines (iocPrec inst) (fun _ ↦ 1) s ∧
        makespan (fun _ ↦ 1) s ≤ inst.target :=
  Iff.rfl

/-! ### Appendix A gadget construction (`main.tex:791–869`) -/

/-- Target makespan `τ = k + 2 + ∑_{i=1}^k n_i` (`main.tex:793`). -/
def iocTau (F : BalancedSATInstance) : ℕ :=
  F.clauses.length + 2 + (F.clauses.map List.length).sum

/-- Equation lemma for `iocTau`. -/
theorem iocTau_eq (F : BalancedSATInstance) :
    iocTau F = F.clauses.length + 2 + (F.clauses.map List.length).sum := by
  unfold iocTau; rfl

/-- Number of identical parallel machines `m = 2n + 2` (`main.tex:794`). -/
def iocMachines (F : BalancedSATInstance) : ℕ :=
  2 * F.numVars + 2

/-- Equation lemma for `iocMachines`. -/
theorem iocMachines_eq (F : BalancedSATInstance) : iocMachines F = 2 * F.numVars + 2 := by
  unfold iocMachines; rfl

/-- Starting backbone slot index of clause `c` (`clauseBase F 0 = 1`). -/
def clauseBase (F : BalancedSATInstance) (c : ℕ) : ℕ :=
  1 + ((F.clauses.take c).map fun cl ↦ cl.length + 1).sum

/-- Equation lemma for `clauseBase`. -/
theorem clauseBase_eq (F : BalancedSATInstance) (c : ℕ) :
    clauseBase F c = 1 + ((F.clauses.take c).map fun cl ↦ cl.length + 1).sum := by
  unfold clauseBase; rfl

/-- Backbone slot index of clause slot `C_c`, placed after its negated literals (`main.tex:798`). -/
def clauseSlot (F : BalancedSATInstance) (c : ℕ) : ℕ :=
  clauseBase F c + ((F.clauses.getD c []).filter fun l ↦ !l.2).length

/-- Equation lemma for `clauseSlot`. -/
theorem clauseSlot_eq (F : BalancedSATInstance) (c : ℕ) :
    clauseSlot F c = clauseBase F c + ((F.clauses.getD c []).filter fun l ↦ !l.2).length := by
  unfold clauseSlot; rfl

/-- Left-to-right list of literal occurrences `(a_ℓ, v_ℓ, pol_ℓ, a_c)` where `a_ℓ` is the backbone
slot of `X_ℓ`, `v_ℓ` is the variable index, `pol_ℓ` is the literal polarity (`false` = negated,
`true` = positive), and `a_c` is the backbone slot of clause `C_c` (`main.tex:798, 817–820`). -/
def orderedOccs (F : BalancedSATInstance) : List (ℕ × ℕ × Bool × ℕ) :=
  (List.range F.clauses.length).flatMap fun c ↦
    let cl := F.clauses.getD c []
    let b := clauseBase F c
    let negs := cl.filter fun l ↦ !l.2
    let poss := cl.filter fun l ↦ l.2
    let ac := b + negs.length
    (negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
      (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac))

/-- Equation lemma for `orderedOccs`. -/
theorem orderedOccs_eq (F : BalancedSATInstance) :
    orderedOccs F =
      (List.range F.clauses.length).flatMap fun c ↦
        let cl := F.clauses.getD c []
        let b := clauseBase F c
        let negs := cl.filter fun l ↦ !l.2
        let poss := cl.filter fun l ↦ l.2
        let ac := b + negs.length
        (negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
          (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac)) := by
  unfold orderedOccs; rfl

/-- Left-to-right backbone slot positions of all occurrences of variable `r` in `F`. -/
def varOccPositions (F : BalancedSATInstance) (r : ℕ) : List ℕ :=
  ((orderedOccs F).filter fun occ ↦ decide (occ.2.1 = r)).map Prod.fst

/-- Equation lemma for `varOccPositions`. -/
theorem varOccPositions_eq (F : BalancedSATInstance) (r : ℕ) :
    varOccPositions F r =
      ((orderedOccs F).filter fun occ ↦ decide (occ.2.1 = r)).map Prod.fst := by
  unfold varOccPositions; rfl

/-- Left boundary filler chains `B^1_L, ..., B^{m - n/2}_L` (`main.tex:856`). -/
def bLChains (F : BalancedSATInstance) : List IOCChain :=
  (List.range (iocMachines F - F.numVars / 2)).map fun _ ↦ ⟨1, 0, 0⟩

/-- Equation lemma for `bLChains`. -/
theorem bLChains_eq (F : BalancedSATInstance) :
    bLChains F = (List.range (iocMachines F - F.numVars / 2)).map fun _ ↦ ⟨1, 0, 0⟩ := by
  unfold bLChains; rfl

/-- Right boundary filler chains `B^1_R, ..., B^{m - n/2}_R` (`main.tex:856`). -/
def bRChains (F : BalancedSATInstance) : List IOCChain :=
  (List.range (iocMachines F - F.numVars / 2)).map fun _ ↦
    ⟨1, 2 * ((iocTau F - 1 : ℕ) : ℤ), 2 * ((iocTau F - 1 : ℕ) : ℤ)⟩

/-- Equation lemma for `bRChains`. -/
theorem bRChains_eq (F : BalancedSATInstance) :
    bRChains F = (List.range (iocMachines F - F.numVars / 2)).map fun _ ↦
      ⟨1, 2 * ((iocTau F - 1 : ℕ) : ℤ), 2 * ((iocTau F - 1 : ℕ) : ℤ)⟩ := by
  unfold bRChains; rfl

/-- Clause-slot filler chains `B^1_{C_c}, ..., B^{m - n - n_c + 1}_{C_c}` (`main.tex:841`). -/
def bCChains (F : BalancedSATInstance) : List IOCChain :=
  (List.range F.clauses.length).flatMap fun c ↦
    let ac := clauseSlot F c
    let cnt := iocMachines F - F.numVars - (F.clauses.getD c []).length + 1
    (List.range cnt).map fun _ ↦ ⟨1, 2 * (ac : ℤ), 2 * (ac : ℤ)⟩

/-- Equation lemma for `bCChains`. -/
theorem bCChains_eq (F : BalancedSATInstance) :
    bCChains F =
      (List.range F.clauses.length).flatMap fun c ↦
        let ac := clauseSlot F c
        let cnt := iocMachines F - F.numVars - (F.clauses.getD c []).length + 1
        (List.range cnt).map fun _ ↦ ⟨1, 2 * (ac : ℤ), 2 * (ac : ℤ)⟩ := by
  unfold bCChains; rfl

/-- **Definition 3 (Variable gadgets `X`, `main.tex:821–824`)**: chain of length `1` spanning
`[2 a_ℓ, 2 a_ℓ + 1]` for each literal occurrence `ℓ`. -/
def xChains (F : BalancedSATInstance) : List IOCChain :=
  (orderedOccs F).map fun occ ↦ ⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩

/-- Equation lemma for `xChains`. -/
theorem xChains_eq (F : BalancedSATInstance) :
    xChains F = (orderedOccs F).map fun occ ↦ ⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩ := by
  unfold xChains; rfl

/-- **Definition 4 (Clause gadgets `Y`, `main.tex:835–847`)**: for a negated literal at `a_ℓ < a_c`,
interval `[2 a_ℓ + 1, 2 a_c]` of length `a_c - a_ℓ`; for a positive literal at `a_c < a_ℓ`,
interval `[2 a_c, 2 a_ℓ]` of length `a_ℓ - a_c`. -/
def yChains (F : BalancedSATInstance) : List IOCChain :=
  (orderedOccs F).map fun occ ↦
    if occ.2.2.1 then
      ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩
    else
      ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩

/-- Equation lemma for `yChains`. -/
theorem yChains_eq (F : BalancedSATInstance) :
    yChains F = (orderedOccs F).map fun occ ↦
      if occ.2.2.1 then
        ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩
      else
        ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩ := by
  unfold yChains; rfl

/-- **Definition 5 (Copy gadgets `Z` for one variable, `main.tex:859–869`)**: segments between
consecutive occurrences `[0, a_1], [a_1, a_2], ..., [a_q, τ - 1]`, or a single `[0, τ - 1]` chain
of length `τ - 1` when `occPos = []`. -/
def zChainsForVar (τ : ℕ) (occPos : List ℕ) : List IOCChain :=
  let starts := 0 :: occPos
  let ends := occPos ++ [τ - 1]
  (starts.zip ends).zipIdx.map fun p ↦
    ⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩

/-- Equation lemma for `zChainsForVar`. -/
theorem zChainsForVar_eq (τ : ℕ) (occPos : List ℕ) :
    zChainsForVar τ occPos =
      ((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx.map fun p ↦
        ⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩ := by
  unfold zChainsForVar; rfl

/-- Copy gadgets `Z` across all variables `r = 0, ..., n - 1`. -/
def zChains (F : BalancedSATInstance) : List IOCChain :=
  (List.range F.numVars).flatMap fun r ↦ zChainsForVar (iocTau F) (varOccPositions F r)

/-- Equation lemma for `zChains`. -/
theorem zChains_eq (F : BalancedSATInstance) :
    zChains F =
      (List.range F.numVars).flatMap fun r ↦ zChainsForVar (iocTau F) (varOccPositions F r) := by
  unfold zChains; rfl

/-- Full Appendix A reduction from `BalancedSATInstance` to `IOCInstance` (`main.tex:791–877`). -/
def balancedSATToIOC (F : BalancedSATInstance) : IOCInstance :=
  ⟨bLChains F ++ bRChains F ++ bCChains F ++ xChains F ++ yChains F ++ zChains F,
    iocMachines F, iocTau F⟩

/-- Equation lemma for `balancedSATToIOC`. -/
theorem balancedSATToIOC_eq (F : BalancedSATInstance) :
    balancedSATToIOC F =
      ⟨bLChains F ++ bRChains F ++ bCChains F ++ xChains F ++ yChains F ++ zChains F,
        iocMachines F, iocTau F⟩ := by
  unfold balancedSATToIOC; rfl

/-! ### Tagged chain view for clean gadget reasoning -/

/-- Exact origin tag of each chain in `balancedSATToIOC F`. -/
inductive IOCLabel where
  /-- Left boundary filler `B^idx_L`. -/
  | bL (idx : ℕ)
  /-- Right boundary filler `B^idx_R`. -/
  | bR (idx : ℕ)
  /-- Clause-slot filler `B^{copyIdx}_{C_c}` at backbone slot `ac`. -/
  | bC (c ac copyIdx : ℕ)
  /-- Variable gadget `X_ℓ` for occurrence `(a_ℓ, v_ℓ, pol_ℓ, a_c)`. -/
  | varX (a v : ℕ) (pol : Bool) (ac : ℕ)
  /-- Clause gadget `Y_ℓ` for occurrence `(a_ℓ, v_ℓ, pol_ℓ, a_c)`. -/
  | clauseY (a v : ℕ) (pol : Bool) (ac : ℕ)
  /-- Copy gadget `Z^{segIdx + 1}_{x_r}` spanning backbone interval `(lo, hi)`. -/
  | copyZ (r lo hi segIdx : ℕ)
  deriving DecidableEq, Repr

/-- Tagged list of `(chain, label)` pairs whose first projection equals
`(balancedSATToIOC F).chains`. -/
def labeledChains (F : BalancedSATInstance) : List (IOCChain × IOCLabel) :=
  let bL := (List.range (iocMachines F - F.numVars / 2)).map fun i ↦
    (⟨1, 0, 0⟩, IOCLabel.bL i)
  let bR := (List.range (iocMachines F - F.numVars / 2)).map fun i ↦
    (⟨1, 2 * ((iocTau F - 1 : ℕ) : ℤ), 2 * ((iocTau F - 1 : ℕ) : ℤ)⟩, IOCLabel.bR i)
  let bC := (List.range F.clauses.length).flatMap fun c ↦
    let ac := clauseSlot F c
    let cnt := iocMachines F - F.numVars - (F.clauses.getD c []).length + 1
    (List.range cnt).map fun i ↦ (⟨1, 2 * (ac : ℤ), 2 * (ac : ℤ)⟩, IOCLabel.bC c ac i)
  let xL := (orderedOccs F).map fun occ ↦
    (⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩, IOCLabel.varX occ.1 occ.2.1 occ.2.2.1 occ.2.2.2)
  let yL := (orderedOccs F).map fun occ ↦
    (if occ.2.2.1 then
      ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩
     else
      ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩,
     IOCLabel.clauseY occ.1 occ.2.1 occ.2.2.1 occ.2.2.2)
  let zL := (List.range F.numVars).flatMap fun r ↦
    let occPos := varOccPositions F r
    ((0 :: occPos).zip (occPos ++ [iocTau F - 1])).zipIdx.map fun p ↦
      (⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩,
        IOCLabel.copyZ r p.1.1 p.1.2 p.2)
  bL ++ bR ++ bC ++ xL ++ yL ++ zL

/-- Equation lemma for `labeledChains`. -/
theorem labeledChains_eq (F : BalancedSATInstance) :
    labeledChains F =
      ((List.range (iocMachines F - F.numVars / 2)).map fun i ↦ (⟨1, 0, 0⟩, IOCLabel.bL i)) ++
      ((List.range (iocMachines F - F.numVars / 2)).map fun i ↦
        (⟨1, 2 * ((iocTau F - 1 : ℕ) : ℤ), 2 * ((iocTau F - 1 : ℕ) : ℤ)⟩, IOCLabel.bR i)) ++
      ((List.range F.clauses.length).flatMap fun c ↦
        let ac := clauseSlot F c
        let cnt := iocMachines F - F.numVars - (F.clauses.getD c []).length + 1
        (List.range cnt).map fun i ↦ (⟨1, 2 * (ac : ℤ), 2 * (ac : ℤ)⟩, IOCLabel.bC c ac i)) ++
      ((orderedOccs F).map fun occ ↦
        (⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩,
          IOCLabel.varX occ.1 occ.2.1 occ.2.2.1 occ.2.2.2)) ++
      ((orderedOccs F).map fun occ ↦
        (if occ.2.2.1 then ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩
         else ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩,
         IOCLabel.clauseY occ.1 occ.2.1 occ.2.2.1 occ.2.2.2)) ++
      ((List.range F.numVars).flatMap fun r ↦
        let occPos := varOccPositions F r
        ((0 :: occPos).zip (occPos ++ [iocTau F - 1])).zipIdx.map fun p ↦
          (⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩,
            IOCLabel.copyZ r p.1.1 p.1.2 p.2)) := by
  unfold labeledChains; rfl

/-- The first projection of `labeledChains F` is identically `(balancedSATToIOC F).chains`. -/
theorem map_fst_labeledChains (F : BalancedSATInstance) :
    (labeledChains F).map Prod.fst = (balancedSATToIOC F).chains := by
  simp only [labeledChains, balancedSATToIOC, bLChains, bRChains, bCChains, xChains, yChains,
    zChains, zChainsForVar, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]

/-- `labeledChains F` has the same length as `(balancedSATToIOC F).chains`. -/
theorem length_labeledChains (F : BalancedSATInstance) :
    (labeledChains F).length = (balancedSATToIOC F).chains.length := by
  rw [← map_fst_labeledChains, List.length_map]

/-! ### Structural properties of `clauseBase`, `clauseSlot`, `orderedOccs`, and `zChainsForVar` -/

/-- `clauseBase F 0 = 1`. -/
theorem clauseBase_zero (F : BalancedSATInstance) : clauseBase F 0 = 1 := by
  simp [clauseBase]

/-- Recurrence for `clauseBase`: advancing past clause `c` adds `F.clauses[c].length + 1`. -/
theorem clauseBase_succ (F : BalancedSATInstance) {c : ℕ} (hc : c < F.clauses.length) :
    clauseBase F (c + 1) = clauseBase F c + (F.clauses[c]).length + 1 := by
  rw [clauseBase_eq, clauseBase_eq, List.take_add_one, List.getElem?_eq_getElem hc]
  simp only [Option.toList_some, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]
  omega

/-- Monotonicity of `clauseBase`. -/
theorem clauseBase_mono (F : BalancedSATInstance) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ F.clauses.length) : clauseBase F a ≤ clauseBase F b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact (ih h (by omega)).trans (by rw [clauseBase_succ F (by omega)]; omega)
    · have ha : a = b + 1 := by omega
      subst ha; exact le_rfl

/-- `clauseBase F F.clauses.length = iocTau F - 1`. -/
theorem clauseBase_length (F : BalancedSATInstance) :
    clauseBase F F.clauses.length = iocTau F - 1 := by
  rw [clauseBase_eq, iocTau_eq, List.take_length]
  have hsum : ∀ (ls : List (Clause ℕ)),
      (ls.map fun cl ↦ cl.length + 1).sum = (ls.map List.length).sum + ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons cl rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hsum]
  omega

/-- Clause `c` has its clause slot strictly inside `[clauseBase F c, clauseBase F (c + 1))`. -/
theorem clauseSlot_bounds (F : BalancedSATInstance) {c : ℕ} (hc : c < F.clauses.length) :
    clauseBase F c ≤ clauseSlot F c ∧ clauseSlot F c < clauseBase F (c + 1) ∧
    1 ≤ clauseSlot F c ∧ clauseSlot F c < iocTau F - 1 := by
  have hle_end : clauseBase F (c + 1) ≤ iocTau F - 1 := by
    rw [← clauseBase_length F]; exact clauseBase_mono F hc le_rfl
  rw [clauseSlot_eq, clauseBase_succ F hc, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hc, Option.getD_some]
  rw [clauseBase_succ F hc] at hle_end
  have hflen : ((F.clauses[c]).filter fun l ↦ !l.2).length ≤ (F.clauses[c]).length :=
    List.length_filter_le _ _
  have hge1 : 1 ≤ clauseBase F c := by rw [clauseBase_eq]; omega
  omega

/-- Strictly increasing clause slots across distinct clauses. -/
theorem clauseSlot_strictMono (F : BalancedSATInstance) {c₁ c₂ : ℕ}
    (h12 : c₁ < c₂) (h2 : c₂ < F.clauses.length) :
    clauseSlot F c₁ < clauseSlot F c₂ := by
  have hb1 := (clauseSlot_bounds F (c := c₁) (by omega)).2.1
  have hmono := clauseBase_mono F (show c₁ + 1 ≤ c₂ by omega) (by omega)
  have hb2 := (clauseSlot_bounds F (c := c₂) h2).1
  omega

private lemma length_filter_neg_add_pos (cl : Clause ℕ) :
    (cl.filter fun l ↦ !l.2).length + (cl.filter fun l ↦ l.2).length = cl.length := by
  induction cl with
  | nil => simp
  | cons l rest ih =>
    cases hb : l.2 <;> simp [hb] <;> omega

/-- Membership characterization of `orderedOccs F`. -/
theorem mem_orderedOccs_iff {F : BalancedSATInstance} {occ : ℕ × ℕ × Bool × ℕ} :
    occ ∈ orderedOccs F ↔
      ∃ (c : ℕ) (hc : c < F.clauses.length),
        let cl := F.clauses[c]
        let b := clauseBase F c
        let negs := cl.filter fun l ↦ !l.2
        let poss := cl.filter fun l ↦ l.2
        let ac := b + negs.length
        (∃ (idx : ℕ) (hi : idx < negs.length),
            occ = (b + idx, (negs[idx]).1, false, ac)) ∨
        (∃ (idx : ℕ) (hi : idx < poss.length),
            occ = (ac + 1 + idx, (poss[idx]).1, true, ac)) := by
  rw [orderedOccs_eq, List.mem_flatMap]
  constructor
  · rintro ⟨c, hcR, hmem⟩
    have hc : c < F.clauses.length := List.mem_range.mp hcR
    have hget : F.clauses.getD c [] = F.clauses[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    rw [hget] at hmem
    refine ⟨c, hc, ?_⟩
    rcases List.mem_append.mp hmem with hneg | hpos
    · left
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hneg
      obtain ⟨idx, hi, hzi⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zipIdx] at hi
      rw [List.getElem_zipIdx] at hzi
      simp only [Nat.zero_add] at hzi
      refine ⟨idx, hi, ?_⟩
      rw [← hzi]
    · right
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpos
      obtain ⟨idx, hi, hzi⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zipIdx] at hi
      rw [List.getElem_zipIdx] at hzi
      simp only [Nat.zero_add] at hzi
      refine ⟨idx, hi, ?_⟩
      rw [← hzi]
  · rintro ⟨c, hc, hdisj⟩
    refine ⟨c, List.mem_range.mpr hc, ?_⟩
    have hget : F.clauses.getD c [] = F.clauses[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    rw [hget]
    rcases hdisj with ⟨idx, hi, rfl⟩ | ⟨idx, hi, rfl⟩
    · apply List.mem_append_left
      refine List.mem_map.mpr ⟨((F.clauses[c].filter fun l ↦ !l.2)[idx], idx), ?_, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨idx, by simp [hi], by simp [List.getElem_zipIdx]⟩
    · apply List.mem_append_right
      refine List.mem_map.mpr ⟨((F.clauses[c].filter fun l ↦ l.2)[idx], idx), ?_, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨idx, by simp [hi], by simp [List.getElem_zipIdx]⟩

/-- Basic bounds and slot orientation of every occurrence in `orderedOccs F`. -/
theorem orderedOccs_bounds {F : BalancedSATInstance} {occ : ℕ × ℕ × Bool × ℕ}
    (hocc : occ ∈ orderedOccs F) :
    1 ≤ occ.1 ∧ occ.1 < iocTau F - 1 ∧
    (occ.2.2.1 = false → occ.1 < occ.2.2.2) ∧
    (occ.2.2.1 = true → occ.2.2.2 < occ.1) ∧
    (∀ c < F.clauses.length, occ.1 ≠ clauseSlot F c) ∧
    ∃ (c : ℕ) (hc : c < F.clauses.length),
      occ.2.2.2 = clauseSlot F c ∧
      clauseBase F c ≤ occ.1 ∧ occ.1 < clauseBase F (c + 1) ∧
      (occ.2.1, occ.2.2.1) ∈ F.clauses[c] := by
  obtain ⟨c, hc, hdisj⟩ := mem_orderedOccs_iff.mp hocc
  dsimp only at hdisj
  have hslot_eq :
      clauseSlot F c = clauseBase F c + ((F.clauses[c]).filter fun l ↦ !l.2).length := by
    rw [clauseSlot_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  have hlen_sum := length_filter_neg_add_pos (F.clauses[c])
  have hcb_succ := clauseBase_succ F hc
  have hcb_ge1 : 1 ≤ clauseBase F c := by rw [clauseBase_eq]; omega
  have hcb_le_end : clauseBase F (c + 1) ≤ iocTau F - 1 := by
    rw [← clauseBase_length F]; exact clauseBase_mono F hc le_rfl
  have hne_all : ∀ a, clauseBase F c ≤ a → a < clauseBase F (c + 1) → a ≠ clauseSlot F c →
      ∀ c' < F.clauses.length, a ≠ clauseSlot F c' := by
    intro a ha1 ha2 hne c' hc'
    rcases lt_trichotomy c' c with hlt | rfl | hgt
    · have h1 := (clauseSlot_bounds F hc').2.1
      have h2 := clauseBase_mono F (show c' + 1 ≤ c by omega) (by omega)
      omega
    · exact hne
    · have h1 := (clauseSlot_bounds F hc').1
      have h2 := clauseBase_mono F (show c + 1 ≤ c' by omega) (by omega)
      omega
  rcases hdisj with ⟨idx, hi, rfl⟩ | ⟨idx, hi, rfl⟩
  · have hmemF := List.mem_filter.mp (List.getElem_mem hi)
    have hpol : ((F.clauses[c].filter fun l ↦ !l.2)[idx]).2 = false := by
      have := hmemF.2; simpa using this
    have hlit : (((F.clauses[c].filter fun l ↦ !l.2)[idx]).1, false) ∈ F.clauses[c] := by
      have heq : (((F.clauses[c].filter fun l ↦ !l.2)[idx]).1, false) =
          (F.clauses[c].filter fun l ↦ !l.2)[idx] := by
        ext <;> [rfl; exact hpol.symm]
      rw [heq]; exact hmemF.1
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun _ ↦ by dsimp only; omega,
      fun h ↦ by simp at h,
      hne_all _ (by omega) (by omega) (by omega),
      c, hc, hslot_eq.symm, by dsimp only; omega, by dsimp only; omega, hlit⟩
  · have hmemF := List.mem_filter.mp (List.getElem_mem hi)
    have hpol : ((F.clauses[c].filter fun l ↦ l.2)[idx]).2 = true := hmemF.2
    have hlit : (((F.clauses[c].filter fun l ↦ l.2)[idx]).1, true) ∈ F.clauses[c] := by
      have heq : (((F.clauses[c].filter fun l ↦ l.2)[idx]).1, true) =
          (F.clauses[c].filter fun l ↦ l.2)[idx] := by
        ext <;> [rfl; exact hpol.symm]
      rw [heq]; exact hmemF.1
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun h ↦ by simp at h,
      fun _ ↦ by dsimp only; omega,
      hne_all _ (by omega) (by omega) (by omega),
      c, hc, hslot_eq.symm, by dsimp only; omega, by dsimp only; omega, hlit⟩

/-- The backbone slot positions in `orderedOccs F` are strictly increasing. -/
theorem pairwise_lt_orderedOccs (F : BalancedSATInstance) :
    ((orderedOccs F).map Prod.fst).Pairwise (· < ·) := by
  rw [orderedOccs_eq, List.map_flatMap]
  have hblock : ∀ c < F.clauses.length,
      let cl := F.clauses.getD c []
      let b := clauseBase F c
      let negs := cl.filter fun l ↦ !l.2
      let poss := cl.filter fun l ↦ l.2
      let ac := b + negs.length
      (((negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
          (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac))).map
            Prod.fst).Pairwise (· < ·) ∧
      ∀ a ∈ ((negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
          (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac))).map Prod.fst,
        clauseBase F c ≤ a ∧ a < clauseBase F (c + 1) := by
    intro c hc
    have hget : F.clauses.getD c [] = F.clauses[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    dsimp only
    rw [hget]
    set negs := F.clauses[c].filter fun l ↦ !l.2
    set poss := F.clauses[c].filter fun l ↦ l.2
    set b := clauseBase F c
    set ac := b + negs.length
    have hlen := length_filter_neg_add_pos (F.clauses[c])
    have hsucc := clauseBase_succ F hc
    have hzip : ∀ (l : List (Literal ℕ)) (offset : ℕ),
        (l.zipIdx.map fun p ↦ offset + p.2) = (List.range l.length).map fun i ↦ offset + i := by
      intro l offset
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp [List.getElem_zipIdx]
    have hneg_eq : ((negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)).map Prod.fst) =
        (List.range negs.length).map fun i ↦ b + i := by
      rw [List.map_map]; exact hzip negs b
    have hpos_eq : ((poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac)).map Prod.fst) =
        (List.range poss.length).map fun i ↦ ac + 1 + i := by
      rw [List.map_map]; exact hzip poss (ac + 1)
    rw [List.map_append, hneg_eq, hpos_eq]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_lt_range.map _ (fun x y h ↦ by omega),
        List.pairwise_lt_range.map _ (fun x y h ↦ by omega), fun x hx y hy ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      have hilt := List.mem_range.mp hi
      omega
    · rcases List.mem_append.mp ha with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
        have hilt := List.mem_range.mp hi; dsimp only [b, ac, negs, poss] at *; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
        have hjlt := List.mem_range.mp hj; dsimp only [b, ac, negs, poss] at *; omega
  have haux : ∀ (cs : List ℕ), cs.Pairwise (· < ·) → (∀ c ∈ cs, c < F.clauses.length) →
      (cs.flatMap fun c ↦
        let cl := F.clauses.getD c []
        let b := clauseBase F c
        let negs := cl.filter fun l ↦ !l.2
        let poss := cl.filter fun l ↦ l.2
        let ac := b + negs.length
        ((negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
          (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac))).map
            Prod.fst).Pairwise (· < ·) := by
    intro cs hpw hlt
    induction cs with
    | nil => simp
    | cons c rest ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      have hc := hlt c List.mem_cons_self
      obtain ⟨hpw_c, hrel_c⟩ := List.pairwise_cons.mp hpw
      refine ⟨(hblock c hc).1, ih hrel_c (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)),
        fun x hx y hy ↦ ?_⟩
      obtain ⟨c', hc', hy'⟩ := List.mem_flatMap.mp hy
      have hc'_lt := hlt c' (List.mem_cons_of_mem _ hc')
      have hcc' : c < c' := hpw_c c' hc'
      have hx_b := ((hblock c hc).2 x hx).2
      have hy_b := ((hblock c' hc'_lt).2 y hy').1
      have hmono := clauseBase_mono F (show c + 1 ≤ c' by omega) (by omega)
      omega
  exact haux (List.range F.clauses.length) List.pairwise_lt_range (fun c hc ↦ List.mem_range.mp hc)

/-- `varOccPositions F r` is strictly increasing inside `(0, iocTau F - 1)`. -/
theorem varOccPositions_spec (F : BalancedSATInstance) (r : ℕ) :
    (varOccPositions F r).Pairwise (· < ·) ∧
    ∀ a ∈ varOccPositions F r, 1 ≤ a ∧ a < iocTau F - 1 := by
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [varOccPositions_eq]
    have hsub : ((orderedOccs F).filter fun occ ↦ decide (occ.2.1 = r)).Sublist (orderedOccs F) :=
      List.filter_sublist
    exact (pairwise_lt_orderedOccs F).sublist (hsub.map Prod.fst)
  · rw [varOccPositions_eq] at ha
    obtain ⟨occ, hocc, rfl⟩ := List.mem_map.mp ha
    have hb := orderedOccs_bounds (List.mem_filter.mp hocc).1
    exact ⟨hb.1, hb.2.1⟩

/-- Every inner backbone slot `1 ≤ a < iocTau F - 1` is either a clause slot `clauseSlot F c` or
the occurrence slot `occ.1` of an element `occ ∈ orderedOccs F`. -/
theorem backbone_partition (F : BalancedSATInstance) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a < iocTau F - 1) :
    (∃ c < F.clauses.length, a = clauseSlot F c) ∨
    (∃ occ ∈ orderedOccs F, occ.1 = a) := by
  have hex_c : ∃ c < F.clauses.length, clauseBase F c ≤ a ∧ a < clauseBase F (c + 1) := by
    have hrec : ∀ k ≤ F.clauses.length, a < clauseBase F k →
        ∃ c < k, clauseBase F c ≤ a ∧ a < clauseBase F (c + 1) := by
      intro k hk
      induction k with
      | zero => rw [clauseBase_zero]; omega
      | succ k ih =>
        intro halt
        by_cases h : a < clauseBase F k
        · obtain ⟨c, hc, h1, h2⟩ := ih (by omega) h
          exact ⟨c, by omega, h1, h2⟩
        · exact ⟨k, Nat.lt_succ_self k, by omega, halt⟩
    exact hrec F.clauses.length le_rfl (by rwa [clauseBase_length])
  obtain ⟨c, hc, hb1, hb2⟩ := hex_c
  have hslot_eq :
      clauseSlot F c = clauseBase F c + ((F.clauses[c]).filter fun l ↦ !l.2).length := by
    rw [clauseSlot_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  have hlen_sum := length_filter_neg_add_pos (F.clauses[c])
  have hsucc := clauseBase_succ F hc
  rcases lt_trichotomy a (clauseSlot F c) with hlt | heq | hgt
  · right
    set negs := (F.clauses[c]).filter fun l ↦ !l.2
    have hidx : a - clauseBase F c < negs.length := by omega
    refine ⟨(a, (negs[a - clauseBase F c]).1, false, clauseSlot F c), ?_, rfl⟩
    rw [mem_orderedOccs_iff]
    refine ⟨c, hc, Or.inl ⟨a - clauseBase F c, hidx, ?_⟩⟩
    ext <;> [omega; rfl; rfl; exact hslot_eq]
  · exact Or.inl ⟨c, hc, heq⟩
  · right
    set poss := (F.clauses[c]).filter fun l ↦ l.2
    have hidx : a - (clauseSlot F c + 1) < poss.length := by omega
    refine ⟨(a, (poss[a - (clauseSlot F c + 1)]).1, true, clauseSlot F c), ?_, rfl⟩
    rw [mem_orderedOccs_iff]
    refine ⟨c, hc, Or.inr ⟨a - (clauseSlot F c + 1), hidx, ?_⟩⟩
    ext <;> [omega; rfl; rfl; exact hslot_eq]

/-- Every literal `l` in clause `c` appears as an occurrence in `orderedOccs F` at clause slot
`clauseSlot F c`. -/
theorem exists_occ_of_mem_clause {F : BalancedSATInstance} {c : ℕ} (hc : c < F.clauses.length)
    {l : Literal ℕ} (hl : l ∈ F.clauses[c]) :
    ∃ occ ∈ orderedOccs F, occ.2.1 = l.1 ∧ occ.2.2.1 = l.2 ∧ occ.2.2.2 = clauseSlot F c := by
  have hslot_eq :
      clauseSlot F c = clauseBase F c + ((F.clauses[c]).filter fun x ↦ !x.2).length := by
    rw [clauseSlot_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  cases hpol : l.2
  · have hmem : l ∈ (F.clauses[c]).filter fun x ↦ !x.2 :=
      List.mem_filter.mpr ⟨hl, by simp [hpol]⟩
    obtain ⟨idx, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨(clauseBase F c + idx, l.1, false, clauseSlot F c), ?_, rfl, rfl, rfl⟩
    rw [mem_orderedOccs_iff]
    refine ⟨c, hc, Or.inl ⟨idx, hi, ?_⟩⟩
    rw [heq, hslot_eq]
  · have hmem : l ∈ (F.clauses[c]).filter fun x ↦ x.2 :=
      List.mem_filter.mpr ⟨hl, hpol⟩
    obtain ⟨idx, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨(clauseSlot F c + 1 + idx, l.1, true, clauseSlot F c), ?_, rfl, rfl, rfl⟩
    rw [mem_orderedOccs_iff]
    refine ⟨c, hc, Or.inr ⟨idx, hi, ?_⟩⟩
    rw [heq, hslot_eq]

/-- Properties of the zipped segments `((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx` for any
strictly increasing list `occPos` inside `(0, τ - 1)`. -/
theorem zZip_spec {τ : ℕ} (hτ : 2 ≤ τ) {occPos : List ℕ}
    (hpw : occPos.Pairwise (· < ·)) (hbounds : ∀ a ∈ occPos, 1 ≤ a ∧ a < τ - 1) :
    let segs := ((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx
    segs.length = occPos.length + 1 ∧
    (∀ (k : ℕ) (hk : k < occPos.length + 1),
      let p := segs[k]'(by simp [segs, List.length_zip]; omega)
      p.2 = k ∧ p.1.1 < p.1.2 ∧ p.1.2 ≤ τ - 1 ∧
      (k = 0 → p.1.1 = 0) ∧
      ((hk0 : 0 < k) → p.1.1 = occPos[k - 1]'(by omega)) ∧
      ((hkL : k < occPos.length) → p.1.2 = occPos[k]'hkL) ∧
      (k = occPos.length → p.1.2 = τ - 1)) := by
  have hlen : ((0 :: occPos).zip (occPos ++ [τ - 1])).length = occPos.length + 1 := by
    simp [List.length_zip]
  refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
  have hzi : (((0 :: occPos).zip (occPos ++ [τ - 1])).zipIdx)[k]'(by simp [hlen]; omega) =
      (((0 :: occPos).zip (occPos ++ [τ - 1]))[k]'(by omega), k) := by
    simp [List.getElem_zipIdx]
  dsimp only
  rw [hzi]
  have hz : ((0 :: occPos).zip (occPos ++ [τ - 1]))[k]'(by omega) =
      ((0 :: occPos)[k]'(by simp; omega), (occPos ++ [τ - 1])[k]'(by simp; omega)) := by
    simp [List.getElem_zip]
  rw [hz]
  dsimp only
  have hlo0 : k = 0 → (0 :: occPos)[k]'(by simp; omega) = 0 := by
    intro h0; subst h0; rfl
  have hloPos : ∀ hpos : 0 < k, (0 :: occPos)[k]'(by simp; omega) = occPos[k - 1]'(by omega) := by
    intro hpos
    cases k with
    | zero => omega
    | succ k' => rfl
  have hhiLt : ∀ hlt : k < occPos.length,
      (occPos ++ [τ - 1])[k]'(by simp; omega) = occPos[k]'hlt := fun hlt ↦
    List.getElem_append_left hlt
  have hhiEnd : k = occPos.length → (occPos ++ [τ - 1])[k]'(by simp; omega) = τ - 1 := by
    intro heq; subst heq; simp
  have hlt_lo_hi : (0 :: occPos)[k]'(by simp; omega) < (occPos ++ [τ - 1])[k]'(by simp; omega) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [List.getElem_cons_zero]
      by_cases hne : 0 < occPos.length
      · rw [List.getElem_append_left hne]
        have := (hbounds _ (List.getElem_mem hne)).1; omega
      · have h0 : occPos.length = 0 := by omega
        have heq0 : occPos = [] := List.eq_nil_of_length_eq_zero h0
        subst heq0; simp; omega
    · rw [hloPos (by omega)]
      by_cases hlt : k < occPos.length
      · rw [hhiLt hlt]
        exact List.pairwise_iff_getElem.mp hpw (k - 1) k (by omega) hlt (by omega)
      · rw [hhiEnd (by omega)]
        exact (hbounds _ (List.getElem_mem (show k - 1 < occPos.length by omega))).2
  have hhi_le : (occPos ++ [τ - 1])[k]'(by simp; omega) ≤ τ - 1 := by
    by_cases hlt : k < occPos.length
    · rw [hhiLt hlt]
      exact (hbounds _ (List.getElem_mem hlt)).2.le
    · rw [hhiEnd (by omega)]
  exact ⟨rfl, hlt_lo_hi, hhi_le, hlo0, hloPos, hhiLt, hhiEnd⟩

/-- Every chain in `balancedSATToIOC F` has nonempty interval (`left ≤ right`) and positive
length. -/
theorem balancedSATToIOC_chains_valid (F : BalancedSATInstance) :
    ∀ c ∈ (balancedSATToIOC F).chains, 1 ≤ c.length ∧ c.left ≤ c.right := by
  intro c hc
  rw [← map_fst_labeledChains] at hc
  obtain ⟨⟨c', lbl⟩, hmem, rfl⟩ := List.mem_map.mp hc
  have hτ2 : 2 ≤ iocTau F := by rw [iocTau_eq]; omega
  unfold labeledChains at hmem
  dsimp only at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨_, _, heq⟩ := List.mem_map.mp hL
    cases heq; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨_, _, heq⟩ := List.mem_map.mp hR
    cases heq; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hC
    obtain ⟨_, _, heq⟩ := List.mem_map.mp h1
    cases heq; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨occ, _, heq⟩ := List.mem_map.mp hX
    cases heq; dsimp only; exact ⟨le_rfl, by omega⟩
  · obtain ⟨occ, hocc, heq⟩ := List.mem_map.mp hY
    cases heq; dsimp only
    have hb := orderedOccs_bounds hocc
    split_ifs with hp
    · have hlt := hb.2.2.2.1 hp; dsimp only; exact ⟨by omega, by omega⟩
    · have hlt := hb.2.2.1 (Bool.eq_false_iff.mpr hp); dsimp only; exact ⟨by omega, by omega⟩
  · obtain ⟨r, _, h1⟩ := List.mem_flatMap.mp hZ
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h1
    cases heq; dsimp only
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hsp := zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2
    have hkl : k < (varOccPositions F r).length + 1 := by simpa [hsp.1] using hk
    have hspk := hsp.2 k hkl
    rw [hpk] at hspk
    refine ⟨by omega, ?_⟩
    split_ifs <;> omega

/-! ### Lemma 9 (Critical path) & Lemma 10 (Choice precedence constraints) -/

/-- Monotone backbone point `phi F σ a : ℤ` associated with backbone slot `a < iocTau F` under
truth assignment `σ`: `2 * a` at boundary/clause slots or `true` variable occurrences, and
`2 * a + 1` at `false` variable occurrences. -/
def slotPhi (F : BalancedSATInstance) (σ : ℕ → Bool) (a : ℕ) : ℤ :=
  match (orderedOccs F).find? fun occ ↦ occ.1 == a with
  | some occ => if σ occ.2.1 then 2 * (a : ℤ) else 2 * (a : ℤ) + 1
  | none => 2 * (a : ℤ)

/-- `slotPhi F σ a` always lies in `{2 * a, 2 * a + 1}` and is strictly monotone in `a`. -/
theorem slotPhi_bounds_and_strictMono (F : BalancedSATInstance) (σ : ℕ → Bool) :
    (∀ a : ℕ, 2 * (a : ℤ) ≤ slotPhi F σ a ∧ slotPhi F σ a ≤ 2 * (a : ℤ) + 1) ∧
    StrictMono (slotPhi F σ) := by
  have hb : ∀ a : ℕ, 2 * (a : ℤ) ≤ slotPhi F σ a ∧ slotPhi F σ a ≤ 2 * (a : ℤ) + 1 := by
    intro a
    unfold slotPhi
    cases h : (orderedOccs F).find? fun occ ↦ occ.1 == a with
    | none => simp
    | some occ => dsimp only; split_ifs <;> omega
  refine ⟨hb, fun a b hab ↦ ?_⟩
  have h1 := (hb a).2
  have h2 := (hb b).1
  omega

/-- Value of `slotPhi F σ` at a non-occurrence slot (such as `0`, `clauseSlot F c`,
`iocTau F - 1`). -/
theorem slotPhi_of_not_occ (F : BalancedSATInstance) (σ : ℕ → Bool) {a : ℕ}
    (hnot : ∀ occ ∈ orderedOccs F, occ.1 ≠ a) :
    slotPhi F σ a = 2 * (a : ℤ) := by
  unfold slotPhi
  cases h : (orderedOccs F).find? fun occ ↦ occ.1 == a with
  | none => rfl
  | some occ =>
    have hmem := List.mem_of_find?_eq_some h
    have hbeq : (occ.1 == a) = true :=
      List.find?_some (p := fun (x : ℕ × ℕ × Bool × ℕ) ↦ x.1 == a) h
    exact absurd (beq_iff_eq.mp hbeq) (hnot occ hmem)

/-- Value of `slotPhi F σ` at a literal occurrence slot `occ.1`. -/
theorem slotPhi_of_occ (F : BalancedSATInstance) (σ : ℕ → Bool) {occ : ℕ × ℕ × Bool × ℕ}
    (hocc : occ ∈ orderedOccs F) :
    slotPhi F σ occ.1 = if σ occ.2.1 then 2 * (occ.1 : ℤ) else 2 * (occ.1 : ℤ) + 1 := by
  unfold slotPhi
  have hnd : ((orderedOccs F).map Prod.fst).Nodup :=
    (pairwise_lt_orderedOccs F).nodup
  cases h : (orderedOccs F).find? fun x ↦ x.1 == occ.1 with
  | none =>
    have hbad := List.find?_eq_none.mp h occ hocc
    simp at hbad
  | some occ' =>
    have hmem' := List.mem_of_find?_eq_some h
    have hbeq : (occ'.1 == occ.1) = true :=
      List.find?_some (p := fun (x : ℕ × ℕ × Bool × ℕ) ↦ x.1 == occ.1) h
    have heq1 : occ'.1 = occ.1 := beq_iff_eq.mp hbeq
    obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hocc
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmem'
    have hij : i = j := by
      have hfin : (⟨i, by simpa using hi⟩ : Fin ((orderedOccs F).map Prod.fst).length) =
          ⟨j, by simpa using hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnd (by simp [hiEq, hjEq, heq1])
      exact congrArg Fin.val hfin
    have hocceq : occ' = occ := by
      subst hij
      exact hjEq.symm.trans hiEq
    rw [hocceq]

/-- Every `bL`, `bR`, `bC`, or `varX` chain in `labeledChains F` has length `1`. -/
theorem length_eq_one_of_mem_labeledChains {F : BalancedSATInstance}
    {ch : IOCChain} {lbl : IOCLabel} (hmem : (ch, lbl) ∈ labeledChains F)
    (hunit : (∃ i, lbl = IOCLabel.bL i) ∨ (∃ i, lbl = IOCLabel.bR i) ∨
      (∃ c ac i, lbl = IOCLabel.bC c ac i) ∨ (∃ a v pol ac, lbl = IOCLabel.varX a v pol ac)) :
    ch.length = 1 := by
  unfold labeledChains at hmem; dsimp only at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨_, _, heq⟩ := List.mem_map.mp hL; cases heq; rfl
  · obtain ⟨_, _, heq⟩ := List.mem_map.mp hR; cases heq; rfl
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hC
    obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq; rfl
  · obtain ⟨_, _, heq⟩ := List.mem_map.mp hX; cases heq; rfl
  · obtain ⟨_, _, heq⟩ := List.mem_map.mp hY; cases heq
    rcases hunit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hZ
    obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
    rcases hunit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

private def critRank (F : BalancedSATInstance) (job : IOCJob (balancedSATToIOC F)) : ℕ :=
  let idx := job.1.val
  let hidx : idx < (labeledChains F).length := by rw [length_labeledChains]; exact job.1.isLt
  match ((labeledChains F)[idx]'hidx).2 with
  | IOCLabel.bL _ => 0
  | IOCLabel.bR _ => iocTau F - 1
  | IOCLabel.bC _ ac _ => ac
  | IOCLabel.varX a _ _ _ => a
  | IOCLabel.clauseY a _ pol ac => if pol then ac + job.2.val else a + job.2.val
  | IOCLabel.copyZ _ lo _ _ => lo + job.2.val

private theorem critRank_spec (F : BalancedSATInstance) :
    ∀ job : IOCJob (balancedSATToIOC F),
      critRank F job < iocTau F ∧
      ((balancedSATToIOC F).chains[job.1]).left ≤ slotPhi F (fun _ ↦ false) (critRank F job) ∧
      slotPhi F (fun _ ↦ false) (critRank F job) ≤ ((balancedSATToIOC F).chains[job.1]).right := by
  set inst := balancedSATToIOC F
  set τ := iocTau F
  set σ₀ : ℕ → Bool := fun _ ↦ false
  intro job
  have hτ2 : 2 ≤ τ := by dsimp only [τ]; rw [iocTau_eq]; omega
  set idx := job.1.val
  have hidx : idx < (labeledChains F).length := by rw [length_labeledChains]; exact job.1.isLt
  have hmem : (labeledChains F)[idx]'hidx ∈ labeledChains F := List.getElem_mem hidx
  have hfst : ((labeledChains F)[idx]'hidx).1 = inst.chains[job.1] := by
    have := congrArg (fun l ↦ l[idx]?) (map_fst_labeledChains F)
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx,
      List.getElem?_eq_getElem job.1.isLt] at this
    simpa using this
  have hphiB := (slotPhi_bounds_and_strictMono F σ₀).1
  unfold labeledChains at hmem; dsimp only at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((((hL | hR) | hC) | hX) | hY) | hZ
  · obtain ⟨i, _, heq⟩ := List.mem_map.mp hL
    have hch : inst.chains[job.1] = ⟨1, 0, 0⟩ := hfst.symm.trans (congrArg Prod.fst heq.symm)
    have hlbl : ((labeledChains F)[idx]'hidx).2 = IOCLabel.bL i := congrArg Prod.snd heq.symm
    have hr : critRank F job = 0 := by dsimp only [critRank]; rw [hlbl]
    have hphi0 : slotPhi F σ₀ 0 = 0 := by
      rw [slotPhi_of_not_occ F σ₀ fun occ hocc ↦ by have := (orderedOccs_bounds hocc).1; omega]
      norm_num
    rw [hch, hr, hphi0]; exact ⟨by omega, le_rfl, le_rfl⟩
  · obtain ⟨i, _, heq⟩ := List.mem_map.mp hR
    have hch : inst.chains[job.1] = ⟨1, 2 * ((τ - 1 : ℕ) : ℤ), 2 * ((τ - 1 : ℕ) : ℤ)⟩ :=
      hfst.symm.trans (congrArg Prod.fst heq.symm)
    have hlbl : ((labeledChains F)[idx]'hidx).2 = IOCLabel.bR i := congrArg Prod.snd heq.symm
    have hr : critRank F job = τ - 1 := by dsimp only [critRank]; rw [hlbl]
    have hphiR : slotPhi F σ₀ (τ - 1) = 2 * ((τ - 1 : ℕ) : ℤ) :=
      slotPhi_of_not_occ F σ₀ fun occ hocc ↦ by have := (orderedOccs_bounds hocc).2.1; omega
    rw [hch, hr, hphiR]; exact ⟨by omega, le_rfl, le_rfl⟩
  · obtain ⟨c, hcR, h1⟩ := List.mem_flatMap.mp hC
    obtain ⟨i, _, heq⟩ := List.mem_map.mp h1
    have hc : c < F.clauses.length := List.mem_range.mp hcR
    have hch : inst.chains[job.1] = ⟨1, 2 * (clauseSlot F c : ℤ), 2 * (clauseSlot F c : ℤ)⟩ :=
      hfst.symm.trans (congrArg Prod.fst heq.symm)
    have hlbl : ((labeledChains F)[idx]'hidx).2 = IOCLabel.bC c (clauseSlot F c) i :=
      congrArg Prod.snd heq.symm
    have hr : critRank F job = clauseSlot F c := by dsimp only [critRank]; rw [hlbl]
    have hphiC : slotPhi F σ₀ (clauseSlot F c) = 2 * (clauseSlot F c : ℤ) :=
      slotPhi_of_not_occ F σ₀ fun occ hocc ↦ (orderedOccs_bounds hocc).2.2.2.2.1 c hc
    have hcb := clauseSlot_bounds F hc
    rw [hch, hr, hphiC]; exact ⟨by omega, le_rfl, le_rfl⟩
  · obtain ⟨occ, hocc, heq⟩ := List.mem_map.mp hX
    have hch : inst.chains[job.1] = ⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩ :=
      hfst.symm.trans (congrArg Prod.fst heq.symm)
    have hlbl : ((labeledChains F)[idx]'hidx).2 =
        IOCLabel.varX occ.1 occ.2.1 occ.2.2.1 occ.2.2.2 := congrArg Prod.snd heq.symm
    have hr : critRank F job = occ.1 := by dsimp only [critRank]; rw [hlbl]
    have hb := orderedOccs_bounds hocc
    have hp := hphiB occ.1
    rw [hch, hr]; exact ⟨by omega, hp.1, hp.2⟩
  · obtain ⟨occ, hocc, heq⟩ := List.mem_map.mp hY
    have hb := orderedOccs_bounds hocc
    obtain ⟨c, hc, hac, _, _, _⟩ := hb.2.2.2.2.2
    have hcb := clauseSlot_bounds F hc
    have hch : inst.chains[job.1] =
        if occ.2.2.1 then ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩
        else ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩ :=
      hfst.symm.trans (congrArg Prod.fst heq.symm)
    have hlen_eq : (inst.chains[job.1]).length =
        (if occ.2.2.1 then occ.1 - occ.2.2.2 else occ.2.2.2 - occ.1) := by
      have := congrArg IOCChain.length hch
      cases hpol : occ.2.2.1 <;> simp only [hpol, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
        exact this
    have hjobLt' : job.2.val < if occ.2.2.1 then occ.1 - occ.2.2.2 else occ.2.2.2 - occ.1 := by
      rw [← hlen_eq]; exact job.2.isLt
    have hlbl : ((labeledChains F)[idx]'hidx).2 =
        IOCLabel.clauseY occ.1 occ.2.1 occ.2.2.1 occ.2.2.2 := congrArg Prod.snd heq.symm
    have hr : critRank F job = if occ.2.2.1 then occ.2.2.2 + job.2.val else occ.1 + job.2.val := by
      dsimp only [critRank]; rw [hlbl]
    cases hpol : occ.2.2.1
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hch hr hjobLt'
      have hlt : occ.1 < occ.2.2.2 := hb.2.2.1 hpol
      rw [hch, hr]; dsimp only
      refine ⟨by omega, ?_, ?_⟩
      · by_cases hu0 : job.2.val = 0
        · rw [hu0, add_zero, slotPhi_of_occ F σ₀ hocc]; simp [σ₀]
        · have := (hphiB (occ.1 + job.2.val)).1; omega
      · have := (hphiB (occ.1 + job.2.val)).2; omega
    · simp only [hpol, ↓reduceIte] at hch hr hjobLt'
      have hlt : occ.2.2.2 < occ.1 := hb.2.2.2.1 hpol
      rw [hch, hr]; dsimp only
      refine ⟨by omega, ?_, ?_⟩
      · have := (hphiB (occ.2.2.2 + job.2.val)).1; omega
      · have := (hphiB (occ.2.2.2 + job.2.val)).2; omega
  · obtain ⟨r, _, h1⟩ := List.mem_flatMap.mp hZ
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h1
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hsp := zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2
    have hkl : k < (varOccPositions F r).length + 1 := by simpa [hsp.1] using hk
    have hspk := hsp.2 k hkl
    rw [hpk] at hspk
    have hch : inst.chains[job.1] =
        ⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩ :=
      hfst.symm.trans (congrArg Prod.fst heq.symm)
    have hlen_eq : (inst.chains[job.1]).length = p.1.2 - p.1.1 := congrArg IOCChain.length hch
    have hjobLt' : job.2.val < p.1.2 - p.1.1 := by rw [← hlen_eq]; exact job.2.isLt
    have hlbl : ((labeledChains F)[idx]'hidx).2 = IOCLabel.copyZ r p.1.1 p.1.2 p.2 :=
      congrArg Prod.snd heq.symm
    have hr : critRank F job = p.1.1 + job.2.val := by dsimp only [critRank]; rw [hlbl]
    rw [hch, hr]; dsimp only
    refine ⟨by omega, ?_, ?_⟩
    · split_ifs with hp0
      · have := (hphiB (p.1.1 + job.2.val)).1; omega
      · by_cases hu0 : job.2.val = 0
        · have hp_pos : 0 < k := by omega
          have hlo_eq := hspk.2.2.2.2.1 hp_pos
          have hmem_pos : p.1.1 ∈ varOccPositions F r := hlo_eq ▸ List.getElem_mem _
          rw [varOccPositions_eq] at hmem_pos
          obtain ⟨occ, hoccF, hocc1⟩ := List.mem_map.mp hmem_pos
          have hocc := (List.mem_filter.mp hoccF).1
          rw [hu0, add_zero, ← hocc1, slotPhi_of_occ F σ₀ hocc]
          simp [σ₀]
        · have := (hphiB (p.1.1 + job.2.val)).1; omega
    · have := (hphiB (p.1.1 + job.2.val)).2; omega

private theorem critRank_lt_of_prec (F : BalancedSATInstance)
    {a b : IOCJob (balancedSATToIOC F)} (hab : iocPrec (balancedSATToIOC F) a b) :
    critRank F a < critRank F b := by
  rcases a with ⟨ia, ua⟩
  rcases b with ⟨ib, ub⟩
  rcases (iocPrec_iff (balancedSATToIOC F) ⟨ia, ua⟩ ⟨ib, ub⟩).mp hab with ⟨h1, h2⟩ | hright
  · dsimp only at h1 h2
    subst h1
    set idx := ia.val
    have hidx : idx < (labeledChains F).length := by rw [length_labeledChains]; exact ia.isLt
    have hmem : (labeledChains F)[idx]'hidx ∈ labeledChains F := List.getElem_mem hidx
    have hfst : ((labeledChains F)[idx]'hidx).1 = (balancedSATToIOC F).chains[ia] := by
      have := congrArg (fun l ↦ l[idx]?) (map_fst_labeledChains F)
      rw [List.getElem?_map, List.getElem?_eq_getElem hidx,
        List.getElem?_eq_getElem ia.isLt] at this
      simpa using this
    dsimp only [critRank]
    cases hl : ((labeledChains F)[idx]'hidx).2 with
    | bL i =>
      have hlen1 := length_eq_one_of_mem_labeledChains (ch := (balancedSATToIOC F).chains[ia])
        (lbl := .bL i) (by rw [← hfst, ← hl]; exact hmem) (Or.inl ⟨i, rfl⟩)
      have := ub.isLt; omega
    | bR i =>
      have hlen1 := length_eq_one_of_mem_labeledChains (ch := (balancedSATToIOC F).chains[ia])
        (lbl := .bR i) (by rw [← hfst, ← hl]; exact hmem) (Or.inr (Or.inl ⟨i, rfl⟩))
      have := ub.isLt; omega
    | bC c ac i =>
      have hlen1 := length_eq_one_of_mem_labeledChains (ch := (balancedSATToIOC F).chains[ia])
        (lbl := .bC c ac i) (by rw [← hfst, ← hl]; exact hmem)
        (Or.inr (Or.inr (Or.inl ⟨c, ac, i, rfl⟩)))
      have := ub.isLt; omega
    | varX a v pol ac =>
      have hlen1 := length_eq_one_of_mem_labeledChains (ch := (balancedSATToIOC F).chains[ia])
        (lbl := .varX a v pol ac) (by rw [← hfst, ← hl]; exact hmem)
        (Or.inr (Or.inr (Or.inr ⟨a, v, pol, ac, rfl⟩)))
      have := ub.isLt; omega
    | clauseY _ _ pol _ => cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    | copyZ _ _ _ _ => dsimp only; omega
  · have ha := (critRank_spec F ⟨ia, ua⟩).2.2
    have hb := (critRank_spec F ⟨ib, ub⟩).2.1
    have hphiLt : slotPhi F (fun _ ↦ false) (critRank F ⟨ia, ua⟩) <
        slotPhi F (fun _ ↦ false) (critRank F ⟨ib, ub⟩) := by omega
    exact (slotPhi_bounds_and_strictMono F (fun _ ↦ false)).2.lt_iff_lt.mp hphiLt

/-- **Lemma 9 (`lem:NP_critical_path`, `main.tex:881–899`)**: The constructed IOC instance
`balancedSATToIOC F` has exact critical-path length `τ = k + 2 + ∑ n_i`:
1. There exists a precedence chain of length `iocTau F` in `balancedSATToIOC F`.
2. Every precedence chain in `balancedSATToIOC F` has length at most `iocTau F`. -/
theorem ioc_critical_path (F : BalancedSATInstance) :
    (∃ L : List (IOCJob (balancedSATToIOC F)),
      L.IsChain (iocPrec (balancedSATToIOC F)) ∧ L.length = iocTau F) ∧
    (∀ L : List (IOCJob (balancedSATToIOC F)),
      L.IsChain (iocPrec (balancedSATToIOC F)) → L.length ≤ iocTau F) := by
  set inst := balancedSATToIOC F
  set τ := iocTau F
  have hτ2 : 2 ≤ τ := by dsimp only [τ]; rw [iocTau_eq]; omega
  -- Part 1: Explicit critical chain of length `τ` using `B_L`, backbone slots `1..τ-2`, and `B_R`.
  have hex_slot : ∀ a < τ, ∃ i : Fin inst.chains.length,
      (inst.chains[i]).length = 1 ∧
      (inst.chains[i]).left = 2 * (a : ℤ) ∧
      (inst.chains[i]).right ≤ 2 * (a : ℤ) + 1 := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      have hcnt : 0 < iocMachines F - F.numVars / 2 := by rw [iocMachines_eq]; omega
      have hmem : (⟨1, 0, 0⟩, IOCLabel.bL 0) ∈ labeledChains F := by
        unfold labeledChains; dsimp only
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ ?_))))
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr hcnt, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      have hidx' : idx < inst.chains.length := by rwa [← length_labeledChains]
      have hch : inst.chains[idx]'hidx' = ⟨1, 0, 0⟩ := by
        have := congrArg (fun l ↦ l[idx]?) (map_fst_labeledChains F)
        rw [List.getElem?_map, List.getElem?_eq_getElem hidx,
          List.getElem?_eq_getElem hidx'] at this
        simpa [hget] using this.symm
      exact ⟨⟨idx, hidx'⟩, by simp [hch], by simp [hch], by simp [hch]⟩
    · by_cases haR : a = τ - 1
      · subst haR
        have hcnt : 0 < iocMachines F - F.numVars / 2 := by rw [iocMachines_eq]; omega
        have hmem : (⟨1, 2 * ((τ - 1 : ℕ) : ℤ), 2 * ((τ - 1 : ℕ) : ℤ)⟩, IOCLabel.bR 0) ∈
            labeledChains F := by
          unfold labeledChains; dsimp only
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ ?_))))
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr hcnt, rfl⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        have hidx' : idx < inst.chains.length := by rwa [← length_labeledChains]
        have hch : inst.chains[idx]'hidx' =
            ⟨1, 2 * ((τ - 1 : ℕ) : ℤ), 2 * ((τ - 1 : ℕ) : ℤ)⟩ := by
          have := congrArg (fun l ↦ l[idx]?) (map_fst_labeledChains F)
          rw [List.getElem?_map, List.getElem?_eq_getElem hidx,
            List.getElem?_eq_getElem hidx'] at this
          simpa [hget] using this.symm
        exact ⟨⟨idx, hidx'⟩, by simp [hch], by simp [hch], by simp [hch]⟩
      · have haLt : a < iocTau F - 1 := by dsimp only [τ] at ha haR; omega
        rcases backbone_partition F (by omega) haLt with ⟨c, hc, rfl⟩ | ⟨occ, hocc, rfl⟩
        · have hmem : (⟨1, 2 * (clauseSlot F c : ℤ), 2 * (clauseSlot F c : ℤ)⟩,
              IOCLabel.bC c (clauseSlot F c) 0) ∈ labeledChains F := by
            unfold labeledChains; dsimp only
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ ?_)))
            refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
            exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
          have hidx' : idx < inst.chains.length := by rwa [← length_labeledChains]
          have hch : inst.chains[idx]'hidx' =
              ⟨1, 2 * (clauseSlot F c : ℤ), 2 * (clauseSlot F c : ℤ)⟩ := by
            have := congrArg (fun l ↦ l[idx]?) (map_fst_labeledChains F)
            rw [List.getElem?_map, List.getElem?_eq_getElem hidx,
              List.getElem?_eq_getElem hidx'] at this
            simpa [hget] using this.symm
          exact ⟨⟨idx, hidx'⟩, by simp [hch], by simp [hch], by simp [hch]⟩
        · have hmem : (⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩,
              IOCLabel.varX occ.1 occ.2.1 occ.2.2.1 occ.2.2.2) ∈ labeledChains F := by
            unfold labeledChains; dsimp only
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
            exact List.mem_map.mpr ⟨occ, hocc, rfl⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
          have hidx' : idx < inst.chains.length := by rwa [← length_labeledChains]
          have hch : inst.chains[idx]'hidx' = ⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩ := by
            have := congrArg (fun l ↦ l[idx]?) (map_fst_labeledChains F)
            rw [List.getElem?_map, List.getElem?_eq_getElem hidx,
              List.getElem?_eq_getElem hidx'] at this
            simpa [hget] using this.symm
          exact ⟨⟨idx, hidx'⟩, by simp [hch], by simp [hch], by simp [hch]⟩
  choose chIdx hchLen hchL hchR using hex_slot
  let critJob : Fin τ → IOCJob inst := fun a ↦ ⟨chIdx a.val a.isLt, ⟨0, by rw [hchLen]; omega⟩⟩
  have hcritChain : ((List.finRange τ).map critJob).IsChain (iocPrec inst) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [iocPrec_iff]
    right
    have h1 := hchR i (by omega)
    have h2 := hchL (i + 1) (by omega)
    dsimp only [critJob]
    push_cast at h2
    omega
  refine ⟨⟨(List.finRange τ).map critJob, hcritChain, by simp⟩, fun L hL ↦ ?_⟩
  have hchain_rk : (L.map (critRank F)).IsChain (· < ·) := by
    rw [List.isChain_iff_getElem] at hL ⊢
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact critRank_lt_of_prec F (hL i hi)
  have hpw : (L.map (critRank F)).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hchain_rk
  have hnd : (L.map (critRank F)).Nodup := hpw.nodup
  have hsub : (L.map (critRank F)).toFinset ⊆ Finset.range τ := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr (critRank_spec F j).1
  calc L.length = (L.map (critRank F)).length := (List.length_map ..).symm
    _ = (L.map (critRank F)).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range τ).card := Finset.card_le_card hsub
    _ = τ := Finset.card_range τ

/-- **Lemma 10 (`lem:NP_choice_precedence_constraints`, `main.tex:903–923`)**: For every literal
occurrence `occ = (a_ℓ, r, pol, a_c) ∈ orderedOccs F` with `r < F.numVars`, there exist the
variable gadget `X_ℓ`, clause gadget `Y_ℓ`, and adjacent copy gadgets `Z^j_{x_r}` (ending at
`2 a_ℓ`) and `Z^{j+1}_{x_r}` (starting at `2 a_ℓ + 1`) in `(balancedSATToIOC F).chains` such that:
* If `pol = false` (negated), `Z^j_{x_r} ≺ Y_ℓ` and `X_ℓ` overlaps both `Z^j_{x_r}` and `Y_ℓ`.
* If `pol = true` (positive), `Y_ℓ ≺ Z^{j+1}_{x_r}` and `X_ℓ` overlaps both `Y_ℓ` and
  `Z^{j+1}_{x_r}`. -/
theorem ioc_choice_precedence_constraints {F : BalancedSATInstance}
    {occ : ℕ × ℕ × Bool × ℕ} (hocc : occ ∈ orderedOccs F) (hr : occ.2.1 < F.numVars) :
    ∃ (cX cY cZprev cZnext : IOCChain),
      cX ∈ xChains F ∧ cY ∈ yChains F ∧ cZprev ∈ zChains F ∧ cZnext ∈ zChains F ∧
      cX = ⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩ ∧
      cZprev.right = 2 * (occ.1 : ℤ) ∧
      cZnext.left = 2 * (occ.1 : ℤ) + 1 ∧
      (occ.2.2.1 = false →
        cZprev.right < cY.left ∧
        (cX.left ≤ cZprev.right ∧ cZprev.left ≤ cX.right) ∧
        (cX.left ≤ cY.right ∧ cY.left ≤ cX.right)) ∧
      (occ.2.2.1 = true →
        cY.right < cZnext.left ∧
        (cX.left ≤ cY.right ∧ cY.left ≤ cX.right) ∧
        (cX.left ≤ cZnext.right ∧ cZnext.left ≤ cX.right)) := by
  set r := occ.2.1
  set τ := iocTau F
  have hτ2 : 2 ≤ τ := by dsimp only [τ]; rw [iocTau_eq]; omega
  have hmem_pos : occ.1 ∈ varOccPositions F r := by
    rw [varOccPositions_eq]
    exact List.mem_map.mpr ⟨occ, List.mem_filter.mpr ⟨hocc, by simp [r]⟩, rfl⟩
  obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmem_pos
  have hsp := zZip_spec hτ2 (varOccPositions_spec F r).1 (varOccPositions_spec F r).2
  set segs := ((0 :: varOccPositions F r).zip (varOccPositions F r ++ [τ - 1])).zipIdx
  have hsegs_len : segs.length = (varOccPositions F r).length + 1 := hsp.1
  have hsp_j := hsp.2 j (by omega)
  have hsp_j1 := hsp.2 (j + 1) (by omega)
  let mkZ : ((ℕ × ℕ) × ℕ) → IOCChain := fun p ↦
    ⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩
  let cZprev := mkZ (segs[j]'(by omega))
  let cZnext := mkZ (segs[j + 1]'(by omega))
  let cX : IOCChain := ⟨1, 2 * (occ.1 : ℤ), 2 * (occ.1 : ℤ) + 1⟩
  let cY : IOCChain :=
    if occ.2.2.1 then ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩
    else ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩
  have hcZprev_mem : cZprev ∈ zChains F := by
    rw [zChains_eq, List.mem_flatMap]
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    rw [zChainsForVar_eq]
    exact List.mem_map.mpr ⟨segs[j]'(by omega), List.getElem_mem _, rfl⟩
  have hcZnext_mem : cZnext ∈ zChains F := by
    rw [zChains_eq, List.mem_flatMap]
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    rw [zChainsForVar_eq]
    exact List.mem_map.mpr ⟨segs[j + 1]'(by omega), List.getElem_mem _, rfl⟩
  have hcZprev_R : cZprev.right = 2 * (occ.1 : ℤ) := by
    dsimp only [cZprev, mkZ]; rw [hsp_j.2.2.2.2.2.1 hj, hjEq]
  have hcZprev_L : cZprev.left ≤ 2 * (occ.1 : ℤ) := by
    dsimp only [cZprev, mkZ, segs]
    have hlt := hsp_j.2.1
    rw [hsp_j.2.2.2.2.2.1 hj, hjEq] at hlt
    split_ifs <;> omega
  have hcZnext_L : cZnext.left = 2 * (occ.1 : ℤ) + 1 := by
    dsimp only [cZnext, mkZ, segs]
    have hne : (((0 :: varOccPositions F r).zip
        (varOccPositions F r ++ [τ - 1])).zipIdx[j + 1]'(by omega)).2 ≠ 0 := by
      have := hsp_j1.1; omega
    simp only [hne, ↓reduceIte]
    have hlo := hsp_j1.2.2.2.2.1 (Nat.succ_pos j)
    simp only [Nat.add_sub_cancel] at hlo
    rw [hlo, hjEq]
  have hcZnext_R : 2 * (occ.1 : ℤ) + 1 ≤ cZnext.right := by
    dsimp only [cZnext, mkZ, segs]
    have hlt := hsp_j1.2.1
    have hlo := hsp_j1.2.2.2.2.1 (Nat.succ_pos j)
    simp only [Nat.add_sub_cancel] at hlo
    rw [hlo, hjEq] at hlt
    omega
  have hb := orderedOccs_bounds hocc
  refine ⟨cX, cY, cZprev, cZnext,
    by rw [xChains_eq]; exact List.mem_map.mpr ⟨occ, hocc, rfl⟩,
    by rw [yChains_eq]; exact List.mem_map.mpr ⟨occ, hocc, rfl⟩,
    hcZprev_mem, hcZnext_mem, rfl, hcZprev_R, hcZnext_L, fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hlt := hb.2.2.1 hneg
    have hcY_eq : cY = ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩ := by
      simp [cY, hneg]
    rw [hcY_eq]
    dsimp only [cX]
    omega
  · have hlt := hb.2.2.2.1 hpos
    have hcY_eq : cY = ⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩ := by
      simp [cY, hpos]
    rw [hcY_eq]
    dsimp only [cX]
    omega

end Papers.arxiv_2608_29418
