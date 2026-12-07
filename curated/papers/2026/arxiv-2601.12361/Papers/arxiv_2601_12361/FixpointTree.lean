module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12361.Defs
public import Papers.arxiv_2601_12361.HornSAT
public import Papers.arxiv_2601_12361.Semantics
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Horn-SAT Reduction to `MC[Fixpoint, Tree]` (Section 3)

This module formalizes the semantic reduction from 3-literal Horn-SAT to `MC[Fixpoint, Tree]`
(Section 3, `main.tex:443-514` and Appendix `app:fppcomplete`).

Given a 3-literal Horn formula `h`, `hornToTree h` constructs a rooted tree Kripke structure whose
branches encode positive and negative assignments for each variable (plus `⊤` and `⊥`) and each
clause in binary using `B = Nat.size (h.numVars + 2)` steps. The fixed closed Fixpoint Hyper²LTL_fp
formula `phiHorn` builds the least-fixpoint assignment set `A` and checks consistency.

We also record `hornToTree_empty_not_models_phiHornRaw`, showing that the unguarded consistency
check in `main.tex:491` (`¬□(pos_π ↔ neg_{1,π'})` without `◇ pos_π`) fails even on the trivially
satisfiable empty Horn formula, while adding the `◇ pos_π` guard repairs the equivalence faithfully.

The log-space implementation realizing `hornToTree ∘ tableauToHorn` and proving
`LogSpaceComplete @P encKripke (MCFixpointTree phiHorn)` lives in `FixpointTreeLogSpace.lean`.

## Main definitions

* `phiHorn`: the fixed closed Fixpoint Hyper²LTL_fp formula for Horn-SAT (repaired `main.tex:490`).
* `phiHornRaw`: the unguarded formula verbatim from `main.tex:490-491`.
* `hornToTree`: the tree-shaped Kripke structure constructed from a `HornFormula3`.

## Main results

* `hornToTree_isTreeShaped`: `hornToTree h` is always tree-shaped.
* `mem_traces_hornToTree_iff`: exact trace set of `hornToTree h`.
* `hornToTree_models_phiHorn_iff`: for well-formed `h`,
  `phiHorn.models (hornToTree h) ↔ h ∈ HornSAT3`.
* `hornToTree_empty_not_models_phiHornRaw`: verified counterexample to the unguarded check in
  `main.tex:491`.
-/

public section

namespace Papers.arxiv_2601_12361

/-! ### Atomic Propositions and Fixed Formula `phiHorn` -/

/-- Atomic proposition `pos` (`0`). -/
@[expose] def apPos : ℕ := 0

/-- Atomic proposition `neg₁` (`1`). -/
@[expose] def apNeg1 : ℕ := 1

/-- Atomic proposition `neg₂` (`2`). -/
@[expose] def apNeg2 : ℕ := 2

/-- Atomic proposition `c` marking clause branches (`3`). -/
@[expose] def apClause : ℕ := 3

/-- Atomic proposition `a` marking the `⊤` and `⊥` initializer branches (`4`). -/
@[expose] def apInit : ℕ := 4

/-- Second-order set variable `A` (`1`). -/
@[expose] def setA : ℕ := 1

/-- Quantifier-free formula `□(a_π ↔ b_{π'})`. -/
@[expose]
def propEq (a π b π' : ℕ) : QFFormula :=
  QFFormula.globally π (QFFormula.iff (.atom a π) (.atom b π'))

/-- Fixpoint initializer rule `φ'_fp`: `∀ π ∈ 𝔊. ○ a_π → π ▷ A` (`main.tex:492`). -/
@[expose]
def hornInitRule : FixpointRule where
  binders := [(0, globalSetVar)]
  step := .next (.atom apInit 0)
  targetIdx := 0

/-- Fixpoint propagation rule `φ_fp` (`main.tex:494-506`). -/
@[expose]
def hornStepRule : FixpointRule where
  binders := [(0, globalSetVar), (1, setA), (2, setA), (3, globalSetVar)]
  step :=
    let guard : QFFormula :=
      (QFFormula.next (.atom apClause 0)).and
        ((QFFormula.neg (.next (.atom apClause 1))).and
          ((QFFormula.neg (.next (.atom apClause 2))).and
            (QFFormula.neg (.next (.atom apClause 3)))))
    let d1 : QFFormula :=
      (propEq apPos 1 apNeg1 0).and
        ((propEq apPos 2 apNeg2 0).and (propEq apPos 3 apPos 0))
    let d2 : QFFormula :=
      (propEq apPos 1 apNeg1 0).and
        ((propEq apNeg1 2 apPos 0).and (propEq apNeg1 3 apNeg2 0))
    let d3 : QFFormula :=
      (propEq apPos 1 apNeg2 0).and
        ((propEq apNeg1 2 apPos 0).and (propEq apNeg1 3 apNeg1 0))
    guard.and (d1.or (d2.or d3))
  targetIdx := 3

/-- Fixed Fixpoint Hyper²LTL_fp formula `φ` for Horn-SAT (`main.tex:490-506`, with the `◇ pos_π`
non-emptiness guard ensuring `pos_π` is not identically false). -/
@[expose]
def phiHorn : FpFormula :=
  .fixpoint setA [hornInitRule, hornStepRule]
    (.forallTrace 0 setA
      (.forallTrace 1 setA
        (.qf (.neg ((QFFormula.eventually 0 (.atom apPos 0)).and (propEq apPos 0 apNeg1 1))))))

/-- Unguarded formula verbatim from `main.tex:490-491` (omitting `◇ pos_π`), kept to witness that
`s'_{k+2}` and `s_{k+1}` otherwise vacuously satisfy `□(pos_π ↔ neg_{1,π'})`. -/
@[expose]
def phiHornRaw : FpFormula :=
  .fixpoint setA [hornInitRule, hornStepRule]
    (.forallTrace 0 setA
      (.forallTrace 1 setA
        (.qf (.neg (propEq apPos 0 apNeg1 1)))))

/-- `phiHorn` is a closed Fixpoint Hyper²LTL_fp formula. -/
theorem phiHorn_closed : phiHorn.Closed := by
  simp only [FpFormula.closed_iff, phiHorn, FpFormula.wellFormedIn_fixpoint,
    FpFormula.wellFormedIn_forallTrace, FpFormula.wellFormedIn_qf, hornInitRule, hornStepRule,
    FixpointRule.wellFormed_iff, propEq, QFFormula.freeTraceVars_neg, QFFormula.freeTraceVars_and,
    QFFormula.freeTraceVars_eventually, QFFormula.freeTraceVars_globally,
    QFFormula.freeTraceVars_iff, QFFormula.freeTraceVars_atom, setA, globalSetVar_eq]
  refine ⟨fun r hr ↦ ?_, by simp, by simp, fun π hπ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb; simp
      · simp only [QFFormula.freeTraceVars_next, QFFormula.freeTraceVars_atom,
          List.mem_cons, List.not_mem_nil, or_false] at hπ
        subst hπ; simp
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> simp
      · simp only [QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_or,
          QFFormula.freeTraceVars_neg, QFFormula.freeTraceVars_next,
          QFFormula.freeTraceVars_globally, QFFormula.freeTraceVars_iff,
          QFFormula.freeTraceVars_atom, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hπ
        have hcases : π = 0 ∨ π = 1 ∨ π = 2 ∨ π = 3 := by tauto
        rcases hcases with rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hπ
    have hcases : π = 0 ∨ π = 1 := by tauto
    rcases hcases with rfl | rfl <;> simp

/-! ### Binary Width and Literal Encoding -/

/-- One-based literal identifier in `{1, ..., k + 2}`: variable `v` maps to `v + 1`, `⊤` maps to
`k + 1`, and `⊥` maps to `k + 2`. Every identifier is strictly positive so its binary encoding has
at least one `1`-bit. -/
@[expose]
def litId (k : ℕ) : HornLit → ℕ
  | .var v => v + 1
  | .top => k + 1
  | .bot => k + 2

/-- Identifier of a variable literal. -/
theorem litId_var (k v : ℕ) : litId k (.var v) = v + 1 := rfl

/-- Identifier of the `⊤` literal. -/
theorem litId_top (k : ℕ) : litId k .top = k + 1 := rfl

/-- Identifier of the `⊥` literal. -/
theorem litId_bot (k : ℕ) : litId k .bot = k + 2 := rfl

/-- Bit-width `B = Nat.size (k + 2)` of each branch in `hornToTree` (`⌈log₂(k + 3)⌉`). -/
@[expose]
def hornWidth (k : ℕ) : ℕ :=
  Nat.size (k + 2)

/-- Explicit formula for `hornWidth`. -/
theorem hornWidth_eq (k : ℕ) : hornWidth k = Nat.size (k + 2) := rfl

theorem hornWidth_ge_two (k : ℕ) : 2 ≤ hornWidth k := by
  unfold hornWidth
  have h1 : 2 ≤ k + 2 := by omega
  have h2 : Nat.size 2 ≤ Nat.size (k + 2) := Nat.size_le_size h1
  have h3 : Nat.size 2 = 2 := by decide
  omega

theorem lt_two_pow_hornWidth {k id : ℕ} (hid : id ≤ k + 2) : id < 2 ^ hornWidth k :=
  lt_of_le_of_lt hid (Nat.lt_size_self (k + 2))

theorem litId_ge_one (k : ℕ) (l : HornLit) : 1 ≤ litId k l := by
  cases l <;> simp [litId]

theorem litId_le {k : ℕ} {l : HornLit} (hl : l.InRange k) : litId k l ≤ k + 2 := by
  cases l with
  | var v => simp [HornLit.inRange_var] at hl; simp [litId]; omega
  | top => simp [litId]
  | bot => simp [litId]

private theorem testBit_ge_hornWidth {k id m : ℕ} (hid : id ≤ k + 2) (hm : hornWidth k ≤ m) :
    id.testBit m = false := by
  apply Nat.testBit_lt_two_pow
  calc
    id < 2 ^ hornWidth k := lt_two_pow_hornWidth hid
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm

private theorem eq_of_testBit_hornWidth {k a b : ℕ} (ha : a ≤ k + 2) (hb : b ≤ k + 2)
    (h : ∀ m < hornWidth k, a.testBit m = b.testBit m) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < hornWidth k
  · exact h m hm
  · rw [testBit_ge_hornWidth ha (by omega), testBit_ge_hornWidth hb (by omega)]

private theorem exists_testBit_hornWidth {k id : ℕ} (h1 : 1 ≤ id) (h2 : id ≤ k + 2) :
    ∃ m < hornWidth k, id.testBit m = true := by
  by_contra hnone
  push Not at hnone
  have h0 : id = 0 := eq_of_testBit_hornWidth h2 (by omega) fun m hm ↦ by
    have := hnone m hm
    cases htb : id.testBit m with
    | false => simp
    | true => exact absurd htb this
  omega

/-! ### Tree Kripke Structure `hornToTree` -/

/-- State label at position `m < B` on a positive variable branch for identifier `id`. -/
@[expose]
def posLabel (k id m : ℕ) : List ℕ :=
  (if id.testBit m then [apPos] else []) ++
    (if m = 0 ∧ id = k + 1 then [apInit] else [])

/-- State label at position `m < B` on a negative variable branch for identifier `id`. -/
@[expose]
def negLabel (k id m : ℕ) : List ℕ :=
  (if id.testBit m then [apNeg1] else []) ++
    (if m = 0 ∧ id = k + 2 then [apInit] else [])

/-- State label at position `m < B` on a clause branch for literal identifiers
`(posId, neg1Id, neg2Id)`. -/
@[expose]
def clauseLabelIds (posId neg1Id neg2Id m : ℕ) : List ℕ :=
  (if posId.testBit m then [apPos] else []) ++
    (if neg1Id.testBit m then [apNeg1] else []) ++
    (if neg2Id.testBit m then [apNeg2] else []) ++
    (if m = 0 then [apClause] else [])

/-- State label at position `m < B` on a clause branch for clause `c`. -/
@[expose]
def clauseLabel (k : ℕ) (c : HornClause3) (m : ℕ) : List ℕ :=
  clauseLabelIds (litId k c.pos) (litId k c.neg1) (litId k c.neg2) m

/-- Explicit formula for `posLabel`. -/
theorem posLabel_eq (k id m : ℕ) :
    posLabel k id m =
      (if id.testBit m then [apPos] else []) ++
        (if m = 0 ∧ id = k + 1 then [apInit] else []) := rfl

/-- Explicit formula for `negLabel`. -/
theorem negLabel_eq (k id m : ℕ) :
    negLabel k id m =
      (if id.testBit m then [apNeg1] else []) ++
        (if m = 0 ∧ id = k + 2 then [apInit] else []) := rfl

/-- Explicit formula for `clauseLabelIds`. -/
theorem clauseLabelIds_eq (posId neg1Id neg2Id m : ℕ) :
    clauseLabelIds posId neg1Id neg2Id m =
      (if posId.testBit m then [apPos] else []) ++
        (if neg1Id.testBit m then [apNeg1] else []) ++
        (if neg2Id.testBit m then [apNeg2] else []) ++
        (if m = 0 then [apClause] else []) := rfl

/-- Explicit formula for `clauseLabel`. -/
theorem clauseLabel_eq (k : ℕ) (c : HornClause3) (m : ℕ) :
    clauseLabel k c m = clauseLabelIds (litId k c.pos) (litId k c.neg1) (litId k c.neg2) m := rfl

/-- Tree Kripke structure constructed from a 3-literal Horn formula `h` (`main.tex:466-488`).
State `0` is the root; branch `b ∈ {0, ..., M - 1}` occupies states `1 + b * B + m` (`0 ≤ m < B`)
where `B = hornWidth h.numVars` and `M = 2 * (h.numVars + 2) + h.clauses.length`. -/
@[expose]
def hornToTree (h : HornFormula3) : KripkeStructure :=
  let k := h.numVars
  let B := hornWidth k
  let M := 2 * (k + 2) + h.clauses.length
  let rootEdges := (List.range M).map fun b ↦ (0, 1 + b * B)
  let branchEdges := (List.range (M * B)).map fun idx ↦
    let b := idx / B
    let m := idx % B
    (1 + b * B + m, 1 + b * B + min (m + 1) (B - 1))
  let posLabels := (List.range ((k + 2) * B)).map fun idx ↦ posLabel k (idx / B + 1) (idx % B)
  let negLabels := (List.range ((k + 2) * B)).map fun idx ↦ negLabel k (idx / B + 1) (idx % B)
  let clauseLabels := h.clauses.flatMap fun c ↦ (List.range B).map (clauseLabel k c)
  { init := 0
    edges := rootEdges ++ branchEdges
    labels := [] :: (posLabels ++ negLabels ++ clauseLabels) }

/-- Initial state of `hornToTree h`. -/
theorem hornToTree_init (h : HornFormula3) : (hornToTree h).init = 0 := rfl

/-- Edge list of `hornToTree h`. -/
theorem hornToTree_edges (h : HornFormula3) :
    (hornToTree h).edges =
      ((List.range (2 * (h.numVars + 2) + h.clauses.length)).map
        fun b ↦ (0, 1 + b * hornWidth h.numVars)) ++
      ((List.range ((2 * (h.numVars + 2) + h.clauses.length) * hornWidth h.numVars)).map
        fun idx ↦
          (1 + (idx / hornWidth h.numVars) * hornWidth h.numVars + idx % hornWidth h.numVars,
           1 + (idx / hornWidth h.numVars) * hornWidth h.numVars +
             min (idx % hornWidth h.numVars + 1) (hornWidth h.numVars - 1))) := rfl

/-- Label table of `hornToTree h`. -/
theorem hornToTree_labels (h : HornFormula3) :
    (hornToTree h).labels =
      [] :: (((List.range ((h.numVars + 2) * hornWidth h.numVars)).map fun idx ↦
                posLabel h.numVars (idx / hornWidth h.numVars + 1) (idx % hornWidth h.numVars)) ++
              ((List.range ((h.numVars + 2) * hornWidth h.numVars)).map fun idx ↦
                negLabel h.numVars (idx / hornWidth h.numVars + 1) (idx % hornWidth h.numVars)) ++
              (h.clauses.flatMap fun c ↦
                (List.range (hornWidth h.numVars)).map (clauseLabel h.numVars c))) := rfl

private theorem mul_add_div_mod {B b m : ℕ} (hm : m < B) :
    (b * B + m) / B = b ∧ (b * B + m) % B = m := by
  have hB : 0 < B := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hm, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

theorem hornToTree_numStates (h : HornFormula3) :
    (hornToTree h).numStates =
      1 + (2 * (h.numVars + 2) + h.clauses.length) * hornWidth h.numVars := by
  simp only [KripkeStructure.numStates_eq, hornToTree, List.length_cons, List.length_append,
    List.length_map, List.length_range, List.length_flatMap, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

private theorem mem_edges_hornToTree_iff (k : ℕ) (cs : List HornClause3) (u v : ℕ) :
    (u, v) ∈ (hornToTree ⟨k, cs⟩).edges ↔
      (u = 0 ∧ ∃ b < 2 * (k + 2) + cs.length, v = 1 + b * hornWidth k) ∨
      (∃ b < 2 * (k + 2) + cs.length, ∃ m < hornWidth k,
        u = 1 + b * hornWidth k + m ∧
        v = 1 + b * hornWidth k + min (m + 1) (hornWidth k - 1)) := by
  have hBpos : 0 < hornWidth k := lt_of_lt_of_le (by omega) (hornWidth_ge_two k)
  simp only [hornToTree, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨b, hb, rfl, rfl⟩ | ⟨idx, hidx, rfl, rfl⟩)
    · left; exact ⟨rfl, b, hb, rfl⟩
    · right
      refine ⟨idx / hornWidth k, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), idx % hornWidth k,
        Nat.mod_lt _ hBpos, rfl, rfl⟩
  · rintro (⟨rfl, b, hb, rfl⟩ | ⟨b, hb, m, hm, rfl, rfl⟩)
    · left; exact ⟨b, hb, rfl, rfl⟩
    · right
      have hdm := mul_add_div_mod (b := b) hm
      refine ⟨b * hornWidth k + m, ?_, ?_, ?_⟩
      · have h1 : (b + 1) * hornWidth k ≤ (2 * (k + 2) + cs.length) * hornWidth k :=
          Nat.mul_le_mul_right (hornWidth k) hb
        have h2 : b * hornWidth k + m < (b + 1) * hornWidth k := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      · rw [hdm.1, hdm.2]
      · rw [hdm.1, hdm.2]

private theorem state_decomp_inj {B b₁ m₁ b₂ m₂ : ℕ} (hm₁ : m₁ < B) (hm₂ : m₂ < B)
    (heq : 1 + b₁ * B + m₁ = 1 + b₂ * B + m₂) : b₁ = b₂ ∧ m₁ = m₂ := by
  have h1 : b₁ * B + m₁ = b₂ * B + m₂ := by omega
  have hb : b₁ = b₂ := by
    have := congrArg (· / B) h1
    rw [(mul_add_div_mod hm₁).1, (mul_add_div_mod hm₂).1] at this
    exact this
  subst hb
  exact ⟨rfl, by omega⟩

/-- `hornToTree h` is always a tree-shaped Kripke structure. -/
theorem hornToTree_isTreeShaped (h : HornFormula3) : (hornToTree h).IsTreeShaped := by
  rcases h with ⟨k, cs⟩
  have hB2 : 2 ≤ hornWidth k := hornWidth_ge_two k
  have hBpos : 0 < hornWidth k := by omega
  have hMpos : 0 < 2 * (k + 2) + cs.length := by omega
  have hnum : (hornToTree ⟨k, cs⟩).numStates =
      1 + (2 * (k + 2) + cs.length) * hornWidth k := hornToTree_numStates ⟨k, cs⟩
  have hlt_num : ∀ b < 2 * (k + 2) + cs.length, ∀ m < hornWidth k,
      1 + b * hornWidth k + m < 1 + (2 * (k + 2) + cs.length) * hornWidth k := fun b hb m hm ↦ by
    have h1 : (b + 1) * hornWidth k ≤ (2 * (k + 2) + cs.length) * hornWidth k :=
      Nat.mul_le_mul_right (hornWidth k) hb
    have h2 : b * hornWidth k + m < (b + 1) * hornWidth k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hwf : (hornToTree ⟨k, cs⟩).WellFormed := by
    refine ⟨by change 0 < (hornToTree ⟨k, cs⟩).numStates; rw [hnum]; omega, ?_, ?_⟩
    · rintro ⟨u, v⟩ huv
      rw [mem_edges_hornToTree_iff] at huv
      rw [hnum]
      rcases huv with ⟨rfl, b, hb, rfl⟩ | ⟨b, hb, m, hm, rfl, rfl⟩
      · exact ⟨by omega, by simpa using hlt_num b hb 0 hBpos⟩
      · exact ⟨hlt_num b hb m hm, hlt_num b hb _ (by omega)⟩
    · intro s hs
      rw [hnum] at hs
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨1, ?_⟩
        rw [mem_edges_hornToTree_iff]
        left; exact ⟨rfl, 0, hMpos, by simp⟩
      · have hb : (s - 1) / hornWidth k < 2 * (k + 2) + cs.length :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hm : (s - 1) % hornWidth k < hornWidth k := Nat.mod_lt _ hBpos
        have hs_eq : s = 1 + (s - 1) / hornWidth k * hornWidth k + (s - 1) % hornWidth k := by
          have hdiv := Nat.div_add_mod (s - 1) (hornWidth k)
          rw [Nat.mul_comm] at hdiv
          omega
        refine ⟨1 + (s - 1) / hornWidth k * hornWidth k +
          min ((s - 1) % hornWidth k + 1) (hornWidth k - 1), ?_⟩
        rw [mem_edges_hornToTree_iff]
        right; exact ⟨(s - 1) / hornWidth k, hb, (s - 1) % hornWidth k, hm, hs_eq, rfl⟩
  have hstrict_lt : ∀ u v, (hornToTree ⟨k, cs⟩).StrictEdge u v → u < v := by
    intro u v ⟨huv, hne⟩
    rw [mem_edges_hornToTree_iff] at huv
    rcases huv with ⟨rfl, b, _, rfl⟩ | ⟨b, _, m, hm, rfl, rfl⟩
    · omega
    · omega
  have hself_uniq : ∀ s, (s, s) ∈ (hornToTree ⟨k, cs⟩).edges →
      ∀ t, (s, t) ∈ (hornToTree ⟨k, cs⟩).edges → t = s := by
    intro s hself t hst
    rw [mem_edges_hornToTree_iff] at hself hst
    rcases hself with ⟨rfl, b, _, h0⟩ | ⟨b, hb, m, hm, hs1, hs2⟩
    · omega
    · rcases hst with ⟨hs0, _, _, _⟩ | ⟨b', _, m', hm', hs1', ht⟩
      · omega
      · have ⟨rfl, rfl⟩ := state_decomp_inj hm hm' (hs1.symm.trans hs1')
        omega
  have hacyc : (hornToTree ⟨k, cs⟩).IsAcyclic := by
    refine ⟨hwf, fun s htr ↦ ?_, hself_uniq⟩
    have hlt : ∀ u v, Relation.TransGen (hornToTree ⟨k, cs⟩).StrictEdge u v → u < v := by
      intro u v h
      induction h with
      | single huv => exact hstrict_lt _ _ huv
      | tail _ hbc ih => exact lt_trans ih (hstrict_lt _ _ hbc)
    exact lt_irrefl s (hlt s s htr)
  refine ⟨hacyc, ?_, ?_, ?_⟩
  · intro s hs hne
    rw [hnum] at hs
    change s ≠ 0 at hne
    have hb : (s - 1) / hornWidth k < 2 * (k + 2) + cs.length :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hm : (s - 1) % hornWidth k < hornWidth k := Nat.mod_lt _ hBpos
    have hs_eq : s = 1 + (s - 1) / hornWidth k * hornWidth k + (s - 1) % hornWidth k := by
      have hdiv := Nat.div_add_mod (s - 1) (hornWidth k)
      rw [Nat.mul_comm] at hdiv
      omega
    by_cases hm0 : (s - 1) % hornWidth k = 0
    · refine ⟨0, ⟨by omega, ?_⟩, ?_⟩
      · rw [mem_edges_hornToTree_iff]
        left; exact ⟨rfl, (s - 1) / hornWidth k, hb, by omega⟩
      · intro p ⟨hpne, hp⟩
        rw [mem_edges_hornToTree_iff] at hp
        rcases hp with ⟨rfl, _, _, _⟩ | ⟨b', _, m', hm', rfl, heq⟩
        · rfl
        · have ⟨_, hmeq⟩ := state_decomp_inj hm (by omega) (hs_eq.symm.trans heq)
          omega
    · refine ⟨1 + (s - 1) / hornWidth k * hornWidth k + ((s - 1) % hornWidth k - 1),
        ⟨by omega, ?_⟩, ?_⟩
      · rw [mem_edges_hornToTree_iff]
        right
        refine ⟨(s - 1) / hornWidth k, hb, (s - 1) % hornWidth k - 1, by omega, rfl, ?_⟩
        have hmin : min ((s - 1) % hornWidth k - 1 + 1) (hornWidth k - 1) =
            (s - 1) % hornWidth k := by omega
        rw [hmin, ← hs_eq]
      · intro p ⟨hpne, hp⟩
        rw [mem_edges_hornToTree_iff] at hp
        rcases hp with ⟨rfl, b', _, heq⟩ | ⟨b', _, m', hm', rfl, heq⟩
        · have ⟨_, hmeq⟩ := state_decomp_inj hm hBpos
            (by omega : 1 + (s - 1) / hornWidth k * hornWidth k + (s - 1) % hornWidth k =
              1 + b' * hornWidth k + 0)
          omega
        · have ⟨hb_eq, hmeq⟩ := state_decomp_inj hm (by omega) (hs_eq.symm.trans heq)
          rw [hb_eq]
          omega
  · intro s _ hs0
    change (s, 0) ∈ (hornToTree ⟨k, cs⟩).edges at hs0
    rw [mem_edges_hornToTree_iff] at hs0
    rcases hs0 with ⟨_, _, _, h0⟩ | ⟨_, _, _, _, _, h0⟩ <;> omega
  · intro s hs
    refine ⟨hself_uniq s, fun hall ↦ ?_⟩
    obtain ⟨t, hst⟩ := hwf.2.2 s hs
    have hts : t = s := hall t hst
    rwa [hts] at hst

/-! ### Exact Characterization of Traces of `hornToTree` -/

/-- Canonical infinite trace of a positive variable branch for identifier `id`. -/
@[expose]
def posTrace (k id : ℕ) : Trace := fun t ↦
  if t = 0 then ∅ else { a | a ∈ posLabel k id (min (t - 1) (hornWidth k - 1)) }

/-- Canonical infinite trace of a negative variable branch for identifier `id`. -/
@[expose]
def negTrace (k id : ℕ) : Trace := fun t ↦
  if t = 0 then ∅ else { a | a ∈ negLabel k id (min (t - 1) (hornWidth k - 1)) }

/-- Canonical infinite trace of a clause branch for clause `c`. -/
@[expose]
def clauseTrace (k : ℕ) (c : HornClause3) : Trace := fun t ↦
  if t = 0 then ∅ else { a | a ∈ clauseLabel k c (min (t - 1) (hornWidth k - 1)) }

private theorem labels_getD_hornToTree (k : ℕ) (cs : List HornClause3) (b : ℕ)
    (hb : b < 2 * (k + 2) + cs.length) (m : ℕ) (hm : m < hornWidth k) :
    (hornToTree ⟨k, cs⟩).labels.getD (1 + b * hornWidth k + m) [] =
      if b < k + 2 then posLabel k (b + 1) m
      else if b < 2 * (k + 2) then negLabel k (b - (k + 2) + 1) m
      else clauseLabel k (cs.getD (b - 2 * (k + 2)) default) m := by
  simp only [hornToTree, List.getD_eq_getElem?_getD]
  have hidx : 1 + b * hornWidth k + m = (b * hornWidth k + m) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  set posL := (List.range ((k + 2) * hornWidth k)).map fun idx ↦
    posLabel k (idx / hornWidth k + 1) (idx % hornWidth k)
  set negL := (List.range ((k + 2) * hornWidth k)).map fun idx ↦
    negLabel k (idx / hornWidth k + 1) (idx % hornWidth k)
  have hpos_len : posL.length = (k + 2) * hornWidth k := by simp [posL]
  have hneg_len : negL.length = (k + 2) * hornWidth k := by simp [negL]
  have hdiv : (b * hornWidth k + m) / hornWidth k = b := (mul_add_div_mod hm).1
  have hmod : (b * hornWidth k + m) % hornWidth k = m := (mul_add_div_mod hm).2
  by_cases hb1 : b < k + 2
  · have hlt : b * hornWidth k + m < posL.length := by
      rw [hpos_len]
      have h1 : (b + 1) * hornWidth k ≤ (k + 2) * hornWidth k := Nat.mul_le_mul_right _ hb1
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [List.append_assoc, List.getElem?_append_left hlt]
    simp only [posL, List.getElem?_map,
      List.getElem?_range (by omega : b * hornWidth k + m < (k + 2) * hornWidth k),
      Option.map_some, Option.getD_some, hdiv, hmod, hb1, ↓reduceIte]
  · have hle1 : (k + 2) * hornWidth k ≤ b * hornWidth k := Nat.mul_le_mul_right _ (by omega)
    rw [List.append_assoc, List.getElem?_append_right (by rw [hpos_len]; omega), hpos_len]
    have hsub1 : b * hornWidth k + m - (k + 2) * hornWidth k = (b - (k + 2)) * hornWidth k + m := by
      rw [Nat.sub_add_comm hle1, ← Nat.sub_mul]
    rw [hsub1]
    by_cases hb2 : b < 2 * (k + 2)
    · have hlt : (b - (k + 2)) * hornWidth k + m < negL.length := by
        rw [hneg_len]
        have h1 : (b - (k + 2) + 1) * hornWidth k ≤ (k + 2) * hornWidth k :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      rw [List.getElem?_append_left hlt]
      have hdiv2 : ((b - (k + 2)) * hornWidth k + m) / hornWidth k = b - (k + 2) :=
        (mul_add_div_mod hm).1
      have hmod2 : ((b - (k + 2)) * hornWidth k + m) % hornWidth k = m :=
        (mul_add_div_mod hm).2
      simp only [negL, List.getElem?_map,
        List.getElem?_range (by omega : (b - (k + 2)) * hornWidth k + m < (k + 2) * hornWidth k),
        Option.map_some, Option.getD_some, hdiv2, hmod2, hb1, hb2, ↓reduceIte]
    · have hle2 : (k + 2) * hornWidth k ≤ (b - (k + 2)) * hornWidth k :=
        Nat.mul_le_mul_right _ (by omega)
      rw [List.getElem?_append_right (by rw [hneg_len]; omega), hneg_len]
      have hsub2 : (b - (k + 2)) * hornWidth k + m - (k + 2) * hornWidth k =
          (b - 2 * (k + 2)) * hornWidth k + m := by
        rw [Nat.sub_add_comm hle2, ← Nat.sub_mul, show b - (k + 2) - (k + 2) = b - 2 * (k + 2) by
          omega]
      rw [hsub2]
      have hc_lt : b - 2 * (k + 2) < cs.length := by omega
      have hflat : ∀ (ds : List HornClause3) (j : ℕ) (hj : j < ds.length),
          (ds.flatMap fun c ↦
            (List.range (hornWidth k)).map (clauseLabel k c))[j * hornWidth k + m]? =
            some (clauseLabel k (ds[j]'hj) m) := by
        intro ds
        induction ds with
        | nil => intro j hj; simp at hj
        | cons c ds ih =>
          intro j hj
          cases j with
          | zero =>
            simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem?_append_left (by simp [hm])]
            simp [hm]
          | succ j =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hlenB : ((List.range (hornWidth k)).map (clauseLabel k c)).length =
                hornWidth k := by simp
            rw [List.getElem?_append_right (by rw [hlenB, Nat.succ_mul]; omega), hlenB]
            have hsub3 : (j + 1) * hornWidth k + m - hornWidth k = j * hornWidth k + m := by
              rw [Nat.succ_mul]; omega
            rw [hsub3]
            exact ih j (by simpa using hj)
      rw [hflat cs (b - 2 * (k + 2)) hc_lt]
      simp [hb1, hb2, hc_lt]

/-- Exact characterization of the trace set of `hornToTree h`. -/
theorem mem_traces_hornToTree_iff (h : HornFormula3) (t : Trace) :
    t ∈ (hornToTree h).traces ↔
      (∃ id, 1 ≤ id ∧ id ≤ h.numVars + 2 ∧ t = posTrace h.numVars id) ∨
      (∃ id, 1 ≤ id ∧ id ≤ h.numVars + 2 ∧ t = negTrace h.numVars id) ∨
      (∃ c ∈ h.clauses, t = clauseTrace h.numVars c) := by
  rcases h with ⟨k, cs⟩
  dsimp only
  have hB2 : 2 ≤ hornWidth k := hornWidth_ge_two k
  have hBpos : 0 < hornWidth k := by omega
  have hpath_branch : ∀ b < 2 * (k + 2) + cs.length, (hornToTree ⟨k, cs⟩).IsPath
      (fun n ↦ if n = 0 then 0 else 1 + b * hornWidth k + min (n - 1) (hornWidth k - 1)) := by
    intro b hb
    refine ⟨rfl, fun n ↦ ?_⟩
    change (_, _) ∈ (hornToTree ⟨k, cs⟩).edges
    rw [mem_edges_hornToTree_iff]
    cases n with
    | zero =>
      left; exact ⟨rfl, b, hb, by simp⟩
    | succ n =>
      right
      refine ⟨b, hb, min n (hornWidth k - 1), by omega, by simp, ?_⟩
      have hmin : min (n + 1) (hornWidth k - 1) =
          min (min n (hornWidth k - 1) + 1) (hornWidth k - 1) := by omega
      simp [hmin]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp0 : p 0 = 0 := hp.1
    have hp1 : (p 0, p 1) ∈ (hornToTree ⟨k, cs⟩).edges := hp.2 0
    rw [hp0, mem_edges_hornToTree_iff] at hp1
    rcases hp1 with ⟨_, b, hb, hp1_eq⟩ | ⟨_, _, _, _, h0, _⟩
    · have hp_eq : ∀ n, p (n + 1) = 1 + b * hornWidth k + min n (hornWidth k - 1) := by
        intro n
        induction n with
        | zero => simpa using hp1_eq
        | succ n ih =>
          have hstep : (p (n + 1), p (n + 2)) ∈ (hornToTree ⟨k, cs⟩).edges := hp.2 (n + 1)
          rw [ih, mem_edges_hornToTree_iff] at hstep
          rcases hstep with ⟨h0, _, _, _⟩ | ⟨b', _, m', hm', heq1, heq2⟩
          · omega
          · have ⟨rfl, hmeq⟩ := state_decomp_inj (by omega) hm' heq1
            rw [heq2, ← hmeq]
            have hmin : min (min n (hornWidth k - 1) + 1) (hornWidth k - 1) =
                min (n + 1) (hornWidth k - 1) := by omega
            rw [hmin]
      have htrace_eq : (hornToTree ⟨k, cs⟩).traceOfPath p =
          if b < k + 2 then posTrace k (b + 1)
          else if b < 2 * (k + 2) then negTrace k (b - (k + 2) + 1)
          else clauseTrace k (cs.getD (b - 2 * (k + 2)) default) := by
        funext n
        ext a
        cases n with
        | zero =>
          split_ifs <;> simp [KripkeStructure.mem_traceOfPath_iff, hp0,
            hornToTree, posTrace, negTrace, clauseTrace]
        | succ n =>
          simp only [KripkeStructure.mem_traceOfPath_iff, hp_eq n]
          rw [labels_getD_hornToTree k cs b hb (min n (hornWidth k - 1)) (by omega)]
          split_ifs <;> simp [posTrace, negTrace, clauseTrace]
      rw [htrace_eq]
      split_ifs with hb1 hb2
      · left; exact ⟨b + 1, by omega, by omega, rfl⟩
      · right; left; exact ⟨b - (k + 2) + 1, by omega, by omega, rfl⟩
      · right; right
        have hc_lt : b - 2 * (k + 2) < cs.length := by omega
        refine ⟨cs[b - 2 * (k + 2)]'hc_lt, List.getElem_mem hc_lt, ?_⟩
        simp [List.getD_eq_getElem?_getD, hc_lt]
    · omega
  · rintro (⟨id, h1, h2, rfl⟩ | ⟨id, h1, h2, rfl⟩ | ⟨c, hc, rfl⟩)
    · refine ⟨fun n ↦ if n = 0 then 0 else
          1 + (id - 1) * hornWidth k + min (n - 1) (hornWidth k - 1),
        hpath_branch (id - 1) (by omega), ?_⟩
      funext n
      ext a
      cases n with
      | zero => simp [KripkeStructure.mem_traceOfPath_iff, hornToTree, posTrace]
      | succ n =>
        simp only [KripkeStructure.mem_traceOfPath_iff, Nat.succ_ne_zero,
          ↓reduceIte, Nat.add_sub_cancel, posTrace]
        rw [labels_getD_hornToTree k cs (id - 1) (by omega) (min n (hornWidth k - 1)) (by omega)]
        have hlt : id - 1 < k + 2 := by omega
        have heq : id - 1 + 1 = id := by omega
        simp [hlt, heq]
    · refine ⟨fun n ↦ if n = 0 then 0 else
          1 + (k + 2 + (id - 1)) * hornWidth k + min (n - 1) (hornWidth k - 1),
        hpath_branch (k + 2 + (id - 1)) (by omega), ?_⟩
      funext n
      ext a
      cases n with
      | zero => simp [KripkeStructure.mem_traceOfPath_iff, hornToTree, negTrace]
      | succ n =>
        simp only [KripkeStructure.mem_traceOfPath_iff, Nat.succ_ne_zero,
          ↓reduceIte, Nat.add_sub_cancel, negTrace]
        rw [labels_getD_hornToTree k cs (k + 2 + (id - 1)) (by omega)
          (min n (hornWidth k - 1)) (by omega)]
        have hlt1 : ¬(k + 2 + (id - 1) < k + 2) := by omega
        have hlt2 : k + 2 + (id - 1) < 2 * (k + 2) := by omega
        have heq : id - 1 + 1 = id := by omega
        simp [hlt1, hlt2, heq]
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨fun n ↦ if n = 0 then 0 else
          1 + (2 * (k + 2) + j) * hornWidth k + min (n - 1) (hornWidth k - 1),
        hpath_branch (2 * (k + 2) + j) (by omega), ?_⟩
      funext n
      ext a
      cases n with
      | zero =>
        simp [KripkeStructure.mem_traceOfPath_iff, hornToTree, clauseTrace]
      | succ n =>
        simp only [KripkeStructure.mem_traceOfPath_iff, Nat.succ_ne_zero,
          ↓reduceIte, Nat.add_sub_cancel, clauseTrace]
        rw [labels_getD_hornToTree k cs (2 * (k + 2) + j) (by omega)
          (min n (hornWidth k - 1)) (by omega)]
        have hlt1 : ¬(2 * (k + 2) + j < k + 2) := by omega
        have hlt2 : ¬(2 * (k + 2) + j < 2 * (k + 2)) := by omega
        have hsub : 2 * (k + 2) + j - 2 * (k + 2) = j := by omega
        simp [hlt1, hlt2, hsub, List.getD_eq_getElem?_getD, hj]

/-! ### Semantics of `phiHorn` on `hornToTree` -/

private theorem mem_posLabel_iff (k id m a : ℕ) :
    a ∈ posLabel k id m ↔ (a = apPos ∧ id.testBit m = true) ∨
      (a = apInit ∧ m = 0 ∧ id = k + 1) := by
  simp only [posLabel, List.mem_append]
  cases id.testBit m <;> by_cases h0 : m = 0 ∧ id = k + 1 <;>
    simp [h0, apPos, apInit]

private theorem mem_negLabel_iff (k id m a : ℕ) :
    a ∈ negLabel k id m ↔ (a = apNeg1 ∧ id.testBit m = true) ∨
      (a = apInit ∧ m = 0 ∧ id = k + 2) := by
  simp only [negLabel, List.mem_append]
  cases id.testBit m <;> by_cases h0 : m = 0 ∧ id = k + 2 <;>
    simp [h0, apNeg1, apInit]

private theorem mem_clauseLabel_iff (k : ℕ) (c : HornClause3) (m a : ℕ) :
    a ∈ clauseLabel k c m ↔
      (a = apPos ∧ (litId k c.pos).testBit m = true) ∨
      (a = apNeg1 ∧ (litId k c.neg1).testBit m = true) ∨
      (a = apNeg2 ∧ (litId k c.neg2).testBit m = true) ∨
      (a = apClause ∧ m = 0) := by
  simp only [clauseLabel, clauseLabelIds, List.mem_append]
  cases (litId k c.pos).testBit m <;>
    cases (litId k c.neg1).testBit m <;>
    cases (litId k c.neg2).testBit m <;>
    by_cases h0 : m = 0 <;>
    simp [h0, apPos, apNeg1, apNeg2, apClause, or_assoc]

private theorem apClause_at_one_pos (k id : ℕ) : apClause ∉ posTrace k id 1 := by
  simp [posTrace, mem_posLabel_iff, apClause, apPos, apInit]

private theorem apClause_at_one_neg (k id : ℕ) : apClause ∉ negTrace k id 1 := by
  simp [negTrace, mem_negLabel_iff, apClause, apNeg1, apInit]

private theorem apClause_at_one_clause (k : ℕ) (c : HornClause3) :
    apClause ∈ clauseTrace k c 1 := by
  simp [clauseTrace, mem_clauseLabel_iff]

private theorem apInit_at_one_pos (k id : ℕ) : apInit ∈ posTrace k id 1 ↔ id = k + 1 := by
  simp [posTrace, mem_posLabel_iff, apInit, apPos]

private theorem apInit_at_one_neg (k id : ℕ) : apInit ∈ negTrace k id 1 ↔ id = k + 2 := by
  simp [negTrace, mem_negLabel_iff, apInit, apNeg1]

private theorem apInit_at_one_clause (k : ℕ) (c : HornClause3) : apInit ∉ clauseTrace k c 1 := by
  simp [clauseTrace, mem_clauseLabel_iff, apInit, apPos, apNeg1, apNeg2, apClause]

private theorem pos_mem_posTrace (k id n : ℕ) :
    apPos ∈ posTrace k id n ↔ n ≠ 0 ∧ id.testBit (min (n - 1) (hornWidth k - 1)) = true := by
  cases n with
  | zero => simp [posTrace]
  | succ n => simp [posTrace, mem_posLabel_iff, apPos, apInit]

private theorem pos_not_mem_negTrace (k id n : ℕ) : apPos ∉ negTrace k id n := by
  cases n with
  | zero => simp [negTrace]
  | succ n => simp [negTrace, mem_negLabel_iff, apPos, apNeg1, apInit]

private theorem neg1_mem_negTrace (k id n : ℕ) :
    apNeg1 ∈ negTrace k id n ↔ n ≠ 0 ∧ id.testBit (min (n - 1) (hornWidth k - 1)) = true := by
  cases n with
  | zero => simp [negTrace]
  | succ n => simp [negTrace, mem_negLabel_iff, apNeg1, apInit]

private theorem neg1_not_mem_posTrace (k id n : ℕ) : apNeg1 ∉ posTrace k id n := by
  cases n with
  | zero => simp [posTrace]
  | succ n => simp [posTrace, mem_posLabel_iff, apNeg1, apPos, apInit]

private theorem pos_mem_clauseTrace (k : ℕ) (c : HornClause3) (n : ℕ) :
    apPos ∈ clauseTrace k c n ↔
      n ≠ 0 ∧ (litId k c.pos).testBit (min (n - 1) (hornWidth k - 1)) = true := by
  cases n with
  | zero => simp [clauseTrace]
  | succ n => simp [clauseTrace, mem_clauseLabel_iff, apPos, apNeg1, apNeg2, apClause]

private theorem neg1_mem_clauseTrace (k : ℕ) (c : HornClause3) (n : ℕ) :
    apNeg1 ∈ clauseTrace k c n ↔
      n ≠ 0 ∧ (litId k c.neg1).testBit (min (n - 1) (hornWidth k - 1)) = true := by
  cases n with
  | zero => simp [clauseTrace]
  | succ n => simp [clauseTrace, mem_clauseLabel_iff, apPos, apNeg1, apNeg2, apClause]

private theorem neg2_mem_clauseTrace (k : ℕ) (c : HornClause3) (n : ℕ) :
    apNeg2 ∈ clauseTrace k c n ↔
      n ≠ 0 ∧ (litId k c.neg2).testBit (min (n - 1) (hornWidth k - 1)) = true := by
  cases n with
  | zero => simp [clauseTrace]
  | succ n => simp [clauseTrace, mem_clauseLabel_iff, apPos, apNeg1, apNeg2, apClause]

private theorem satisfies_propEq_iff (ρ : ℕ → Trace) (a π b π' : ℕ) :
    QFFormula.satisfies ρ (propEq a π b π') ↔ ∀ n, (a ∈ ρ π n ↔ b ∈ ρ π' n) := by
  simp [propEq, QFFormula.satisfies_globally, QFFormula.satisfies_iff, shiftEnv_apply,
    shiftTrace_apply]

private theorem pos_eq_id_iff {k id₁ id₂ : ℕ} (h1 : id₁ ≤ k + 2) (h2 : id₂ ≤ k + 2) :
    (∀ n, (n ≠ 0 ∧ id₁.testBit (min (n - 1) (hornWidth k - 1)) = true) ↔
          (n ≠ 0 ∧ id₂.testBit (min (n - 1) (hornWidth k - 1)) = true)) ↔ id₁ = id₂ := by
  constructor
  · intro hall
    apply eq_of_testBit_hornWidth h1 h2
    intro m hm
    have hm_min : min m (hornWidth k - 1) = m := by omega
    have hstep := hall (m + 1)
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, Nat.add_sub_cancel, hm_min,
      true_and] at hstep
    cases htb : id₁.testBit m <;> cases htb' : id₂.testBit m <;> simp_all
  · rintro rfl; intro _; rfl

private def evalLitId (α : ℕ → Bool) (k : ℕ) : ℕ → Bool
  | 0 => false
  | v + 1 => if v < k then α v else if v = k then true else false

private theorem evalLitId_litId (α : ℕ → Bool) {k : ℕ} {l : HornLit} (hl : l.InRange k) :
    evalLitId α k (litId k l) = l.eval α := by
  cases l with
  | var v =>
    simp only [HornLit.inRange_var] at hl
    simp [litId, evalLitId, hl, HornLit.eval_var]
  | top =>
    simp [litId, evalLitId, HornLit.eval_top]
  | bot =>
    have h1 : ¬(k + 1 < k) := by omega
    simp [litId, evalLitId, h1, HornLit.eval_bot]

private theorem assignBinders_hornStep (ρ : ℕ → Trace) (ts : Fin 4 → Trace) :
    assignBinders ρ [(0, globalSetVar), (1, setA), (2, setA), (3, globalSetVar)] ts 0 = ts 0 ∧
    assignBinders ρ [(0, globalSetVar), (1, setA), (2, setA), (3, globalSetVar)] ts 1 = ts 1 ∧
    assignBinders ρ [(0, globalSetVar), (1, setA), (2, setA), (3, globalSetVar)] ts 2 = ts 2 ∧
    assignBinders ρ [(0, globalSetVar), (1, setA), (2, setA), (3, globalSetVar)] ts 3 = ts 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [assignBinders_cons, assignBinders_nil]

/-- **Correctness of the Section 3 reduction**: for any well-formed 3-literal Horn formula `h`,
`hornToTree h` models `phiHorn` if and only if `h ∈ HornSAT3`. -/
theorem hornToTree_models_phiHorn_iff {h : HornFormula3} (hwf : h.WellFormed) :
    phiHorn.models (hornToTree h) ↔ h ∈ HornSAT3 := by
  set k := h.numVars
  set K := hornToTree h
  set T := K.traces
  set ρ0 := Formula.emptyTraceEnv
  set Δ0 := Formula.initSetEnv T
  have hΔ0 : ∀ Y, Δ0 Y ⊆ T := by
    intro Y
    by_cases hY : Y = globalSetVar
    · subst hY; simp [Δ0, Formula.initSetEnv_global]
    · simp [Δ0, Formula.initSetEnv_of_ne _ hY]
  let A := fixpointLfp T ρ0 Δ0 setA [hornInitRule, hornStepRule]
  have hmodels : phiHorn.models K ↔
      ∀ t₁ ∈ A, ∀ t₂ ∈ A,
        ¬((∃ n, apPos ∈ t₁ n) ∧ ∀ n, apPos ∈ t₁ n ↔ apNeg1 ∈ t₂ n) := by
    simp only [FpFormula.models_iff, phiHorn]
    rw [FpFormula.satisfies_fixpoint_iff hΔ0]
    simp only [FpFormula.satisfies_forallTrace, FpFormula.satisfies_qf, Function.update_self,
      QFFormula.satisfies_neg, QFFormula.satisfies_and, QFFormula.satisfies_eventually,
      satisfies_propEq_iff, QFFormula.satisfies_atom, shiftEnv_apply, shiftTrace_apply,
      Nat.zero_add, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    rfl
  rw [hmodels]
  simp only [mem_HornSAT3_iff, hwf, true_and]
  have hrulesA := rulesHold_fixpointLfp T ρ0 Δ0 setA [hornInitRule, hornStepRule]
  have hinitA : hornInitRule.Holds ρ0 Δ0 setA A := hrulesA hornInitRule (by simp)
  have hstepA : hornStepRule.Holds ρ0 Δ0 setA A := hrulesA hornStepRule (by simp)
  have hpos_top_mem : posTrace k (k + 1) ∈ A := by
    have hmemT : posTrace k (k + 1) ∈ T := by
      rw [mem_traces_hornToTree_iff]; left; exact ⟨k + 1, by omega, by omega, rfl⟩
    exact hinitA (fun _ ↦ posTrace k (k + 1)) (fun i ↦ by
      fin_cases i
      change posTrace k (k + 1) ∈ Function.update Δ0 setA A globalSetVar
      simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using hmemT)
      (by simp [hornInitRule, assignBinders_cons, assignBinders_nil, shiftEnv_apply,
        shiftTrace_apply, apInit_at_one_pos])
      (by decide)
  have hneg_bot_mem : negTrace k (k + 2) ∈ A := by
    have hmemT : negTrace k (k + 2) ∈ T := by
      rw [mem_traces_hornToTree_iff]; right; left; exact ⟨k + 2, by omega, by omega, rfl⟩
    exact hinitA (fun _ ↦ negTrace k (k + 2)) (fun i ↦ by
      fin_cases i
      change negTrace k (k + 2) ∈ Function.update Δ0 setA A globalSetVar
      simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using hmemT)
      (by simp [hornInitRule, assignBinders_cons, assignBinders_nil, shiftEnv_apply,
        shiftTrace_apply, apInit_at_one_neg])
      (by decide)
  constructor
  · intro hcons
    let α : ℕ → Bool := fun v ↦ by classical exact decide (posTrace k (v + 1) ∈ A)
    refine ⟨α, fun c hc ↦ ?_⟩
    have hcrange := hwf c hc
    by_contra hfalse
    simp only [HornClause3.eval_eq, Bool.or_eq_true, Bool.not_eq_true', not_or] at hfalse
    rcases hfalse with ⟨⟨hn1, hn2⟩, hp⟩
    have hn1_t : c.neg1.eval α = true := by cases h1 : c.neg1.eval α <;> simp_all
    have hn2_t : c.neg2.eval α = true := by cases h2 : c.neg2.eval α <;> simp_all
    have hp_f : c.pos.eval α = false := by cases h3 : c.pos.eval α <;> simp_all
    have hlit_mem : ∀ l : HornLit, l.InRange k → l.eval α = true → posTrace k (litId k l) ∈ A := by
      intro l hl heval
      cases l with
      | var v =>
        simp only [HornLit.eval_var, α, decide_eq_true_eq] at heval
        exact heval
      | top => exact hpos_top_mem
      | bot => simp [HornLit.eval_bot] at heval
    have h1A : posTrace k (litId k c.neg1) ∈ A := hlit_mem c.neg1 hcrange.1 hn1_t
    have h2A : posTrace k (litId k c.neg2) ∈ A := hlit_mem c.neg2 hcrange.2.1 hn2_t
    have hclT : clauseTrace k c ∈ T := by
      rw [mem_traces_hornToTree_iff]; right; right; exact ⟨c, hc, rfl⟩
    have hposT : posTrace k (litId k c.pos) ∈ T := by
      rw [mem_traces_hornToTree_iff]; left
      exact ⟨litId k c.pos, litId_ge_one k c.pos, litId_le hcrange.2.2, rfl⟩
    let ts : Fin 4 → Trace := ![clauseTrace k c, posTrace k (litId k c.neg1),
      posTrace k (litId k c.neg2), posTrace k (litId k c.pos)]
    have hposA : posTrace k (litId k c.pos) ∈ A := by
      have hts : ∀ i : Fin 4, ts i ∈ Function.update Δ0 setA A (hornStepRule.binders[i].2) := by
        intro i
        fin_cases i
        · change clauseTrace k c ∈ Function.update Δ0 setA A globalSetVar
          simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using hclT
        · change posTrace k (litId k c.neg1) ∈ Function.update Δ0 setA A setA
          simpa using h1A
        · change posTrace k (litId k c.neg2) ∈ Function.update Δ0 setA A setA
          simpa using h2A
        · change posTrace k (litId k c.pos) ∈ Function.update Δ0 setA A globalSetVar
          simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using hposT
      have hsat :
          QFFormula.satisfies (assignBinders ρ0 hornStepRule.binders ts) hornStepRule.step := by
        obtain ⟨he0, he1, he2, he3⟩ := assignBinders_hornStep ρ0 ts
        simp only [hornStepRule, QFFormula.satisfies_and, QFFormula.satisfies_or,
          QFFormula.satisfies_neg, QFFormula.satisfies_next, satisfies_propEq_iff,
          QFFormula.satisfies_atom, shiftEnv_apply, shiftTrace_apply, Nat.zero_add]
        rw [he0, he1, he2, he3]
        simp only [ts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        refine ⟨⟨apClause_at_one_clause k c, apClause_at_one_pos k _,
          apClause_at_one_pos k _, apClause_at_one_pos k _⟩, Or.inl ?_⟩
        refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
        · rw [pos_mem_posTrace, neg1_mem_clauseTrace]
        · rw [pos_mem_posTrace, neg2_mem_clauseTrace]
        · rw [pos_mem_posTrace, pos_mem_clauseTrace]
      exact hstepA ts hts hsat (by decide)
    cases hpos : c.pos with
    | var v =>
      rw [hpos] at hp_f hposA
      simp only [HornLit.eval_var, α, decide_eq_false_iff_not] at hp_f
      exact hp_f hposA
    | top =>
      rw [hpos] at hp_f
      simp [HornLit.eval_top] at hp_f
    | bot =>
      rw [hpos] at hposA
      simp only [litId] at hposA
      apply hcons (posTrace k (k + 2)) hposA (negTrace k (k + 2)) hneg_bot_mem
      refine ⟨?_, fun n ↦ ?_⟩
      · obtain ⟨m, hm, htb⟩ := exists_testBit_hornWidth (k := k) (id := k + 2) (by omega) le_rfl
        refine ⟨m + 1, ?_⟩
        rw [pos_mem_posTrace]
        exact ⟨Nat.succ_ne_zero m, by simpa [Nat.min_eq_left (by omega : m ≤ hornWidth k - 1)]⟩
      · rw [pos_mem_posTrace, neg1_mem_negTrace]
  · rintro ⟨α, hα⟩
    let S : Set Trace :=
      { t | (∃ id, 1 ≤ id ∧ id ≤ k + 2 ∧ evalLitId α k id = true ∧ t = posTrace k id) ∨
            (∃ id, 1 ≤ id ∧ id ≤ k + 2 ∧ evalLitId α k id = false ∧ t = negTrace k id) }
    have hSsubT : S ⊆ T := by
      rintro t (⟨id, h1, h2, _, rfl⟩ | ⟨id, h1, h2, _, rfl⟩)
      · rw [mem_traces_hornToTree_iff]; left; exact ⟨id, h1, h2, rfl⟩
      · rw [mem_traces_hornToTree_iff]; right; left; exact ⟨id, h1, h2, rfl⟩
    have hSinit : hornInitRule.Holds ρ0 Δ0 setA S := by
      intro ts hts hsat _
      let t0 : Trace := ts ⟨0, by decide⟩
      have h0T : t0 ∈ T := by
        have h := hts ⟨0, by decide⟩
        change t0 ∈ Function.update Δ0 setA S globalSetVar at h
        simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using h
      have hsat0 : apInit ∈ t0 1 := by
        let ts' : Fin 1 → Trace := ts
        have hsat' : QFFormula.satisfies (assignBinders ρ0 [(0, globalSetVar)] ts')
            (.next (.atom apInit 0)) := hsat
        rw [assignBinders_cons, assignBinders_nil] at hsat'
        simp only [QFFormula.satisfies_next, QFFormula.satisfies_atom, shiftEnv_apply,
          shiftTrace_apply, Nat.zero_add, Function.update_self] at hsat'
        exact hsat'
      change t0 ∈ S
      rw [mem_traces_hornToTree_iff] at h0T
      rcases h0T with ⟨id, h1, h2, heq⟩ | ⟨id, h1, h2, heq⟩ | ⟨c, _, heq⟩
      · rw [heq, apInit_at_one_pos] at hsat0
        subst hsat0
        left
        refine ⟨k + 1, by omega, by omega, ?_, heq⟩
        simp [evalLitId]
      · rw [heq, apInit_at_one_neg] at hsat0
        subst hsat0
        right
        refine ⟨k + 2, by omega, by omega, ?_, heq⟩
        have h1' : ¬(k + 1 < k) := by omega
        simp [evalLitId, h1']
      · rw [heq] at hsat0
        exact absurd hsat0 (apInit_at_one_clause k c)
    have hSstep : hornStepRule.Holds ρ0 Δ0 setA S := by
      intro ts hts hsat _
      let ts4 : Fin 4 → Trace := fun i ↦ ts i
      have h0T : ts4 0 ∈ T := by
        have h := hts ⟨0, by decide⟩
        change ts4 0 ∈ Function.update Δ0 setA S globalSetVar at h
        simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using h
      have h1S : ts4 1 ∈ S := by
        have h := hts ⟨1, by decide⟩
        change ts4 1 ∈ Function.update Δ0 setA S setA at h
        simpa using h
      have h2S : ts4 2 ∈ S := by
        have h := hts ⟨2, by decide⟩
        change ts4 2 ∈ Function.update Δ0 setA S setA at h
        simpa using h
      have h3T : ts4 3 ∈ T := by
        have h := hts ⟨3, by decide⟩
        change ts4 3 ∈ Function.update Δ0 setA S globalSetVar at h
        simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using h
      obtain ⟨he0, he1, he2, he3⟩ := assignBinders_hornStep ρ0 ts4
      have hsat' :
          QFFormula.satisfies (assignBinders ρ0 hornStepRule.binders ts4) hornStepRule.step := hsat
      simp only [hornStepRule, QFFormula.satisfies_and, QFFormula.satisfies_or,
        QFFormula.satisfies_neg, QFFormula.satisfies_next, satisfies_propEq_iff,
        QFFormula.satisfies_atom, shiftEnv_apply, shiftTrace_apply, Nat.zero_add] at hsat'
      rw [he0, he1, he2, he3] at hsat'
      rcases hsat' with ⟨⟨hcl0, _, _, hncl3⟩, hdisj⟩
      rw [mem_traces_hornToTree_iff] at h0T
      rcases h0T with ⟨_, _, _, heq0⟩ | ⟨_, _, _, heq0⟩ | ⟨c, hc, heq0⟩
      · rw [heq0] at hcl0; exact absurd hcl0 (apClause_at_one_pos k _)
      · rw [heq0] at hcl0; exact absurd hcl0 (apClause_at_one_neg k _)
      · have hcr := hwf c hc
        have hcsat := hα c hc
        simp only [HornClause3.eval_eq, Bool.or_eq_true, Bool.not_eq_true'] at hcsat
        have h_pos_match : ∀ t ∈ T, apClause ∉ t 1 → ∀ id, 1 ≤ id → id ≤ k + 2 →
            (∀ n, apPos ∈ t n ↔
              (n ≠ 0 ∧ id.testBit (min (n - 1) (hornWidth k - 1)) = true)) →
            t = posTrace k id := by
          intro t ht hncl id h1 h2 hiff
          rw [mem_traces_hornToTree_iff] at ht
          rcases ht with ⟨id', _, h2', rfl⟩ | ⟨id', _, _, rfl⟩ | ⟨c', _, rfl⟩
          · have : id' = id := (pos_eq_id_iff h2' h2).mp fun n ↦ by
              simpa [pos_mem_posTrace] using hiff n
            subst this; rfl
          · obtain ⟨m, hm, htb⟩ := exists_testBit_hornWidth h1 h2
            have hmem := (hiff (m + 1)).mpr
              ⟨Nat.succ_ne_zero m, by simpa [Nat.min_eq_left (by omega : m ≤ hornWidth k - 1)]⟩
            exact absurd hmem (pos_not_mem_negTrace k id' (m + 1))
          · exact absurd (apClause_at_one_clause k c') hncl
        have h_neg_match : ∀ t ∈ T, apClause ∉ t 1 → ∀ id, 1 ≤ id → id ≤ k + 2 →
            (∀ n, apNeg1 ∈ t n ↔
              (n ≠ 0 ∧ id.testBit (min (n - 1) (hornWidth k - 1)) = true)) →
            t = negTrace k id := by
          intro t ht hncl id h1 h2 hiff
          rw [mem_traces_hornToTree_iff] at ht
          rcases ht with ⟨id', _, _, rfl⟩ | ⟨id', _, h2', rfl⟩ | ⟨c', _, rfl⟩
          · obtain ⟨m, hm, htb⟩ := exists_testBit_hornWidth h1 h2
            have hmem := (hiff (m + 1)).mpr
              ⟨Nat.succ_ne_zero m, by simpa [Nat.min_eq_left (by omega : m ≤ hornWidth k - 1)]⟩
            exact absurd hmem (neg1_not_mem_posTrace k id' (m + 1))
          · have : id' = id := (pos_eq_id_iff h2' h2).mp fun n ↦ by
              simpa [neg1_mem_negTrace] using hiff n
            subst this; rfl
          · exact absurd (apClause_at_one_clause k c') hncl
        have hS_pos_val : ∀ id, 1 ≤ id → id ≤ k + 2 → posTrace k id ∈ S →
            evalLitId α k id = true := by
          rintro id h1 h2 (⟨id', _, h2', hval, heq⟩ | ⟨id', _, _, _, heq⟩)
          · have : id = id' := (pos_eq_id_iff h2 h2').mp fun n ↦ by
              have := congrArg (fun tr ↦ apPos ∈ tr n) heq
              simpa [pos_mem_posTrace] using this
            rwa [this]
          · obtain ⟨m, hm, htb⟩ := exists_testBit_hornWidth h1 h2
            have hmem : apPos ∈ posTrace k id (m + 1) := by
              rw [pos_mem_posTrace]
              exact ⟨Nat.succ_ne_zero m,
                by simpa [Nat.min_eq_left (by omega : m ≤ hornWidth k - 1)]⟩
            rw [heq] at hmem
            exact absurd hmem (pos_not_mem_negTrace k id' (m + 1))
        have hS_neg_val : ∀ id, 1 ≤ id → id ≤ k + 2 → negTrace k id ∈ S →
            evalLitId α k id = false := by
          rintro id h1 h2 (⟨id', _, _, _, heq⟩ | ⟨id', _, h2', hval, heq⟩)
          · obtain ⟨m, hm, htb⟩ := exists_testBit_hornWidth h1 h2
            have hmem : apNeg1 ∈ negTrace k id (m + 1) := by
              rw [neg1_mem_negTrace]
              exact ⟨Nat.succ_ne_zero m,
                by simpa [Nat.min_eq_left (by omega : m ≤ hornWidth k - 1)]⟩
            rw [heq] at hmem
            exact absurd hmem (neg1_not_mem_posTrace k id' (m + 1))
          · have : id = id' := (pos_eq_id_iff h2 h2').mp fun n ↦ by
              have := congrArg (fun tr ↦ apNeg1 ∈ tr n) heq
              simpa [neg1_mem_negTrace] using this
            rwa [this]
        have hncl1 : apClause ∉ ts4 1 1 := by
          rcases h1S with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
          · rw [heq]; exact apClause_at_one_pos k _
          · rw [heq]; exact apClause_at_one_neg k _
        have hncl2 : apClause ∉ ts4 2 1 := by
          rcases h2S with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
          · rw [heq]; exact apClause_at_one_pos k _
          · rw [heq]; exact apClause_at_one_neg k _
        rw [heq0] at hdisj
        change ts4 3 ∈ S
        rcases hdisj with ⟨hm1, hm2, hm3⟩ | ⟨hm1, hm2, hm3⟩ | ⟨hm1, hm2, hm3⟩
        · have ht1 : ts4 1 = posTrace k (litId k c.neg1) :=
            h_pos_match (ts4 1) (hSsubT h1S) hncl1 _ (litId_ge_one k _) (litId_le hcr.1)
              (fun n ↦ by rw [hm1 n, neg1_mem_clauseTrace])
          have ht2 : ts4 2 = posTrace k (litId k c.neg2) :=
            h_pos_match (ts4 2) (hSsubT h2S) hncl2 _ (litId_ge_one k _) (litId_le hcr.2.1)
              (fun n ↦ by rw [hm2 n, neg2_mem_clauseTrace])
          have ht3 : ts4 3 = posTrace k (litId k c.pos) :=
            h_pos_match (ts4 3) h3T hncl3 _ (litId_ge_one k _) (litId_le hcr.2.2)
              (fun n ↦ by rw [hm3 n, pos_mem_clauseTrace])
          have hv1 : c.neg1.eval α = true := by
            rw [← evalLitId_litId α hcr.1]
            exact hS_pos_val _ (litId_ge_one k _) (litId_le hcr.1) (ht1 ▸ h1S)
          have hv2 : c.neg2.eval α = true := by
            rw [← evalLitId_litId α hcr.2.1]
            exact hS_pos_val _ (litId_ge_one k _) (litId_le hcr.2.1) (ht2 ▸ h2S)
          have hvp : c.pos.eval α = true := by simp_all
          left
          exact ⟨litId k c.pos, litId_ge_one k _, litId_le hcr.2.2,
            by rw [evalLitId_litId α hcr.2.2, hvp], ht3⟩
        · have ht1 : ts4 1 = posTrace k (litId k c.neg1) :=
            h_pos_match (ts4 1) (hSsubT h1S) hncl1 _ (litId_ge_one k _) (litId_le hcr.1)
              (fun n ↦ by rw [hm1 n, neg1_mem_clauseTrace])
          have ht2 : ts4 2 = negTrace k (litId k c.pos) :=
            h_neg_match (ts4 2) (hSsubT h2S) hncl2 _ (litId_ge_one k _) (litId_le hcr.2.2)
              (fun n ↦ by rw [hm2 n, pos_mem_clauseTrace])
          have ht3 : ts4 3 = negTrace k (litId k c.neg2) :=
            h_neg_match (ts4 3) h3T hncl3 _ (litId_ge_one k _) (litId_le hcr.2.1)
              (fun n ↦ by rw [hm3 n, neg2_mem_clauseTrace])
          have hv1 : c.neg1.eval α = true := by
            rw [← evalLitId_litId α hcr.1]
            exact hS_pos_val _ (litId_ge_one k _) (litId_le hcr.1) (ht1 ▸ h1S)
          have hvp : c.pos.eval α = false := by
            rw [← evalLitId_litId α hcr.2.2]
            exact hS_neg_val _ (litId_ge_one k _) (litId_le hcr.2.2) (ht2 ▸ h2S)
          have hv2 : c.neg2.eval α = false := by simp_all
          right
          exact ⟨litId k c.neg2, litId_ge_one k _, litId_le hcr.2.1,
            by rw [evalLitId_litId α hcr.2.1, hv2], ht3⟩
        · have ht1 : ts4 1 = posTrace k (litId k c.neg2) :=
            h_pos_match (ts4 1) (hSsubT h1S) hncl1 _ (litId_ge_one k _) (litId_le hcr.2.1)
              (fun n ↦ by rw [hm1 n, neg2_mem_clauseTrace])
          have ht2 : ts4 2 = negTrace k (litId k c.pos) :=
            h_neg_match (ts4 2) (hSsubT h2S) hncl2 _ (litId_ge_one k _) (litId_le hcr.2.2)
              (fun n ↦ by rw [hm2 n, pos_mem_clauseTrace])
          have ht3 : ts4 3 = negTrace k (litId k c.neg1) :=
            h_neg_match (ts4 3) h3T hncl3 _ (litId_ge_one k _) (litId_le hcr.1)
              (fun n ↦ by rw [hm3 n, neg1_mem_clauseTrace])
          have hv2 : c.neg2.eval α = true := by
            rw [← evalLitId_litId α hcr.2.1]
            exact hS_pos_val _ (litId_ge_one k _) (litId_le hcr.2.1) (ht1 ▸ h1S)
          have hvp : c.pos.eval α = false := by
            rw [← evalLitId_litId α hcr.2.2]
            exact hS_neg_val _ (litId_ge_one k _) (litId_le hcr.2.2) (ht2 ▸ h2S)
          have hv1 : c.neg1.eval α = false := by simp_all
          right
          exact ⟨litId k c.neg1, litId_ge_one k _, litId_le hcr.1,
            by rw [evalLitId_litId α hcr.1, hv1], ht3⟩
    have hAsubS : A ⊆ S := by
      apply Set.sInter_subset_of_mem
      refine ⟨hSsubT, fun r hr ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hSinit
      · exact hSstep
    intro t₁ ht₁ t₂ ht₂ ⟨⟨n₀, hn₀⟩, hiff⟩
    have h1S := hAsubS ht₁
    have h2S := hAsubS ht₂
    rcases h1S with ⟨id₁, h1, h2, hv1, rfl⟩ | ⟨id₁, _, _, _, rfl⟩
    · rcases h2S with ⟨id₂, _, _, _, rfl⟩ | ⟨id₂, _, h2', hv2, rfl⟩
      · have := (hiff n₀).mp hn₀
        exact neg1_not_mem_posTrace k id₂ n₀ this
      · have heq : id₁ = id₂ := (pos_eq_id_iff h2 h2').mp fun n ↦ by
          simpa [pos_mem_posTrace, neg1_mem_negTrace] using hiff n
        rw [heq, hv2] at hv1
        cases hv1
    · exact pos_not_mem_negTrace k id₁ n₀ hn₀

/-! ### Verified Counterexample to the Unguarded Formula in `main.tex:491` -/

/-- The empty Horn formula `⟨0, []⟩` is trivially satisfiable. -/
theorem emptyHorn_mem_hornSAT3 : (⟨0, []⟩ : HornFormula3) ∈ HornSAT3 := by
  exact ⟨(fun _ h ↦ by cases h), ⟨fun _ ↦ false, fun _ h ↦ by cases h⟩⟩

/-- **Disproof witness for `main.tex:491`**: without the `◇ pos_π` guard, `phiHornRaw` evaluates
to `False` even on `hornToTree ⟨0, []⟩`, because `negTrace 0 2 ∈ A` has `pos ≡ false` and
`posTrace 0 1 ∈ A` has `neg₁ ≡ false`, so `□(pos_π ↔ neg_{1,π'})` holds vacuously. -/
theorem hornToTree_empty_not_models_phiHornRaw :
    ¬ phiHornRaw.models (hornToTree ⟨0, []⟩) := by
  set K := hornToTree ⟨0, []⟩
  set T := K.traces
  set ρ0 := Formula.emptyTraceEnv
  set Δ0 := Formula.initSetEnv T
  have hΔ0 : ∀ Y, Δ0 Y ⊆ T := by
    intro Y
    by_cases hY : Y = globalSetVar
    · subst hY; simp [Δ0, Formula.initSetEnv_global]
    · simp [Δ0, Formula.initSetEnv_of_ne _ hY]
  let A := fixpointLfp T ρ0 Δ0 setA [hornInitRule, hornStepRule]
  simp only [FpFormula.models_iff, phiHornRaw]
  rw [FpFormula.satisfies_fixpoint_iff hΔ0]
  simp only [FpFormula.satisfies_forallTrace, FpFormula.satisfies_qf, Function.update_self,
    QFFormula.satisfies_neg, satisfies_propEq_iff, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  intro hfor
  have hinitA : hornInitRule.Holds ρ0 Δ0 setA A :=
    rulesHold_fixpointLfp T ρ0 Δ0 setA [hornInitRule, hornStepRule] hornInitRule (by simp)
  have hpos1 : posTrace 0 1 ∈ A := by
    have hmemT : posTrace 0 1 ∈ T := by
      rw [mem_traces_hornToTree_iff]; left; exact ⟨1, by omega, by omega, rfl⟩
    exact hinitA (fun _ ↦ posTrace 0 1) (fun i ↦ by
      fin_cases i
      change posTrace 0 1 ∈ Function.update Δ0 setA A globalSetVar
      simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using hmemT)
      (by simp [hornInitRule, assignBinders_cons, assignBinders_nil, shiftEnv_apply,
        shiftTrace_apply, apInit_at_one_pos])
      (by decide)
  have hneg2 : negTrace 0 2 ∈ A := by
    have hmemT : negTrace 0 2 ∈ T := by
      rw [mem_traces_hornToTree_iff]; right; left; exact ⟨2, by omega, by omega, rfl⟩
    exact hinitA (fun _ ↦ negTrace 0 2) (fun i ↦ by
      fin_cases i
      change negTrace 0 2 ∈ Function.update Δ0 setA A globalSetVar
      simpa [Δ0, Formula.initSetEnv_apply, setA, globalSetVar_eq] using hmemT)
      (by simp [hornInitRule, assignBinders_cons, assignBinders_nil, shiftEnv_apply,
        shiftTrace_apply, apInit_at_one_neg])
      (by decide)
  exact hfor (negTrace 0 2) hneg2 (posTrace 0 1) hpos1 fun n ↦
    ⟨fun h ↦ absurd h (pos_not_mem_negTrace 0 2 n),
     fun h ↦ absurd h (neg1_not_mem_posTrace 0 1 n)⟩

end Papers.arxiv_2601_12361
