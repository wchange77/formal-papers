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

public import Papers.arxiv_2601_12361.StarTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair

/-!
# CNF Star-Tree Encoding and Section 5 Hyper²LTL Formulas

This module defines the Section 5 star-tree encoding `cnfToTree` of a relabeled CNF partitioned
into `k + 1` alternating blocks, proves its polynomial-time computability
(`computableInPolyTime_cnfToTree`) and atomic-proposition trace characterizations, and defines the
closed `Σ_k`- and `Π_k`-Hyper²LTL formulas `phiSigmaTree k` and `phiPiTree k`.

## Main definitions

* `cnfToTree`: uniform star-tree encoding of a relabeled CNF with `k + 1` blocks.
* `phiSigmaTree`, `phiPiTree`: closed `Σ_k` and `Π_k` Hyper²LTL formulas for Theorem
  `proofs:hierarchycomplete:complete`.

## Main results

* `cnfToTree_isTreeShaped`: `cnfToTree` always produces a tree-shaped Kripke structure.
* `phiSigmaTree_isSigmaK`, `phiPiTree_isPiK`: exact alternation counts and closure.
* `computableInPolyTime_cnfToTree`: `cnfToTree` is computable in polynomial time.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Turing.MultiTapeTM

/-! ### Atomic Propositions and CNF Star-Tree Encoding -/

/-- Sentinel trace tag (ensures nonemptiness of every truth-assignment set). -/
@[expose] def htApSent : ℕ := 0
/-- Variable trace tag. -/
@[expose] def htApVar : ℕ := 1
/-- Clause trace tag. -/
@[expose] def htApClause : ℕ := 2
/-- Literal trace tag. -/
@[expose] def htApLit : ℕ := 3
/-- Positive literal tag. -/
@[expose] def htApPos : ℕ := 4
/-- Negative literal tag. -/
@[expose] def htApNeg : ℕ := 5
/-- Variable binary-bit atomic proposition. -/
@[expose] def htApVarBit : ℕ := 6
/-- Clause binary-bit atomic proposition. -/
@[expose] def htApClauseBit : ℕ := 7
/-- Quantifier-block tag `b ∈ {0, ..., k}`. -/
@[expose] def htApBlock (b : ℕ) : ℕ := 8 + b

/-- Value of `htApVar`. -/
theorem htApVar_eq : htApVar = 1 := rfl
/-- Value of `htApClause`. -/
theorem htApClause_eq : htApClause = 2 := rfl
/-- Value of `htApLit`. -/
theorem htApLit_eq : htApLit = 3 := rfl
/-- Value of `htApPos`. -/
theorem htApPos_eq : htApPos = 4 := rfl
/-- Value of `htApNeg`. -/
theorem htApNeg_eq : htApNeg = 5 := rfl
/-- Value of `htApBlock`. -/
theorem htApBlock_eq (b : ℕ) : htApBlock b = 8 + b := rfl

/-- Helper computing `min (j / m) r` without division for fixed block count `r`. -/
@[expose]
def blockOfCert (m j : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | r + 1, b => if j < (b + 1) * m then b else blockOfCert m j r (b + 1)

theorem blockOfCert_eq (m j r b : ℕ) (hm : 1 ≤ m) (hge : b * m ≤ j) :
    blockOfCert m j r b = min (j / m) (b + r) := by
  induction r generalizing b with
  | zero =>
    simp only [blockOfCert, Nat.add_zero]
    have : b ≤ j / m := (Nat.le_div_iff_mul_le (by omega)).mpr hge
    omega
  | succ r ih =>
    simp only [blockOfCert]
    split_ifs with hlt
    · have hle : b ≤ j / m := (Nat.le_div_iff_mul_le (by omega)).mpr hge
      have hlt' : j / m < b + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      omega
    · rw [ih (b + 1) (by omega)]
      congr 1; omega

/-- Block index `0..k` assigned to a Cook–Levin variable index `u`: certificate variable `cert j`
(`u = Nat.pair 1 j` with `j < (k + 1) * m`) goes to block `j / m`, and all auxiliary variables go
to the final block `k`. -/
@[expose]
def blockOfVar (k m u : ℕ) : ℕ :=
  if u.unpair.1 = 1 ∧ u.unpair.2 < (k + 1) * m then
    blockOfCert m u.unpair.2 k 0
  else
    k

theorem blockOfVar_lt (k m u : ℕ) (hm : 1 ≤ m) : blockOfVar k m u < k + 1 := by
  unfold blockOfVar
  split_ifs with h
  · rw [blockOfCert_eq m u.unpair.2 k 0 hm (by omega)]
    omega
  · omega

theorem blockOfVar_pair_one {k m j : ℕ} (hm : 1 ≤ m) (hj : j < (k + 1) * m) :
    blockOfVar k m (Nat.pair 1 j) = j / m := by
  simp only [blockOfVar, Nat.unpair_pair, true_and, hj, ↓reduceIte]
  rw [blockOfCert_eq m j k 0 hm (by omega)]
  have : j / m < k + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj
  omega

theorem blockOfVar_pair_zero (k m x : ℕ) : blockOfVar k m (Nat.pair 0 x) = k := by
  simp [blockOfVar]

/-- Explicit formula for `blockOfVar`. -/
theorem blockOfVar_eq (k m u : ℕ) :
    blockOfVar k m u =
      if u.unpair.1 = 1 ∧ u.unpair.2 < (k + 1) * m then
        blockOfCert m u.unpair.2 k 0
      else k := rfl

/-- Uniform branch of length `B + 2`: time `1` carries `tag`, times `2..B+1` carry binary bits of
`x1` on `ap1` (and optionally `x2` on `ap2`), and time `B + 2` stutters `[]`. -/
@[expose]
def htBitBranch (B : ℕ) (tag : List ℕ) (ap1 x1 : ℕ) (ap2 : Option (ℕ × ℕ)) : FinTrace :=
  tag ::
    (((List.range B).map fun j ↦
      (if x1.testBit j then [ap1] else []) ++
      match ap2 with
      | none => []
      | some (a2, x2) => if x2.testBit j then [a2] else []) ++ [[]])

theorem length_htBitBranch (B : ℕ) (tag : List ℕ) (ap1 x1 : ℕ) (ap2 : Option (ℕ × ℕ)) :
    (htBitBranch B tag ap1 x1 ap2).length = B + 2 := by
  simp [htBitBranch]

/-- Sentinel trace branch guaranteeing nonemptiness of every truth-assignment set. -/
@[expose]
def htSentBranch (B : ℕ) : FinTrace :=
  [htApSent] :: List.replicate (B + 1) []

/-- Variable trace branch for variable index `u`. -/
@[expose]
def htVarBranch (B u : ℕ) : FinTrace :=
  htBitBranch B [htApVar] htApVarBit u none

/-- Clause trace branch for clause index `cIdx`. -/
@[expose]
def htClauseBranch (B cIdx : ℕ) : FinTrace :=
  htBitBranch B [htApClause] htApClauseBit cIdx none

/-- Literal trace branch for literal `(u, sign)` in clause `cIdx` assigned to block `b`. -/
@[expose]
def htLitBranch (B cIdx u : ℕ) (sign : Bool) (b : ℕ) : FinTrace :=
  htBitBranch B [htApLit, if sign then htApPos else htApNeg, htApBlock b]
    htApClauseBit cIdx (some (htApVarBit, u))

/-- Infinite sentinel trace. -/
@[expose] def htSentTrace (B : ℕ) : Trace := FinTrace.toTrace ([] :: htSentBranch B)
/-- Infinite variable trace for variable index `u`. -/
@[expose] def htVarTrace (B u : ℕ) : Trace := FinTrace.toTrace ([] :: htVarBranch B u)
/-- Infinite clause trace for clause index `cIdx`. -/
@[expose] def htClauseTrace (B cIdx : ℕ) : Trace := FinTrace.toTrace ([] :: htClauseBranch B cIdx)
/-- Infinite literal trace for literal `(u, sign)` in clause `cIdx` and block `b`. -/
@[expose] def htLitTrace (B cIdx u : ℕ) (sign : Bool) (b : ℕ) : Trace :=
  FinTrace.toTrace ([] :: htLitBranch B cIdx u sign b)

/-- Raw relabeled CNF (clauses of unary variable indices and polarities). -/
abbrev RawCNF := List (List (ℕ × Bool))

/-- Framed binary encoding of `RawCNF` with unary variable indices. -/
@[expose]
def encRawCNF : RawCNF ↪ List Bool :=
  encList (encList (encPair encUnary encBool))

/-- All branches of the Section 5 star tree for relabeled CNF `clauses` with block count `k + 1`,
block width `m`, and bit width `B`. -/
@[expose]
def cnfBranches (k m B : ℕ) (clauses : RawCNF) : List FinTrace :=
  let varIds : List ℕ :=
    ((List.range ((k + 1) * m)).map (Nat.pair 1)) ++
      (clauses.flatten.map Prod.fst)
  let varBranches := varIds.map (htVarBranch B)
  let clauseBranches := (List.range clauses.length).map (htClauseBranch B)
  let litBranches :=
    clauses.zipIdx.flatMap fun p ↦
      p.1.map fun l ↦ htLitBranch B p.2 l.1 l.2 (blockOfVar k m l.1)
  htSentBranch B :: (varBranches ++ (clauseBranches ++ litBranches))

/-- The Section 5 star tree encoding a relabeled CNF `clauses` with `k + 1` alternating blocks. -/
@[expose]
def cnfToTree (k m B : ℕ) (clauses : RawCNF) : KripkeStructure :=
  starTree (B + 2) (cnfBranches k m B clauses)

/-- Explicit formula for `encRawCNF`. -/
theorem encRawCNF_eq : encRawCNF = encList (encList (encPair encUnary encBool)) := rfl

/-- Explicit formula for `cnfBranches`. -/
theorem cnfBranches_eq (k m B : ℕ) (clauses : RawCNF) :
    cnfBranches k m B clauses =
      htSentBranch B ::
        (((((List.range ((k + 1) * m)).map (Nat.pair 1)) ++
            (clauses.flatten.map Prod.fst)).map (htVarBranch B)) ++
          (((List.range clauses.length).map (htClauseBranch B)) ++
            (clauses.zipIdx.flatMap fun p ↦
              p.1.map fun l ↦ htLitBranch B p.2 l.1 l.2 (blockOfVar k m l.1)))) := rfl

/-- Explicit formula for `cnfToTree`. -/
theorem cnfToTree_eq (k m B : ℕ) (clauses : RawCNF) :
    cnfToTree k m B clauses = starTree (B + 2) (cnfBranches k m B clauses) := rfl

theorem cnfBranches_len (k m B : ℕ) (clauses : RawCNF) :
    ∀ b ∈ cnfBranches k m B clauses, b.length = B + 2 := by
  intro b hb
  simp only [cnfBranches, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hb
  rcases hb with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · simp [htSentBranch]
  · exact length_htBitBranch ..
  · exact length_htBitBranch ..
  · exact length_htBitBranch ..

theorem cnfToTree_isTreeShaped (k m B : ℕ) (clauses : RawCNF) :
    (cnfToTree k m B clauses).IsTreeShaped :=
  starTree_isTreeShaped (by omega) (by simp [cnfBranches]) (cnfBranches_len k m B clauses)

/-! ### Atomic-Proposition Characterizations of Star-Tree Traces -/

private theorem htBitBranch_toTrace_at1 (B : ℕ) (tag : List ℕ) (ap1 x1 : ℕ)
    (ap2 : Option (ℕ × ℕ)) (a : ℕ) :
    a ∈ FinTrace.toTrace ([] :: htBitBranch B tag ap1 x1 ap2) 1 ↔ a ∈ tag := by
  simp [FinTrace.mem_toTrace_iff, htBitBranch]

private theorem htBitBranch_toTrace_bit (B : ℕ) (tag : List ℕ) (ap1 x1 : ℕ)
    (ap2 : Option (ℕ × ℕ)) (a : ℕ) (ha_tag : a ∉ tag) (n : ℕ) :
    a ∈ FinTrace.toTrace ([] :: htBitBranch B tag ap1 x1 ap2) n ↔
      ∃ j < B, n = j + 2 ∧
        ((x1.testBit j = true ∧ a = ap1) ∨
          ∃ a2 x2, ap2 = some (a2, x2) ∧ x2.testBit j = true ∧ a = a2) := by
  have hlen : ([] :: htBitBranch B tag ap1 x1 ap2).length - 1 = B + 2 := by
    simp [htBitBranch]
  simp only [FinTrace.mem_toTrace_iff, hlen]
  match n with
  | 0 => simp [htBitBranch]
  | 1 => simp [htBitBranch, ha_tag]
  | j + 2 =>
    simp only [htBitBranch]
    by_cases hj : j < B
    · have hmin : min (j + 2) (B + 2) = j + 2 := by omega
      rw [hmin]
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
      constructor
      · intro h
        refine ⟨j, hj, rfl, ?_⟩
        rw [List.mem_append] at h
        rcases h with h1 | h2
        · left; split_ifs at h1 with hb <;> simp_all
        · right
          cases ap2 with
          | none => simp at h2
          | some p =>
            dsimp only at h2
            refine ⟨p.1, p.2, rfl, ?_⟩
            split_ifs at h2 with hb <;> simp_all
      · rintro ⟨j', hj', heq, h⟩
        have : j' = j := by omega
        subst this
        rw [List.mem_append]
        rcases h with ⟨hb, rfl⟩ | ⟨a2, x2, rfl, hb, rfl⟩
        · left; simp [hb]
        · right; simp [hb]
    · have hmin : min (j + 2) (B + 2) = B + 2 := by omega
      rw [hmin]
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton,
        List.not_mem_nil, false_iff, not_exists, not_and]
      intro j' hj' heq; omega

theorem htSentTrace_mem (B n a : ℕ) :
    a ∈ htSentTrace B n ↔ n = 1 ∧ a = htApSent := by
  have hlen : ([] :: htSentBranch B).length - 1 = B + 2 := by simp [htSentBranch]
  simp only [htSentTrace, FinTrace.mem_toTrace_iff, hlen]
  match n with
  | 0 => simp [htSentBranch]
  | 1 => simp [htSentBranch]
  | j + 2 =>
    have hmin : min (j + 2) (B + 2) = min j B + 2 := by omega
    rw [hmin]
    simp only [htSentBranch, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_replicate]
    simp

theorem htVarTrace_at1 (B u a : ℕ) : a ∈ htVarTrace B u 1 ↔ a = htApVar := by
  simpa [htVarTrace, htVarBranch] using htBitBranch_toTrace_at1 B [htApVar] htApVarBit u none a

theorem htClauseTrace_at1 (B c a : ℕ) : a ∈ htClauseTrace B c 1 ↔ a = htApClause := by
  simpa [htClauseTrace, htClauseBranch] using
    htBitBranch_toTrace_at1 B [htApClause] htApClauseBit c none a

theorem htLitTrace_at1 (B c u : ℕ) (s : Bool) (b a : ℕ) :
    a ∈ htLitTrace B c u s b 1 ↔
      a = htApLit ∨ a = (if s then htApPos else htApNeg) ∨ a = htApBlock b := by
  simpa [htLitTrace, htLitBranch, List.mem_cons] using
    htBitBranch_toTrace_at1 B [htApLit, if s then htApPos else htApNeg, htApBlock b]
      htApClauseBit c (some (htApVarBit, u)) a

theorem htVarTrace_varBit (B u n : ℕ) :
    htApVarBit ∈ htVarTrace B u n ↔ ∃ j < B, n = j + 2 ∧ u.testBit j = true := by
  rw [htVarTrace, htVarBranch, htBitBranch_toTrace_bit]
  · simp
  · decide

theorem htClauseTrace_clauseBit (B c n : ℕ) :
    htApClauseBit ∈ htClauseTrace B c n ↔ ∃ j < B, n = j + 2 ∧ c.testBit j = true := by
  rw [htClauseTrace, htClauseBranch, htBitBranch_toTrace_bit]
  · simp
  · decide

theorem htLitTrace_clauseBit (B c u : ℕ) (s : Bool) (b n : ℕ) :
    htApClauseBit ∈ htLitTrace B c u s b n ↔ ∃ j < B, n = j + 2 ∧ c.testBit j = true := by
  rw [htLitTrace, htLitBranch, htBitBranch_toTrace_bit]
  · simp [htApClauseBit, htApVarBit]
  · cases s <;> simp [htApLit, htApPos, htApNeg, htApBlock, htApClauseBit] <;> omega

theorem htLitTrace_varBit (B c u : ℕ) (s : Bool) (b n : ℕ) :
    htApVarBit ∈ htLitTrace B c u s b n ↔ ∃ j < B, n = j + 2 ∧ u.testBit j = true := by
  rw [htLitTrace, htLitBranch, htBitBranch_toTrace_bit]
  · simp [htApClauseBit, htApVarBit]
  · cases s <;> simp [htApLit, htApPos, htApNeg, htApBlock, htApVarBit] <;> omega

theorem nat_eq_of_testBit_lt_ht {B x y : ℕ} (hx : x < 2 ^ B) (hy : y < 2 ^ B)
    (h : ∀ j < B, x.testBit j = y.testBit j) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < B
  · exact h j hj
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem htVarTrace_injective {B u₁ u₂ : ℕ} (h₁ : u₁ < 2 ^ B) (h₂ : u₂ < 2 ^ B)
    (heq : htVarTrace B u₁ = htVarTrace B u₂) : u₁ = u₂ := by
  refine nat_eq_of_testBit_lt_ht h₁ h₂ fun j hj ↦ Bool.eq_iff_iff.mpr ?_
  have hmem : htApVarBit ∈ htVarTrace B u₁ (j + 2) ↔ htApVarBit ∈ htVarTrace B u₂ (j + 2) := by
    rw [heq]
  rw [htVarTrace_varBit, htVarTrace_varBit] at hmem
  simpa [hj] using hmem

theorem htSentTrace_ne_htVarTrace (B u : ℕ) : htSentTrace B ≠ htVarTrace B u := by
  intro h
  have h1 : htApSent ∈ htSentTrace B 1 := (htSentTrace_mem B 1 htApSent).mpr ⟨rfl, rfl⟩
  rw [h, htVarTrace_at1] at h1
  exact absurd h1 (by decide)

/-! ### Section 5 Formulas `phiSigmaTree` and `phiPiTree` -/

/-- Atomic proposition `a` holds at time step `1` on trace `π`. -/
@[expose] def htAt1 (π a : ℕ) : QFFormula := .next (.atom a π)

/-- Traces `π₁` and `π₂` agree on atomic proposition `a` at all time steps. -/
@[expose] def htSameBit (π₁ π₂ a : ℕ) : QFFormula :=
  QFFormula.globally π₁ (QFFormula.iff (.atom a π₁) (.atom a π₂))

/-- Satisfaction characterization of `htAt1`. -/
theorem satisfies_htAt1_iff (ρ : ℕ → Trace) (π a : ℕ) :
    QFFormula.satisfies ρ (htAt1 π a) ↔ a ∈ ρ π 1 := by
  simp [htAt1, shiftEnv_apply, shiftTrace_apply]

/-- Satisfaction characterization of `htSameBit`. -/
theorem satisfies_htSameBit_iff (ρ : ℕ → Trace) (π₁ π₂ a : ℕ) :
    QFFormula.satisfies ρ (htSameBit π₁ π₂ a) ↔ ∀ n, a ∈ ρ π₁ n ↔ a ∈ ρ π₂ n := by
  simp [htSameBit, shiftEnv_apply, shiftTrace_apply]

/-- Finite disjunction of quantifier-free formulas (anchored at trace variable `1` if empty). -/
@[expose]
def htBigOr : List QFFormula → QFFormula
  | [] => QFFormula.bot 1
  | [φ] => φ
  | φ :: fs => .or φ (htBigOr fs)

theorem satisfies_htBigOr (ρ : ℕ → Trace) (fs : List QFFormula) :
    QFFormula.satisfies ρ (htBigOr fs) ↔ ∃ φ ∈ fs, QFFormula.satisfies ρ φ := by
  induction fs with
  | nil => simp [htBigOr]
  | cons φ fs ih =>
    cases fs with
    | nil => simp [htBigOr]
    | cons ψ fs =>
      simp only [htBigOr, QFFormula.satisfies_or, ih, List.mem_cons, exists_eq_or_imp]

theorem freeTraceVars_htBigOr (fs : List QFFormula) (v : ℕ) :
    v ∈ (htBigOr fs).freeTraceVars → v = 1 ∨ ∃ φ ∈ fs, v ∈ φ.freeTraceVars := by
  induction fs with
  | nil =>
    simp only [htBigOr, QFFormula.freeTraceVars_bot, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl) <;> exact Or.inl rfl
  | cons φ fs ih =>
    cases fs with
    | nil => intro h; exact Or.inr ⟨φ, List.mem_cons_self, h⟩
    | cons ψ fs =>
      simp only [htBigOr, QFFormula.freeTraceVars_or, List.mem_append]
      rintro (h | h)
      · exact Or.inr ⟨φ, List.mem_cons_self, h⟩
      · rcases ih h with rfl | ⟨χ, hχ, hv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨χ, .tail _ hχ, hv⟩

/-- First-order existential prefix `∃ p_b ∈ X_{b+1}` for blocks `b..b+m-1` (vars `3 + 2*b`). -/
@[expose]
def wrapExFrom (b : ℕ) : ℕ → Formula → Formula
  | 0, body => body
  | m + 1, body => .existsTrace (3 + 2 * b) (b + 1) (wrapExFrom (b + 1) m body)

/-- First-order universal prefix `∀ q_b ∈ X_{b+1}` for blocks `b..b+m-1` (vars `4 + 2*b`). -/
@[expose]
def wrapAllFrom (b : ℕ) : ℕ → Formula → Formula
  | 0, body => body
  | m + 1, body => .forallTrace (4 + 2 * b) (b + 1) (wrapAllFrom (b + 1) m body)

/-- Quantifier-free matrix checking that literal `π_l` matches clause `π_c` and is satisfied by
one of the block choices `(p_b, q_b)`. -/
@[expose]
def htMatrix (k : ℕ) : QFFormula :=
  QFFormula.imp (htAt1 1 htApClause)
    (QFFormula.and (htAt1 2 htApLit)
      (QFFormula.and (htSameBit 2 1 htApClauseBit)
        (htBigOr ((List.range (k + 1)).map fun b ↦
          QFFormula.and (htAt1 2 (htApBlock b))
            (.or
              (QFFormula.and (htAt1 2 htApPos)
                (QFFormula.and (htAt1 (3 + 2 * b) htApVar) (htSameBit 2 (3 + 2 * b) htApVarBit)))
              (QFFormula.and (htAt1 2 htApNeg)
                (.neg (QFFormula.and (htAt1 (4 + 2 * b) htApVar)
                  (htSameBit 2 (4 + 2 * b) htApVarBit)))))))))

/-- Purely first-order prenex body checking CNF satisfaction against the `k + 1` nonempty set
assignments `X_1, ..., X_{k+1}`. -/
@[expose]
def htBody (k : ℕ) : Formula :=
  .forallTrace 1 globalSetVar
    (.existsTrace 2 globalSetVar
      (wrapExFrom 0 (k + 1) (wrapAllFrom 0 (k + 1) (.qf (htMatrix k)))))

/-- Closed `Σ_k`-Hyper²LTL formula witnessing `Σ^p_{k+1}`-completeness on tree-shaped structures
(Theorem `proofs:hierarchycomplete:complete`). -/
@[expose]
def phiSigmaTree (k : ℕ) : Formula :=
  wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1)
    (if k % 2 = 0 then htBody k else (htBody k).dual))

/-- Closed `Π_k`-Hyper²LTL formula witnessing `Π^p_{k+1}`-completeness on tree-shaped structures
(Theorem `proofs:hierarchycomplete:complete`). -/
@[expose]
def phiPiTree (k : ℕ) : Formula :=
  (phiSigmaTree k).dual

/-- Zero-block base case of `wrapExFrom`. -/
theorem wrapExFrom_zero (b : ℕ) (body : Formula) : wrapExFrom b 0 body = body := rfl

/-- Step equation of `wrapExFrom`. -/
theorem wrapExFrom_succ (b m : ℕ) (body : Formula) :
    wrapExFrom b (m + 1) body = .existsTrace (3 + 2 * b) (b + 1) (wrapExFrom (b + 1) m body) := rfl

/-- Zero-block base case of `wrapAllFrom`. -/
theorem wrapAllFrom_zero (b : ℕ) (body : Formula) : wrapAllFrom b 0 body = body := rfl

/-- Step equation of `wrapAllFrom`. -/
theorem wrapAllFrom_succ (b m : ℕ) (body : Formula) :
    wrapAllFrom b (m + 1) body =
      .forallTrace (4 + 2 * b) (b + 1) (wrapAllFrom (b + 1) m body) := rfl

/-- Explicit formula for `htMatrix`. -/
theorem htMatrix_eq (k : ℕ) :
    htMatrix k =
      QFFormula.imp (htAt1 1 htApClause)
        (QFFormula.and (htAt1 2 htApLit)
          (QFFormula.and (htSameBit 2 1 htApClauseBit)
            (htBigOr ((List.range (k + 1)).map fun b ↦
              QFFormula.and (htAt1 2 (htApBlock b))
                (.or
                  (QFFormula.and (htAt1 2 htApPos)
                    (QFFormula.and (htAt1 (3 + 2 * b) htApVar)
                      (htSameBit 2 (3 + 2 * b) htApVarBit)))
                  (QFFormula.and (htAt1 2 htApNeg)
                    (.neg (QFFormula.and (htAt1 (4 + 2 * b) htApVar)
                      (htSameBit 2 (4 + 2 * b) htApVarBit))))))))) := rfl

/-- Explicit formula for `htBody`. -/
theorem htBody_eq (k : ℕ) :
    htBody k =
      .forallTrace 1 globalSetVar
        (.existsTrace 2 globalSetVar
          (wrapExFrom 0 (k + 1) (wrapAllFrom 0 (k + 1) (.qf (htMatrix k))))) := rfl

/-- Explicit formula for `phiSigmaTree`. -/
theorem phiSigmaTree_eq (k : ℕ) :
    phiSigmaTree k =
      wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1)
        (if k % 2 = 0 then htBody k else (htBody k).dual)) := rfl

/-- Explicit formula for `phiPiTree`. -/
theorem phiPiTree_eq (k : ℕ) : phiPiTree k = (phiSigmaTree k).dual := rfl

private theorem soQuantifiers_wrapExFrom (b m : ℕ) (body : Formula) :
    (wrapExFrom b m body).soQuantifiers = body.soQuantifiers := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp [wrapExFrom, Formula.soQuantifiers_existsTrace, ih]

private theorem soQuantifiers_wrapAllFrom (b m : ℕ) (body : Formula) :
    (wrapAllFrom b m body).soQuantifiers = body.soQuantifiers := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp [wrapAllFrom, Formula.soQuantifiers_forallTrace, ih]

theorem soQuantifiers_htBody (k : ℕ) : (htBody k).soQuantifiers = [] := by
  simp [htBody, Formula.soQuantifiers_forallTrace, Formula.soQuantifiers_existsTrace,
    Formula.soQuantifiers_qf, soQuantifiers_wrapExFrom, soQuantifiers_wrapAllFrom]

private theorem mem_freeTraceVars_wrapExFrom (b m : ℕ) (body : Formula) (v : ℕ) :
    v ∈ (wrapExFrom b m body).freeTraceVars ↔
      v ∈ body.freeTraceVars ∧ ¬ (∃ i < m, v = 3 + 2 * (b + i)) := by
  induction m generalizing b with
  | zero => simp [wrapExFrom]
  | succ m ih =>
    simp only [wrapExFrom, Formula.freeTraceVars_existsTrace, List.mem_filter, bne_iff_ne,
      ne_eq, ih (b + 1)]
    constructor
    · rintro ⟨⟨hv, hnot⟩, hne⟩
      refine ⟨hv, fun ⟨i, hi, heq⟩ ↦ ?_⟩
      cases i with
      | zero => exact hne (by omega)
      | succ j => exact hnot ⟨j, by omega, by omega⟩
    · rintro ⟨hv, hnot⟩
      refine ⟨⟨hv, fun ⟨j, hj, heq⟩ ↦ hnot ⟨j + 1, by omega, by omega⟩⟩,
        fun heq ↦ hnot ⟨0, by omega, by omega⟩⟩

private theorem mem_freeTraceVars_wrapAllFrom (b m : ℕ) (body : Formula) (v : ℕ) :
    v ∈ (wrapAllFrom b m body).freeTraceVars ↔
      v ∈ body.freeTraceVars ∧ ¬ (∃ i < m, v = 4 + 2 * (b + i)) := by
  induction m generalizing b with
  | zero => simp [wrapAllFrom]
  | succ m ih =>
    simp only [wrapAllFrom, Formula.freeTraceVars_forallTrace, List.mem_filter, bne_iff_ne,
      ne_eq, ih (b + 1)]
    constructor
    · rintro ⟨⟨hv, hnot⟩, hne⟩
      refine ⟨hv, fun ⟨i, hi, heq⟩ ↦ ?_⟩
      cases i with
      | zero => exact hne (by omega)
      | succ j => exact hnot ⟨j, by omega, by omega⟩
    · rintro ⟨hv, hnot⟩
      refine ⟨⟨hv, fun ⟨j, hj, heq⟩ ↦ hnot ⟨j + 1, by omega, by omega⟩⟩,
        fun heq ↦ hnot ⟨0, by omega, by omega⟩⟩

private theorem mem_freeSetVars_wrapExFrom (b m : ℕ) (body : Formula) (X : ℕ) :
    X ∈ (wrapExFrom b m body).freeSetVars ↔
      (b + 1 ≤ X ∧ X ≤ b + m) ∨ X ∈ body.freeSetVars := by
  induction m generalizing b with
  | zero =>
    simp only [wrapExFrom, Nat.add_zero]
    exact ⟨Or.inr, fun h ↦ by rcases h with ⟨h1, h2⟩ | h <;> [omega; exact h]⟩
  | succ m ih =>
    simp only [wrapExFrom, Formula.freeSetVars_existsTrace, List.mem_cons, ih (b + 1)]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | h) <;> [left; left; right] <;> omega
    · rintro (⟨h1, h2⟩ | h)
      · by_cases hX : X = b + 1
        · exact Or.inl hX
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr h)

private theorem mem_freeSetVars_wrapAllFrom (b m : ℕ) (body : Formula) (X : ℕ) :
    X ∈ (wrapAllFrom b m body).freeSetVars ↔
      (b + 1 ≤ X ∧ X ≤ b + m) ∨ X ∈ body.freeSetVars := by
  induction m generalizing b with
  | zero =>
    simp only [wrapAllFrom, Nat.add_zero]
    exact ⟨Or.inr, fun h ↦ by rcases h with ⟨h1, h2⟩ | h <;> [omega; exact h]⟩
  | succ m ih =>
    simp only [wrapAllFrom, Formula.freeSetVars_forallTrace, List.mem_cons, ih (b + 1)]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | h) <;> [left; left; right] <;> omega
    · rintro (⟨h1, h2⟩ | h)
      · by_cases hX : X = b + 1
        · exact Or.inl hX
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr h)

private theorem freeTraceVars_htSameBit (π₁ π₂ a v : ℕ) :
    v ∈ (htSameBit π₁ π₂ a).freeTraceVars → v = π₁ ∨ v = π₂ := by
  simp only [htSameBit, QFFormula.freeTraceVars_globally, QFFormula.freeTraceVars_iff,
    QFFormula.freeTraceVars_atom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem freeTraceVars_htBody (k : ℕ) : (htBody k).freeTraceVars = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro v hv
  simp only [htBody, Formula.freeTraceVars_forallTrace, Formula.freeTraceVars_existsTrace,
    Formula.freeTraceVars_qf, List.mem_filter, bne_iff_ne, ne_eq,
    mem_freeTraceVars_wrapExFrom, mem_freeTraceVars_wrapAllFrom] at hv
  rcases hv with ⟨⟨⟨⟨hmat, hnotA⟩, hnotE⟩, hne2⟩, hne1⟩
  simp only [htMatrix, htAt1, QFFormula.freeTraceVars_imp, QFFormula.freeTraceVars_and,
    QFFormula.freeTraceVars_next, QFFormula.freeTraceVars_atom,
    List.mem_append, List.mem_singleton] at hmat
  rcases hmat with rfl | rfl | hsame | hbig
  · exact hne1 rfl
  · exact hne2 rfl
  · rcases freeTraceVars_htSameBit _ _ _ _ hsame with rfl | rfl
    · exact hne2 rfl
    · exact hne1 rfl
  · rcases freeTraceVars_htBigOr _ _ hbig with rfl | ⟨_, hmem, hdisj⟩
    · exact hne1 rfl
    · simp only [List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨b, hb, rfl⟩
      simp only [QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_or,
        QFFormula.freeTraceVars_neg, QFFormula.freeTraceVars_next, QFFormula.freeTraceVars_atom,
        List.mem_append, List.mem_singleton] at hdisj
      rcases hdisj with rfl | (rfl | rfl | hs) | (rfl | rfl | hs)
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hnotE ⟨b, hb, by omega⟩
      · rcases freeTraceVars_htSameBit _ _ _ _ hs with rfl | rfl
        · exact hne2 rfl
        · exact hnotE ⟨b, hb, by omega⟩
      · exact hne2 rfl
      · exact hnotA ⟨b, hb, by omega⟩
      · rcases freeTraceVars_htSameBit _ _ _ _ hs with rfl | rfl
        · exact hne2 rfl
        · exact hnotA ⟨b, hb, by omega⟩

theorem freeSetVars_htBody (k : ℕ) : ∀ X ∈ (htBody k).freeSetVars, X ≤ k + 1 := by
  intro X hX
  simp only [htBody, globalSetVar_eq, Formula.freeSetVars_forallTrace,
    Formula.freeSetVars_existsTrace, Formula.freeSetVars_qf, List.mem_cons,
    mem_freeSetVars_wrapExFrom, mem_freeSetVars_wrapAllFrom, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | ⟨_, hle⟩ | ⟨_, hle⟩ <;> omega

/-- `phiSigmaTree k` is a closed `Σ_k`-Hyper²LTL formula. -/
theorem phiSigmaTree_isSigmaK (k : ℕ) :
    (phiSigmaTree k).IsSigmaK k ∧ (phiSigmaTree k).Closed := by
  have hsq : (if k % 2 = 0 then htBody k else (htBody k).dual).soQuantifiers = [] := by
    split_ifs <;> simp [Formula.soQuantifiers_dual, soQuantifiers_htBody]
  have hft : (if k % 2 = 0 then htBody k else (htBody k).dual).freeTraceVars = [] := by
    split_ifs <;> simp [freeTraceVars_dual, freeTraceVars_htBody]
  have hfs : ∀ X ∈ (if k % 2 = 0 then htBody k else (htBody k).dual).freeSetVars, X ≤ k + 1 := by
    intro X hX; split_ifs at hX
    · exact freeSetVars_htBody k X hX
    · rw [freeSetVars_dual] at hX; exact freeSetVars_htBody k X hX
  exact ⟨isSigmaK_wrapSO_wrapNonempty k _ hsq, closed_wrapSO_wrapNonempty k _ hft hfs⟩

/-- `phiPiTree k` is a closed `Π_k`-Hyper²LTL formula. -/
theorem phiPiTree_isPiK (k : ℕ) :
    (phiPiTree k).IsPiK k ∧ (phiPiTree k).Closed := by
  have h := phiSigmaTree_isSigmaK k
  refine ⟨(Formula.isPiK_dual_iff k (phiSigmaTree k)).mpr h.1, ?_⟩
  exact ⟨by rw [phiPiTree, freeTraceVars_dual]; exact h.2.1,
    fun X hX ↦ h.2.2 X (by rwa [phiPiTree, freeSetVars_dual] at hX)⟩

/-! ### Polynomial-Time Computability of `cnfToTree` -/

private theorem computableInPolyTime_blockOfCert (r b : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ blockOfCert p.1 p.2 r b)
      (encPair encUnary encUnary) encUnary := by
  induction r generalizing b with
  | zero => exact ComputableInPolyTime.const b
  | succ r ih =>
    have hM := ComputableInPolyTime.fst encUnary encUnary
    have hJ := ComputableInPolyTime.snd encUnary encUnary
    have hCond := ComputableInPolyTime.unary_lt' hJ
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (b + 1)) hM)
    exact (ComputableInPolyTime.ite' hCond (ComputableInPolyTime.const b) (ih (b + 1))).of_enc_eq
      fun p ↦ congrArg encUnary (by
        dsimp only [blockOfCert, Function.comp_apply]
        by_cases h : p.2 < (b + 1) * p.1 <;> simp [h])

private theorem computableInPolyTime_blockOfVar (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ blockOfVar k p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hM := ComputableInPolyTime.fst encUnary encUnary
  have hU := ComputableInPolyTime.snd encUnary encUnary
  have hUnp := ComputableInPolyTime.unary_unpair' hU
  have hU1 := (ComputableInPolyTime.fst encUnary encUnary).comp hUnp
  have hU2 := (ComputableInPolyTime.snd encUnary encUnary).comp hUnp
  have hLim := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (k + 1)) hM
  have hCond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_beq hU1 (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.unary_lt' hU2 hLim)
  have hBody := (computableInPolyTime_blockOfCert k 0).comp (hM.prod hU2)
  exact (ComputableInPolyTime.ite' hCond hBody (ComputableInPolyTime.const k)).of_enc_eq
    fun p ↦ congrArg encUnary (by
      dsimp only [blockOfVar, Function.comp_apply]
      by_cases h1 : p.2.unpair.1 = 1 <;> by_cases h2 : p.2.unpair.2 < (k + 1) * p.1 <;>
        simp [h1, h2])

private theorem computableInPolyTime_htBitBranch_none (ap1 : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ ↦ htBitBranch p.1.1 p.1.2 ap1 p.2 none)
      (encPair (encPair encUnary (encList encNat)) encUnary) encFinTrace := by
  let encIn := encPair (encPair encUnary (encList encNat)) encUnary
  have hBT := ComputableInPolyTime.fst (encPair encUnary (encList encNat)) encUnary
  have hB := (ComputableInPolyTime.fst encUnary (encList encNat)).comp hBT
  have hTag := (ComputableInPolyTime.snd encUnary (encList encNat)).comp hBT
  have hX := ComputableInPolyTime.snd (encPair encUnary (encList encNat)) encUnary
  have hBits : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ ↦
        (List.range p.1.1).map fun j ↦ (if p.2.testBit j then [ap1] else []) ++ [])
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hB) ?_
    have hP := ComputableInPolyTime.fst encIn encUnary
    have hJ := ComputableInPolyTime.snd encIn encUnary
    have hBit := ComputableInPolyTime.unary_testBit' (hX.comp hP) hJ
    exact (ComputableInPolyTime.ite' hBit
      (ComputableInPolyTime.const (encOut := encList encNat) [ap1])
      (ComputableInPolyTime.const (encOut := encList encNat) [])).of_enc_eq fun q ↦
        congrArg (encList encNat) (by simp)
  exact (ComputableInPolyTime.cons' hTag
    (ComputableInPolyTime.listAppend' hBits (ComputableInPolyTime.const [[]]))).of_enc_eq
    fun _ ↦ rfl

private theorem computableInPolyTime_htBitBranch_some (ap1 ap2 : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × ℕ) ↦ htBitBranch p.1.1 p.1.2 ap1 p.2.1 (some (ap2, p.2.2)))
      (encPair (encPair encUnary (encList encNat)) (encPair encUnary encUnary)) encFinTrace := by
  let encIn := encPair (encPair encUnary (encList encNat)) (encPair encUnary encUnary)
  have hBT := ComputableInPolyTime.fst
    (encPair encUnary (encList encNat)) (encPair encUnary encUnary)
  have hB := (ComputableInPolyTime.fst encUnary (encList encNat)).comp hBT
  have hTag := (ComputableInPolyTime.snd encUnary (encList encNat)).comp hBT
  have hXY := ComputableInPolyTime.snd
    (encPair encUnary (encList encNat)) (encPair encUnary encUnary)
  have hX1 := (ComputableInPolyTime.fst encUnary encUnary).comp hXY
  have hX2 := (ComputableInPolyTime.snd encUnary encUnary).comp hXY
  have hBits : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × ℕ) ↦
        (List.range p.1.1).map fun j ↦
          (if p.2.1.testBit j then [ap1] else []) ++
          (if p.2.2.testBit j then [ap2] else []))
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hB) ?_
    have hP := ComputableInPolyTime.fst encIn encUnary
    have hJ := ComputableInPolyTime.snd encIn encUnary
    have h1 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_testBit' (hX1.comp hP) hJ)
      (ComputableInPolyTime.const (encOut := encList encNat) [ap1])
      (ComputableInPolyTime.const (encOut := encList encNat) [])
    have h2 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_testBit' (hX2.comp hP) hJ)
      (ComputableInPolyTime.const (encOut := encList encNat) [ap2])
      (ComputableInPolyTime.const (encOut := encList encNat) [])
    exact ComputableInPolyTime.listAppend' h1 h2
  exact (ComputableInPolyTime.cons' hTag
    (ComputableInPolyTime.listAppend' hBits (ComputableInPolyTime.const [[]]))).of_enc_eq
    fun _ ↦ rfl

private theorem computableInPolyTime_htLitBranch (k : ℕ) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦
        htLitBranch q.1.1.2 q.1.2 q.2.1 q.2.2 (blockOfVar k q.1.1.1 q.2.1))
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encBool))
      encFinTrace := by
  let encL := encPair (encPair encUnary encUnary) encUnary
  let encR := encPair encUnary encBool
  have hL := ComputableInPolyTime.fst encL encR
  have hR := ComputableInPolyTime.snd encL encR
  have hMB := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hL
  have hM := (ComputableInPolyTime.fst encUnary encUnary).comp hMB
  have hB := (ComputableInPolyTime.snd encUnary encUnary).comp hMB
  have hC := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hL
  have hU := (ComputableInPolyTime.fst encUnary encBool).comp hR
  have hS := (ComputableInPolyTime.snd encUnary encBool).comp hR
  have hBlk := (computableInPolyTime_blockOfVar k).comp (hM.prod hU)
  have hBlkAp := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 8) hBlk)
  have hSignAp := ComputableInPolyTime.ite' hS
    (ComputableInPolyTime.const (encOut := encNat) htApPos)
    (ComputableInPolyTime.const (encOut := encNat) htApNeg)
  have hTag := ComputableInPolyTime.cons' (ComputableInPolyTime.const (encOut := encNat) htApLit)
    (ComputableInPolyTime.cons' hSignAp
      (ComputableInPolyTime.cons' hBlkAp
        (ComputableInPolyTime.const (encOut := encList encNat) [])))
  exact (computableInPolyTime_htBitBranch_some htApClauseBit htApVarBit).comp
    ((hB.prod hTag).prod (hC.prod hU))

/-- `cnfToTree k` is computable in polynomial time for every fixed `k : ℕ`. -/
theorem computableInPolyTime_cnfToTree (k : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawCNF ↦ cnfToTree k p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encRawCNF) encKripke := by
  let encIn := encPair (encPair encUnary encUnary) encRawCNF
  have hMB := ComputableInPolyTime.fst (encPair encUnary encUnary) encRawCNF
  have hM := (ComputableInPolyTime.fst encUnary encUnary).comp hMB
  have hB := (ComputableInPolyTime.snd encUnary encUnary).comp hMB
  have hCl := ComputableInPolyTime.snd (encPair encUnary encUnary) encRawCNF
  have hSent : ComputableInPolyTime (fun p : (ℕ × ℕ) × RawCNF ↦ htSentBranch p.1.2)
      encIn encFinTrace :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const [htApSent])
      (ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_add' hB (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const []))
  have hCertIds : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawCNF ↦ (List.range ((k + 1) * p.1.1)).map (Nat.pair 1))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (k + 1)) hM)) ?_
    exact ComputableInPolyTime.unary_pair.comp
      ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.snd encIn encUnary))
  have hFlatVars : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawCNF ↦ p.2.flatten.map Prod.fst) encIn (encList encUnary) := by
    have hFlat := (ComputableInPolyTime.flatten (encPair encUnary encBool)).comp hCl
    exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encUnary encBool)).comp hFlat
  have hVarIds := ComputableInPolyTime.listAppend' hCertIds hFlatVars
  have hVarBranches : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawCNF ↦
        (((List.range ((k + 1) * p.1.1)).map (Nat.pair 1)) ++ (p.2.flatten.map Prod.fst)).map
          (htVarBranch p.1.2))
      encIn (encList encFinTrace) := by
    refine ComputableInPolyTime.mapWithInput hVarIds ?_
    have hP := ComputableInPolyTime.fst encIn encUnary
    have hU := ComputableInPolyTime.snd encIn encUnary
    exact (computableInPolyTime_htBitBranch_none htApVarBit).comp
      (((hB.comp hP).prod (ComputableInPolyTime.const [htApVar])).prod hU)
  have hClauseBranches : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawCNF ↦ (List.range p.2.length).map (htClauseBranch p.1.2))
      encIn (encList encFinTrace) := by
    have hLen := (ComputableInPolyTime.length_list (encList (encPair encUnary encBool))).comp hCl
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hLen) ?_
    have hP := ComputableInPolyTime.fst encIn encUnary
    have hC := ComputableInPolyTime.snd encIn encUnary
    exact (computableInPolyTime_htBitBranch_none htApClauseBit).comp
      (((hB.comp hP).prod (ComputableInPolyTime.const [htApClause])).prod hC)
  have hLitBranches : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawCNF ↦
        p.2.zipIdx.flatMap fun q ↦
          q.1.map fun l ↦ htLitBranch p.1.2 q.2 l.1 l.2 (blockOfVar k p.1.1 l.1))
      encIn (encList encFinTrace) := by
    have hZip := (ComputableInPolyTime.zipIdx (encList (encPair encUnary encBool))).comp hCl
    refine ComputableInPolyTime.flatMapWithInput hZip ?_
    let encQ := encPair (encList (encPair encUnary encBool)) encUnary
    let encPQ := encPair encIn encQ
    have hP := ComputableInPolyTime.fst encIn encQ
    have hQ := ComputableInPolyTime.snd encIn encQ
    have hCList := (ComputableInPolyTime.fst (encList (encPair encUnary encBool)) encUnary).comp hQ
    have hCIdx := (ComputableInPolyTime.snd (encList (encPair encUnary encBool)) encUnary).comp hQ
    refine ComputableInPolyTime.mapWithInput hCList ?_
    have hPQ := ComputableInPolyTime.fst encPQ (encPair encUnary encBool)
    have hLit := ComputableInPolyTime.snd encPQ (encPair encUnary encBool)
    have hArgs : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × RawCNF) × (List (ℕ × Bool) × ℕ)) × (ℕ × Bool) ↦
          ((q.1.1.1, q.1.2.2), q.2))
        (encPair encPQ (encPair encUnary encBool))
        (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encBool)) :=
      (((hMB.comp (hP.comp hPQ)).prod (hCIdx.comp hPQ)).prod hLit).of_enc_eq fun _ ↦ rfl
    exact ((computableInPolyTime_htLitBranch k).comp hArgs).of_enc_eq fun _ ↦ rfl
  have hBranches : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawCNF ↦ cnfBranches k p.1.1 p.1.2 p.2)
      encIn (encList encFinTrace) :=
    (ComputableInPolyTime.cons' hSent
      (ComputableInPolyTime.listAppend' hVarBranches
        (ComputableInPolyTime.listAppend' hClauseBranches hLitBranches))).of_enc_eq fun _ ↦ rfl
  have hL : ComputableInPolyTime (fun p : (ℕ × ℕ) × RawCNF ↦ p.1.2 + 2) encIn encUnary :=
    (ComputableInPolyTime.unary_add' hB (ComputableInPolyTime.const 2)).of_enc_eq fun _ ↦ rfl
  exact (computableInPolyTime_starTree.comp (hL.prod hBranches)).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2601_12361
