module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Capogrosso, Luca Geretti, Marco
   Cristani, Franco Fummi, Tiziano Villa, "HermesBDD: A Multi-Core and Multi-Platform Binary
   Decision Diagram Package", arXiv:2305.00039, https://arxiv.org/abs/2305.00039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00039.ITEAlgorithms
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Canonical BDD Satisfying-Assignment Counting and the $n$-Queens Problem

Formalizes the $n$-Queens BDD encoding, row-by-row accumulation construction, and exact
satisfying-assignment counting from Section 4 and Appendix C (`main.tex:205, 452-456`) of
Capogrosso et al., *HermesBDD: A Multi-Core and Multi-Platform Binary Decision Diagram Package*
(`arXiv:2305.00039`).

## Main definitions

- `satCount`: exact number of satisfying Boolean assignments of a `Cslib.BooleanFunction n`.
- `bddSatCount`: linear-time bottom-up canonical BDD satisfying-assignment counter over a
  Minato-canonical `UniqueTable n`.
- `boardOfBitString`, `bitStringOfBoard`: canonical bijection between `BitString (n * n)` and
  `n × n` Boolean chessboards via `finProdFinEquiv`.
- `sameDiag`, `queensAttack`, `IsNQueensBoard`, `IsNQueensPerm`: queen attack relation and
  board/permutation formulations of the $n$-Queens problem (`main.tex:453`).
- `bddRowPlace`, `bddRowLegal`, `buildNQueensBDD`: row-by-row BDD construction using `bddVar`,
  `bddAnd`, `bddOr`, and constant-time complemented edges (`main.tex:455`).

## Main results

- `two_mul_satCount`: Shannon counting identity
  `2 * satCount f = satCount (cofactor f x true) + satCount (cofactor f x false)`.
- `bddSatCount_eq_satCount`: exactness of `bddSatCount` for every Minato-canonical unique table
  and valid edge reference.
- `nQueensBoardEquivPerm`: bijection between valid $n$-Queens bitstring assignments and valid
  $n$-Queens permutations in `Equiv.Perm (Fin n)`.
- `buildNQueensBDD_inv`, `buildNQueensBDD_validRef`, `buildNQueensBDD_eval`: the row-by-row
  accumulation BDD preserves `IteState.Inv` and exactly characterizes `IsNQueensBoard`.
- `bddSatCount_nQueens_eq_perm_card`: `bddSatCount` on the accumulation BDD equals the exact
  number of $n$-Queens solutions.
- `nQueens_count_1`, `nQueens_count_2`, `nQueens_count_3`, `nQueens_count_4`,
  `nQueens_count_5`: verified exact $n$-Queens solution counts `1, 0, 0, 2, 10`, together with a
  concrete 4-Queens board witness `queens4Board`.

## References

- L. Capogrosso, L. Geretti, M. Cristani, F. Fummi, T. Villa, *HermesBDD: A Multi-Core and
  Multi-Platform Binary Decision Diagram Package*, `arXiv:2305.00039`, Section 4 and Appendix C.
- I. Rivin, I. Vardi, P. Zimmermann, *The n-queens problem*, Amer. Math. Monthly 101(7) (1994),
  629–639.
- D. Kunkle, V. Slavici, G. Cooperman, *Parallel disk-based computation for large, monolithic
  binary decision diagrams*, PASCO 2010.
-/

public section

namespace Papers.arxiv_2305_00039

open Cslib

/-! ### Exact satisfying-assignment counting (`satCount`) and BDD model counting (`bddSatCount`) -/

/-- Exact number of satisfying Boolean assignments in `BitString n` for `f`. -/
def satCount {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Fintype.card { a : BitString n // f a = true }

/-- The constant-false function has `0` satisfying assignments. -/
@[simp] theorem satCount_bfFalse (n : ℕ) : satCount (bfFalse n) = 0 := by
  unfold satCount
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simp [bfFalse_eval] at h⟩

/-- The constant-true function has `2 ^ n` satisfying assignments. -/
@[simp] theorem satCount_bfTrue (n : ℕ) : satCount (bfTrue n) = 2 ^ n := by
  unfold satCount
  have heq : { a : BitString n // bfTrue n a = true } ≃ BitString n :=
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, bfTrue_eval a⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq]
  change Fintype.card (Fin n → Bool) = 2 ^ n
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Complementing a Boolean function subtracts its satisfying-assignment count from `2 ^ n`. -/
theorem satCount_add_bfNot {n : ℕ} (f : BooleanFunction n) :
    satCount f + satCount (bfNot f) = 2 ^ n := by
  unfold satCount
  have heq : { a : BitString n // f a = true } ⊕ { a : BitString n // bfNot f a = true } ≃
      BitString n :=
    { toFun := fun s ↦ s.elim Subtype.val Subtype.val
      invFun := fun a ↦
        if h : f a = true then .inl ⟨a, h⟩
        else .inr ⟨a, by simp [bfNot_eval, Bool.eq_false_iff.mpr h]⟩
      left_inv := fun s ↦ by
        rcases s with ⟨a, ha⟩ | ⟨a, ha⟩
        · simp [ha]
        · have hne : ¬(f a = true) := by
            intro h
            simp [bfNot_eval, h] at ha
          simp [hne]
      right_inv := fun a ↦ by
        by_cases h : f a = true <;> simp [h] }
  rw [← Fintype.card_sum, Fintype.card_congr heq]
  change Fintype.card (Fin n → Bool) = 2 ^ n
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact satisfying-assignment count of `bfNot f`. -/
theorem satCount_bfNot {n : ℕ} (f : BooleanFunction n) :
    satCount (bfNot f) = 2 ^ n - satCount f := by
  have h := satCount_add_bfNot f
  omega

/-- Every Boolean function on `n` variables has at most `2 ^ n` satisfying assignments. -/
theorem satCount_le {n : ℕ} (f : BooleanFunction n) : satCount f ≤ 2 ^ n := by
  have h := satCount_add_bfNot f
  omega

private theorem satCount_cofactor_eq_two_mul {n : ℕ} (f : BooleanFunction n) (x : Fin n)
    (b : Bool) :
    satCount (cofactor f x b) = 2 * Fintype.card { a : BitString n // f a = true ∧ a x = b } := by
  unfold satCount
  have heq : { a : BitString n // cofactor f x b a = true } ≃
      Bool × { a : BitString n // f a = true ∧ a x = b } :=
    { toFun := fun ⟨a, ha⟩ ↦
        (a x, ⟨Function.update a x b, by
          refine ⟨?_, Function.update_self x b a⟩
          simpa [cofactor_eval] using ha⟩)
      invFun := fun ⟨bit, ⟨a, hfa, hax⟩⟩ ↦
        ⟨Function.update a x bit, by
          rw [cofactor_eval, Function.update_idem, Function.update_eq_self_iff.mpr hax.symm]
          exact hfa⟩
      left_inv := fun ⟨a, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨bit, ⟨a, _, hax⟩⟩ ↦ by
        apply Prod.ext
        · simp
        · apply Subtype.ext
          dsimp only
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hax.symm] }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_bool]

/-- **Shannon counting identity**: twice the satisfying-assignment count of `f` equals the sum of
the satisfying-assignment counts of its positive and negative cofactors at any variable `x`. -/
theorem two_mul_satCount {n : ℕ} (f : BooleanFunction n) (x : Fin n) :
    2 * satCount f = satCount (cofactor f x true) + satCount (cofactor f x false) := by
  rw [satCount_cofactor_eq_two_mul f x true, satCount_cofactor_eq_two_mul f x false,
    ← Nat.mul_add]
  congr 1
  unfold satCount
  have heq : { a : BitString n // f a = true ∧ a x = true } ⊕
      { a : BitString n // f a = true ∧ a x = false } ≃
      { a : BitString n // f a = true } :=
    { toFun := fun s ↦ s.elim (fun p ↦ ⟨p.1, p.2.1⟩) (fun p ↦ ⟨p.1, p.2.1⟩)
      invFun := fun ⟨a, hfa⟩ ↦
        if h : a x = true then .inl ⟨a, hfa, h⟩
        else .inr ⟨a, hfa, Bool.eq_false_iff.mpr h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨a, hfa, hax⟩ | ⟨a, hfa, hax⟩
        · simp [hax]
        · simp [hax]
      right_inv := fun ⟨a, hfa⟩ ↦ by
        by_cases h : a x = true <;> simp [h] }
  rw [← Fintype.card_sum, Fintype.card_congr heq]

private def edgeSatCountFrom (n : ℕ) (counts : Array ℕ) (e : CEEdge ℕ) : ℕ :=
  let raw := match e.target with
    | .inr c => if c then 2 ^ n else 0
    | .inl w => (counts[w]?).getD 0
  if e.comp then 2 ^ n - raw else raw

private def buildSatCountsAux {n : ℕ} : List (NodeEntry n) → Array ℕ → Array ℕ
  | [], counts => counts
  | entry :: rest, counts =>
    let hi := edgeSatCountFrom n counts entry.high
    let lo := edgeSatCountFrom n counts entry.low
    buildSatCountsAux rest (counts.push ((hi + lo) / 2))

private def buildSatCounts {n : ℕ} (ut : UniqueTable n) : Array ℕ :=
  buildSatCountsAux ut.nodes #[]

/-- **Linear-time canonical BDD satisfying-assignment counter (`main.tex:455`)**: performs a single
bottom-up pass over the topological unique table `ut` and returns the exact count of satisfying
assignments in `BitString n` for `ref`. -/
def bddSatCount {n : ℕ} (ut : UniqueTable n) (ref : CEEdge ℕ) : ℕ :=
  edgeSatCountFrom n (buildSatCounts ut) ref

private theorem edgeSatCountFrom_eq {n : ℕ} {ut : UniqueTable n} {counts : Array ℕ}
    (hcounts : ∀ w, w < counts.size →
      counts[w]? = some (satCount (ut.evalTableRef ⟨.inl w, false⟩)))
    {e : CEEdge ℕ} (he : ValidRef counts.size e) :
    edgeSatCountFrom n counts e = satCount (ut.evalTableRef e) := by
  rcases e with ⟨t, comp⟩
  cases t with
  | inr c =>
    have hc : c = false := ((CEEdge.usesOnlyZeroLeaf_iff _).mp he.usesOnlyZeroLeaf) c rfl
    subst hc
    cases comp
    · have heq : (⟨.inr false, false⟩ : CEEdge ℕ) = CEEdge.zero :=
        CEEdge.ext (by simp) (by simp)
      rw [heq, UniqueTable.evalTableRef_zero, satCount_bfFalse]
      simp [edgeSatCountFrom]
    · have heq : (⟨.inr false, true⟩ : CEEdge ℕ) = CEEdge.one :=
        CEEdge.ext (by simp) (by simp)
      rw [heq, UniqueTable.evalTableRef_one, satCount_bfTrue]
      simp [edgeSatCountFrom]
  | inl w =>
    have hw : w < counts.size := he.lt_of_inl rfl
    have hget := hcounts w hw
    cases comp
    · simp [edgeSatCountFrom, hget]
    · have heq : (⟨.inl w, true⟩ : CEEdge ℕ) = (⟨.inl w, false⟩ : CEEdge ℕ).complement :=
        CEEdge.ext (by simp) (by simp)
      rw [heq, UniqueTable.evalTableRef_complement, satCount_bfNot]
      simp [edgeSatCountFrom, hget]

private theorem buildSatCountsAux_spec {n : ℕ} {ut : UniqueTable n} (hut : ut.Inv) :
    ∀ (rest : List (NodeEntry n)) (counts : Array ℕ),
      (∀ (i : ℕ) (e : NodeEntry n), rest[i]? = some e → ut.nodes[counts.size + i]? = some e) →
      (∀ w, w < counts.size →
        counts[w]? = some (satCount (ut.evalTableRef ⟨.inl w, false⟩))) →
      let final := buildSatCountsAux rest counts
      final.size = counts.size + rest.length ∧
      ∀ w, w < final.size →
        final[w]? = some (satCount (ut.evalTableRef ⟨.inl w, false⟩)) := by
  intro rest
  induction rest with
  | nil =>
    intro counts _ hcounts
    exact ⟨by simp [buildSatCountsAux], hcounts⟩
  | cons entry tail ih =>
    intro counts hrest hcounts
    have h0 : ut.nodes[counts.size]? = some entry := by
      simpa using hrest 0 entry rfl
    have hhi_eq : edgeSatCountFrom n counts entry.high =
        satCount (ut.evalTableRef entry.high) :=
      edgeSatCountFrom_eq hcounts (hut.valid_high counts.size entry h0)
    have hlo_eq : edgeSatCountFrom n counts entry.low =
        satCount (ut.evalTableRef entry.low) :=
      edgeSatCountFrom_eq hcounts (hut.valid_low counts.size entry h0)
    have hcur : (edgeSatCountFrom n counts entry.high + edgeSatCountFrom n counts entry.low) / 2 =
        satCount (ut.evalTableRef ⟨.inl counts.size, false⟩) := by
      rw [hhi_eq, hlo_eq]
      have h2 := two_mul_satCount (ut.evalTableRef ⟨.inl counts.size, false⟩) entry.var
      rw [ut.cofactor_evalTableRef_inl hut h0 true,
        ut.cofactor_evalTableRef_inl hut h0 false] at h2
      simp only [Bool.cond_true, Bool.cond_false] at h2
      omega
    set counts' := counts.push
      ((edgeSatCountFrom n counts entry.high + edgeSatCountFrom n counts entry.low) / 2)
    have hsize' : counts'.size = counts.size + 1 := Array.size_push _
    have hrest' : ∀ (i : ℕ) (e : NodeEntry n),
        tail[i]? = some e → ut.nodes[counts'.size + i]? = some e := by
      intro i e hi
      have hidx : counts'.size + i = counts.size + (i + 1) := by omega
      rw [hidx]
      exact hrest (i + 1) e hi
    have hcounts' : ∀ w, w < counts'.size →
        counts'[w]? = some (satCount (ut.evalTableRef ⟨.inl w, false⟩)) := by
      intro w hw
      by_cases hlt : w < counts.size
      · rw [Array.getElem?_push_lt hlt]
        simpa [Array.getElem?_eq_getElem hlt] using hcounts w hlt
      · have hweq : w = counts.size := by omega
        subst hweq
        rw [Array.getElem?_push_size, hcur]
    obtain ⟨hsz, hfin⟩ := ih counts' hrest' hcounts'
    refine ⟨?_, hfin⟩
    simp only [buildSatCountsAux]
    rw [hsz, hsize', List.length_cons]
    omega

/-- **Exactness of `bddSatCount`**: for every Minato-canonical unique table `ut` and valid
reference `ref`, `bddSatCount ut ref` equals the exact satisfying-assignment count
`satCount (ut.evalTableRef ref)`. -/
theorem bddSatCount_eq_satCount {n : ℕ} {ut : UniqueTable n} (hut : ut.Inv) {ref : CEEdge ℕ}
    (href : ValidRef ut.nodes.length ref) :
    bddSatCount ut ref = satCount (ut.evalTableRef ref) := by
  obtain ⟨hsz, hfin⟩ := buildSatCountsAux_spec hut ut.nodes #[]
    (fun i e hi ↦ by simpa using hi)
    (fun w hw ↦ by cases hw)
  have hsz' : (buildSatCounts ut).size = ut.nodes.length := by simpa [buildSatCounts] using hsz
  have href' : ValidRef (buildSatCounts ut).size ref := by rw [hsz']; exact href
  exact edgeSatCountFrom_eq hfin href'

/-! ### $n$-Queens Boolean formulation and permutation bijection (`main.tex:452-455`) -/

/-- Interpret a `BitString (n * n)` as an `n × n` Boolean chessboard via `finProdFinEquiv`. -/
def boardOfBitString (n : ℕ) (a : BitString (n * n)) (r c : Fin n) : Bool :=
  a (finProdFinEquiv (r, c))

/-- Encode an `n × n` Boolean chessboard as a `BitString (n * n)`. -/
def bitStringOfBoard (n : ℕ) (B : Fin n → Fin n → Bool) : BitString (n * n) :=
  fun idx ↦ let p := finProdFinEquiv.symm idx; B p.1 p.2

/-- Canonical equivalence between `BitString (n * n)` and `n × n` Boolean chessboards. -/
def bitStringBoardEquiv (n : ℕ) : BitString (n * n) ≃ (Fin n → Fin n → Bool) where
  toFun := boardOfBitString n
  invFun := bitStringOfBoard n
  left_inv a := by
    funext idx
    simp only [boardOfBitString, bitStringOfBoard, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv B := by
    funext r c
    simp only [boardOfBitString, bitStringOfBoard, Equiv.symm_apply_apply]

/-- Two squares `(r₁, c₁)` and `(r₂, c₂)` lie on the same positive or negative diagonal. -/
def sameDiag {n : ℕ} (r₁ c₁ r₂ c₂ : Fin n) : Bool :=
  (r₁.val + c₁.val == r₂.val + c₂.val) || (r₁.val + c₂.val == r₂.val + c₁.val)

/-- `sameDiag` is symmetric in the two squares. -/
theorem sameDiag_symm {n : ℕ} (r₁ c₁ r₂ c₂ : Fin n) :
    sameDiag r₁ c₁ r₂ c₂ = sameDiag r₂ c₂ r₁ c₁ := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameDiag, Bool.or_eq_true, beq_iff_eq]
  omega

/-- Two squares `(r₁, c₁)` and `(r₂, c₂)` share a row, column, or diagonal (`main.tex:453`). -/
def queensAttack {n : ℕ} (r₁ c₁ r₂ c₂ : Fin n) : Bool :=
  decide (r₁ = r₂) || decide (c₁ = c₂) || sameDiag r₁ c₁ r₂ c₂

/-- `queensAttack` is symmetric in the two squares. -/
theorem queensAttack_symm {n : ℕ} (r₁ c₁ r₂ c₂ : Fin n) :
    queensAttack r₁ c₁ r₂ c₂ = queensAttack r₂ c₂ r₁ c₁ := by
  simp only [queensAttack, sameDiag_symm r₁ c₁ r₂ c₂]
  by_cases hr : r₁ = r₂ <;> by_cases hc : c₁ = c₂ <;> simp [hr, hc, eq_comm]

/-- Any two squares in the same row attack each other. -/
theorem queensAttack_same_row {n : ℕ} (r c₁ c₂ : Fin n) : queensAttack r c₁ r c₂ = true := by
  simp [queensAttack]

/-- Any two squares in the same column attack each other. -/
theorem queensAttack_same_col {n : ℕ} (r₁ r₂ c : Fin n) : queensAttack r₁ c r₂ c = true := by
  simp [queensAttack]

/-- Board formulation of the $n$-Queens problem (`main.tex:453`): every row contains a queen, and
no two distinct queens attack each other along a row, column, or diagonal. -/
structure IsNQueensBoard (n : ℕ) (B : Fin n → Fin n → Bool) : Prop where
  /-- Every row contains at least one queen. -/
  row_exists : ∀ r : Fin n, ∃ c : Fin n, B r c = true
  /-- No two distinct queens share a row, column, or diagonal. -/
  no_attack : ∀ r₁ c₁ r₂ c₂ : Fin n, B r₁ c₁ = true → B r₂ c₂ = true →
    (r₁, c₁) ≠ (r₂, c₂) → queensAttack r₁ c₁ r₂ c₂ = false

/-- Permutation formulation of the $n$-Queens problem: a permutation `σ` of `Fin n` (assigning
each row `r` a unique column `σ r`) with no two queens on the same diagonal. -/
def IsNQueensPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → sameDiag r₁ (σ r₁) r₂ (σ r₂) = false

instance instDecidableIsNQueensPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Decidable (IsNQueensPerm n σ) :=
  inferInstanceAs (Decidable (∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → sameDiag r₁ (σ r₁) r₂ (σ r₂) = false))

/-- In any valid $n$-Queens board, each row has a unique queen. -/
theorem IsNQueensBoard.col_unique {n : ℕ} {B : Fin n → Fin n → Bool} (hB : IsNQueensBoard n B)
    {r c₁ c₂ : Fin n} (h₁ : B r c₁ = true) (h₂ : B r c₂ = true) : c₁ = c₂ := by
  by_contra hne
  have hne' : (r, c₁) ≠ (r, c₂) := fun h ↦ hne (Prod.mk.inj h).2
  have hna := hB.no_attack r c₁ r c₂ h₁ h₂ hne'
  rw [queensAttack_same_row] at hna
  cases hna

private noncomputable def boardToPerm {n : ℕ} {a : BitString (n * n)}
    (hB : IsNQueensBoard n (boardOfBitString n a)) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun r ↦ Classical.choose (hB.row_exists r)
  have hf_true : ∀ r, boardOfBitString n a r (f r) = true :=
    fun r ↦ Classical.choose_spec (hB.row_exists r)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hfeq
    by_contra hne
    have hne' : (r₁, f r₁) ≠ (r₂, f r₂) := fun h ↦ hne (Prod.mk.inj h).1
    have hna := hB.no_attack r₁ (f r₁) r₂ (f r₂) (hf_true r₁) (hf_true r₂) hne'
    rw [hfeq, queensAttack_same_col] at hna
    cases hna
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private theorem boardToPerm_spec {n : ℕ} {a : BitString (n * n)}
    (hB : IsNQueensBoard n (boardOfBitString n a)) (r : Fin n) :
    boardOfBitString n a r (boardToPerm hB r) = true :=
  Classical.choose_spec (hB.row_exists r)

/-- **Bijection between $n$-Queens bitstrings and $n$-Queens permutations**: valid `BitString (n*n)`
board configurations are in 1-to-1 correspondence with non-diagonal-attacking permutations in
`Equiv.Perm (Fin n)`. -/
noncomputable def nQueensBoardEquivPerm (n : ℕ) :
    { a : BitString (n * n) // IsNQueensBoard n (boardOfBitString n a) } ≃
      { σ : Equiv.Perm (Fin n) // IsNQueensPerm n σ } where
  toFun := fun ⟨a, hB⟩ ↦
    ⟨boardToPerm hB, fun r₁ r₂ hne ↦ by
      have hne' : (r₁, boardToPerm hB r₁) ≠ (r₂, boardToPerm hB r₂) :=
        fun h ↦ hne (Prod.mk.inj h).1
      have hna := hB.no_attack r₁ (boardToPerm hB r₁) r₂ (boardToPerm hB r₂)
        (boardToPerm_spec hB r₁) (boardToPerm_spec hB r₂) hne'
      simp only [queensAttack, Bool.or_eq_false_iff] at hna
      exact hna.2⟩
  invFun := fun ⟨σ, hσ⟩ ↦
    ⟨bitStringOfBoard n (fun r c ↦ decide (c = σ r)),
      { row_exists := fun r ↦ ⟨σ r, by simp [boardOfBitString, bitStringOfBoard]⟩
        no_attack := fun r₁ c₁ r₂ c₂ h₁ h₂ hne ↦ by
          simp only [boardOfBitString, bitStringOfBoard, Equiv.symm_apply_apply,
            decide_eq_true_eq] at h₁ h₂
          have hrne : r₁ ≠ r₂ := by
            intro hr
            apply hne
            exact Prod.ext hr (by rw [h₁, h₂, hr])
          have hcne : c₁ ≠ c₂ := by
            rw [h₁, h₂]
            exact fun hc ↦ hrne (σ.injective hc)
          have hdiag := hσ r₁ r₂ hrne
          rw [← h₁, ← h₂] at hdiag
          simp [queensAttack, hrne, hcne, hdiag] }⟩
  left_inv := fun ⟨a, hB⟩ ↦ by
    apply Subtype.ext
    funext idx
    set p := finProdFinEquiv.symm idx
    have hidx : finProdFinEquiv p = idx := finProdFinEquiv.apply_symm_apply idx
    change decide (p.2 = boardToPerm hB p.1) = a idx
    rw [← hidx]
    change decide (p.2 = boardToPerm hB p.1) = boardOfBitString n a p.1 p.2
    have hc_true := boardToPerm_spec hB p.1
    by_cases heq : p.2 = boardToPerm hB p.1
    · rw [heq]
      simp [hc_true]
    · simp only [heq, decide_false]
      symm
      by_contra hne
      have hbt : boardOfBitString n a p.1 p.2 = true := Bool.eq_true_of_not_eq_false hne
      exact heq (hB.col_unique hbt hc_true)
  right_inv := fun ⟨σ, hσ⟩ ↦ by
    apply Subtype.ext
    apply Equiv.ext
    intro r
    have hspec := boardToPerm_spec
      (show IsNQueensBoard n (boardOfBitString n (bitStringOfBoard n fun r c ↦ decide (c = σ r)))
        from ⟨fun r ↦ ⟨σ r, by simp [boardOfBitString, bitStringOfBoard]⟩,
          fun r₁ c₁ r₂ c₂ h₁ h₂ hne ↦ by
            simp only [boardOfBitString, bitStringOfBoard, Equiv.symm_apply_apply,
              decide_eq_true_eq] at h₁ h₂
            have hrne : r₁ ≠ r₂ := fun hr ↦ hne (Prod.ext hr (by rw [h₁, h₂, hr]))
            have hcne : c₁ ≠ c₂ := by rw [h₁, h₂]; exact fun hc ↦ hrne (σ.injective hc)
            have hdiag := hσ r₁ r₂ hrne
            rw [← h₁, ← h₂] at hdiag
            simp [queensAttack, hrne, hcne, hdiag]⟩) r
    simp only [boardOfBitString, bitStringOfBoard, Equiv.symm_apply_apply,
      decide_eq_true_eq] at hspec
    exact hspec

/-! ### Row-by-row BDD construction for $n$-Queens (`main.tex:455`) -/

private def foldlBddAnd {α : Type*} {m : ℕ}
    (build : IteState m → α → IteState m × CEEdge ℕ) :
    List α → IteState m → CEEdge ℕ → IteState m × CEEdge ℕ
  | [], st, acc => (st, acc)
  | x :: xs, st, acc =>
    let res₁ := build st x
    let res₂ := bddAnd res₁.1 acc res₁.2
    foldlBddAnd build xs res₂.1 res₂.2

private def foldlBddOr {α : Type*} {m : ℕ}
    (build : IteState m → α → IteState m × CEEdge ℕ) :
    List α → IteState m → CEEdge ℕ → IteState m × CEEdge ℕ
  | [], st, acc => (st, acc)
  | x :: xs, st, acc =>
    let res₁ := build st x
    let res₂ := bddOr res₁.1 acc res₁.2
    foldlBddOr build xs res₂.1 res₂.2

private theorem foldlBddAnd_spec {α : Type*} {m : ℕ}
    (build : IteState m → α → IteState m × CEEdge ℕ) (sem : α → BooleanFunction m)
    (hbuild : ∀ (st : IteState m) (x : α), st.Inv →
      (build st x).1.Inv ∧ st.ut.Extends (build st x).1.ut ∧
        ValidRef (build st x).1.ut.nodes.length (build st x).2 ∧
        (build st x).1.ut.evalTableRef (build st x).2 = sem x) :
    ∀ (xs : List α) (st : IteState m) (acc : CEEdge ℕ),
      st.Inv → ValidRef st.ut.nodes.length acc →
      let res := foldlBddAnd build xs st acc
      res.1.Inv ∧ st.ut.Extends res.1.ut ∧ ValidRef res.1.ut.nodes.length res.2 ∧
        ∀ a : BitString m,
          res.1.ut.evalTableRef res.2 a =
            (st.ut.evalTableRef acc a && xs.all (fun x ↦ sem x a)) := by
  intro xs
  induction xs with
  | nil =>
    intro st acc hst hacc
    exact ⟨hst, UniqueTable.Extends.refl _, hacc, fun a ↦ by simp [foldlBddAnd]⟩
  | cons x rest ih =>
    intro st acc hst hacc
    obtain ⟨hst₁, hext₁, hx_v, hx_ev⟩ := hbuild st x hst
    have hacc₁ : ValidRef (build st x).1.ut.nodes.length acc := hacc.mono hext₁.length_le
    obtain ⟨hst₂, hext₂, hacc₂_v, hacc₂_ev⟩ := bddAnd_spec hst₁ hacc₁ hx_v
    obtain ⟨hst₃, hext₃, hres_v, hres_ev⟩ := ih _ _ hst₂ hacc₂_v
    refine ⟨hst₃, (hext₁.trans hext₂).trans hext₃, hres_v, fun a ↦ ?_⟩
    simp only [foldlBddAnd]
    rw [hres_ev a, hacc₂_ev, bfAnd_eval,
      UniqueTable.evalTableRef_of_extends hst.ut_inv hext₁ hacc, hx_ev]
    simp [Bool.and_assoc]

private theorem foldlBddOr_spec {α : Type*} {m : ℕ}
    (build : IteState m → α → IteState m × CEEdge ℕ) (sem : α → BooleanFunction m)
    (hbuild : ∀ (st : IteState m) (x : α), st.Inv →
      (build st x).1.Inv ∧ st.ut.Extends (build st x).1.ut ∧
        ValidRef (build st x).1.ut.nodes.length (build st x).2 ∧
        (build st x).1.ut.evalTableRef (build st x).2 = sem x) :
    ∀ (xs : List α) (st : IteState m) (acc : CEEdge ℕ),
      st.Inv → ValidRef st.ut.nodes.length acc →
      let res := foldlBddOr build xs st acc
      res.1.Inv ∧ st.ut.Extends res.1.ut ∧ ValidRef res.1.ut.nodes.length res.2 ∧
        ∀ a : BitString m,
          res.1.ut.evalTableRef res.2 a =
            (st.ut.evalTableRef acc a || xs.any (fun x ↦ sem x a)) := by
  intro xs
  induction xs with
  | nil =>
    intro st acc hst hacc
    exact ⟨hst, UniqueTable.Extends.refl _, hacc, fun a ↦ by simp [foldlBddOr]⟩
  | cons x rest ih =>
    intro st acc hst hacc
    obtain ⟨hst₁, hext₁, hx_v, hx_ev⟩ := hbuild st x hst
    have hacc₁ : ValidRef (build st x).1.ut.nodes.length acc := hacc.mono hext₁.length_le
    obtain ⟨hst₂, hext₂, hacc₂_v, hacc₂_ev⟩ := bddOr_spec hst₁ hacc₁ hx_v
    obtain ⟨hst₃, hext₃, hres_v, hres_ev⟩ := ih _ _ hst₂ hacc₂_v
    refine ⟨hst₃, (hext₁.trans hext₂).trans hext₃, hres_v, fun a ↦ ?_⟩
    simp only [foldlBddOr]
    rw [hres_ev a, hacc₂_ev, bfOr_eval,
      UniqueTable.evalTableRef_of_extends hst.ut_inv hext₁ hacc, hx_ev]
    simp [Bool.or_assoc]

/-- Negated board variable `¬x_{r, c}` built via constant-time edge complementation. -/
def bddNotSquare {n : ℕ} (st : IteState (n * n)) (sq : Fin n × Fin n) :
    IteState (n * n) × CEEdge ℕ :=
  let res := bddVar st (finProdFinEquiv sq)
  (res.1, res.2.complement)

private theorem bddNotSquare_spec {n : ℕ} (st : IteState (n * n)) (sq : Fin n × Fin n)
    (hst : st.Inv) :
    (bddNotSquare st sq).1.Inv ∧ st.ut.Extends (bddNotSquare st sq).1.ut ∧
      ValidRef (bddNotSquare st sq).1.ut.nodes.length (bddNotSquare st sq).2 ∧
      (bddNotSquare st sq).1.ut.evalTableRef (bddNotSquare st sq).2 =
        bfNot (bfVar (finProdFinEquiv sq)) := by
  obtain ⟨hst', hext, hr, hev⟩ := bddVar_spec hst (finProdFinEquiv sq)
  refine ⟨hst', hext, hr.complement, ?_⟩
  simp only [bddNotSquare, UniqueTable.evalTableRef_complement, hev]

/-- All board squares `(r', c')` forbidden by placing a queen at `(r, c)`: other columns in row
`r` and all attacking squares in earlier rows `r' < r`. -/
def forbiddenSquares (n : ℕ) (r c : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun r' ↦
    (List.finRange n).map fun c' ↦ (r', c')).filter fun sq ↦
      decide ((sq.1 = r ∧ sq.2 ≠ c) ∨ (sq.1 < r ∧ queensAttack sq.1 sq.2 r c = true))

private theorem mem_forbiddenSquares_iff {n : ℕ} {r c r' c' : Fin n} :
    (r', c') ∈ forbiddenSquares n r c ↔
      (r' = r ∧ c' ≠ c) ∨ (r' < r ∧ queensAttack r' c' r c = true) := by
  simp [forbiddenSquares]

/-- Build the BDD for placing a queen at `(r, c)` with no conflicts in row `r` or earlier rows. -/
def bddRowPlace (n : ℕ) (st : IteState (n * n)) (r c : Fin n) :
    IteState (n * n) × CEEdge ℕ :=
  let res₀ := bddVar st (finProdFinEquiv (r, c))
  foldlBddAnd bddNotSquare (forbiddenSquares n r c) res₀.1 res₀.2

/-- Semantics of placing a legal queen at `(r, c)` relative to row `r` and all earlier rows. -/
def rowPlaceFn (n : ℕ) (r c : Fin n) : BooleanFunction (n * n) :=
  fun a ↦ boardOfBitString n a r c &&
    (forbiddenSquares n r c).all (fun sq ↦ !boardOfBitString n a sq.1 sq.2)

private theorem bddRowPlace_spec (n : ℕ) (st : IteState (n * n)) (r c : Fin n) (hst : st.Inv) :
    (bddRowPlace n st r c).1.Inv ∧ st.ut.Extends (bddRowPlace n st r c).1.ut ∧
      ValidRef (bddRowPlace n st r c).1.ut.nodes.length (bddRowPlace n st r c).2 ∧
      (bddRowPlace n st r c).1.ut.evalTableRef (bddRowPlace n st r c).2 = rowPlaceFn n r c := by
  obtain ⟨hst₀, hext₀, hr₀, hev₀⟩ := bddVar_spec hst (finProdFinEquiv (r, c))
  obtain ⟨hst₁, hext₁, hr₁, hev₁⟩ :=
    foldlBddAnd_spec bddNotSquare (fun sq ↦ bfNot (bfVar (finProdFinEquiv sq)))
      (fun s sq hs ↦ bddNotSquare_spec s sq hs) (forbiddenSquares n r c) _ _ hst₀ hr₀
  refine ⟨hst₁, hext₀.trans hext₁, hr₁, ?_⟩
  funext a
  simp only [bddRowPlace, hev₁ a, hev₀, rowPlaceFn, boardOfBitString, bfVar_eval, bfNot_eval]

/-- Build the BDD representing that row `r` is in a legal state relative to rows `0, ..., r`
(`main.tex:455`). -/
def bddRowLegal (n : ℕ) (st : IteState (n * n)) (r : Fin n) :
    IteState (n * n) × CEEdge ℕ :=
  foldlBddOr (fun s c ↦ bddRowPlace n s r c) (List.finRange n) st CEEdge.zero

/-- Semantics of row `r` being in a legal state. -/
def rowLegalFn (n : ℕ) (r : Fin n) : BooleanFunction (n * n) :=
  fun a ↦ (List.finRange n).any (fun c ↦ rowPlaceFn n r c a)

private theorem bddRowLegal_spec (n : ℕ) (st : IteState (n * n)) (r : Fin n) (hst : st.Inv) :
    (bddRowLegal n st r).1.Inv ∧ st.ut.Extends (bddRowLegal n st r).1.ut ∧
      ValidRef (bddRowLegal n st r).1.ut.nodes.length (bddRowLegal n st r).2 ∧
      (bddRowLegal n st r).1.ut.evalTableRef (bddRowLegal n st r).2 = rowLegalFn n r := by
  obtain ⟨hst₁, hext₁, hr₁, hev₁⟩ :=
    foldlBddOr_spec (fun s c ↦ bddRowPlace n s r c) (fun c ↦ rowPlaceFn n r c)
      (fun s c hs ↦ bddRowPlace_spec n s r c hs) (List.finRange n) st CEEdge.zero hst
      (validRef_zero _)
  refine ⟨hst₁, hext₁, hr₁, ?_⟩
  funext a
  simp [bddRowLegal, hev₁ a, rowLegalFn, bfFalse_eval]

/-- **Row-by-row accumulation BDD for the $n$-Queens problem (`main.tex:455`)**: conjoins
`bddRowLegal n` for rows `0, 1, ..., n - 1` into a single Minato-canonical unique table. -/
def buildNQueensBDD (n : ℕ) : IteState (n * n) × CEEdge ℕ :=
  foldlBddAnd (bddRowLegal n) (List.finRange n) (IteState.empty (n * n)) CEEdge.one

/-- `buildNQueensBDD n` maintains the Minato-canonical `IteState.Inv` invariant. -/
theorem buildNQueensBDD_inv (n : ℕ) : (buildNQueensBDD n).1.Inv :=
  (foldlBddAnd_spec (bddRowLegal n) (rowLegalFn n) (fun s r hs ↦ bddRowLegal_spec n s r hs)
    (List.finRange n) (IteState.empty (n * n)) CEEdge.one (IteState.inv_empty _)
    (validRef_one _)).1

/-- `buildNQueensBDD n` returns a valid edge reference in its unique table. -/
theorem buildNQueensBDD_validRef (n : ℕ) :
    ValidRef (buildNQueensBDD n).1.ut.nodes.length (buildNQueensBDD n).2 :=
  (foldlBddAnd_spec (bddRowLegal n) (rowLegalFn n) (fun s r hs ↦ bddRowLegal_spec n s r hs)
    (List.finRange n) (IteState.empty (n * n)) CEEdge.one (IteState.inv_empty _)
    (validRef_one _)).2.2.1

/-- **Correctness of the row-by-row $n$-Queens BDD (`main.tex:455`)**: the accumulation BDD
evaluates to `true` on `a` if and only if `boardOfBitString n a` is a valid $n$-Queens board. -/
theorem buildNQueensBDD_eval (n : ℕ) (a : BitString (n * n)) :
    (buildNQueensBDD n).1.ut.evalTableRef (buildNQueensBDD n).2 a = true ↔
      IsNQueensBoard n (boardOfBitString n a) := by
  have hev :=
    (foldlBddAnd_spec (bddRowLegal n) (rowLegalFn n) (fun s r hs ↦ bddRowLegal_spec n s r hs)
      (List.finRange n) (IteState.empty (n * n)) CEEdge.one (IteState.inv_empty _)
      (validRef_one _)).2.2.2 a
  simp only [UniqueTable.evalTableRef_one, bfTrue_eval, Bool.true_and] at hev
  unfold buildNQueensBDD
  rw [hev]
  constructor
  · intro hall
    have hrow : ∀ r : Fin n, ∃ c : Fin n, rowPlaceFn n r c a = true := by
      intro r
      have hr := (List.all_eq_true.mp hall) r (List.mem_finRange r)
      obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hr
      exact ⟨c, hc⟩
    refine ⟨fun r ↦ ?_, fun r₁ c₁ r₂ c₂ h₁ h₂ hne ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hrow r
      exact ⟨c, (Bool.and_eq_true _ _).mp hc |>.1⟩
    · have hcol_eq : ∀ (r c : Fin n), boardOfBitString n a r c = true →
          ∀ c₀, rowPlaceFn n r c₀ a = true → c = c₀ := by
        intro r c hbc c₀ hc₀
        by_contra hne_c
        have hforb := (Bool.and_eq_true _ _).mp hc₀ |>.2
        have hmem : (r, c) ∈ forbiddenSquares n r c₀ :=
          mem_forbiddenSquares_iff.mpr (.inl ⟨rfl, hne_c⟩)
        have hnot := (List.all_eq_true.mp hforb) (r, c) hmem
        simp [hbc] at hnot
      by_cases hr : r₁ = r₂
      · subst hr
        obtain ⟨c₀, hc₀⟩ := hrow r₁
        have hc1 := hcol_eq r₁ c₁ h₁ c₀ hc₀
        have hc2 := hcol_eq r₁ c₂ h₂ c₀ hc₀
        exact absurd (by rw [hc1, hc2]) hne
      · rcases Nat.lt_or_gt_of_ne (fun h ↦ hr (Fin.ext h)) with hlt | hgt
        · obtain ⟨c₀, hc₀⟩ := hrow r₂
          have hc2 := hcol_eq r₂ c₂ h₂ c₀ hc₀
          subst hc2
          by_contra hatt
          have hatt' : queensAttack r₁ c₁ r₂ c₂ = true := Bool.eq_true_of_not_eq_false hatt
          have hforb := (Bool.and_eq_true _ _).mp hc₀ |>.2
          have hmem : (r₁, c₁) ∈ forbiddenSquares n r₂ c₂ :=
            mem_forbiddenSquares_iff.mpr (.inr ⟨hlt, hatt'⟩)
          have hnot := (List.all_eq_true.mp hforb) (r₁, c₁) hmem
          simp [h₁] at hnot
        · obtain ⟨c₀, hc₀⟩ := hrow r₁
          have hc1 := hcol_eq r₁ c₁ h₁ c₀ hc₀
          subst hc1
          by_contra hatt
          have hatt' : queensAttack r₂ c₂ r₁ c₁ = true := by
            rw [queensAttack_symm]
            exact Bool.eq_true_of_not_eq_false hatt
          have hforb := (Bool.and_eq_true _ _).mp hc₀ |>.2
          have hmem : (r₂, c₂) ∈ forbiddenSquares n r₁ c₁ :=
            mem_forbiddenSquares_iff.mpr (.inr ⟨hgt, hatt'⟩)
          have hnot := (List.all_eq_true.mp hforb) (r₂, c₂) hmem
          simp [h₂] at hnot
  · intro hB
    rw [List.all_eq_true]
    intro r _
    rw [rowLegalFn, List.any_eq_true]
    obtain ⟨c, hc⟩ := hB.row_exists r
    refine ⟨c, List.mem_finRange c, ?_⟩
    rw [rowPlaceFn, Bool.and_eq_true]
    refine ⟨hc, List.all_eq_true.mpr fun sq hsq ↦ ?_⟩
    rcases sq with ⟨r', c'⟩
    have hcond := mem_forbiddenSquares_iff.mp hsq
    simp only [Bool.not_eq_true']
    by_contra hne
    have hbt : boardOfBitString n a r' c' = true := Bool.eq_true_of_not_eq_false hne
    rcases hcond with ⟨rfl, hne_c⟩ | ⟨hlt, hatt⟩
    · exact hne_c (hB.col_unique hbt hc)
    · have hne_sq : (r', c') ≠ (r, c) := fun h ↦
        Nat.ne_of_lt hlt (congrArg Fin.val (Prod.mk.inj h).1)
      have hna := hB.no_attack r' c' r c hbt hc hne_sq
      rw [hatt] at hna
      cases hna

/-- **End-to-end $n$-Queens BDD model counting (`main.tex:455`)**: `bddSatCount` on the
row-by-row accumulation BDD equals the exact number of $n$-Queens solutions. -/
theorem bddSatCount_nQueens_eq_perm_card (n : ℕ) :
    bddSatCount (buildNQueensBDD n).1.ut (buildNQueensBDD n).2 =
      Fintype.card { σ : Equiv.Perm (Fin n) // IsNQueensPerm n σ } := by
  rw [bddSatCount_eq_satCount (buildNQueensBDD_inv n).ut_inv (buildNQueensBDD_validRef n),
    satCount]
  have heq : { a : BitString (n * n) //
      (buildNQueensBDD n).1.ut.evalTableRef (buildNQueensBDD n).2 a = true } ≃
      { a : BitString (n * n) // IsNQueensBoard n (boardOfBitString n a) } :=
    Equiv.subtypeEquivRight (fun a ↦ buildNQueensBDD_eval n a)
  rw [Fintype.card_congr (heq.trans (nQueensBoardEquivPerm n))]

/-! ### Exact $n$-Queens solution counts and concrete 4-Queens witness -/

/-- Exact 1-Queens count computed by `bddSatCount`: `1` solution. -/
theorem nQueens_count_1 : bddSatCount (buildNQueensBDD 1).1.ut (buildNQueensBDD 1).2 = 1 := by
  rw [bddSatCount_nQueens_eq_perm_card 1]
  decide

/-- Exact 2-Queens count computed by `bddSatCount`: `0` solutions. -/
theorem nQueens_count_2 : bddSatCount (buildNQueensBDD 2).1.ut (buildNQueensBDD 2).2 = 0 := by
  rw [bddSatCount_nQueens_eq_perm_card 2]
  decide

/-- Exact 3-Queens count computed by `bddSatCount`: `0` solutions. -/
theorem nQueens_count_3 : bddSatCount (buildNQueensBDD 3).1.ut (buildNQueensBDD 3).2 = 0 := by
  rw [bddSatCount_nQueens_eq_perm_card 3]
  decide

/-- Exact 4-Queens count computed by `bddSatCount`: `2` solutions. -/
theorem nQueens_count_4 : bddSatCount (buildNQueensBDD 4).1.ut (buildNQueensBDD 4).2 = 2 := by
  rw [bddSatCount_nQueens_eq_perm_card 4]
  decide

/-- Exact 5-Queens count computed by `bddSatCount`: `10` solutions. -/
theorem nQueens_count_5 : bddSatCount (buildNQueensBDD 5).1.ut (buildNQueensBDD 5).2 = 10 := by
  rw [bddSatCount_nQueens_eq_perm_card 5]
  decide

/-- Concrete 4-Queens solution placing queens at `(0, 1), (1, 3), (2, 0), (3, 2)`. -/
def queens4Board (r c : Fin 4) : Bool :=
  match r.val, c.val with
  | 0, 1 => true
  | 1, 3 => true
  | 2, 0 => true
  | 3, 2 => true
  | _, _ => false

/-- Unconditional non-degenerate witness that `queens4Board` satisfies `IsNQueensBoard 4` and is
accepted by `buildNQueensBDD 4`. -/
theorem queens4Board_accepted :
    IsNQueensBoard 4 queens4Board ∧
      (buildNQueensBDD 4).1.ut.evalTableRef (buildNQueensBDD 4).2
        (bitStringOfBoard 4 queens4Board) = true := by
  have hB : IsNQueensBoard 4 queens4Board := ⟨by decide, by decide⟩
  refine ⟨hB, (buildNQueensBDD_eval 4 _).mpr ?_⟩
  have hconv : boardOfBitString 4 (bitStringOfBoard 4 queens4Board) = queens4Board :=
    (bitStringBoardEquiv 4).right_inv queens4Board
  rw [hconv]
  exact hB

end Papers.arxiv_2305_00039
