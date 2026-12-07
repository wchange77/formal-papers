module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpeng Liu, "Linked Array Tree: A
   Constant-Time Search Structure for Big Data", arXiv:2504.00828,
   https://arxiv.org/abs/2504.00828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00828.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (`findLeftDataArray`) and Clear-Scan Combinators

Executable implementation, functional correctness, and exact step-count bounds for Algorithm 2
(finding the left data array, `main.tex:146-162`) and the deletion clear-check scan
(`main.tex:163-165, 260-272`) from Songpeng Liu, *"Linked Array Tree: A Constant-Time Search
Structure for Big Data"* (`arXiv:2504.00828`).

## Main definitions

- `leftSearchKey`: key conversion `k - (k mod r) - 1` (`main.tex:157`).
- `scanDown`: right-to-left slot scan on an index array with `isOnBranch` propagation.
- `LATNode.findLeftNode`, `LinkedArrayTree.findLeftDataArray`: Algorithm 2 returning
  `(leftBlock?, steps)`.
- `IsMaxBlockLe`: exact specification that `res` is the maximum allocated data-array block
  `≤ target`.
- `scanUp`: left-to-right emptiness check returning `(isEmpty, steps)`.

## Main results

- `leftSearchKey_div`, `leftSearchKey_mod`, `leftSearchKey_div_lt`: arithmetic properties of
  the key conversion (`main.tex:157`).
- `LATNode.findLeftNode_true_master`, `LinkedArrayTree.findLeftDataArray_correct`:
  Algorithm 2 correctness and exact step bounds (`I_b = h`, `I_w = (2h - 3) * r`, slot-indexed
  cancellation bound `(2h - 3) * r - j`, and failure bound `(h - 1) * r - 1`).
- `scanUp_fst_eq_true_iff`, `scanUp_snd_of_true`, `scanUp_of_exists_true`,
  `scanUp_eq_of_zero_true`: exact semantics and step counts for `scanUp`.
-/

namespace Papers.arxiv_2504_00828

public section

universe u v

/-! ### Key Conversion (`main.tex:157`) -/

/-- Key conversion from Algorithm 2 (`main.tex:157`): `key - (key mod radix) - 1`, which
places the left-data-array search strictly to the left of the data array containing `k`. -/
def leftSearchKey (r k : ℕ) : ℕ :=
  k - k % r - 1

/-- For `0 < r` and `r ≤ k`, `leftSearchKey r k + 1 = (k / r) * r`. -/
theorem leftSearchKey_add_one {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    leftSearchKey r k + 1 = (k / r) * r := by
  unfold leftSearchKey
  have hdiv := Nat.div_add_mod k r
  have hq : 1 ≤ k / r := Nat.div_pos hk hr
  have hmul : r ≤ r * (k / r) := by
    calc r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * (k / r) := Nat.mul_le_mul_left r hq
  have hcomm : r * (k / r) = (k / r) * r := Nat.mul_comm r (k / r)
  omega

private theorem leftSearchKey_decomp {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    leftSearchKey r k = r * (k / r - 1) + (r - 1) := by
  have hadd := leftSearchKey_add_one hr hk
  have hq : 1 ≤ k / r := Nat.div_pos hk hr
  have h1 : (k / r) * r = r * (k / r - 1) + r := by
    have := Nat.sub_add_cancel hq
    calc (k / r) * r = (k / r - 1 + 1) * r := by rw [this]
      _ = r * (k / r - 1) + r := by ring
  omega

/-- For `0 < r` and `r ≤ k`, the data-array block index of `leftSearchKey r k` is
`k / r - 1`. -/
theorem leftSearchKey_div {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    leftSearchKey r k / r = k / r - 1 := by
  rw [leftSearchKey_decomp hr hk, Nat.mul_add_div hr,
    Nat.div_eq_of_lt (show r - 1 < r by omega), add_zero]

/-- For `0 < r` and `r ≤ k`, the slot remainder of `leftSearchKey r k` is `r - 1`. -/
theorem leftSearchKey_mod {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    leftSearchKey r k % r = r - 1 := by
  rw [leftSearchKey_decomp hr hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (show r - 1 < r by omega)]

/-- For `0 < r` and `r ≤ k`, `leftSearchKey r k` lies in a strictly smaller data-array block
than `k`, preventing Algorithm 2 from revisiting the newly allocated data array
(`main.tex:157`). -/
theorem leftSearchKey_div_lt {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    leftSearchKey r k / r < k / r := by
  rw [leftSearchKey_div hr hk]
  have hq : 1 ≤ k / r := Nat.div_pos hk hr
  omega

/-! ### `scanDown` Combinator -/

/-- Scan index-array slots `j, j - 1, ..., 0` using `probe idx onBranch`. Only the starting
slot `j` inherits `firstOnBranch`; all strictly smaller slots `j - 1, ..., 0` are probed with
`onBranch = false`. -/
def scanDown {r : ℕ} (probe : Fin r → Bool → Option ℕ × ℕ) :
    (j : ℕ) → j < r → Bool → Option ℕ × ℕ
  | 0, hj, firstOnBranch => probe ⟨0, hj⟩ firstOnBranch
  | j + 1, hj, firstOnBranch =>
    let cur := probe ⟨j + 1, hj⟩ firstOnBranch
    if cur.1.isSome then cur
    else
      let rest := scanDown probe j (Nat.lt_of_succ_lt hj) false
      (rest.1, cur.2 + rest.2)

@[simp]
theorem scanDown_zero {r : ℕ} (probe : Fin r → Bool → Option ℕ × ℕ)
    (h0 : 0 < r) (b : Bool) :
    scanDown probe 0 h0 b = probe ⟨0, h0⟩ b := by
  rfl

/-- Unfolding one step of `scanDown` at `j + 1`. -/
theorem scanDown_succ {r : ℕ} (probe : Fin r → Bool → Option ℕ × ℕ)
    (j : ℕ) (hj : j + 1 < r) (b : Bool) :
    scanDown probe (j + 1) hj b =
      let cur := probe ⟨j + 1, hj⟩ b
      if cur.1.isSome then cur
      else
        let rest := scanDown probe j (Nat.lt_of_succ_lt hj) false
        (rest.1, cur.2 + rest.2) := by
  rfl

/-- Congruence for `scanDown`: two probes agreeing on every visited `(idx, onBranch)` pair
yield identical results and step counts. -/
theorem scanDown_congr {r : ℕ} {p₁ p₂ : Fin r → Bool → Option ℕ × ℕ}
    {j : ℕ} (hj : j < r) (b₁ b₂ : Bool)
    (htop : p₁ ⟨j, hj⟩ b₁ = p₂ ⟨j, hj⟩ b₂)
    (hrest : ∀ (i : Fin r), i.val < j → p₁ i false = p₂ i false) :
    scanDown p₁ j hj b₁ = scanDown p₂ j hj b₂ := by
  cases j with
  | zero => exact htop
  | succ j' =>
    rw [scanDown_succ, scanDown_succ]
    simp only [htop]
    split
    · rfl
    · have hj' : j' < r := Nat.lt_of_succ_lt hj
      have hsub := scanDown_congr hj' false false (hrest ⟨j', hj'⟩ (Nat.lt_succ_self j'))
        (fun i hi ↦ hrest i (Nat.lt_succ_of_lt hi))
      simp only [hsub]

/-- When the starting slot `j` probes to `some val`, `scanDown` returns that result
immediately. -/
theorem scanDown_of_top_some {r : ℕ} {probe : Fin r → Bool → Option ℕ × ℕ}
    {j : ℕ} (hj : j < r) (b : Bool) {val : ℕ}
    (htop : (probe ⟨j, hj⟩ b).1 = some val) :
    scanDown probe j hj b = probe ⟨j, hj⟩ b := by
  cases j with
  | zero => exact scanDown_zero probe hj b
  | succ j' =>
    rw [scanDown_succ]
    simp [htop]

/-- When the starting slot `j + 1` probes to `none`, `scanDown` continues from `j` with
`onBranch = false` and adds the step counts. -/
theorem scanDown_of_top_none_succ {r : ℕ} {probe : Fin r → Bool → Option ℕ × ℕ}
    {j : ℕ} (hj : j + 1 < r) (b : Bool)
    (htop : (probe ⟨j + 1, hj⟩ b).1 = none) :
    scanDown probe (j + 1) hj b =
      ((scanDown probe j (Nat.lt_of_succ_lt hj) false).1,
        (probe ⟨j + 1, hj⟩ b).2 + (scanDown probe j (Nat.lt_of_succ_lt hj) false).2) := by
  rw [scanDown_succ]
  simp [htop]

/-- If every slot `≤ j` probes to `(none, 1)` off-branch, then `scanDown ... false` returns
`(none, j + 1)`. -/
theorem scanDown_false_none {r : ℕ} {probe : Fin r → Bool → Option ℕ × ℕ}
    {j : ℕ} (hj : j < r)
    (hnone : ∀ i : Fin r, i.val ≤ j → probe i false = (none, 1)) :
    scanDown probe j hj false = (none, j + 1) := by
  induction j with
  | zero => exact hnone ⟨0, hj⟩ (Nat.le_refl 0)
  | succ j ih =>
    rw [scanDown_succ, hnone ⟨j + 1, hj⟩ (Nat.le_refl _)]
    have hrest := ih (Nat.lt_of_succ_lt hj) (fun i hi ↦ hnone i (Nat.le_succ_of_le hi))
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hrest]
    congr 1
    omega

/-- If `i₀ ≤ j` is the largest slot `≤ j` returning `some b` off-branch (while every slot in
`(i₀, j]` returns `(none, 1)`), then `scanDown ... false` returns
`(some b, (j - i₀) + (probe i₀ false).2)`. -/
theorem scanDown_false_some {r : ℕ} {probe : Fin r → Bool → Option ℕ × ℕ}
    {j : ℕ} (hj : j < r) {i₀ : Fin r} {b : ℕ}
    (hi₀_le : i₀.val ≤ j)
    (hi₀_some : (probe i₀ false).1 = some b)
    (habove : ∀ i : Fin r, i₀.val < i.val → i.val ≤ j → probe i false = (none, 1)) :
    scanDown probe j hj false = (some b, (j - i₀.val) + (probe i₀ false).2) := by
  induction j with
  | zero =>
    have heq : i₀ = ⟨0, hj⟩ := Fin.ext (show i₀.val = 0 by omega)
    subst heq
    rw [scanDown_zero]
    cases h : probe ⟨0, hj⟩ false with
    | mk fst snd =>
      simp only [h] at hi₀_some ⊢
      simp [hi₀_some]
  | succ j ih =>
    by_cases htop : i₀.val = j + 1
    · have heq : i₀ = ⟨j + 1, hj⟩ := Fin.ext htop
      subst heq
      rw [scanDown_succ]
      cases h : probe ⟨j + 1, hj⟩ false with
      | mk fst snd =>
        simp only [h] at hi₀_some ⊢
        simp [hi₀_some]
    · have hi₀_lt : i₀.val < j + 1 := by omega
      rw [scanDown_succ, habove ⟨j + 1, hj⟩ hi₀_lt (Nat.le_refl _)]
      have hrest := ih (Nat.lt_of_succ_lt hj) (by omega)
        (fun i h1 h2 ↦ habove i h1 (Nat.le_succ_of_le h2))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hrest]
      congr 1
      omega

/-! ### Algorithm 2: `findLeftNode` and `findLeftDataArray` (`main.tex:146-162`) -/

/-- Recursive search of Algorithm 2 (`main.tex:146-162`) on an index node at remaining depth
`d' + 1`. When `isOnBranch = true`, starts at the remainder of `target` for the current level
and returns the largest allocated block `≤ target`; when `isOnBranch = false`, scans from
`r - 1` down to `0` and returns the largest allocated block in the subtree. Returns
`(foundBlock?, steps)`. -/
def LATNode.findLeftNode {r : ℕ} {α : Type u} :
    {d' : ℕ} → LATNode r α (d' + 1) → ℕ → Bool → Option ℕ × ℕ
  | 0, .index children, target, isOnBranch =>
    let start := if isOnBranch then target % r else r - 1
    if h : start < r then
      scanDown (fun idx _ ↦ (children idx).elim (none, 1) fun _ ↦ (some idx.val, 2))
        start h isOnBranch
    else (none, 0)
  | d' + 1, .index children, target, isOnBranch =>
    let start := if isOnBranch then (target / r ^ (d' + 1)) % r else r - 1
    if h : start < r then
      scanDown
        (fun idx onBranch ↦
          (children idx).elim (none, 1) fun child ↦
            let res := LATNode.findLeftNode child (target % r ^ (d' + 1)) onBranch
            (res.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), res.2 + 1))
        start h isOnBranch
    else (none, 0)
termination_by d' _ _ _ => d'

/-- Unfolding `findLeftNode` at `d' = 0` (lowest index level, pointing to data arrays). -/
theorem LATNode.findLeftNode_zero {r : ℕ} {α : Type u}
    (children : Fin r → LATChild r α 0) (target : ℕ) (isOnBranch : Bool) :
    LATNode.findLeftNode (.index children) target isOnBranch =
      let start := if isOnBranch then target % r else r - 1
      if h : start < r then
        scanDown (fun idx _ ↦ (children idx).elim (none, 1) fun _ ↦ (some idx.val, 2))
          start h isOnBranch
      else (none, 0) := by
  rw [LATNode.findLeftNode]

/-- Unfolding `findLeftNode` at `d' + 1` (higher index level, pointing to index arrays). -/
theorem LATNode.findLeftNode_succ {r d' : ℕ} {α : Type u}
    (children : Fin r → LATChild r α (d' + 1)) (target : ℕ) (isOnBranch : Bool) :
    LATNode.findLeftNode (.index children) target isOnBranch =
      let start := if isOnBranch then (target / r ^ (d' + 1)) % r else r - 1
      if h : start < r then
        scanDown
          (fun idx onBranch ↦
            (children idx).elim (none, 1) fun child ↦
              let res := LATNode.findLeftNode child (target % r ^ (d' + 1)) onBranch
              (res.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), res.2 + 1))
          start h isOnBranch
      else (none, 0) := by
  rw [LATNode.findLeftNode]

/-- Tree-level Algorithm 2 (`main.tex:146-162`): given key `k`, converts to
`leftSearchKey r k = k - (k mod r) - 1` (`main.tex:157`) and searches from the root for the
immediately preceding allocated data-array block, returning `(leftBlock?, steps)`. -/
def LinkedArrayTree.findLeftDataArray {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : Option ℕ × ℕ :=
  match d, t.root with
  | 0, _ => (none, 0)
  | _ + 1, root =>
    if k < r then (none, 0)
    else LATNode.findLeftNode root (leftSearchKey r k / r) true

@[simp]
theorem LinkedArrayTree.findLeftDataArray_zero {r : ℕ} {α : Type u}
    (t : LinkedArrayTree r 0 α) (k : ℕ) :
    t.findLeftDataArray k = (none, 0) := by
  rfl

/-- Unfolding `findLeftDataArray` for height `≥ 2` (`d = d' + 1`). -/
theorem LinkedArrayTree.findLeftDataArray_succ {r d' : ℕ} {α : Type u}
    (t : LinkedArrayTree r (d' + 1) α) (k : ℕ) :
    t.findLeftDataArray k =
      if k < r then (none, 0)
      else LATNode.findLeftNode t.root (leftSearchKey r k / r) true := by
  rfl

/-- Mapping values preserves `findLeftNode` identically (result and step count). -/
theorem LATNode.findLeftNode_map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d' : ℕ} → (node : LATNode r α (d' + 1)) → (target : ℕ) → (isOnBranch : Bool) →
      LATNode.findLeftNode (node.map f) target isOnBranch =
        LATNode.findLeftNode node target isOnBranch
  | 0, .index children, target, isOnBranch => by
    rw [LATNode.map_index, LATNode.findLeftNode_zero, LATNode.findLeftNode_zero]
    dsimp only
    by_cases hlt : (if isOnBranch = true then target % r else r - 1) < r
    · simp only [hlt, ↓reduceDIte]
      apply scanDown_congr
      · cases children _ <;> simp
      · intro i _
        cases children i <;> simp
    · simp [hlt]
  | d' + 1, .index children, target, isOnBranch => by
    rw [LATNode.map_index, LATNode.findLeftNode_succ, LATNode.findLeftNode_succ]
    dsimp only
    by_cases hlt : (if isOnBranch = true then target / r ^ (d' + 1) % r else r - 1) < r
    · simp only [hlt, ↓reduceDIte]
      apply scanDown_congr
      · cases children _ with
        | null => simp
        | ptr child =>
          simp only [LATChild.map_ptr, LATChild.elim_ptr]
          rw [LATNode.findLeftNode_map f child]
      · intro i _
        cases children i with
        | null => simp
        | ptr child =>
          simp only [LATChild.map_ptr, LATChild.elim_ptr]
          rw [LATNode.findLeftNode_map f child]
    · simp [hlt]
termination_by d' _ _ _ => d'

/-- Mapping values preserves `findLeftDataArray` identically. -/
theorem LinkedArrayTree.findLeftDataArray_map {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) (k : ℕ) :
    (t.map f).findLeftDataArray k = t.findLeftDataArray k := by
  cases d with
  | zero => rfl
  | succ d' =>
    unfold LinkedArrayTree.findLeftDataArray
    simp only [LinkedArrayTree.map_root]
    split
    · rfl
    · exact LATNode.findLeftNode_map f t.root _ true

/-- Off-branch `findLeftNode` does not depend on `target`. -/
theorem LATNode.findLeftNode_false_irrel {r : ℕ} {α : Type u} :
    {d' : ℕ} → (node : LATNode r α (d' + 1)) → (t₁ t₂ : ℕ) →
      LATNode.findLeftNode node t₁ false = LATNode.findLeftNode node t₂ false
  | 0, .index children, t₁, t₂ => by
    rw [LATNode.findLeftNode_zero, LATNode.findLeftNode_zero]
    simp
  | d' + 1, .index children, t₁, t₂ => by
    rw [LATNode.findLeftNode_succ, LATNode.findLeftNode_succ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : r - 1 < r
    · simp only [hlt, ↓reduceDIte]
      apply scanDown_congr
      · cases children _ with
        | null => simp only [LATChild.elim_null]
        | ptr child =>
          simp only [LATChild.elim_ptr]
          rw [LATNode.findLeftNode_false_irrel child]
      · intro i _
        cases children i with
        | null => simp only [LATChild.elim_null]
        | ptr child =>
          simp only [LATChild.elim_ptr]
          rw [LATNode.findLeftNode_false_irrel child]
    · simp [hlt]
termination_by d' _ _ _ => d'

private theorem pow_sub_one_div_mod {r : ℕ} (hr : 0 < r) (d' : ℕ) :
    (r ^ (d' + 1) - 1) / r ^ d' = r - 1 ∧ (r ^ (d' + 1) - 1) % r ^ d' = r ^ d' - 1 := by
  have hpow : 0 < r ^ d' := Nat.pow_pos hr
  have heq : r ^ (d' + 1) - 1 = r ^ d' * (r - 1) + (r ^ d' - 1) := by
    have h1 : r ^ (d' + 1) = r ^ d' * (r - 1) + r ^ d' := by
      have := Nat.sub_add_cancel hr
      calc r ^ (d' + 1) = r ^ d' * r := pow_succ r d'
        _ = r ^ d' * (r - 1 + 1) := by rw [this]
        _ = r ^ d' * (r - 1) + r ^ d' := by ring
    omega
  constructor
  · rw [heq, Nat.mul_add_div hpow, Nat.div_eq_of_lt (show r ^ d' - 1 < r ^ d' by omega), add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (show r ^ d' - 1 < r ^ d' by omega)]

/-- On-branch `findLeftNode` with the maximal target `r^(d'+1) - 1` behaves identically to
off-branch `findLeftNode`, because every base-`r` digit of `r^(d'+1) - 1` is `r - 1`. -/
theorem LATNode.findLeftNode_max_true_eq_false {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d' : ℕ} → (node : LATNode r α (d' + 1)) → (t₂ : ℕ) →
      LATNode.findLeftNode node (r ^ (d' + 1) - 1) true =
        LATNode.findLeftNode node t₂ false
  | 0, .index children, t₂ => by
    rw [LATNode.findLeftNode_zero, LATNode.findLeftNode_zero]
    have hmod : (r ^ 1 - 1) % r = r - 1 := by
      rw [pow_one, Nat.mod_eq_of_lt (by omega)]
    have hlt : r - 1 < r := by omega
    simp only [↓reduceIte, Bool.false_eq_true, hmod, hlt, ↓reduceDIte]
    exact scanDown_congr hlt true false rfl (fun _ _ ↦ rfl)
  | d' + 1, .index children, t₂ => by
    rw [LATNode.findLeftNode_succ, LATNode.findLeftNode_succ]
    obtain ⟨hdiv, hmod⟩ := pow_sub_one_div_mod hr (d' + 1)
    have hdivmod : (r ^ (d' + 2) - 1) / r ^ (d' + 1) % r = r - 1 := by
      rw [hdiv, Nat.mod_eq_of_lt (by omega)]
    have hlt : r - 1 < r := by omega
    simp only [↓reduceIte, Bool.false_eq_true, hdivmod, hmod, hlt, ↓reduceDIte]
    apply scanDown_congr hlt true false
    · cases children _ with
      | null => simp only [LATChild.elim_null]
      | ptr child =>
        simp only [LATChild.elim_ptr]
        rw [LATNode.findLeftNode_max_true_eq_false hr child (t₂ % r ^ (d' + 1))]
    · intro i _
      cases children i with
      | null => simp only [LATChild.elim_null]
      | ptr child =>
        simp only [LATChild.elim_ptr]
        rw [LATNode.findLeftNode_false_irrel child]
termination_by d' _ _ => d'

/-! ### Exact Specification and Step-Count Theorems for Algorithm 2 -/

/-- Exact specification of Algorithm 2: `res = some b` iff `b` is the maximum allocated block
in `node` with `b ≤ target`, and `res = none` iff every allocated block in `node` exceeds
`target`. -/
def IsMaxBlockLe {r d : ℕ} {α : Type u} (node : LATNode r α d) (target : ℕ) :
    Option ℕ → Prop
  | some b =>
    b ∈ node.allocatedBlocks ∧ b ≤ target ∧ ∀ x ∈ node.allocatedBlocks, x ≤ target → x ≤ b
  | none =>
    ∀ x ∈ node.allocatedBlocks, target < x

/-- Unfolding `IsMaxBlockLe` at `some b`. -/
theorem isMaxBlockLe_some_iff {r d : ℕ} {α : Type u} {node : LATNode r α d} {target b : ℕ} :
    IsMaxBlockLe node target (some b) ↔
      b ∈ node.allocatedBlocks ∧ b ≤ target ∧ ∀ x ∈ node.allocatedBlocks, x ≤ target → x ≤ b := by
  rfl

/-- Unfolding `IsMaxBlockLe` at `none`. -/
theorem isMaxBlockLe_none_iff {r d : ℕ} {α : Type u} {node : LATNode r α d} {target : ℕ} :
    IsMaxBlockLe node target none ↔ ∀ x ∈ node.allocatedBlocks, target < x := by
  rfl

/-- Membership characterization in `allocatedBlocks` of an index node. -/
theorem LATNode.mem_allocatedBlocks_index_iff {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) (b : ℕ) :
    b ∈ (LATNode.index children).allocatedBlocks ↔
      ∃ (i : Fin r) (child : LATNode r α d) (rel : ℕ),
        children i = .ptr child ∧ rel ∈ child.allocatedBlocks ∧ b = i.val * r ^ d + rel := by
  rw [LATNode.allocatedBlocks_index, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hi⟩
    cases hc : children i with
    | null => simp [hc] at hi
    | ptr child =>
      simp only [hc, LATChild.elim_ptr, List.mem_map] at hi
      rcases hi with ⟨rel, hrel, rfl⟩
      exact ⟨i, child, rel, hc, hrel, rfl⟩
  · rintro ⟨i, child, rel, hc, hrel, rfl⟩
    refine ⟨i, List.mem_finRange i, ?_⟩
    simp only [hc, LATChild.elim_ptr, List.mem_map]
    exact ⟨rel, hrel, rfl⟩

/-- At `d = 0`, a non-empty data array has `allocatedBlocks = [0]`. -/
theorem LATNode.allocatedBlocks_eq_singleton_of_hasData {r : ℕ} {α : Type u}
    {node : LATNode r α 0} (hd : node.hasData) :
    node.allocatedBlocks = [0] := by
  cases node with
  | data slots =>
    rw [LATNode.hasData_data_iff] at hd
    rcases hd with ⟨i, hi⟩
    rw [LATNode.allocatedBlocks_data]
    have hany : (List.finRange r).any (fun j ↦ (slots j).isSome) = true :=
      List.any_eq_true.mpr ⟨i, List.mem_finRange i, hi⟩
    simp [hany]

private theorem exists_max_fin {r : ℕ} {P : Fin r → Prop}
    {j : ℕ} (hj : j < r) (hex : ∃ i : Fin r, i.val ≤ j ∧ P i) :
    ∃ i₀ : Fin r, i₀.val ≤ j ∧ P i₀ ∧ ∀ i : Fin r, i₀.val < i.val → i.val ≤ j → ¬P i := by
  classical
  induction j with
  | zero =>
    rcases hex with ⟨i, hi, hpi⟩
    have hi0 : i = ⟨0, hj⟩ := Fin.ext (show i.val = 0 by omega)
    subst hi0
    exact ⟨⟨0, hj⟩, Nat.le_refl 0, hpi, fun _ h1 h2 ↦ by omega⟩
  | succ j ih =>
    by_cases htop : P ⟨j + 1, hj⟩
    · exact ⟨⟨j + 1, hj⟩, Nat.le_refl _, htop, fun _ h1 h2 ↦ by
        simp only at h1; omega⟩
    · have hex' : ∃ i : Fin r, i.val ≤ j ∧ P i := by
        rcases hex with ⟨i, hi, hpi⟩
        have hne : i.val ≠ j + 1 := by
          intro heq
          exact htop (by convert hpi using 1; exact Fin.ext heq.symm)
        exact ⟨i, by omega, hpi⟩
      rcases ih (Nat.lt_of_succ_lt hj) hex' with ⟨i₀, hi₀_le, hpi₀, hmax⟩
      refine ⟨i₀, Nat.le_succ_of_le hi₀_le, hpi₀, fun i h1 h2 ↦ ?_⟩
      by_cases hi_top : i.val = j + 1
      · intro hpi
        exact htop (by convert hpi using 1; exact Fin.ext hi_top.symm)
      · exact hmax i h1 (by omega)

/-- Off-branch `findLeftNode` on any non-empty well-formed index node always succeeds,
returning the maximum allocated block in the subtree in between `d' + 2` and
`(d' + 1) * r + 1` steps. -/
theorem LATNode.findLeftNode_false_spec {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d' : ℕ} → {node : LATNode r α (d' + 1)} →
      node.NonEmptySubtree → node.hasData → (target : ℕ) →
      ∃ b : ℕ,
        (LATNode.findLeftNode node target false).1 = some b ∧
        b ∈ node.allocatedBlocks ∧
        (∀ x ∈ node.allocatedBlocks, x ≤ b) ∧
        d' + 2 ≤ (LATNode.findLeftNode node target false).2 ∧
        (LATNode.findLeftNode node target false).2 ≤ (d' + 1) * r + 1
  | 0, .index children, hne, hdata, target => by
    rw [LATNode.nonEmptySubtree_index_iff] at hne
    rw [LATNode.hasData_index_iff] at hdata
    rw [LATNode.findLeftNode_zero]
    have hlt : r - 1 < r := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
    have hex : ∃ i : Fin r, i.val ≤ r - 1 ∧ (children i).isPtr = true := by
      rcases hdata with ⟨i, child, hc, _⟩
      exact ⟨i, by omega, by simp [hc]⟩
    rcases exists_max_fin (P := fun i ↦ (children i).isPtr = true) hlt hex with
      ⟨i₀, hi₀_le, hi₀_ptr, hmax⟩
    cases hc₀ : children i₀ with
    | null => simp [hc₀] at hi₀_ptr
    | ptr child₀ =>
      have habove : ∀ i : Fin r, i₀.val < i.val → i.val ≤ r - 1 →
          ((children i).elim (none, 1) fun _ ↦ (some i.val, 2)) = (none, 1) := by
        intro i h1 h2
        cases hci : children i with
        | null => exact LATChild.elim_null _ _
        | ptr c => exact absurd (by simp [hci]) (hmax i h1 h2)
      have hscan := scanDown_false_some
        (probe := fun idx _ ↦ (children idx).elim (none, 1) fun _ ↦ (some idx.val, 2))
        hlt (i₀ := i₀) (b := i₀.val) hi₀_le (by simp [hc₀]) habove
      rw [hscan]
      refine ⟨i₀.val, rfl, ?_, ?_, ?_, ?_⟩
      · rw [LATNode.mem_allocatedBlocks_index_iff]
        have hcb : child₀.allocatedBlocks = [0] :=
          LATNode.allocatedBlocks_eq_singleton_of_hasData (hne i₀ child₀ hc₀).1
        exact ⟨i₀, child₀, 0, hc₀, by simp [hcb], by simp⟩
      · intro x hx
        rw [LATNode.mem_allocatedBlocks_index_iff] at hx
        rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
        have hrel0 : rel = 0 := by
          have hrel_lt := child.mem_allocatedBlocks_lt hrel
          simp only [pow_zero, Nat.lt_one_iff] at hrel_lt
          exact hrel_lt
        have hile : i.val ≤ i₀.val := by
          by_contra hgt
          exact hmax i (by omega) (by omega) (by simp [hci])
        simp [hrel0, hile]
      · simp [hc₀]
      · simp only [hc₀, LATChild.elim_ptr]
        omega
  | d' + 1, .index children, hne, hdata, target => by
    rw [LATNode.nonEmptySubtree_index_iff] at hne
    rw [LATNode.hasData_index_iff] at hdata
    rw [LATNode.findLeftNode_succ]
    have hlt : r - 1 < r := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
    have hex : ∃ i : Fin r, i.val ≤ r - 1 ∧ (children i).isPtr = true := by
      rcases hdata with ⟨i, child, hc, _⟩
      exact ⟨i, by omega, by simp [hc]⟩
    rcases exists_max_fin (P := fun i ↦ (children i).isPtr = true) hlt hex with
      ⟨i₀, hi₀_le, hi₀_ptr, hmax⟩
    cases hc₀ : children i₀ with
    | null => simp [hc₀] at hi₀_ptr
    | ptr child₀ =>
      have hne₀ := hne i₀ child₀ hc₀
      rcases LATNode.findLeftNode_false_spec hr hne₀.2 hne₀.1 (target % r ^ (d' + 1)) with
        ⟨rel₀, hres₀, hmem₀, hmax₀, hlo₀, hhi₀⟩
      let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
        (children idx).elim (none, 1) fun child ↦
          let res := LATNode.findLeftNode child (target % r ^ (d' + 1)) onBranch
          (res.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), res.2 + 1)
      have hp₀ : (probe i₀ false).1 = some (i₀.val * r ^ (d' + 1) + rel₀) := by
        simp [probe, hc₀, hres₀]
      have hp₀_snd : (probe i₀ false).2 =
          (LATNode.findLeftNode child₀ (target % r ^ (d' + 1)) false).2 + 1 := by
        simp [probe, hc₀]
      have habove : ∀ i : Fin r, i₀.val < i.val → i.val ≤ r - 1 → probe i false = (none, 1) := by
        intro i h1 h2
        cases hci : children i with
        | null => simp [probe, hci]
        | ptr c => exact absurd (by simp [hci]) (hmax i h1 h2)
      have hscan := scanDown_false_some (probe := probe) hlt (i₀ := i₀)
        (b := i₀.val * r ^ (d' + 1) + rel₀) hi₀_le hp₀ habove
      refine ⟨i₀.val * r ^ (d' + 1) + rel₀, ?_, ?_, ?_, ?_, ?_⟩
      · exact congrArg Prod.fst hscan
      · rw [LATNode.mem_allocatedBlocks_index_iff]
        exact ⟨i₀, child₀, rel₀, hc₀, hmem₀, rfl⟩
      · intro x hx
        rw [LATNode.mem_allocatedBlocks_index_iff] at hx
        rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
        have hile : i.val ≤ i₀.val := by
          by_contra hgt
          exact hmax i (by omega) (by omega) (by simp [hci])
        by_cases heq : i = i₀
        · subst heq
          rw [hc₀] at hci
          cases hci
          exact Nat.add_le_add_left (hmax₀ rel hrel) _
        · have hilt : i.val < i₀.val := by
            have : i.val ≠ i₀.val := fun h ↦ heq (Fin.ext h)
            omega
          have hrellt : rel < r ^ (d' + 1) := child.mem_allocatedBlocks_lt hrel
          calc i.val * r ^ (d' + 1) + rel
              ≤ i.val * r ^ (d' + 1) + r ^ (d' + 1) := by omega
            _ = (i.val + 1) * r ^ (d' + 1) := by ring
            _ ≤ i₀.val * r ^ (d' + 1) := Nat.mul_le_mul_right _ hilt
            _ ≤ i₀.val * r ^ (d' + 1) + rel₀ := Nat.le_add_right _ _
      · rw [congrArg Prod.snd hscan, hp₀_snd]
        omega
      · rw [congrArg Prod.snd hscan, hp₀_snd]
        have hstep : (r - 1 - i₀.val) +
            ((LATNode.findLeftNode child₀ (target % r ^ (d' + 1)) false).2 + 1) ≤
            r + ((d' + 1) * r + 1) := by omega
        calc (r - 1 - i₀.val) +
              ((LATNode.findLeftNode child₀ (target % r ^ (d' + 1)) false).2 + 1)
            ≤ r + ((d' + 1) * r + 1) := hstep
          _ = (d' + 2) * r + 1 := by ring
termination_by d' _ _ _ _ => d'

private theorem scanDown_children_false {r d' : ℕ} (hr : 0 < r) {α : Type u}
    (children : Fin r → LATChild r α (d' + 1))
    (hne : (LATNode.index children).NonEmptySubtree)
    (target : ℕ) (lim : ℕ) (hlim : lim < r) :
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
      (children idx).elim (none, 1) fun child ↦
        let res := LATNode.findLeftNode child (target % r ^ (d' + 1)) onBranch
        (res.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), res.2 + 1)
    let res := scanDown probe lim hlim false
    (∀ b, res.1 = some b →
      ∃ (i₀ : Fin r) (child₀ : LATNode r α (d' + 1)) (rel₀ : ℕ),
        i₀.val ≤ lim ∧ children i₀ = .ptr child₀ ∧
        rel₀ ∈ child₀.allocatedBlocks ∧ b = i₀.val * r ^ (d' + 1) + rel₀ ∧
        (∀ x ∈ child₀.allocatedBlocks, x ≤ rel₀) ∧
        (∀ i : Fin r, i₀.val < i.val → i.val ≤ lim → children i = .null) ∧
        d' + 3 ≤ res.2 ∧ res.2 ≤ (lim - i₀.val) + (d' + 1) * r + 2) ∧
    (res.1 = none →
      (∀ i : Fin r, i.val ≤ lim → children i = .null) ∧ res.2 = lim + 1) := by
  rw [LATNode.nonEmptySubtree_index_iff] at hne
  intro probe res
  by_cases hex : ∃ i : Fin r, i.val ≤ lim ∧ (children i).isPtr = true
  · rcases exists_max_fin (P := fun i ↦ (children i).isPtr = true) hlim hex with
      ⟨i₀, hi₀_le, hi₀_ptr, hmax⟩
    cases hc₀ : children i₀ with
    | null => simp [hc₀] at hi₀_ptr
    | ptr child₀ =>
      have hne₀ := hne i₀ child₀ hc₀
      rcases LATNode.findLeftNode_false_spec hr hne₀.2 hne₀.1 (target % r ^ (d' + 1)) with
        ⟨rel₀, hres₀, hmem₀, hmax₀, hlo₀, hhi₀⟩
      have habove_null : ∀ i : Fin r, i₀.val < i.val → i.val ≤ lim → children i = .null := by
        intro i h1 h2
        cases hci : children i with
        | null => rfl
        | ptr c => exact absurd (by simp [hci]) (hmax i h1 h2)
      have habove : ∀ i : Fin r, i₀.val < i.val → i.val ≤ lim → probe i false = (none, 1) := by
        intro i h1 h2
        simp [probe, habove_null i h1 h2]
      have hp₀ : (probe i₀ false).1 = some (i₀.val * r ^ (d' + 1) + rel₀) := by
        simp [probe, hc₀, hres₀]
      have hp₀_snd : (probe i₀ false).2 =
          (LATNode.findLeftNode child₀ (target % r ^ (d' + 1)) false).2 + 1 := by
        simp [probe, hc₀]
      have hscan : res = (some (i₀.val * r ^ (d' + 1) + rel₀),
          (lim - i₀.val) + (probe i₀ false).2) :=
        scanDown_false_some (probe := probe) hlim hi₀_le hp₀ habove
      refine ⟨?_, ?_⟩
      · intro b hb
        rw [hscan] at hb
        injection hb with hb_eq
        subst hb_eq
        refine ⟨i₀, child₀, rel₀, hi₀_le, hc₀, hmem₀, rfl, hmax₀, habove_null, ?_, ?_⟩
        · rw [hscan, hp₀_snd]; omega
        · rw [hscan, hp₀_snd]; omega
      · intro hnone
        rw [hscan] at hnone
        cases hnone
  · push Not at hex
    have hall_null : ∀ i : Fin r, i.val ≤ lim → children i = .null := by
      intro i hi
      cases hci : children i with
      | null => rfl
      | ptr c => exact absurd (by simp [hci]) (hex i hi)
    have hnone_probe : ∀ i : Fin r, i.val ≤ lim → probe i false = (none, 1) := by
      intro i hi
      simp [probe, hall_null i hi]
    have hscan : res = (none, lim + 1) := scanDown_false_none hlim hnone_probe
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [hscan] at hb
      cases hb
    · intro _
      exact ⟨hall_null, by rw [hscan]⟩

/-- Shared helper for the `d' + 1` case of `findLeftNode_true_master` when slot `s` returns
`none` (either because `children ⟨s, _⟩ = .null` or because the recursive call returned
`none`). -/
private theorem findLeftNode_succ_after_top_none {r d' : ℕ} (hr : 2 ≤ r) {α : Type u}
    (children : Fin r → LATChild r α (d' + 1))
    (hne : (LATNode.index children).NonEmptySubtree)
    {target : ℕ} (htlt : target < r ^ (d' + 2))
    {topSteps : ℕ} (htop_le : topSteps ≤ (d' + 1) * r)
    (htop_none : ∀ child : LATNode r α (d' + 1),
      children ⟨target / r ^ (d' + 1), by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
        simpa [pow_succ, Nat.mul_comm] using htlt⟩ = .ptr child →
      ∀ rel ∈ child.allocatedBlocks, target % r ^ (d' + 1) < rel)
    {res : Option ℕ × ℕ}
    (hres :
      let s := target / r ^ (d' + 1)
      let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
        (children idx).elim (none, 1) fun child ↦
          let sub := LATNode.findLeftNode child (target % r ^ (d' + 1)) onBranch
          (sub.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), sub.2 + 1)
      match s with
      | 0 => res = (none, topSteps)
      | s' + 1 =>
        ∃ hs' : s' < r,
          res = ((scanDown probe s' hs' false).1, topSteps + (scanDown probe s' hs' false).2)) :
    IsMaxBlockLe (.index children) target res.1 ∧
    (∀ b, res.1 = some b → d' + 3 ≤ res.2) ∧
    (target + 1 < r ^ (d' + 2) →
      (∀ b, res.1 = some b →
        res.2 ≤ (2 * (d' + 1) + 1) * r ∧
        (b / r ^ (d' + 1) < target / r ^ (d' + 1) ∨
          (target % r ^ (d' + 1) = r ^ (d' + 1) - 1 ∧
            b / r ^ (d' + 1) ≤ target / r ^ (d' + 1)) →
          res.2 ≤ (2 * (d' + 1) + 1) * r - b / r ^ (d' + 1))) ∧
      (res.1 = none → res.2 ≤ (d' + 2) * r - 1)) := by
  have hr0 : 0 < r := by omega
  have hpow_pos : 0 < r ^ (d' + 1) := Nat.pow_pos hr0
  set s := target / r ^ (d' + 1) with hs_def
  set rem := target % r ^ (d' + 1) with hrem_def
  have hs_lt : s < r := by
    rw [hs_def, Nat.div_lt_iff_lt_mul hpow_pos]
    simpa [pow_succ, Nat.mul_comm] using htlt
  have ht_decomp : target = s * r ^ (d' + 1) + rem := by
    have hdm := Nat.div_add_mod target (r ^ (d' + 1))
    rw [Nat.mul_comm, ← hs_def, ← hrem_def] at hdm
    exact hdm.symm
  have hrem_lt : rem < r ^ (d' + 1) := Nat.mod_lt target hpow_pos
  dsimp only at hres
  cases hs_eq : target / r ^ (d' + 1) with
  | zero =>
    have hs0 : s = 0 := hs_def.trans hs_eq
    rw [hs0] at hres
    refine ⟨?_, ?_, ?_⟩
    · rw [hres]
      intro x hx
      rw [LATNode.mem_allocatedBlocks_index_iff] at hx
      rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨s, hs_lt⟩ := Fin.ext (show i.val = s by omega)
        subst hi_eq
        have hlt := htop_none child (by convert hci using 2) rel hrel
        simp only
        omega
      · have h1 : r ^ (d' + 1) ≤ i.val * r ^ (d' + 1) := by
          calc r ^ (d' + 1) = 1 * r ^ (d' + 1) := (Nat.one_mul _).symm
            _ ≤ i.val * r ^ (d' + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [hs0, zero_mul, zero_add] at ht_decomp
        omega
    · intro b hb; rw [hres] at hb; cases hb
    · intro _
      refine ⟨(fun b hb ↦ by rw [hres] at hb; cases hb), fun _ ↦ ?_⟩
      rw [hres]
      have h1 : (d' + 2) * r = (d' + 1) * r + r := by ring
      omega
  | succ s' =>
    have hs_succ : s = s' + 1 := hs_def.trans hs_eq
    rw [hs_succ] at hres
    rcases hres with ⟨hs'_lt, hscan⟩
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
      (children idx).elim (none, 1) fun child ↦
        let sub := LATNode.findLeftNode child (target % r ^ (d' + 1)) onBranch
        (sub.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), sub.2 + 1)
    have hscan' : res = ((scanDown probe s' hs'_lt false).1,
        topSteps + (scanDown probe s' hs'_lt false).2) := hscan
    rcases scanDown_children_false hr0 children hne target s' hs'_lt with
      ⟨hleft_some, hleft_none⟩
    cases hrest : (scanDown probe s' hs'_lt false).1 with
    | some b =>
      rcases hleft_some b hrest with
        ⟨i₀, child₀, rel₀, hi₀_le, hc₀, hrel₀_mem, rfl, hrel₀_max, habove_null,
          hrest_lo, hrest_hi⟩
      have hrest_lo' : d' + 3 ≤ (scanDown probe s' hs'_lt false).2 := hrest_lo
      have hrest_hi' : (scanDown probe s' hs'_lt false).2 ≤
          (s' - i₀.val) + (d' + 1) * r + 2 := hrest_hi
      have hrel₀_lt : rel₀ < r ^ (d' + 1) := child₀.mem_allocatedBlocks_lt hrel₀_mem
      have hb_div : (i₀.val * r ^ (d' + 1) + rel₀) / r ^ (d' + 1) = i₀.val := by
        rw [Nat.mul_comm i₀.val (r ^ (d' + 1)), Nat.mul_add_div hpow_pos,
          Nat.div_eq_of_lt hrel₀_lt, add_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hscan', hrest]
        refine ⟨?_, ?_, ?_⟩
        · rw [LATNode.mem_allocatedBlocks_index_iff]
          exact ⟨i₀, child₀, rel₀, hc₀, hrel₀_mem, rfl⟩
        · calc i₀.val * r ^ (d' + 1) + rel₀
              ≤ i₀.val * r ^ (d' + 1) + r ^ (d' + 1) := by omega
            _ = (i₀.val + 1) * r ^ (d' + 1) := by ring
            _ ≤ s * r ^ (d' + 1) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ s * r ^ (d' + 1) + rem := Nat.le_add_right _ _
            _ = target := ht_decomp.symm
        · intro x hx hxle
          rw [LATNode.mem_allocatedBlocks_index_iff] at hx
          rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
          have hi_le_s : i.val ≤ s := by
            by_contra hgt
            have h1 : (s + 1) * r ^ (d' + 1) ≤ i.val * r ^ (d' + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (s + 1) * r ^ (d' + 1) = s * r ^ (d' + 1) + r ^ (d' + 1) := by ring
            omega
          by_cases his : i.val = s
          · exfalso
            have hi_eq : i = ⟨s, hs_lt⟩ := Fin.ext his
            subst hi_eq
            have hlt := htop_none child (by convert hci using 2) rel hrel
            simp only at hxle
            omega
          · have hi_le_i₀ : i.val ≤ i₀.val := by
              by_contra hgt
              rw [habove_null i (by omega) (by omega)] at hci
              cases hci
            by_cases heqi : i = i₀
            · subst heqi
              rw [hc₀] at hci
              cases hci
              exact Nat.add_le_add_left (hrel₀_max rel hrel) _
            · have hilt : i.val < i₀.val := by
                have : i.val ≠ i₀.val := fun h ↦ heqi (Fin.ext h)
                omega
              have hrel_lt : rel < r ^ (d' + 1) := child.mem_allocatedBlocks_lt hrel
              calc i.val * r ^ (d' + 1) + rel
                  ≤ i.val * r ^ (d' + 1) + r ^ (d' + 1) := by omega
                _ = (i.val + 1) * r ^ (d' + 1) := by ring
                _ ≤ i₀.val * r ^ (d' + 1) := Nat.mul_le_mul_right _ hilt
                _ ≤ i₀.val * r ^ (d' + 1) + rel₀ := Nat.le_add_right _ _
      · intro b' hb'
        rw [hscan'] at hb' ⊢
        omega
      · intro _
        refine ⟨?_, fun hnone ↦ by rw [hscan', hrest] at hnone; cases hnone⟩
        intro b' hb'
        rw [hscan', hrest] at hb' ⊢
        injection hb' with hb_eq
        subst hb_eq
        have hstep : topSteps + (scanDown probe s' hs'_lt false).2 ≤
            (2 * (d' + 1) + 1) * r - i₀.val := by
          have h1 : (2 * (d' + 1) + 1) * r = (d' + 1) * r + (d' + 1) * r + r := by ring
          have hs'_bound : s' ≤ r - 2 := by omega
          omega
        refine ⟨Nat.le_trans hstep (Nat.sub_le _ _), fun _ ↦ ?_⟩
        rw [hb_div]
        exact hstep
    | none =>
      rcases hleft_none hrest with ⟨hall_null, hrest_eq⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hscan', hrest]
        intro x hx
        rw [LATNode.mem_allocatedBlocks_index_iff] at hx
        rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
        by_cases his : i.val = s
        · have hi_eq : i = ⟨s, hs_lt⟩ := Fin.ext his
          subst hi_eq
          have hlt := htop_none child (by convert hci using 2) rel hrel
          simp only
          omega
        · have hi_gt : s < i.val := by
            by_contra hle
            rw [hall_null i (by omega)] at hci
            cases hci
          have h1 : (s + 1) * r ^ (d' + 1) ≤ i.val * r ^ (d' + 1) :=
            Nat.mul_le_mul_right _ hi_gt
          have h2 : (s + 1) * r ^ (d' + 1) = s * r ^ (d' + 1) + r ^ (d' + 1) := by ring
          omega
      · intro b hb; rw [hscan', hrest] at hb; cases hb
      · intro _
        refine ⟨(fun b hb ↦ by rw [hscan', hrest] at hb; cases hb), fun _ ↦ ?_⟩
        rw [hscan', hrest_eq]
        have h1 : (d' + 2) * r = (d' + 1) * r + r := by ring
        omega

/-- Master theorem for Algorithm 2 (`findLeftNode` on-branch): for any `2 ≤ r`, well-formed
index node `node : LATNode r α (d' + 1)`, and `target < r ^ (d' + 1)`:
1. **Exact correctness**: `(findLeftNode node target true).1` satisfies `IsMaxBlockLe node target`.
2. **Lower bound when found**: if a left block `b` is returned, `d' + 2 ≤ steps` (`I_b = h`).
3. **Upper bound when `target + 1 < r ^ (d' + 1)`**:
   - If `some b` is returned: `steps ≤ (2 * d' + 1) * r` (`I_w = (2h - 3) * r`), and furthermore
     the slot-indexed cancellation bound `steps ≤ (2 * d' + 1) * r - b / r ^ d'` holds whenever
     `b / r ^ d' < target / r ^ d'` or `target % r ^ d' = r ^ d' - 1`.
   - If `none` is returned: `steps ≤ (d' + 1) * r - 1`. -/
theorem LATNode.findLeftNode_true_master {r : ℕ} (hr : 2 ≤ r) {α : Type u} :
    {d' : ℕ} → {node : LATNode r α (d' + 1)} →
      node.NonEmptySubtree → {target : ℕ} → target < r ^ (d' + 1) →
      let res := LATNode.findLeftNode node target true
      IsMaxBlockLe node target res.1 ∧
      (∀ b, res.1 = some b → d' + 2 ≤ res.2) ∧
      (target + 1 < r ^ (d' + 1) →
        (∀ b, res.1 = some b →
          res.2 ≤ (2 * d' + 1) * r ∧
          (b / r ^ d' < target / r ^ d' ∨
            (target % r ^ d' = r ^ d' - 1 ∧ b / r ^ d' ≤ target / r ^ d') →
            res.2 ≤ (2 * d' + 1) * r - b / r ^ d')) ∧
        (res.1 = none → res.2 ≤ (d' + 1) * r - 1))
  | 0, .index children, hne, target, htlt => by
    rw [LATNode.nonEmptySubtree_index_iff] at hne
    rw [pow_one] at htlt
    have hmod : target % r = target := Nat.mod_eq_of_lt htlt
    intro res
    have hres_eq : res =
        scanDown (fun idx _ ↦ (children idx).elim (none, 1) fun _ ↦ (some idx.val, 2))
          target htlt false := by
      simp only [res, LATNode.findLeftNode_zero, ↓reduceIte, hmod, htlt, ↓reduceDIte]
      exact scanDown_congr htlt true false rfl (fun _ _ ↦ rfl)
    by_cases hex : ∃ i : Fin r, i.val ≤ target ∧ (children i).isPtr = true
    · rcases exists_max_fin (P := fun i ↦ (children i).isPtr = true) htlt hex with
        ⟨i₀, hi₀_le, hi₀_ptr, hmax⟩
      cases hc₀ : children i₀ with
      | null => simp [hc₀] at hi₀_ptr
      | ptr child₀ =>
        have habove : ∀ i : Fin r, i₀.val < i.val → i.val ≤ target →
            ((children i).elim (none, 1) fun _ ↦ (some i.val, 2)) = (none, 1) := by
          intro i h1 h2
          cases hci : children i with
          | null => exact LATChild.elim_null _ _
          | ptr c => exact absurd (by simp [hci]) (hmax i h1 h2)
        have hscan : res = (some i₀.val, (target - i₀.val) + 2) := by
          rw [hres_eq]
          simpa [hc₀] using scanDown_false_some
            (probe := fun idx _ ↦ (children idx).elim (none, 1) fun _ ↦ (some idx.val, 2))
            htlt hi₀_le (by simp [hc₀]) habove
        refine ⟨?_, ?_, ?_⟩
        · rw [hscan]
          refine ⟨?_, hi₀_le, ?_⟩
          · rw [LATNode.mem_allocatedBlocks_index_iff]
            have hcb := LATNode.allocatedBlocks_eq_singleton_of_hasData (hne i₀ child₀ hc₀).1
            exact ⟨i₀, child₀, 0, hc₀, by simp [hcb], by simp⟩
          · intro x hx hxle
            rw [LATNode.mem_allocatedBlocks_index_iff] at hx
            rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
            have hrel0 : rel = 0 := by
              have hrel_lt := child.mem_allocatedBlocks_lt hrel
              simp only [pow_zero, Nat.lt_one_iff] at hrel_lt
              exact hrel_lt
            have hile : i.val ≤ i₀.val := by
              by_contra hgt
              exact hmax i (by omega) (by simpa [hrel0] using hxle) (by simp [hci])
            simp [hrel0, hile]
        · intro b hb
          rw [hscan] at hb ⊢
          omega
        · intro hstrict
          rw [pow_one] at hstrict
          refine ⟨?_, fun hnone ↦ by rw [hscan] at hnone; cases hnone⟩
          intro b hb
          rw [hscan] at hb ⊢
          injection hb with hb_eq
          subst hb_eq
          simp only [pow_zero, Nat.div_one, Nat.mul_zero, zero_add, one_mul]
          exact ⟨by omega, fun _ ↦ by omega⟩
    · push Not at hex
      have hall_null : ∀ i : Fin r, i.val ≤ target → children i = .null := by
        intro i hi
        cases hci : children i with
        | null => rfl
        | ptr c => exact absurd (by simp [hci]) (hex i hi)
      have hscan : res = (none, target + 1) := by
        rw [hres_eq]
        exact scanDown_false_none htlt (fun i hi ↦ by simp [hall_null i hi])
      refine ⟨?_, ?_, ?_⟩
      · rw [hscan]
        intro x hx
        rw [LATNode.mem_allocatedBlocks_index_iff] at hx
        rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
        have hrel0 : rel = 0 := by
          have hrel_lt := child.mem_allocatedBlocks_lt hrel
          simp only [pow_zero, Nat.lt_one_iff] at hrel_lt
          exact hrel_lt
        have hgt : target < i.val := by
          by_contra hle
          rw [hall_null i (by omega)] at hci
          cases hci
        simp [hrel0, hgt]
      · intro b hb
        rw [hscan] at hb
        cases hb
      · intro hstrict
        rw [pow_one] at hstrict
        exact ⟨(fun b hb ↦ by rw [hscan] at hb; cases hb), (fun _ ↦ by rw [hscan]; omega)⟩
  | d' + 1, .index children, hne, target, htlt => by
    have hr0 : 0 < r := by omega
    have hpow_pos : 0 < r ^ (d' + 1) := Nat.pow_pos hr0
    have hne' := hne
    rw [LATNode.nonEmptySubtree_index_iff] at hne
    set s := target / r ^ (d' + 1) with hs_def
    set rem := target % r ^ (d' + 1) with hrem_def
    have hs_lt : s < r := by
      rw [hs_def, Nat.div_lt_iff_lt_mul hpow_pos]
      simpa [pow_succ, Nat.mul_comm] using htlt
    have hrem_lt : rem < r ^ (d' + 1) := Nat.mod_lt target hpow_pos
    have ht_decomp : target = s * r ^ (d' + 1) + rem := by
      have hdm := Nat.div_add_mod target (r ^ (d' + 1))
      rw [Nat.mul_comm, ← hs_def, ← hrem_def] at hdm
      exact hdm.symm
    have hs_mod : s % r = s := Nat.mod_eq_of_lt hs_lt
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
      (children idx).elim (none, 1) fun child ↦
        let sub := LATNode.findLeftNode child rem onBranch
        (sub.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), sub.2 + 1)
    intro res
    have hres_eq : res = scanDown probe s hs_lt true := by
      simp only [res, LATNode.findLeftNode_succ, ↓reduceIte, ← hs_def, hs_mod, hs_lt, ↓reduceDIte,
        ← hrem_def]
      rfl
    cases hcs : children ⟨s, hs_lt⟩ with
    | ptr childS =>
      have hneS := hne ⟨s, hs_lt⟩ childS hcs
      rcases LATNode.findLeftNode_true_master hr hneS.2 hrem_lt with
        ⟨hih_corr, hih_lo, hih_hi⟩
      cases hsub : (LATNode.findLeftNode childS rem true).1 with
      | some relS =>
        have htop_some : (probe ⟨s, hs_lt⟩ true).1 = some (s * r ^ (d' + 1) + relS) := by
          simp [probe, hcs, hsub]
        have hscan : res = (some (s * r ^ (d' + 1) + relS),
            (LATNode.findLeftNode childS rem true).2 + 1) := by
          rw [hres_eq, scanDown_of_top_some hs_lt true htop_some]
          simp [probe, hcs, hsub]
        rw [hsub] at hih_corr
        rcases hih_corr with ⟨hrelS_mem, hrelS_le, hrelS_max⟩
        have hrelS_lt : relS < r ^ (d' + 1) := childS.mem_allocatedBlocks_lt hrelS_mem
        have hb_div : (s * r ^ (d' + 1) + relS) / r ^ (d' + 1) = s := by
          rw [Nat.mul_comm s (r ^ (d' + 1)), Nat.mul_add_div hpow_pos,
            Nat.div_eq_of_lt hrelS_lt, add_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [hscan]
          refine ⟨?_, by omega, ?_⟩
          · rw [LATNode.mem_allocatedBlocks_index_iff]
            exact ⟨⟨s, hs_lt⟩, childS, relS, hcs, hrelS_mem, rfl⟩
          · intro x hx hxle
            rw [LATNode.mem_allocatedBlocks_index_iff] at hx
            rcases hx with ⟨i, child, rel, hci, hrel, rfl⟩
            have hrel_lt : rel < r ^ (d' + 1) := child.mem_allocatedBlocks_lt hrel
            have hi_le_s : i.val ≤ s := by
              by_contra hgt
              have h1 : (s + 1) * r ^ (d' + 1) ≤ i.val * r ^ (d' + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (s + 1) * r ^ (d' + 1) = s * r ^ (d' + 1) + r ^ (d' + 1) := by ring
              omega
            by_cases his : i.val = s
            · have hi_eq : i = ⟨s, hs_lt⟩ := Fin.ext his
              subst hi_eq
              rw [hcs] at hci
              cases hci
              simp only at hxle
              exact Nat.add_le_add_left (hrelS_max rel hrel (by omega)) _
            · have hi_lt : i.val < s := by omega
              calc i.val * r ^ (d' + 1) + rel
                  ≤ i.val * r ^ (d' + 1) + r ^ (d' + 1) := by omega
                _ = (i.val + 1) * r ^ (d' + 1) := by ring
                _ ≤ s * r ^ (d' + 1) := Nat.mul_le_mul_right _ hi_lt
                _ ≤ s * r ^ (d' + 1) + relS := Nat.le_add_right _ _
        · intro b hb
          rw [hscan] at hb ⊢
          have := hih_lo relS hsub
          omega
        · intro hstrict
          refine ⟨?_, fun hnone ↦ by rw [hscan] at hnone; cases hnone⟩
          intro b hb
          rw [hscan] at hb ⊢
          injection hb with hb_eq
          subst hb_eq
          by_cases hrem_max : rem + 1 < r ^ (d' + 1)
          · have hsub_le := ((hih_hi hrem_max).1 relS hsub).1
            refine ⟨?_, ?_⟩
            · have : (2 * (d' + 1) + 1) * r = (2 * d' + 1) * r + 2 * r := by ring
              omega
            · rintro (hdiv_lt | ⟨hrem_eq, _⟩)
              · rw [hb_div] at hdiv_lt
                exact absurd hdiv_lt (Nat.lt_irrefl _)
              · omega
          · have hrem_eq : rem = r ^ (d' + 1) - 1 := by omega
            have hs_lt_pred : s + 1 < r := by
              by_contra hge
              have hs_eq : s = r - 1 := by omega
              have h1 : (r - 1) * r ^ (d' + 1) + r ^ (d' + 1) = r ^ (d' + 2) := by
                have hsubr := Nat.sub_add_cancel (show 1 ≤ r by omega)
                calc (r - 1) * r ^ (d' + 1) + r ^ (d' + 1)
                    = (r - 1 + 1) * r ^ (d' + 1) := by ring
                  _ = r * r ^ (d' + 1) := by rw [hsubr]
                  _ = r ^ (d' + 2) := (pow_succ' r (d' + 1)).symm
              change target + 1 < r ^ (d' + 2) at hstrict
              rw [hs_eq] at ht_decomp
              omega
            have hfalse_eq : LATNode.findLeftNode childS rem true =
                LATNode.findLeftNode childS 0 false := by
              rw [hrem_eq]
              exact LATNode.findLeftNode_max_true_eq_false hr0 childS 0
            rcases LATNode.findLeftNode_false_spec hr0 hneS.2 hneS.1 0 with
              ⟨_, _, _, _, _, hsub_hi⟩
            have hsub_le : (LATNode.findLeftNode childS rem true).2 ≤ (d' + 1) * r + 1 := by
              rw [hfalse_eq]; exact hsub_hi
            have h1 : (2 * (d' + 1) + 1) * r = (d' + 1) * r + (d' + 1) * r + r := by ring
            have h2 : 2 ≤ (d' + 1) * r := by nlinarith
            refine ⟨by omega, fun _ ↦ ?_⟩
            rw [hb_div]
            omega
      | none =>
        have hrem_strict : rem + 1 < r ^ (d' + 1) := by
          by_contra hge
          have hrem_eq : rem = r ^ (d' + 1) - 1 := by omega
          have hfalse_eq : LATNode.findLeftNode childS rem true =
              LATNode.findLeftNode childS 0 false := by
            rw [hrem_eq]
            exact LATNode.findLeftNode_max_true_eq_false hr0 childS 0
          rcases LATNode.findLeftNode_false_spec hr0 hneS.2 hneS.1 0 with ⟨b0, hb0, _⟩
          rw [hfalse_eq, hb0] at hsub
          cases hsub
        have hsub_none_le : (LATNode.findLeftNode childS rem true).2 ≤ (d' + 1) * r - 1 :=
          (hih_hi hrem_strict).2 hsub
        rw [hsub] at hih_corr
        have htop_le : (LATNode.findLeftNode childS rem true).2 + 1 ≤ (d' + 1) * r := by
          have : 1 ≤ (d' + 1) * r := by nlinarith
          omega
        apply findLeftNode_succ_after_top_none hr children hne' htlt htop_le
        · intro child hc rel hrel
          have hc' : children ⟨s, hs_lt⟩ = .ptr child := by convert hc using 2
          rw [hcs] at hc'
          cases hc'
          exact hih_corr rel hrel
        · dsimp only
          have htop_none : (probe ⟨s, hs_lt⟩ true).1 = none := by simp [probe, hcs, hsub]
          have htop_snd : (probe ⟨s, hs_lt⟩ true).2 =
              (LATNode.findLeftNode childS rem true).2 + 1 := by simp [probe, hcs]
          cases hs_eq : target / r ^ (d' + 1) with
          | zero =>
            have hs0 : s = 0 := hs_def.trans hs_eq
            have hres0 : res = probe ⟨0, by omega⟩ true := by
              rw [hres_eq]
              convert scanDown_zero probe (by omega) true using 2
            rw [hres0]
            have hpeq : probe ⟨0, by omega⟩ true = probe ⟨s, hs_lt⟩ true := by
              congr 1; exact Fin.ext hs0.symm
            rw [hpeq]
            exact Prod.ext htop_none htop_snd
          | succ s' =>
            have hs_succ : s = s' + 1 := hs_def.trans hs_eq
            have hs'_lt : s' < r := by omega
            refine ⟨hs'_lt, ?_⟩
            have htop_none' : (probe ⟨s' + 1, by omega⟩ true).1 = none := by
              have hfin : (⟨s' + 1, by omega⟩ : Fin r) = ⟨s, hs_lt⟩ := Fin.ext hs_succ.symm
              rw [hfin]
              exact htop_none
            have htop_snd' : (probe ⟨s' + 1, by omega⟩ true).2 =
                (LATNode.findLeftNode childS rem true).2 + 1 := by
              have hfin : (⟨s' + 1, by omega⟩ : Fin r) = ⟨s, hs_lt⟩ := Fin.ext hs_succ.symm
              rw [hfin]
              exact htop_snd
            have hstep := scanDown_of_top_none_succ (probe := probe) (j := s') (by omega) true
              htop_none'
            rw [htop_snd'] at hstep
            rw [hres_eq]
            convert hstep using 2
    | null =>
      have htop_le : 1 ≤ (d' + 1) * r := by nlinarith
      apply findLeftNode_succ_after_top_none hr children hne' htlt htop_le
      · intro child hc
        have hc' : children ⟨s, hs_lt⟩ = .ptr child := by convert hc using 2
        rw [hcs] at hc'
        cases hc'
      · dsimp only
        have htop_none : (probe ⟨s, hs_lt⟩ true).1 = none := by simp [probe, hcs]
        have htop_snd : (probe ⟨s, hs_lt⟩ true).2 = 1 := by simp [probe, hcs]
        cases hs_eq : target / r ^ (d' + 1) with
        | zero =>
          have hs0 : s = 0 := hs_def.trans hs_eq
          have hres0 : res = probe ⟨0, by omega⟩ true := by
            rw [hres_eq]
            convert scanDown_zero probe (by omega) true using 2
          rw [hres0]
          have hpeq : probe ⟨0, by omega⟩ true = probe ⟨s, hs_lt⟩ true := by
            congr 1; exact Fin.ext hs0.symm
          rw [hpeq]
          exact Prod.ext htop_none htop_snd
        | succ s' =>
          have hs_succ : s = s' + 1 := hs_def.trans hs_eq
          have hs'_lt : s' < r := by omega
          refine ⟨hs'_lt, ?_⟩
          have htop_none' : (probe ⟨s' + 1, by omega⟩ true).1 = none := by
            have hfin : (⟨s' + 1, by omega⟩ : Fin r) = ⟨s, hs_lt⟩ := Fin.ext hs_succ.symm
            rw [hfin]
            exact htop_none
          have htop_snd' : (probe ⟨s' + 1, by omega⟩ true).2 = 1 := by
            have hfin : (⟨s' + 1, by omega⟩ : Fin r) = ⟨s, hs_lt⟩ := Fin.ext hs_succ.symm
            rw [hfin]
            exact htop_snd
          have hstep := scanDown_of_top_none_succ (probe := probe) (j := s') (by omega) true
            htop_none'
          rw [htop_snd'] at hstep
          rw [hres_eq]
          convert hstep using 2
termination_by d' _ _ _ _ => d'

private theorem leftSearchKey_target_bounds {r d' k : ℕ} (hr : 0 < r)
    (hklo : r ≤ k) (hkhi : k < r ^ (d' + 1 + 1)) :
    1 ≤ k / r ∧
    leftSearchKey r k / r = k / r - 1 ∧
    leftSearchKey r k / r < r ^ (d' + 1) ∧
    leftSearchKey r k / r + 1 < r ^ (d' + 1) := by
  have hq_pos : 1 ≤ k / r := Nat.div_pos hklo hr
  have hq_lt : k / r < r ^ (d' + 1) := by
    rw [Nat.div_lt_iff_lt_mul hr]
    simpa [pow_succ] using hkhi
  have htarget_eq : leftSearchKey r k / r = k / r - 1 := leftSearchKey_div hr hklo
  exact ⟨hq_pos, htarget_eq, by omega, by omega⟩

/-- Correctness of `findLeftDataArray` at the tree level: for `2 ≤ r`, `t.WellFormed`, and
`k < maxSize r t.height`, `findLeftDataArray t k` returns `some b` iff `b` is the maximum
allocated data-array block strictly less than `k / r`, and `none` iff no allocated block is
`< k / r`. -/
theorem LinkedArrayTree.findLeftDataArray_correct {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ} (hk : k < maxSize r t.height) :
    (∀ b, (t.findLeftDataArray k).1 = some b →
      b ∈ t.root.allocatedBlocks ∧ b < k / r ∧
        ∀ x ∈ t.root.allocatedBlocks, x < k / r → x ≤ b) ∧
    ((t.findLeftDataArray k).1 = none →
      ∀ x ∈ t.root.allocatedBlocks, k / r ≤ x) := by
  have hne : t.root.NonEmptySubtree := ((LinkedArrayTree.wellFormed_iff t).mp ht).1
  have hr0 : 0 < r := by omega
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk
  cases d with
  | zero =>
    simp only [LinkedArrayTree.findLeftDataArray]
    refine ⟨(fun _ h ↦ by cases h), fun _ x hx ↦ ?_⟩
    have hlt := t.root.mem_allocatedBlocks_lt hx
    simp only [pow_zero, Nat.lt_one_iff] at hlt
    have hk0 : k / r = 0 := Nat.div_eq_of_lt (by simpa using hk)
    omega
  | succ d' =>
    unfold LinkedArrayTree.findLeftDataArray
    by_cases hklt : k < r
    · simp only [hklt, ↓reduceIte]
      have hk0 : k / r = 0 := Nat.div_eq_of_lt hklt
      exact ⟨(fun _ h ↦ by cases h), fun _ x _ ↦ by omega⟩
    · simp only [hklt, ↓reduceIte]
      rcases leftSearchKey_target_bounds hr0 (by omega) hk with
        ⟨hq_pos, htarget_eq, htarget_lt, _⟩
      have hcorr := (LATNode.findLeftNode_true_master hr hne htarget_lt).1
      refine ⟨fun b hres ↦ ?_, fun hres x hx ↦ ?_⟩
      · rw [hres] at hcorr
        rcases hcorr with ⟨hb_mem, hb_le, hb_max⟩
        exact ⟨hb_mem, by omega, fun x hx hxlt ↦ hb_max x hx (by omega)⟩
      · rw [hres] at hcorr
        have := hcorr x hx
        omega

/-- Lower bound `I_b = h` (`main.tex:251-254`): whenever `findLeftDataArray` locates a left
data array, it performs at least `t.height` steps. -/
theorem LinkedArrayTree.findLeftDataArray_steps_ge_height {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k b : ℕ}
    (hk : k < maxSize r t.height) (hfound : (t.findLeftDataArray k).1 = some b) :
    t.height ≤ (t.findLeftDataArray k).2 := by
  have hne : t.root.NonEmptySubtree := ((LinkedArrayTree.wellFormed_iff t).mp ht).1
  have hr0 : 0 < r := by omega
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk
  cases d with
  | zero => simp [LinkedArrayTree.findLeftDataArray] at hfound
  | succ d' =>
    unfold LinkedArrayTree.findLeftDataArray at hfound ⊢
    by_cases hklt : k < r
    · simp [hklt] at hfound
    · simp only [hklt, ↓reduceIte] at hfound ⊢
      rcases leftSearchKey_target_bounds hr0 (by omega) hk with ⟨_, _, htarget_lt, _⟩
      have hlo := (LATNode.findLeftNode_true_master hr hne htarget_lt).2.1 b hfound
      rw [LinkedArrayTree.height_eq]
      omega

/-- Worst-case upper bound `I_w = (2 * h - 3) * r` (`main.tex:248`): for `2 ≤ r`, `2 ≤ t.height`
(i.e. `d = d' + 1`), any well-formed LAT `t`, and any `k < maxSize r t.height`,
`findLeftDataArray t k` takes at most `(2 * t.height - 3) * r` steps. -/
theorem LinkedArrayTree.findLeftDataArray_steps_le_worst {r d' : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r (d' + 1) α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) :
    (t.findLeftDataArray k).2 ≤ (2 * t.height - 3) * r := by
  have hne : t.root.NonEmptySubtree := ((LinkedArrayTree.wellFormed_iff t).mp ht).1
  have hr0 : 0 < r := by omega
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk
  unfold LinkedArrayTree.findLeftDataArray
  rw [LinkedArrayTree.height_eq]
  by_cases hklt : k < r
  · simp [hklt]
  · simp only [hklt, ↓reduceIte]
    rcases leftSearchKey_target_bounds hr0 (by omega) hk with
      ⟨_, _, htarget_lt, htarget_strict⟩
    have hhi := (LATNode.findLeftNode_true_master hr hne htarget_lt).2.2 htarget_strict
    have hcoef : 2 * (d' + 1 + 1) - 3 = 2 * d' + 1 := by omega
    rw [hcoef]
    cases hres : (LATNode.findLeftNode t.root (leftSearchKey r k / r) true).1 with
    | some b => exact (hhi.1 b hres).1
    | none =>
      have hnone := hhi.2 hres
      have hle : (d' + 1) * r ≤ (2 * d' + 1) * r := Nat.mul_le_mul_right r (by omega)
      omega

/-! ### `scanUp`: Deletion Clear-Check Scan (`main.tex:163-165, 266-270`) -/

/-- Auxiliary left-to-right emptiness check over slots `0, ..., k - 1`, stopping at the first
occupied slot (`pred i = true`). Returns `(isEmpty, steps)`. -/
def scanUpAux {r : ℕ} (pred : Fin r → Bool) : (k : ℕ) → k ≤ r → Bool × ℕ
  | 0, _ => (true, 0)
  | k + 1, hk =>
    let prev := scanUpAux pred k (Nat.le_of_succ_le hk)
    if prev.1 then
      if pred ⟨k, hk⟩ then (false, k + 1) else (true, k + 1)
    else prev

/-- Left-to-right emptiness check over all `r` slots of a data or index array, returning
`(isEmpty, steps)` (`main.tex:164, 266`). -/
def scanUp {r : ℕ} (pred : Fin r → Bool) : Bool × ℕ :=
  scanUpAux pred r (Nat.le_refl r)

private theorem scanUpAux_fst_iff {r : ℕ} (pred : Fin r → Bool) :
    (k : ℕ) → (hk : k ≤ r) →
      ((scanUpAux pred k hk).1 = true ↔ ∀ i : Fin r, i.val < k → pred i = false)
  | 0, _ => by simp [scanUpAux]
  | k + 1, hk => by
    have ih := scanUpAux_fst_iff pred k (Nat.le_of_succ_le hk)
    unfold scanUpAux
    cases hprev : (scanUpAux pred k (Nat.le_of_succ_le hk)).1 with
    | true =>
      have hall := ih.mp hprev
      cases hpk : pred ⟨k, hk⟩ with
      | true =>
        simp only [hprev, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro h; have := h ⟨k, hk⟩ (Nat.lt_succ_self k); rw [hpk] at this; cases this
      | false =>
        simp only [hprev, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _ i hi
          by_cases hik : i.val = k
          · convert hpk using 2; exact Fin.ext hik
          · exact hall i (by omega)
        · intro _; trivial
    | false =>
      simp only [hprev, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h
        have : (scanUpAux pred k (Nat.le_of_succ_le hk)).1 = true :=
          ih.mpr (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
        rw [hprev] at this; cases this

private theorem scanUpAux_snd_of_true {r : ℕ} (pred : Fin r → Bool) :
    (k : ℕ) → (hk : k ≤ r) → (scanUpAux pred k hk).1 = true → (scanUpAux pred k hk).2 = k
  | 0, _, _ => rfl
  | k + 1, hk, htrue => by
    unfold scanUpAux at htrue ⊢
    cases hprev : (scanUpAux pred k (Nat.le_of_succ_le hk)).1 with
    | true =>
      cases hpk : pred ⟨k, hk⟩ with
      | true => simp [hprev, hpk] at htrue
      | false => simp [hprev]
    | false => simp [hprev] at htrue

private theorem scanUpAux_snd_le {r : ℕ} (pred : Fin r → Bool) :
    (k : ℕ) → (hk : k ≤ r) → (scanUpAux pred k hk).2 ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold scanUpAux
    cases hprev : (scanUpAux pred k (Nat.le_of_succ_le hk)).1 with
    | true =>
      cases hpk : pred ⟨k, hk⟩ <;> simp [hprev]
    | false =>
      simp only [hprev, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_succ_of_le (scanUpAux_snd_le pred k (Nat.le_of_succ_le hk))

private theorem scanUpAux_of_exists_true {r : ℕ} (pred : Fin r → Bool) :
    (k : ℕ) → (hk : k ≤ r) → ∀ i₀ : Fin r, i₀.val < k → pred i₀ = true →
      (scanUpAux pred k hk).1 = false ∧ (scanUpAux pred k hk).2 ≤ i₀.val + 1
  | 0, _, _, hlt, _ => by omega
  | k + 1, hk, i₀, hlt, hp₀ => by
    unfold scanUpAux
    cases hprev : (scanUpAux pred k (Nat.le_of_succ_le hk)).1 with
    | true =>
      have hall := (scanUpAux_fst_iff pred k (Nat.le_of_succ_le hk)).mp hprev
      have hik : i₀.val = k := by
        by_contra hne
        have := hall i₀ (by omega)
        rw [hp₀] at this
        cases this
      have hpk : pred ⟨k, hk⟩ = true := by convert hp₀ using 2; exact Fin.ext hik.symm
      simp [hprev, hpk, hik]
    | false =>
      simp only [hprev, Bool.false_eq_true, ↓reduceIte]
      by_cases hik : i₀.val < k
      · exact ⟨trivial, (scanUpAux_of_exists_true pred k (Nat.le_of_succ_le hk) i₀ hik hp₀).2⟩
      · have hle := scanUpAux_snd_le pred k (Nat.le_of_succ_le hk)
        exact ⟨trivial, by omega⟩

/-- `scanUp pred` reports empty iff every slot `i : Fin r` has `pred i = false`. -/
theorem scanUp_fst_eq_true_iff {r : ℕ} (pred : Fin r → Bool) :
    (scanUp pred).1 = true ↔ ∀ i : Fin r, pred i = false := by
  have h := scanUpAux_fst_iff pred r (Nat.le_refl r)
  simpa [scanUp, Fin.isLt] using h

/-- When an array is empty, `scanUp` examines all `r` slots. -/
theorem scanUp_snd_of_true {r : ℕ} {pred : Fin r → Bool} (h : (scanUp pred).1 = true) :
    (scanUp pred).2 = r :=
  scanUpAux_snd_of_true pred r (Nat.le_refl r) h

/-- If slot `i₀` is occupied (`pred i₀ = true`), `scanUp` returns `false` in at most
`i₀.val + 1` steps. -/
theorem scanUp_of_exists_true {r : ℕ} {pred : Fin r → Bool} {i₀ : Fin r}
    (h : pred i₀ = true) :
    (scanUp pred).1 = false ∧ (scanUp pred).2 ≤ i₀.val + 1 :=
  scanUpAux_of_exists_true pred r (Nat.le_refl r) i₀ i₀.isLt h

/-- `scanUp` always takes at most `r` steps. -/
theorem scanUp_snd_le {r : ℕ} (pred : Fin r → Bool) : (scanUp pred).2 ≤ r :=
  scanUpAux_snd_le pred r (Nat.le_refl r)

/-- If slot `0` is occupied (`pred ⟨0, hr⟩ = true`), `scanUp` terminates in exactly `1` step
(`main.tex:266`, level-0 clear cost in the worst case). -/
theorem scanUp_eq_of_zero_true {r : ℕ} (hr : 0 < r) {pred : Fin r → Bool}
    (h0 : pred ⟨0, hr⟩ = true) :
    scanUp pred = (false, 1) := by
  have aux : ∀ (k : ℕ) (hk : k + 1 ≤ r), scanUpAux pred (k + 1) hk = (false, 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      unfold scanUpAux
      simp only [scanUpAux, ↓reduceIte, h0]
    | succ k ih =>
      intro hk
      unfold scanUpAux
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact aux r' (Nat.le_refl _)

/-- Congruence for `scanUp`: pointwise equal predicates produce identical `(isEmpty, steps)`. -/
theorem scanUp_congr {r : ℕ} {p₁ p₂ : Fin r → Bool} (h : ∀ i, p₁ i = p₂ i) :
    scanUp p₁ = scanUp p₂ := by
  have heq : p₁ = p₂ := funext h
  rw [heq]

end

end Papers.arxiv_2504_00828
