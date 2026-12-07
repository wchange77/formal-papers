module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "SoK: Authenticated Prefix
   Relations -- A Unified Perspective On Relative Time-Stamping and Append-Only Logs",
   arXiv:2308.13836, https://arxiv.org/abs/2308.13836. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13836.LaminarSchemes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite Merkle Tree `G_tree` (`arXiv:2308.13836`, Section 6.4)

This module formalizes Section 6.4 (`main.tex:766–789`) — the shared infinite Merkle tree `G_tree`
underlying Threaded Authentication Trees (`G_tat`), Hypercore (`G_hyper`), and Certificate
Transparency (`G_ct`):

- `TreeVertex` (`sink n | inner i k`) with canonical `LinearOrder` via `Nat.pair`, `treeOut`, and
  terminating DAG `merkleTreeDAG : FiniteOutDAG TreeVertex`.
- Binary root forest `treeRoots n` of `[G_tree]_n`, exact root characterization
  (`mem_treeRoots_iff`), exact cardinality `(treeRoots n).card = (natBits n).card ≤ Nat.log 2 n + 1`
  (`treeRoots_card_eq`, `treeRoots_card_le`), and binary-carry update
  (`treeRoots_labelDetermines_succ`).
- Exact leaf partition (`merkleTree_reach_sink_iff`, `treeRoots_tightCommitment`) and exact prefix
  vertex count `|V([G_tree]_n)| = 3 * n - (natBits n).card < 3 * n` (`treePrefix_card_eq`,
  `treePrefix_card_lt_three_mul`) with `Θ(log n)` worst-case step (`treePrefix_step_pow_two`).
- Ancestor path `treeAnc`, `treeSib`, `nextRoot`, `nextPower`, and shared certificate pool
  `treeCertPool n` with exact out-neighborhood size `2 * Nat.clog 2 n` (`n ≥ 2`,
  `treeCertPool_outNbhd_card`), plus popcount sum `two_mul_sum_natBits_card_range`.
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Vertex Type and Infinite Merkle Tree `G_tree` (`main.tex:771–775`) -/

/-- Vertices of the infinite Merkle tree `G_tree`: sequence sinks `sink n` (`n ≥ 1`) and internal
tree nodes `inner i k` (`1 ≤ i`, `2^k ∣ i`; `main.tex:771–773`). -/
inductive TreeVertex : Type
  | sink (n : ℕ)
  | inner (i k : ℕ)
  deriving DecidableEq, Repr

/-- Injective encoding of `TreeVertex` into `ℕ` via `Nat.pair`, inducing a canonical total order. -/
@[expose] def TreeVertex.toNat : TreeVertex → ℕ
  | .sink n => 2 * n
  | .inner i k => 2 * Nat.pair i k + 1

/-- `TreeVertex.toNat` is injective. -/
theorem TreeVertex.toNat_injective : Function.Injective TreeVertex.toNat := by
  intro a b h
  cases a with
  | sink n₁ =>
    cases b with
    | sink n₂ => simp only [TreeVertex.toNat] at h; congr 1; omega
    | inner _ _ => simp only [TreeVertex.toNat] at h; omega
  | inner i₁ k₁ =>
    cases b with
    | sink _ => simp only [TreeVertex.toNat] at h; omega
    | inner i₂ k₂ =>
      simp only [TreeVertex.toNat] at h
      have hpair : Nat.pair i₁ k₁ = Nat.pair i₂ k₂ := by omega
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hpair
      rfl

/-- Canonical `LinearOrder` on `TreeVertex` induced by `TreeVertex.toNat`. -/
instance TreeVertex.instLinearOrder : LinearOrder TreeVertex :=
  LinearOrder.lift' TreeVertex.toNat TreeVertex.toNat_injective

/-- Termination rank for `G_tree`: sinks have rank `0`, and `inner i k` has rank `k + 1`. -/
@[expose] def TreeVertex.rank : TreeVertex → ℕ
  | .sink _ => 0
  | .inner _ k => k + 1

/-- Rank of a sink in `TreeVertex` is `0`. -/
theorem TreeVertex.rank_sink (n : ℕ) : (TreeVertex.sink n).rank = 0 :=
  rfl

/-- Rank of `inner i k` in `TreeVertex` is `k + 1`. -/
theorem TreeVertex.rank_inner (i k : ℕ) : (TreeVertex.inner i k).rank = k + 1 :=
  rfl

/-- Out-neighbors of a vertex in the infinite Merkle tree `G_tree` (`main.tex:772–773`). -/
@[expose] def treeOut : TreeVertex → Finset TreeVertex
  | .sink _ => ∅
  | .inner i 0 => if 1 ≤ i then {.sink i} else ∅
  | .inner i (k + 1) =>
      if 1 ≤ i ∧ 2 ^ (k + 1) ∣ i then
        {.inner i k, .inner (i - 2 ^ k) k}
      else
        ∅

/-- Out-neighbors of a sink in `G_tree` are empty. -/
theorem treeOut_sink (n : ℕ) : treeOut (.sink n) = ∅ :=
  rfl

/-- Out-neighbors of a height-`0` internal node `(i, 0)` in `G_tree`. -/
theorem treeOut_inner_zero (i : ℕ) :
    treeOut (.inner i 0) = if 1 ≤ i then {.sink i} else ∅ :=
  rfl

/-- Out-neighbors of an internal node `(i, k + 1)` in `G_tree`. -/
theorem treeOut_inner_succ (i k : ℕ) :
    treeOut (.inner i (k + 1)) =
      if 1 ≤ i ∧ 2 ^ (k + 1) ∣ i then {.inner i k, .inner (i - 2 ^ k) k} else ∅ :=
  rfl

/-- Every edge of `G_tree` strictly decreases `TreeVertex.rank`. -/
theorem treeOut_rank_lt {v w : TreeVertex} (hw : w ∈ treeOut v) : w.rank < v.rank := by
  cases v with
  | sink n => simp [treeOut] at hw
  | inner i k =>
    cases k with
    | zero =>
      simp only [treeOut] at hw
      split_ifs at hw with h1
      · simp only [Finset.mem_singleton] at hw
        subst hw; simp [TreeVertex.rank]
      · simp at hw
    | succ k =>
      simp only [treeOut] at hw
      split_ifs at hw with h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [TreeVertex.rank]
      · simp at hw

/-- The infinite Merkle tree `G_tree` as a terminating `FiniteOutDAG TreeVertex`
(`main.tex:771–775`). -/
@[expose] def merkleTreeDAG : FiniteOutDAG TreeVertex where
  graph := ⟨fun v w => w ∈ treeOut v⟩
  terminating := Subrelation.wf (fun {_ _} h => treeOut_rank_lt h) (measure TreeVertex.rank).wf
  outFinset := treeOut
  mem_outFinset := Iff.rfl

/-- Adjacency in `merkleTreeDAG` is membership in `treeOut`. -/
theorem merkleTreeDAG_adj_iff {v w : TreeVertex} :
    merkleTreeDAG.graph.Adj v w ↔ w ∈ treeOut v :=
  Iff.rfl

/-- Every `TreeVertex.sink n` is a sink of `merkleTreeDAG`. -/
theorem merkleTree_sink_isSink (n : ℕ) : IsSink merkleTreeDAG.graph (.sink n) := by
  rw [isSink_iff]
  intro w hw
  simp [merkleTreeDAG, treeOut] at hw

/-- Every valid internal node `inner i k` (`1 ≤ i`, `2^k ∣ i`) is not a sink of `merkleTreeDAG`. -/
theorem merkleTree_inner_not_isSink {i k : ℕ} (hi : 1 ≤ i) (hdvd : 2 ^ k ∣ i) :
    ¬ IsSink merkleTreeDAG.graph (.inner i k) := by
  rw [isSink_iff]
  intro hsink
  cases k with
  | zero => exact hsink (.sink i) (by simp [merkleTreeDAG, treeOut, hi])
  | succ k => exact hsink (.inner i k) (by simp [merkleTreeDAG, treeOut, hi, hdvd])

/-- Helper: every directed path `IsDirectedPath G v w π` witnesses `ReflTransGen G.Adj v w`. -/
theorem directedPath_to_reach {V : Type*} {G : Digraph V} {v w : V} {π : List V}
    (h : IsDirectedPath G v w π) : Relation.ReflTransGen G.Adj v w := by
  obtain ⟨hchain, hhead, hlast⟩ := h
  induction π generalizing v with
  | nil => simp at hhead
  | cons a as ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact Relation.ReflTransGen.refl
    | cons b bs =>
      have hab : G.Adj a b := List.IsChain.rel hchain
      exact Relation.ReflTransGen.head hab (ih hchain.tail rfl (by simpa using hlast))

/-- Exact sink reachability in `G_tree`: from a valid node `inner i k` (`1 ≤ i`, `2^k ∣ i`),
`sink m` is reachable iff `i - 2^k < m ≤ i`. -/
theorem merkleTree_reach_sink_iff {i k m : ℕ} (hi : 1 ≤ i) (hdvd : 2 ^ k ∣ i) :
    Relation.ReflTransGen merkleTreeDAG.graph.Adj (.inner i k) (.sink m) ↔
      i - 2 ^ k < m ∧ m ≤ i := by
  induction k generalizing i with
  | zero =>
    constructor
    · intro hr
      cases hr using Relation.ReflTransGen.head_induction_on with
      | head hadj hrest =>
        simp only [merkleTreeDAG, treeOut, hi, ↓reduceIte, Finset.mem_singleton] at hadj
        subst hadj
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | refl => omega
        | head hadj2 _ => exact ((isSink_iff.mp (merkleTree_sink_isSink i)) _ hadj2).elim
    · intro ⟨h1, h2⟩
      have hm : m = i := by omega
      subst hm
      exact Relation.ReflTransGen.single (by simp [merkleTreeDAG, treeOut, hi])
  | succ k ih =>
    have hdvd_k : 2 ^ k ∣ i := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hdvd
    have hge : 2 ^ (k + 1) ≤ i := Nat.le_of_dvd (by omega) hdvd
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    have hsub_pos : 1 ≤ i - 2 ^ k := by have := Nat.one_le_pow k 2 (by decide); omega
    have hsub_dvd : 2 ^ k ∣ i - 2 ^ k := (Nat.dvd_sub_iff_left (by omega) dvd_rfl).mpr hdvd_k
    constructor
    · intro hr
      cases hr using Relation.ReflTransGen.head_induction_on with
      | head hadj hrest =>
        simp only [merkleTreeDAG, treeOut, hi, hdvd, and_self, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hadj
        rcases hadj with rfl | rfl
        · have ⟨h1, h2⟩ := (ih hi hdvd_k).mp hrest; omega
        · have ⟨h1, h2⟩ := (ih hsub_pos hsub_dvd).mp hrest; omega
    · intro ⟨h1, h2⟩
      by_cases hm : i - 2 ^ k < m
      · exact Relation.ReflTransGen.head
          (by simp [merkleTreeDAG, treeOut, hi, hdvd]) ((ih hi hdvd_k).mpr ⟨hm, h2⟩)
      · exact Relation.ReflTransGen.head
          (by simp [merkleTreeDAG, treeOut, hi, hdvd])
          ((ih hsub_pos hsub_dvd).mpr ⟨by omega, by omega⟩)

/-! ## Binary Carry Arithmetic and Forest Roots `treeRoots n` (`main.tex:788`) -/

/-- Exact arithmetic characterization of `natBits`: `k ∈ natBits n ↔ (n / 2^k) % 2 = 1`. -/
theorem mem_natBits_iff {n k : ℕ} : k ∈ natBits n ↔ (n / 2 ^ k) % 2 = 1 := by
  rw [mem_natBits, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

/-- `natBits 0 = ∅`. -/
theorem natBits_zero : natBits 0 = ∅ := by
  ext k; simp [mem_natBits_iff]

/-- Number of trailing `1`-bits of `n` (binary carry position for `n → n + 1`). -/
def trailingOnesNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then 0 else trailingOnesNat (n / 2) + 1

private theorem trailingOnesNat_spec (n : ℕ) :
    n % 2 ^ trailingOnesNat n = 2 ^ trailingOnesNat n - 1 ∧
    (n / 2 ^ trailingOnesNat n) % 2 = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [trailingOnesNat]
    split_ifs with h0
    · simp [h0, Nat.mod_one]
    · have hpos : 0 < n := by omega
      have ⟨hm, hd⟩ := ih (n / 2) (Nat.div_lt_self hpos (by decide))
      set c := trailingOnesNat (n / 2)
      have hdiv : n / 2 ^ (c + 1) = (n / 2) / 2 ^ c := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hdiv_n : 2 * (n / 2) + 1 = n := by omega
      have hmod_half : 2 ^ c * ((n / 2) / 2 ^ c) + (2 ^ c - 1) = n / 2 := by
        rw [← hm]; exact Nat.div_add_mod (n / 2) (2 ^ c)
      have hpow1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      have hdecomp : n = 2 ^ (c + 1) * ((n / 2) / 2 ^ c) + (2 ^ (c + 1) - 1) := by
        have hmul : 2 ^ (c + 1) * ((n / 2) / 2 ^ c) = 2 * (2 ^ c * ((n / 2) / 2 ^ c)) := by
          rw [pow_succ', mul_assoc]
        have h2c : 2 ^ (c + 1) = 2 * 2 ^ c := pow_succ' 2 c
        omega
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
      · rw [hdiv]; exact hd

/-- Exact binary-carry transition of `natBits (n + 1)` from `natBits n`:
bit `c = trailingOnesNat n` turns on, bits `< c` turn off, and bits `> c` stay unchanged. -/
theorem natBits_succ_spec (n : ℕ) :
    (∀ k < trailingOnesNat n, (n / 2 ^ k) % 2 = 1 ∧ ((n + 1) / 2 ^ k) % 2 = 0 ∧
      (n / 2 ^ k) * 2 ^ k = n + 1 - 2 ^ k) ∧
    ((n / 2 ^ trailingOnesNat n) % 2 = 0 ∧ ((n + 1) / 2 ^ trailingOnesNat n) % 2 = 1 ∧
      ((n + 1) / 2 ^ trailingOnesNat n) * 2 ^ trailingOnesNat n = n + 1) ∧
    (∀ k, trailingOnesNat n < k → (n + 1) / 2 ^ k = n / 2 ^ k) := by
  let c := trailingOnesNat n
  have ⟨hmod, hdiv_even⟩ := trailingOnesNat_spec n
  set q := (n / 2 ^ c) / 2
  have hnc_pos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
  have hdiv_c : n / 2 ^ c = 2 * q := by change n / 2 ^ c % 2 = 0 at hdiv_even; omega
  have hn_eq : n = q * 2 ^ (c + 1) + (2 ^ c - 1) := by
    have h1 := Nat.div_add_mod n (2 ^ c)
    change n % 2 ^ c = 2 ^ c - 1 at hmod
    rw [hdiv_c, hmod] at h1
    rw [pow_succ]; nlinarith
  have hn1_eq : n + 1 = q * 2 ^ (c + 1) + 2 ^ c := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hkc
    have hpow_k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow_c : 2 ^ c = 2 ^ (c - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    have hpow_c1 : 2 ^ (c + 1) = 2 ^ (c + 1 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    have hck_ge2 : 2 ∣ 2 ^ (c - k) := dvd_pow_self 2 (by omega)
    have hck1_ge2 : 2 ∣ 2 ^ (c + 1 - k) := dvd_pow_self 2 (by omega)
    have h1_le_ck : 1 ≤ 2 ^ (c - k) := Nat.one_le_pow _ 2 (by decide)
    have hdiv_n : n / 2 ^ k = q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1 := by
      have hdecomp : n = 2 ^ k * (q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) + (2 ^ k - 1) := by
        rw [hn_eq, hpow_c1, hpow_c]
        have hsub : (q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) + 1 =
            q * 2 ^ (c + 1 - k) + 2 ^ (c - k) := by omega
        have hmul : 2 ^ k * (q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) + 2 ^ k =
            q * (2 ^ (c + 1 - k) * 2 ^ k) + 2 ^ (c - k) * 2 ^ k := by
          calc
            2 ^ k * (q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) + 2 ^ k
                = 2 ^ k * ((q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) + 1) := by ring
            _ = 2 ^ k * (q * 2 ^ (c + 1 - k) + 2 ^ (c - k)) := by rw [hsub]
            _ = q * (2 ^ (c + 1 - k) * 2 ^ k) + 2 ^ (c - k) * 2 ^ k := by ring
        omega
      rw [hdecomp, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv_n1 : (n + 1) / 2 ^ k = q * 2 ^ (c + 1 - k) + 2 ^ (c - k) := by
      have hdecomp : n + 1 = (q * 2 ^ (c + 1 - k) + 2 ^ (c - k)) * 2 ^ k := by
        rw [hn1_eq, hpow_c1, hpow_c]; ring
      rw [hdecomp, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
    obtain ⟨a, ha⟩ := hck_ge2
    obtain ⟨b, hb⟩ := hck1_ge2
    have h2ab : q * (2 * b) + 2 * a = 2 * (q * b + a) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiv_n, ha, hb, h2ab]
      have h1 : 1 ≤ q * b + a := by omega
      have hsub : 2 * (q * b + a) - 1 = 2 * (q * b + a - 1) + 1 := by omega
      rw [hsub]; omega
    · rw [hdiv_n1, ha, hb, h2ab]; omega
    · have hdecomp : n + 1 = (q * 2 ^ (c + 1 - k) + 2 ^ (c - k)) * 2 ^ k := by
        rw [hn1_eq, hpow_c1, hpow_c]; ring
      rw [hdiv_n]
      have hsub : (q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) + 1 =
          q * 2 ^ (c + 1 - k) + 2 ^ (c - k) := by omega
      have hmul : (q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) * 2 ^ k + 2 ^ k = n + 1 := by
        rw [hdecomp]
        calc
          (q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) * 2 ^ k + 2 ^ k
              = ((q * 2 ^ (c + 1 - k) + 2 ^ (c - k) - 1) + 1) * 2 ^ k := by ring
          _ = (q * 2 ^ (c + 1 - k) + 2 ^ (c - k)) * 2 ^ k := by rw [hsub]
      omega
  · have hdiv_n1 : (n + 1) / 2 ^ c = 2 * q + 1 := by
      have hdecomp : n + 1 = (2 * q + 1) * 2 ^ c := by rw [hn1_eq, pow_succ]; ring
      rw [hdecomp, Nat.mul_div_cancel _ (Nat.two_pow_pos c)]
    refine ⟨hdiv_even, by change (n + 1) / 2 ^ c % 2 = 1; rw [hdiv_n1]; omega, ?_⟩
    change (n + 1) / 2 ^ c * 2 ^ c = n + 1
    rw [hdiv_n1, hn1_eq, pow_succ]; ring
  · intro k hck
    have hpow_split : 2 ^ k = 2 ^ (c + 1) * 2 ^ (k - (c + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hdiv_n : n / 2 ^ (c + 1) = q := by
      rw [hn_eq, mul_comm, Nat.mul_add_div (Nat.two_pow_pos (c + 1)),
        Nat.div_eq_of_lt (by rw [pow_succ]; omega), add_zero]
    have hdiv_n1 : (n + 1) / 2 ^ (c + 1) = q := by
      rw [hn1_eq, mul_comm, Nat.mul_add_div (Nat.two_pow_pos (c + 1)),
        Nat.div_eq_of_lt (by rw [pow_succ]; omega), add_zero]
    rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_n, hdiv_n1]

/-- Exact cardinality transition of `natBits`:
`(natBits (n + 1)).card + trailingOnesNat n = (natBits n).card + 1`. -/
theorem natBits_card_succ (n : ℕ) :
    (natBits (n + 1)).card + trailingOnesNat n = (natBits n).card + 1 := by
  let c := trailingOnesNat n
  obtain ⟨hlo, hmid, hhi⟩ := natBits_succ_spec n
  have h1 : natBits n = (natBits (n + 1) \ {c}) ∪ Finset.range c := by
    ext k
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range,
      mem_natBits_iff]
    rcases lt_trichotomy k c with hlt | rfl | hgt
    · exact ⟨fun _ => Or.inr hlt, fun _ => (hlo k hlt).1⟩
    · constructor
      · intro h; exfalso; have h0 := hmid.1; change n / 2 ^ c % 2 = 0 at h0; rw [h0] at h; omega
      · rintro (⟨_, hne⟩ | hlt)
        · exact (hne rfl).elim
        · omega
    · have heq := hhi k hgt
      constructor
      · intro h; exact Or.inl ⟨by omega, by omega⟩
      · rintro (⟨h1, _⟩ | hlt)
        · omega
        · omega
  have hdisj : Disjoint (natBits (n + 1) \ {c}) (Finset.range c) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hmem := mem_natBits_iff.mp (Finset.mem_sdiff.mp hk1).1
    have hlt := Finset.mem_range.mp hk2
    have := (hlo k hlt).2.1
    omega
  have hc_mem : c ∈ natBits (n + 1) := mem_natBits_iff.mpr hmid.2.1
  have hcard1 := Finset.card_union_of_disjoint hdisj
  rw [← h1, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hc_mem),
    Finset.card_singleton, Finset.card_range] at hcard1
  have hpos : 1 ≤ (natBits (n + 1)).card := Finset.card_pos.mpr ⟨c, hc_mem⟩
  omega

/-- The roots of the prefix forest `[G_tree]_n`, in bijection with `natBits n` (`main.tex:788`). -/
@[expose] def treeRoots (n : ℕ) : Finset TreeVertex :=
  (natBits n).image fun k => TreeVertex.inner ((n / 2 ^ k) * 2 ^ k) k

/-- The empty prefix `n = 0` has no tree roots. -/
theorem treeRoots_zero : treeRoots 0 = ∅ := by
  simp [treeRoots, natBits_zero]

/-- No sink vertex belongs to `treeRoots n`. -/
theorem sink_notMem_treeRoots (n i : ℕ) : TreeVertex.sink i ∉ treeRoots n := by
  simp [treeRoots]

/-- Membership in `treeRoots n` via `natBits n`. -/
theorem mem_treeRoots_image_iff {n : ℕ} {v : TreeVertex} :
    v ∈ treeRoots n ↔ ∃ k ∈ natBits n, TreeVertex.inner ((n / 2 ^ k) * 2 ^ k) k = v :=
  Finset.mem_image

/-- Every root `inner i k ∈ treeRoots n` satisfies `1 ≤ i ≤ n`, `2^k ∣ i`, and
`(i / 2^k) % 2 = 1`. -/
theorem treeRoots_mem_bounds {n : ℕ} {v : TreeVertex} (hv : v ∈ treeRoots n) :
    ∃ i k, v = .inner i k ∧ k ∈ natBits n ∧ i = (n / 2 ^ k) * 2 ^ k ∧
      1 ≤ i ∧ i ≤ n ∧ 2 ^ k ∣ i ∧ (i / 2 ^ k) % 2 = 1 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
  have hmod := mem_natBits_iff.mp hk
  have hpos : 1 ≤ n / 2 ^ k := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; simp at hmod
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  refine ⟨(n / 2 ^ k) * 2 ^ k, k, rfl, hk, rfl, by nlinarith, Nat.div_mul_le_self n (2 ^ k),
    dvd_mul_left _ _, by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos k)]; exact hmod⟩

/-- Exact cardinality of `treeRoots n`: equals `(natBits n).card` (`main.tex:788`). -/
theorem treeRoots_card_eq (n : ℕ) : (treeRoots n).card = (natBits n).card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact (TreeVertex.inner.inj h).2

/-- Upper bound on the number of roots of `[G_tree]_n`: at most `Nat.log 2 n + 1` for `n ≥ 1`
(sharp at `n = 2^k - 1`; note `main.tex:807` & Table 1 write `⌊log₂ n⌋`, off by 1 at `2^k - 1`). -/
theorem treeRoots_card_le {n : ℕ} (_hn : 1 ≤ n) :
    (treeRoots n).card ≤ Nat.log 2 n + 1 := by
  rw [treeRoots_card_eq]
  have hsub : natBits n ⊆ Finset.range (Nat.log 2 n + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have hmod := mem_natBits_iff.mp hk
    have hpos : 1 ≤ n / 2 ^ k := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; simp at hmod
    have hle : 2 ^ k ≤ n := by simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hpos
    have := Nat.le_log_of_pow_le (by decide) hle
    omega
  exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])

/-- Exact root characterization (`main.tex:788`): `inner i k` is a root of `[G_tree]_n`
(valid with `1 ≤ i ≤ n` and no valid parent inside `[G_tree]_n`) iff `inner i k ∈ treeRoots n`. -/
theorem mem_treeRoots_iff {n i k : ℕ} :
    TreeVertex.inner i k ∈ treeRoots n ↔
      1 ≤ i ∧ i ≤ n ∧ 2 ^ k ∣ i ∧ (¬ 2 ^ (k + 1) ∣ i) ∧ n < i + 2 ^ k := by
  constructor
  · intro hv
    obtain ⟨i', k', heq, hk, hi', hi1, hin, hdvd, hodd⟩ := treeRoots_mem_bounds hv
    obtain ⟨rfl, rfl⟩ := TreeVertex.inner.inj heq
    refine ⟨hi1, hin, hdvd, ?_, ?_⟩
    · intro hdvd2
      obtain ⟨q, hq⟩ := hdvd2
      have hdiv : i / 2 ^ k = 2 * q := by
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos k)]
      omega
    · have hlt := Nat.lt_div_mul_add (a := n) (Nat.two_pow_pos k)
      omega
  · rintro ⟨hi1, hin, hdvd, hndvd, hlt⟩
    obtain ⟨q, rfl⟩ := hdvd
    have hq_odd : q % 2 = 1 := by
      by_contra heven
      apply hndvd
      have : q = 2 * (q / 2) := by omega
      exact ⟨q / 2, by rw [pow_succ, mul_assoc, ← this]⟩
    have hdiv_n : n / 2 ^ k = q := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]; exact hin
      · rw [add_mul, one_mul, mul_comm]; exact hlt
    refine Finset.mem_image.mpr ⟨k, mem_natBits_iff.mpr (by rw [hdiv_n]; exact hq_odd), ?_⟩
    rw [hdiv_n, mul_comm]

/-- Binary-carry label determination (`main.tex:807, 832`): in `G_tree`,
`treeRoots n ∪ {sink (n + 1)}` label-determines every vertex of `treeRoots (n + 1)`. -/
theorem treeRoots_labelDetermines_succ (n : ℕ) :
    LabelDeterminesSet merkleTreeDAG.graph
      ((treeRoots n : Set TreeVertex) ∪ {.sink (n + 1)}) (treeRoots (n + 1) : Set TreeVertex) := by
  let c := trailingOnesNat n
  obtain ⟨hlo, hmid, hhi⟩ := natBits_succ_spec n
  have hcarry : ∀ j ≤ c,
      LabelDetermines merkleTreeDAG.graph
        ((treeRoots n : Set TreeVertex) ∪ {.sink (n + 1)}) (.inner (n + 1) j) := by
    intro j
    induction j with
    | zero =>
      intro _ π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
      cases π with
      | nil => simp at hhead
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          exact (merkleTree_inner_not_isSink (by omega) (by simp) hs).elim
        | cons b bs =>
          have hab : b ∈ treeOut (.inner (n + 1) 0) := List.IsChain.rel hchain
          simp only [treeOut, show 1 ≤ n + 1 by omega, ↓reduceIte, Finset.mem_singleton] at hab
          subst hab
          exact ⟨.sink (n + 1), List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inr rfl⟩
    | succ j ih =>
      intro hjc
      have hdvd : 2 ^ (j + 1) ∣ n + 1 := by
        have h1 : 2 ^ c ∣ n + 1 := ⟨(n + 1) / 2 ^ c, by rw [mul_comm]; exact hmid.2.2.symm⟩
        exact dvd_trans (pow_dvd_pow 2 hjc) h1
      have hleft_mem : TreeVertex.inner (n + 1 - 2 ^ j) j ∈ treeRoots n := by
        refine Finset.mem_image.mpr ⟨j, mem_natBits_iff.mpr (hlo j (by omega)).1, ?_⟩
        rw [(hlo j (by omega)).2.2]
      intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
      cases π with
      | nil => simp at hhead
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          exact (merkleTree_inner_not_isSink (by omega) hdvd hs).elim
        | cons b bs =>
          have hab : b ∈ treeOut (.inner (n + 1) (j + 1)) := List.IsChain.rel hchain
          simp only [treeOut, show 1 ≤ n + 1 by omega, hdvd, and_self, ↓reduceIte,
            Finset.mem_insert, Finset.mem_singleton] at hab
          rcases hab with rfl | rfl
          · have hmax : IsMaximalPathFrom merkleTreeDAG.graph (.inner (n + 1) j)
                (.inner (n + 1) j :: bs) :=
              ⟨s, ⟨hchain.tail, rfl, by simpa using hlast⟩, hs⟩
            obtain ⟨u, hu, huU⟩ := ih (by omega) _ hmax
            exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩
          · exact ⟨.inner (n + 1 - 2 ^ j) j, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              Or.inl hleft_mem⟩
  intro v hv
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  have hk_mod := mem_natBits_iff.mp hk
  rcases lt_trichotomy k c with hlt | rfl | hgt
  · have := (hlo k hlt).2.1; omega
  · rw [hmid.2.2]
    exact hcarry c le_rfl
  · apply labelDetermines_of_mem
    left
    refine Finset.mem_image.mpr ⟨k, mem_natBits_iff.mpr (by rw [← hhi k hgt]; exact hk_mod), ?_⟩
    rw [hhi k hgt]

/-- Exact tight commitment of `treeRoots n` to `sinkPrefix TreeVertex.sink n` in `G_tree`
(`main.tex:788`). -/
theorem treeRoots_tightCommitment (n : ℕ) :
    IsTightCommitment merkleTreeDAG.graph (treeRoots n : Set TreeVertex)
      (sinkPrefix TreeVertex.sink n) := by
  constructor
  · have hcov : ∀ N m, 1 ≤ m → m ≤ N →
        TreeVertex.sink m ∈ reachSet merkleTreeDAG.graph (treeRoots N : Set TreeVertex) := by
      intro N
      induction N with
      | zero => intro m hm1 hm2; omega
      | succ N ih =>
        intro m hm1 hmn
        let c := trailingOnesNat N
        obtain ⟨hlo, hmid, hhi⟩ := natBits_succ_spec N
        by_cases hm_top : N + 1 - 2 ^ c < m
        · have hr_mem : TreeVertex.inner (N + 1) c ∈ treeRoots (N + 1) := by
            refine Finset.mem_image.mpr ⟨c, mem_natBits_iff.mpr hmid.2.1, ?_⟩
            rw [hmid.2.2]
          have hdvd : 2 ^ c ∣ N + 1 := ⟨(N + 1) / 2 ^ c, by rw [mul_comm]; exact hmid.2.2.symm⟩
          exact Set.mem_iUnion₂.mpr ⟨.inner (N + 1) c, Finset.mem_coe.mpr hr_mem,
            (merkleTree_reach_sink_iff (by omega) hdvd).mpr ⟨hm_top, hmn⟩⟩
        · have hm_le : m ≤ N := by have := Nat.one_le_pow c 2 (by decide); omega
          obtain ⟨r, hr_mem, hreach⟩ := Set.mem_iUnion₂.mp (ih m hm1 hm_le)
          obtain ⟨i, k, rfl, hk, hi_eq, hi1, _, hdvd, _⟩ :=
            treeRoots_mem_bounds (Finset.mem_coe.mp hr_mem)
          have ⟨h1, h2⟩ := (merkleTree_reach_sink_iff hi1 hdvd).mp hreach
          have hkc : c < k := by
            by_contra hle
            push Not at hle
            rcases lt_or_eq_of_le hle with hlt | rfl
            · have hi_val : i = N + 1 - 2 ^ k := by rw [hi_eq]; exact (hlo k hlt).2.2
              have hpow : 2 ^ (k + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
              have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
              omega
            · have h1 := mem_natBits_iff.mp hk
              have h2 : N / 2 ^ c % 2 = 0 := hmid.1
              rw [h2] at h1; omega
          have hr_mem' : TreeVertex.inner i k ∈ treeRoots (N + 1) := by
            refine Finset.mem_image.mpr
              ⟨k, mem_natBits_iff.mpr (by rw [hhi k hkc]; exact mem_natBits_iff.mp hk), ?_⟩
            rw [hhi k hkc, ← hi_eq]
          exact Set.mem_iUnion₂.mpr ⟨.inner i k, Finset.mem_coe.mpr hr_mem', hreach⟩
    intro v hv
    obtain ⟨m, ⟨hm1, hmn⟩, rfl⟩ := hv
    exact hcov n m hm1 hmn
  · intro v hv π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
    obtain ⟨i, k, rfl, _, _, hi1, hin, hdvd, _⟩ := treeRoots_mem_bounds (Finset.mem_coe.mp hv)
    have hreach : Relation.ReflTransGen merkleTreeDAG.graph.Adj (.inner i k) s :=
      directedPath_to_reach ⟨hchain, hhead, hlast⟩
    cases s with
    | sink m =>
      have ⟨h1, h2⟩ := (merkleTree_reach_sink_iff hi1 hdvd).mp hreach
      exact ⟨.sink m, List.mem_of_getLast? hlast, ⟨m, ⟨by omega, by omega⟩, rfl⟩⟩
    | inner j r =>
      have hvalid : ∀ u, Relation.ReflTransGen merkleTreeDAG.graph.Adj (.inner i k) u →
          ∀ j' r', u = .inner j' r' → 1 ≤ j' ∧ 2 ^ r' ∣ j' := by
        intro u hr_u
        induction hr_u with
        | refl => intro j' r' h; obtain ⟨rfl, rfl⟩ := TreeVertex.inner.inj h; exact ⟨hi1, hdvd⟩
        | @tail a b _ hadj ih =>
          intro j' r' heq
          subst heq
          cases a with
          | sink _ => simp [merkleTreeDAG, treeOut] at hadj
          | inner a_i a_k =>
            obtain ⟨ha1, hadvd⟩ := ih a_i a_k rfl
            cases a_k with
            | zero =>
              simp only [merkleTreeDAG, treeOut, ha1, ↓reduceIte, Finset.mem_singleton] at hadj
              cases hadj
            | succ a_k =>
              simp only [merkleTreeDAG, treeOut, ha1, hadvd, and_self, ↓reduceIte,
                Finset.mem_insert, Finset.mem_singleton] at hadj
              have hdvd_k : 2 ^ a_k ∣ a_i := dvd_trans (pow_dvd_pow 2 (Nat.le_succ a_k)) hadvd
              have hge : 2 ^ (a_k + 1) ≤ a_i := Nat.le_of_dvd (by omega) hadvd
              have hpow : 2 ^ (a_k + 1) = 2 ^ a_k + 2 ^ a_k := by rw [pow_succ]; omega
              have hpow_pos : 1 ≤ 2 ^ a_k := Nat.one_le_pow a_k 2 (by decide)
              rcases hadj with h1 | h2
              · obtain ⟨rfl, rfl⟩ := TreeVertex.inner.inj h1; exact ⟨ha1, hdvd_k⟩
              · obtain ⟨rfl, rfl⟩ := TreeVertex.inner.inj h2
                exact ⟨by omega, (Nat.dvd_sub_iff_left (by omega) dvd_rfl).mpr hdvd_k⟩
      obtain ⟨hj1, hjdvd⟩ := hvalid (.inner j r) hreach j r rfl
      exact (merkleTree_inner_not_isSink hj1 hjdvd hs).elim

/-- Unique root height `k ∈ natBits n` covering leaf `m` (`1 ≤ m ≤ n`). -/
theorem exists_treeRoot_covering {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ k ∈ natBits n, ((n / 2 ^ k) * 2 ^ k) - 2 ^ k < m ∧ m ≤ (n / 2 ^ k) * 2 ^ k := by
  obtain ⟨r, hr, hreach⟩ := Set.mem_iUnion₂.mp
    ((treeRoots_tightCommitment n).1 ⟨m, ⟨hm1, hmn⟩, rfl⟩)
  obtain ⟨i, k, rfl, hk, hi_eq, hi1, _, hdvd, _⟩ := treeRoots_mem_bounds (Finset.mem_coe.mp hr)
  have ⟨h1, h2⟩ := (merkleTree_reach_sink_iff hi1 hdvd).mp hreach
  exact ⟨k, hk, by rw [← hi_eq]; exact h1, by rw [← hi_eq]; exact h2⟩

/-! ## Exact Prefix Vertex Count (`3n - popCount n < 3n`) & Worst-Case Step (`main.tex:784`) -/

/-- Vertex set of the prefix forest `[G_tree]_n` (`main.tex:784`):
all sinks `1..n` and all valid internal nodes `(i, k)` with `1 ≤ i ≤ n` and `2^k ∣ i`. -/
@[expose] def treePrefixVertices (n : ℕ) : Finset TreeVertex :=
  (Finset.Icc 1 n).image TreeVertex.sink ∪
    ((Finset.Icc 1 n).biUnion fun i =>
      ((Finset.range (n + 1)).filter fun k => 2 ^ k ∣ i).image fun k => TreeVertex.inner i k)

/-- Exact vertex count of `[G_tree]_n` (`main.tex:784`):
`|(treePrefixVertices n)| + |(natBits n)| = 3 * n`. -/
theorem treePrefix_card_eq (n : ℕ) :
    (treePrefixVertices n).card + (natBits n).card = 3 * n := by
  induction n with
  | zero => simp [treePrefixVertices, natBits_zero]
  | succ n ih =>
    let c := trailingOnesNat n
    obtain ⟨_, hmid, _⟩ := natBits_succ_spec n
    have hdvd_iff : ∀ k, 2 ^ k ∣ n + 1 ↔ k ≤ c := by
      intro k
      constructor
      · intro hdvd
        by_contra hgt
        push Not at hgt
        have hdvd_c1 : 2 ^ (c + 1) ∣ n + 1 := dvd_trans (pow_dvd_pow 2 hgt) hdvd
        obtain ⟨q, hq⟩ := hdvd_c1
        have hdiv : (n + 1) / 2 ^ c = 2 * q := by
          rw [hq, pow_succ, mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos c)]
        have hodd : (n + 1) / 2 ^ c % 2 = 1 := hmid.2.1
        omega
      · intro hle
        have h1 : 2 ^ c ∣ n + 1 := ⟨(n + 1) / 2 ^ c, by rw [mul_comm]; exact hmid.2.2.symm⟩
        exact dvd_trans (pow_dvd_pow 2 hle) h1
    have hc_lt : c < n + 2 := by
      have h1 : 2 ^ c ≤ n + 1 := Nat.le_of_dvd (by omega) ((hdvd_iff c).mpr le_rfl)
      have h2 : c < 2 ^ c := Nat.lt_two_pow_self
      omega
    set newNodes : Finset TreeVertex :=
      insert (.sink (n + 1)) ((Finset.range (c + 1)).image fun k => TreeVertex.inner (n + 1) k)
    have hstep : treePrefixVertices (n + 1) = treePrefixVertices n ∪ newNodes := by
      ext v
      simp only [treePrefixVertices, newNodes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      cases v with
      | sink m =>
        simp only [TreeVertex.sink.injEq, reduceCtorEq, and_false, exists_false, or_false,
          exists_eq_right]
        omega
      | inner i k =>
        simp only [TreeVertex.inner.injEq, reduceCtorEq, and_false, exists_false, false_or]
        constructor
        · rintro ⟨i', ⟨hi1, hi2⟩, k', ⟨_, hdvd⟩, rfl, rfl⟩
          by_cases htop : i' = n + 1
          · subst htop
            right; exact ⟨k', by have := (hdvd_iff k').mp hdvd; omega, rfl, rfl⟩
          · left
            have hkle : k' < n + 1 := by
              have h1 : 2 ^ k' ≤ i' := Nat.le_of_dvd (by omega) hdvd
              have h2 : k' < 2 ^ k' := Nat.lt_two_pow_self
              omega
            exact ⟨i', ⟨hi1, by omega⟩, k', ⟨hkle, hdvd⟩, rfl, rfl⟩
        · rintro (⟨i', ⟨hi1, hi2⟩, k', ⟨hk, hdvd⟩, rfl, rfl⟩ | ⟨k', hk, rfl, rfl⟩)
          · exact ⟨i', ⟨hi1, by omega⟩, k', ⟨by omega, hdvd⟩, rfl, rfl⟩
          · exact ⟨n + 1, ⟨by omega, le_rfl⟩, k', ⟨by omega, (hdvd_iff k').mpr (by omega)⟩,
              rfl, rfl⟩
    have hdisj : Disjoint (treePrefixVertices n) newNodes := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [treePrefixVertices, newNodes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range] at hv1 hv2
      rcases hv2 with rfl | ⟨k, _, rfl⟩
      · rcases hv1 with ⟨m, ⟨_, hm2⟩, hm⟩ | ⟨i, _, k, _, h⟩
        · have := TreeVertex.sink.inj hm; omega
        · cases h
      · rcases hv1 with ⟨m, _, h⟩ | ⟨i, ⟨_, hi2⟩, _, _, h⟩
        · cases h
        · have := (TreeVertex.inner.inj h).1; omega
    have hnew_card : newNodes.card = c + 2 := by
      have hnot : TreeVertex.sink (n + 1) ∉
          ((Finset.range (c + 1)).image fun k => TreeVertex.inner (n + 1) k) := by
        simp
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun _ _ h => (TreeVertex.inner.inj h).2),
        Finset.card_range]
    have hbits := natBits_card_succ n
    rw [hstep, Finset.card_union_of_disjoint hdisj, hnew_card]
    omega

/-- Upper bound `|V([G_tree]_n)| < 3 * n` for every `n ≥ 1` (`main.tex:784`). -/
theorem treePrefix_card_lt_three_mul {n : ℕ} (hn : 1 ≤ n) :
    (treePrefixVertices n).card < 3 * n := by
  have h1 := treePrefix_card_eq n
  have hpos : 1 ≤ (natBits n).card := by
    apply Finset.card_pos.mpr
    refine ⟨Nat.log 2 n, mem_natBits_iff.mpr ?_⟩
    have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using hle
      · rw [pow_succ'] at hlt; omega
    rw [hdiv]
  omega

/-- Exact bit set of `2^k - 1`: `natBits (2^k - 1) = Finset.range k`. -/
theorem natBits_two_pow_sub_one (k : ℕ) : natBits (2 ^ k - 1) = Finset.range k := by
  ext j
  simp only [mem_natBits_iff, Finset.mem_range]
  constructor
  · intro hmod
    by_contra hge
    have hle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.div_eq_of_lt (by omega)] at hmod; omega
  · intro hlt
    have hpow' : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
    have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    have h1_le : 1 ≤ 2 ^ (k - j) := Nat.one_le_pow _ 2 (by decide)
    have h1_j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have hdecomp : 2 ^ k - 1 = 2 ^ j * (2 ^ (k - j) - 1) + (2 ^ j - 1) := by
      have hmul : 2 ^ j * (2 ^ (k - j) - 1) + 2 ^ j = 2 ^ k := by
        rw [hpow']
        have hsub : (2 ^ (k - j) - 1) + 1 = 2 ^ (k - j) := by omega
        calc
          2 ^ j * (2 ^ (k - j) - 1) + 2 ^ j = 2 ^ j * ((2 ^ (k - j) - 1) + 1) := by ring
          _ = 2 ^ j * 2 ^ (k - j) := by rw [hsub]
      omega
    rw [hdecomp, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt (by omega), add_zero]
    obtain ⟨q, hq⟩ := heven
    rw [hq]; omega

/-- Exact bit set of `2^k`: `natBits (2^k) = {k}`. -/
theorem natBits_two_pow (k : ℕ) : natBits (2 ^ k) = {k} := by
  ext j
  simp only [mem_natBits_iff, Finset.mem_singleton]
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have hdiv : 2 ^ k / 2 ^ j = 2 ^ (k - j) := by
      have hpow' : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
      rw [hpow', Nat.mul_div_cancel _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := heven
    rw [hdiv, hq]; omega
  · subst j; rw [Nat.div_self (Nat.two_pow_pos k)]; simp
  · have hlt' : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by decide) hgt
    rw [Nat.div_eq_of_lt hlt']; omega

/-- Worst-case single-step vertex addition (`main.tex:784`): at `n = 2^k` (`k ≥ 1`),
`|[G_tree]_{2^k} \ [G_tree]_{2^k - 1}| = k + 2` (`Θ(log n)`). -/
theorem treePrefix_step_pow_two {k : ℕ} (hk : 1 ≤ k) :
    (treePrefixVertices (2 ^ k)).card - (treePrefixVertices (2 ^ k - 1)).card = k + 2 := by
  have h1 := treePrefix_card_eq (2 ^ k)
  have h2 := treePrefix_card_eq (2 ^ k - 1)
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [natBits_two_pow k, Finset.card_singleton] at h1
  rw [natBits_two_pow_sub_one k, Finset.card_range] at h2
  omega

/-- Exact total popcount identity: `2 * ∑_{i < 2^k} |(natBits i)| = k * 2^k` (`main.tex:803`). -/
theorem two_mul_sum_natBits_card_range (k : ℕ) :
    2 * ∑ i ∈ Finset.range (2 ^ k), (natBits i).card = k * 2 ^ k := by
  induction k with
  | zero => simp [natBits_zero]
  | succ k ih =>
    have hsplit : Finset.range (2 ^ (k + 1)) =
        Finset.range (2 ^ k) ∪ (Finset.range (2 ^ k)).image (· + 2 ^ k) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      rw [pow_succ']
      constructor
      · intro hi
        by_cases h : i < 2 ^ k
        · exact Or.inl h
        · exact Or.inr ⟨i - 2 ^ k, by omega, by omega⟩
      · rintro (h | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (2 ^ k)) ((Finset.range (2 ^ k)).image (· + 2 ^ k)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_range] at hi1
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi2
      omega
    have hcard_shift : ∀ i < 2 ^ k, (natBits (i + 2 ^ k)).card = (natBits i).card + 1 := by
      intro i hi
      have hset : natBits (i + 2 ^ k) = insert k (natBits i) := by
        ext r
        simp only [mem_natBits_iff, Finset.mem_insert]
        rcases lt_trichotomy r k with hlt | heq | hgt
        · have hpow : 2 ^ k = 2 ^ (k - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
          have hdiv : (i + 2 ^ k) / 2 ^ r = i / 2 ^ r + 2 ^ (k - r) := by
            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
          have heven : 2 ∣ 2 ^ (k - r) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := heven
          rw [hdiv, hq]; omega
        · subst r; rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hi]; simp
        · have hlt' : i + 2 ^ k < 2 ^ r := by
            have h1 : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ'] at h1; omega
          rw [Nat.div_eq_of_lt hlt', Nat.div_eq_of_lt (by omega : i < 2 ^ r)]; omega
      have hnot : k ∉ natBits i := by
        rw [mem_natBits_iff, Nat.div_eq_of_lt hi]; decide
      rw [hset, Finset.card_insert_of_notMem hnot]
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    have hsum_hi : ∑ x ∈ Finset.range (2 ^ k), (natBits (x + 2 ^ k)).card =
        (∑ x ∈ Finset.range (2 ^ k), (natBits x).card) + 2 ^ k := by
      rw [Finset.sum_congr rfl (fun x hx => hcard_shift x (Finset.mem_range.mp hx)),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hsum_hi, pow_succ']
    linarith

/-! ## Ancestors, `nextRoot`, `nextPower`, and Shared Certificate Pool `treeCertPool` -/

/-- Unique ancestor of leaf `(m, 0)` at height `r` in `G_tree` (`m ≥ 1`). -/
@[expose] def treeAnc (m r : ℕ) : TreeVertex :=
  TreeVertex.inner (((m - 1) / 2 ^ r + 1) * 2 ^ r) r

/-- Explicit coordinates of `treeAnc m r`. -/
theorem treeAnc_eq_inner (m r : ℕ) :
    treeAnc m r = TreeVertex.inner (((m - 1) / 2 ^ r + 1) * 2 ^ r) r :=
  rfl

/-- Sibling of `treeAnc m r` under its parent `treeAnc m (r + 1)` in `G_tree` (`m ≥ 1`). -/
@[expose] def treeSib (m r : ℕ) : TreeVertex :=
  if ((m - 1) / 2 ^ r) % 2 = 1 then
    TreeVertex.inner (((m - 1) / 2 ^ r) * 2 ^ r) r
  else
    TreeVertex.inner (((m - 1) / 2 ^ r + 2) * 2 ^ r) r

/-- When `((m - 1) / 2^r)` is odd, `treeSib m r` is the left sibling at height `r`. -/
theorem treeSib_of_odd {m r : ℕ} (h : ((m - 1) / 2 ^ r) % 2 = 1) :
    treeSib m r = TreeVertex.inner (((m - 1) / 2 ^ r) * 2 ^ r) r := by
  simp [treeSib, h]

/-- `treeSib m r` is always distinct from `treeAnc m r`. -/
theorem treeSib_ne_treeAnc (m r : ℕ) : treeSib m r ≠ treeAnc m r := by
  unfold treeSib treeAnc
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  split_ifs with hodd <;> intro h <;> have hi := (TreeVertex.inner.inj h).1
  · rw [add_mul, one_mul] at hi; omega
  · rw [add_mul] at hi; rw [add_mul, one_mul] at hi; omega

/-- `nextroot(n) = (2^⌈log₂ n⌉, ⌈log₂ n⌉)` (`main.tex:786`). -/
@[expose] def nextRoot (n : ℕ) : TreeVertex :=
  TreeVertex.inner (2 ^ Nat.clog 2 n) (Nat.clog 2 n)

/-- `nextpower(n) = (2^⌈log₂ n⌉, 0)` (`main.tex:786`). -/
@[expose] def nextPower (n : ℕ) : TreeVertex :=
  TreeVertex.inner (2 ^ Nat.clog 2 n) 0

/-- At height `0`, `treeAnc m 0 = inner m 0` for `m ≥ 1`. -/
theorem treeAnc_zero {m : ℕ} (hm : 1 ≤ m) : treeAnc m 0 = .inner m 0 := by
  simp only [treeAnc, pow_zero, Nat.div_one, mul_one]
  congr 1; omega

/-- At height `r` with `1 ≤ m ≤ 2^r`, `treeAnc m r = inner (2^r) r`. -/
theorem treeAnc_of_le_pow {m r : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ r) :
    treeAnc m r = .inner (2 ^ r) r := by
  simp only [treeAnc, Nat.div_eq_of_lt (by omega : m - 1 < 2 ^ r), zero_add, one_mul]

/-- In particular, `treeAnc 1 r = inner (2^r) r` for every `r`. -/
theorem treeAnc_one (r : ℕ) : treeAnc 1 r = .inner (2 ^ r) r := by
  simp [treeAnc]

/-- Exact children of `treeAnc m (r + 1)` in `G_tree`: `{treeAnc m r, treeSib m r}`. -/
theorem treeOut_treeAnc_succ (m r : ℕ) :
    treeOut (treeAnc m (r + 1)) = {treeAnc m r, treeSib m r} := by
  set q := (m - 1) / 2 ^ r
  have hdiv : (m - 1) / 2 ^ (r + 1) = q / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hpos : 1 ≤ ((m - 1) / 2 ^ (r + 1) + 1) * 2 ^ (r + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _) |>.trans' (Nat.one_le_pow _ 2 (by decide))
  have hdvd : 2 ^ (r + 1) ∣ ((m - 1) / 2 ^ (r + 1) + 1) * 2 ^ (r + 1) := dvd_mul_left _ _
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
  dsimp only [treeAnc, treeSib]
  rw [hdiv] at hpos hdvd ⊢
  simp only [treeOut, hpos, hdvd, and_self, ↓reduceIte]
  change ({TreeVertex.inner ((q / 2 + 1) * 2 ^ (r + 1)) r,
      TreeVertex.inner ((q / 2 + 1) * 2 ^ (r + 1) - 2 ^ r) r} : Finset TreeVertex) =
    {TreeVertex.inner ((q + 1) * 2 ^ r) r,
      if q % 2 = 1 then TreeVertex.inner (q * 2 ^ r) r else TreeVertex.inner ((q + 2) * 2 ^ r) r}
  by_cases hodd : q % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hq : 2 * (q / 2) + 2 = q + 1 := by omega
    have h1 : (q / 2 + 1) * 2 ^ (r + 1) = (q + 1) * 2 ^ r := by
      calc (q / 2 + 1) * 2 ^ (r + 1) = (2 * (q / 2) + 2) * 2 ^ r := by rw [hpow]; ring
        _ = (q + 1) * 2 ^ r := by rw [hq]
    have h2 : (q / 2 + 1) * 2 ^ (r + 1) - 2 ^ r = q * 2 ^ r := by rw [h1, add_mul, one_mul]; omega
    rw [h2, h1]
  · simp only [hodd, ↓reduceIte]
    have hq : 2 * (q / 2) + 2 = q + 2 := by omega
    have h1 : (q / 2 + 1) * 2 ^ (r + 1) = (q + 2) * 2 ^ r := by
      calc (q / 2 + 1) * 2 ^ (r + 1) = (2 * (q / 2) + 2) * 2 ^ r := by rw [hpow]; ring
        _ = (q + 2) * 2 ^ r := by rw [hq]
    have h2 : (q / 2 + 1) * 2 ^ (r + 1) - 2 ^ r = (q + 1) * 2 ^ r := by
      rw [h1]; have : (q + 2) * 2 ^ r = (q + 1) * 2 ^ r + 2 ^ r := by ring
      omega
    rw [h2, h1, Finset.pair_comm]

/-- `treeAnc m (r + 1)` always has an edge to `treeAnc m r` in `G_tree`. -/
theorem merkleTree_adj_treeAnc (m r : ℕ) :
    merkleTreeDAG.graph.Adj (treeAnc m (r + 1)) (treeAnc m r) := by
  change treeAnc m r ∈ treeOut (treeAnc m (r + 1))
  rw [treeOut_treeAnc_succ m r]
  exact Finset.mem_insert_self ..

/-- Shared Merkle-tree certificate pool `treeCertPool n` (`main.tex:792, 824, 849`):
union of the path from `nextRoot n` to `(n, 0)` and the path from `nextRoot n` to `(1, 0)`. -/
@[expose] def treeCertPool (n : ℕ) : Finset TreeVertex :=
  (Finset.range (Nat.clog 2 n + 1)).image (treeAnc n) ∪
    (Finset.range (Nat.clog 2 n + 1)).image (treeAnc 1)

/-- Membership characterization of `treeCertPool n`. -/
theorem mem_treeCertPool_iff {n : ℕ} {v : TreeVertex} :
    v ∈ treeCertPool n ↔
      (∃ r < Nat.clog 2 n + 1, treeAnc n r = v) ∨
      (∃ r < Nat.clog 2 n + 1, treeAnc 1 r = v) := by
  simp [treeCertPool]

/-- Every vertex in `treeCertPool n` is a valid internal node (hence not a sink). -/
theorem treeCertPool_not_isSink {n : ℕ} {v : TreeVertex} (hv : v ∈ treeCertPool n) :
    ¬ IsSink merkleTreeDAG.graph v := by
  simp only [treeCertPool, Finset.mem_union, Finset.mem_image] at hv
  rcases hv with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · exact merkleTree_inner_not_isSink
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _) |>.trans' (Nat.one_le_pow _ 2 (by decide)))
      (dvd_mul_left _ _)
  · exact merkleTree_inner_not_isSink
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _) |>.trans' (Nat.one_le_pow _ 2 (by decide)))
      (dvd_mul_left _ _)

/-- **Exact Out-Neighborhood Cardinality of `treeCertPool n` in `G_tree` (`main.tex:801, 824`)**:
For every `n ≥ 2`, `|N⁺_{G_tree}(treeCertPool n)| = 2 * Nat.clog 2 n`. -/
theorem treeCertPool_outNbhd_card {n : ℕ} (hn : 2 ≤ n) :
    (merkleTreeDAG.outNbhdFinset (treeCertPool n)).card = 2 * Nat.clog 2 n := by
  set c := Nat.clog 2 n
  have hc1 : 1 ≤ c := by
    have hle : n ≤ 2 ^ c := Nat.le_pow_clog (by decide) n
    by_contra h0
    have : c = 0 := by omega
    rw [this] at hle; omega
  have hlo : 2 ^ (c - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < n)
  have hhi : n ≤ 2 ^ c := Nat.le_pow_clog (by decide) n
  have hidx_anc_n : ∀ r, n ≤ ((n - 1) / 2 ^ r + 1) * 2 ^ r := fun r => by
    have := Nat.lt_div_mul_add (a := n - 1) (Nat.two_pow_pos r)
    rw [add_mul, one_mul]; omega
  have hidx_sib_n : ∀ r, r < c - 1 →
      ∃ j, treeSib n r = .inner j r ∧ 2 ^ (c - 1) < j := by
    intro r hr
    unfold treeSib
    have hpow_c1 : 2 ^ (c - 1 - r) * 2 ^ r = 2 ^ (c - 1) := by rw [← pow_add]; congr 1; omega
    have hq_ge : 2 ^ (c - 1 - r) ≤ (n - 1) / 2 ^ r :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos r)).mpr (by rw [hpow_c1]; omega)
    have heven : 2 ∣ 2 ^ (c - 1 - r) := dvd_pow_self 2 (by omega)
    split_ifs with hodd
    · refine ⟨((n - 1) / 2 ^ r) * 2 ^ r, rfl, ?_⟩
      obtain ⟨t, ht⟩ := heven
      have hgt : 2 ^ (c - 1 - r) < (n - 1) / 2 ^ r := by omega
      have hmul : (2 ^ (c - 1 - r) + 1) * 2 ^ r ≤ ((n - 1) / 2 ^ r) * 2 ^ r :=
        Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul, hpow_c1] at hmul
      have := Nat.one_le_pow r 2 (by decide)
      omega
    · refine ⟨((n - 1) / 2 ^ r + 2) * 2 ^ r, rfl, ?_⟩
      have hmul : 2 ^ (c - 1) ≤ ((n - 1) / 2 ^ r) * 2 ^ r := by
        rw [← hpow_c1]; exact Nat.mul_le_mul_right _ hq_ge
      rw [add_mul]
      have := Nat.one_le_pow r 2 (by decide)
      omega
  have hanc_c1_n : treeAnc n (c - 1) = .inner (2 ^ c) (c - 1) := by
    have hdiv : (n - 1) / 2 ^ (c - 1) = 1 := by
      apply Nat.div_eq_of_lt_le
      · simp; omega
      · rw [show 2 * 2 ^ (c - 1) = 2 ^ c by
          conv_rhs => rw [show c = (c - 1) + 1 by omega, pow_succ']]
        omega
    simp only [treeAnc, hdiv]
    congr 1
    conv_rhs => rw [show c = (c - 1) + 1 by omega, pow_succ']
  have hsib_c1 : treeSib n (c - 1) = treeAnc 1 (c - 1) := by
    have hdiv : (n - 1) / 2 ^ (c - 1) = 1 := by
      apply Nat.div_eq_of_lt_le
      · simp; omega
      · rw [show 2 * 2 ^ (c - 1) = 2 ^ c by
          conv_rhs => rw [show c = (c - 1) + 1 by omega, pow_succ']]
        omega
    simp [treeSib, treeAnc, hdiv]
  have hsib_1_c1 : treeSib 1 (c - 1) = treeAnc n (c - 1) := by
    rw [hanc_c1_n]
    simp only [treeSib, Nat.sub_self, Nat.zero_div, Nat.zero_mod, zero_ne_one, ↓reduceIte, zero_add]
    congr 1
    conv_rhs => rw [show c = (c - 1) + 1 by omega, pow_succ']
  set S_n := (Finset.range (c - 1)).image (treeSib n)
  set S_1 := (Finset.range (c - 1)).image (treeSib 1)
  set S_sinks : Finset TreeVertex := {.sink n, .sink 1}
  have hEq : merkleTreeDAG.outNbhdFinset (treeCertPool n) = S_n ∪ S_1 ∪ S_sinks := by
    ext v
    rw [merkleTreeDAG.mem_outNbhdFinset]
    simp only [Finset.mem_union, S_n, S_1, S_sinks, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvnot, u, hu, huv⟩
      change v ∈ treeOut u at huv
      simp only [treeCertPool, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hu
      rcases hu with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · cases r with
        | zero =>
          rw [treeAnc_zero (by omega)] at huv
          simp only [treeOut, show 1 ≤ n by omega, ↓reduceIte, Finset.mem_singleton] at huv
          exact Or.inr (Or.inl huv)
        | succ r =>
          rw [treeOut_treeAnc_succ n r, Finset.mem_insert, Finset.mem_singleton] at huv
          rcases huv with rfl | rfl
          · exfalso; exact hvnot (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩))
          · by_cases hrc : r = c - 1
            · subst hrc
              exfalso; rw [hsib_c1] at hvnot
              exact hvnot (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨c - 1, Finset.mem_range.mpr (by omega), rfl⟩))
            · exact Or.inl (Or.inl ⟨r, by omega, rfl⟩)
      · cases r with
        | zero =>
          rw [treeAnc_zero le_rfl] at huv
          simp only [treeOut, le_rfl, ↓reduceIte, Finset.mem_singleton] at huv
          exact Or.inr (Or.inr huv)
        | succ r =>
          rw [treeOut_treeAnc_succ 1 r, Finset.mem_insert, Finset.mem_singleton] at huv
          rcases huv with rfl | rfl
          · exfalso; exact hvnot (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩))
          · by_cases hrc : r = c - 1
            · subst hrc
              exfalso; rw [hsib_1_c1] at hvnot
              exact hvnot (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨c - 1, Finset.mem_range.mpr (by omega), rfl⟩))
            · exact Or.inl (Or.inr ⟨r, by omega, rfl⟩)
    · rintro ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | (rfl | rfl))
      · refine ⟨?_, treeAnc n (r + 1),
          Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
        · simp only [treeCertPool, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or,
            not_exists, not_and]
          obtain ⟨j, hj_eq, hj_gt⟩ := hidx_sib_n r hr
          constructor
          · intro r' _ heq
            rw [hj_eq] at heq
            have hr_eq : r' = r := (TreeVertex.inner.inj heq).2
            subst r'
            unfold treeSib at hj_eq
            split_ifs at hj_eq with hodd
            · have h1 := (TreeVertex.inner.inj hj_eq).1
              have h2 := (TreeVertex.inner.inj heq).1
              have := Nat.one_le_pow r 2 (by decide)
              rw [add_mul, one_mul] at h2; omega
            · have h1 := (TreeVertex.inner.inj hj_eq).1
              have h2 := (TreeVertex.inner.inj heq).1
              have := Nat.one_le_pow r 2 (by decide)
              rw [add_mul] at h1
              rw [add_mul, one_mul] at h2
              omega
          · intro r' _ heq
            rw [hj_eq, treeAnc_one] at heq
            obtain ⟨hi_eq, hr_eq⟩ := TreeVertex.inner.inj heq
            subst r'
            have hle : 2 ^ r ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        · change treeSib n r ∈ treeOut (treeAnc n (r + 1))
          rw [treeOut_treeAnc_succ n r]; simp
      · refine ⟨?_, treeAnc 1 (r + 1),
          Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
        · have hs1 : treeSib 1 r = .inner (2 * 2 ^ r) r := by simp [treeSib]
          simp only [treeCertPool, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or,
            not_exists, not_and]
          constructor
          · intro r' _ heq
            rw [hs1] at heq
            obtain ⟨hi_eq, hr_eq⟩ := TreeVertex.inner.inj heq
            subst r'
            have hle1 : 2 * 2 ^ r ≤ 2 ^ (c - 1) := by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
            have hge_n := hidx_anc_n r
            omega
          · intro r' _ heq
            rw [hs1, treeAnc_one] at heq
            obtain ⟨hi_eq, hr_eq⟩ := TreeVertex.inner.inj heq
            subst r'
            have := Nat.one_le_pow r 2 (by decide); omega
        · change treeSib 1 r ∈ treeOut (treeAnc 1 (r + 1))
          rw [treeOut_treeAnc_succ 1 r]; simp
      · refine ⟨by simp [treeCertPool, treeAnc], treeAnc n 0,
          Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
        change TreeVertex.sink n ∈ treeOut (treeAnc n 0)
        rw [treeAnc_zero (by omega)]; simp [treeOut, show 1 ≤ n by omega]
      · refine ⟨by simp [treeCertPool, treeAnc], treeAnc 1 0,
          Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
        change TreeVertex.sink 1 ∈ treeOut (treeAnc 1 0)
        rw [treeAnc_zero le_rfl]; simp [treeOut]
  have hinj_n : Function.Injective (treeSib n) := by
    intro a b h
    unfold treeSib at h
    split_ifs at h <;> exact (TreeVertex.inner.inj h).2
  have hinj_1 : Function.Injective (treeSib 1) := by
    intro a b h
    simp only [treeSib, Nat.sub_self, Nat.zero_div, Nat.zero_mod, zero_ne_one, ↓reduceIte,
      zero_add] at h
    exact (TreeVertex.inner.inj h).2
  have hdisj_n1 : Disjoint S_n S_1 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨r2, hr2, heq⟩ := Finset.mem_image.mp hv2
    have hr2_lt : r2 < c - 1 := Finset.mem_range.mp hr2
    obtain ⟨j, hj_eq, hj_gt⟩ := hidx_sib_n r1 (Finset.mem_range.mp hr1)
    have hs1 : treeSib 1 r2 = .inner (2 * 2 ^ r2) r2 := by simp [treeSib]
    rw [hj_eq, hs1] at heq
    obtain ⟨hi_eq, rfl⟩ := TreeVertex.inner.inj heq
    have hle1 : 2 * 2 ^ r2 ≤ 2 ^ (c - 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdisj_sinks : Disjoint (S_n ∪ S_1) S_sinks := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S_sinks, Finset.mem_insert, Finset.mem_singleton] at hv2
    simp only [Finset.mem_union, S_n, S_1, Finset.mem_image] at hv1
    rcases hv1 with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · unfold treeSib at hv2; split_ifs at hv2 <;> rcases hv2 with h | h <;> cases h
    · unfold treeSib at hv2; split_ifs at hv2 <;> rcases hv2 with h | h <;> cases h
  have hne_sinks : TreeVertex.sink n ≠ TreeVertex.sink 1 := fun h => by
    have := TreeVertex.sink.inj h; omega
  rw [hEq, Finset.card_union_of_disjoint hdisj_sinks, Finset.card_union_of_disjoint hdisj_n1,
    Finset.card_image_of_injective _ hinj_n, Finset.card_image_of_injective _ hinj_1,
    Finset.card_range]
  dsimp only [S_sinks]
  rw [Finset.card_pair hne_sinks]
  omega

/-- Every root of `[G_tree]_{n - 1}` already lies inside
`treeCertPool n ∪ N⁺_{G_tree}(treeCertPool n)` for every `n ≥ 2`. -/
theorem treeRoots_pred_subset_pool_union_outNbhd {n : ℕ} (hn : 2 ≤ n) :
    treeRoots (n - 1) ⊆ treeCertPool n ∪ merkleTreeDAG.outNbhdFinset (treeCertPool n) := by
  intro v hv
  obtain ⟨i, k, rfl, hk, hi_eq, _, _, _, _⟩ := treeRoots_mem_bounds hv
  set c := Nat.clog 2 n
  have hlo : 2 ^ (c - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < n)
  have hhi : n ≤ 2 ^ c := Nat.le_pow_clog (by decide) n
  have hmod := mem_natBits_iff.mp hk
  have hk_lt_c : k < c := by
    have hpos : 1 ≤ (n - 1) / 2 ^ k :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; simp at hmod
    have hle : 2 ^ k ≤ n - 1 := by
      simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hpos
    by_contra hge
    have : 2 ^ c ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsib : TreeVertex.inner i k = treeSib n k := by
    simp [treeSib, hmod, hi_eq]
  rw [Finset.mem_union]
  by_cases hkc : k = c - 1
  · left
    subst hkc
    have hdiv : (n - 1) / 2 ^ (c - 1) = 1 := by
      apply Nat.div_eq_of_lt_le
      · simp; omega
      · rw [show 2 * 2 ^ (c - 1) = 2 ^ c by
          conv_rhs => rw [show c = (c - 1) + 1 by omega, pow_succ']]
        omega
    rw [hi_eq, hdiv, one_mul]
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨c - 1, Finset.mem_range.mpr (by omega), treeAnc_one (c - 1)⟩)
  · by_cases hmem : TreeVertex.inner i k ∈ treeCertPool n
    · exact Or.inl hmem
    · right
      rw [merkleTreeDAG.mem_outNbhdFinset]
      refine ⟨hmem, treeAnc n (k + 1),
        Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
      change TreeVertex.inner i k ∈ treeOut (treeAnc n (k + 1))
      rw [treeOut_treeAnc_succ n k, hsib]
      simp

end Papers.arxiv_2308_13836
