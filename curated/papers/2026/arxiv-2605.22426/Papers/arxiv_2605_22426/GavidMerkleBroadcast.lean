module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22426.Gavid

/-!
# `GAVID` Complexity, Merkle-Authenticated `GAVID-H`, and Byzantine Reliable Broadcast

This module formalizes the complexity and `GAVID-H` Merkle-tree authentication analysis of
Section 8.4 together with the Section 8.5 communication-efficient Byzantine reliable broadcast
construction of Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, and Christian
Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_22426.gavidDisperseMsgCount`,
  `Papers.arxiv_2605_22426.gavidDisperseCommBits`,
  `Papers.arxiv_2605_22426.gavidDisperseCommBits_eq`,
  `Papers.arxiv_2605_22426.linearCode_length_eq_one_add_overhead_mul`,
  `Papers.arxiv_2605_22426.gavidStorageBits`,
  `Papers.arxiv_2605_22426.gavidRetrieveMsgCount`,
  `Papers.arxiv_2605_22426.gavidRetrieveCommBits`: message, communication, and storage
  complexity formulas for `GAVID` `Disperse` and `Retrieve`.
* `Papers.arxiv_2605_22426.merkleEval`, `Papers.arxiv_2605_22426.merkleProof`,
  `Papers.arxiv_2605_22426.merkleRecompute`, `Papers.arxiv_2605_22426.merkleRoot`,
  `Papers.arxiv_2605_22426.merkleFingerprint`, `Papers.arxiv_2605_22426.merkleVerify`,
  `Papers.arxiv_2605_22426.merkleVerify_self`, `Papers.arxiv_2605_22426.eq_of_merkleVerify`:
  binary Merkle tree authentication, completeness, and collision-binding under injective leaf/node
  hashes.
* `Papers.arxiv_2605_22426.GavidHProtocol`, `Papers.arxiv_2605_22426.GavidHExec`,
  `Papers.arxiv_2605_22426.exists_gavidHExec_honest`,
  `Papers.arxiv_2605_22426.exists_gavidHExec_byzantine`,
  `Papers.arxiv_2605_22426.gavidH_ready_unique_root`,
  `Papers.arxiv_2605_22426.gavidH_isGavidScheme`,
  `Papers.arxiv_2605_22426.linearGavidHProtocol`,
  `Papers.arxiv_2605_22426.linearGavidH_isGavidScheme`: operational model of Merkle-authenticated
  `GAVID-H` keyed by root digests `H_r` and sibling fingerprints `FP(i)`, honest and Byzantine
  execution witnesses, root uniqueness across honest `ready` messages without hash injectivity, and
  `IsGavidScheme` security.
* `Papers.arxiv_2605_22426.gavidHDisperseCommBits`,
  `Papers.arxiv_2605_22426.gavidHDisperseCommBits_eq`,
  `Papers.arxiv_2605_22426.gavidHStorageBits`,
  `Papers.arxiv_2605_22426.gavidHStorageBits_eq`,
  `Papers.arxiv_2605_22426.gavidHRetrieveCommBits`,
  `Papers.arxiv_2605_22426.gavidHRetrieveCommBits_eq`,
  `Papers.arxiv_2605_22426.gavidHDisperseCommBits_lt_gavid`,
  `Papers.arxiv_2605_22426.gavidHStorageBits_lt_gavid`,
  `Papers.arxiv_2605_22426.gavidHRetrieveCommBits_lt_gavid`: per-server `GAVID-H` complexity
  sums, closed-form identities, and strict savings over `GAVID` for `4 ≤ n`.
* `Papers.arxiv_2605_22426.IsByzantineReliableBroadcast`,
  `Papers.arxiv_2605_22426.gavidBroadcastOutput`,
  `Papers.arxiv_2605_22426.gavidBroadcast_isReliableBroadcast`: Byzantine reliable broadcast
  derived by decoding reliable `ready` sets in `GAVID` `Disperse`.

## Source correspondence

* Section 8.4, Complexity and `GAVID-H` (lines 2028–2065):
  `gavidDisperseMsgCount`, `gavidDisperseCommBits`, `gavidDisperseCommBits_eq`,
  `linearCode_length_eq_one_add_overhead_mul`, `gavidStorageBits`, `gavidStorageBits_eq`,
  `gavidRetrieveMsgCount`, `gavidRetrieveCommBits`, `gavidRetrieveCommBits_eq`, `merkleRoot`,
  `merkleFingerprint`, `merkleVerify`, `merkleVerify_self`, `eq_of_merkleVerify`,
  `GavidHProtocol`, `GavidHExec`, `exists_gavidHExec_honest`, `exists_gavidHExec_byzantine`,
  `gavidH_ready_unique_root`, `gavidH_isGavidScheme`, `linearGavidH_isGavidScheme`,
  `gavidHDisperseCommBits`, `gavidHDisperseCommBits_eq`, `gavidHStorageBits`,
  `gavidHStorageBits_eq`, `gavidHRetrieveCommBits`, `gavidHRetrieveCommBits_eq`,
  `gavidHDisperseCommBits_lt_gavid`, `gavidHStorageBits_lt_gavid`,
  `gavidHRetrieveCommBits_lt_gavid`.
* Section 8.5, Communication-efficient general Byzantine reliable broadcast (lines 2067–2094):
  `IsByzantineReliableBroadcast`, `gavidBroadcastOutput`, `gavidBroadcast_isReliableBroadcast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_22426

/-! ### Section 8.4: Complexity analysis and Merkle-authenticated `GAVID-H` -/

section ComplexityAndGavidH

/-- Message complexity of `GAVID` `Disperse`: `n + 2 * n^2`. -/
@[expose] def gavidDisperseMsgCount (n : ℕ) : ℕ := n + 2 * n * n

/-- Total communication bits of `GAVID` `Disperse` summed over all servers. -/
@[expose] noncomputable def gavidDisperseCommBits {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) : ℕ :=
  ∑ p : P, (Fintype.card P * (C.fragSize p * qBits) + Fintype.card P * Fintype.card P * hashBits)

/-- Closed-form algebraic identity for `GAVID` `Disperse` communication bits:
`n * m * qBits + n^3 * hashBits`. -/
theorem gavidDisperseCommBits_eq {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) :
    gavidDisperseCommBits C qBits hashBits =
      Fintype.card P * m * qBits +
        Fintype.card P * Fintype.card P * Fintype.card P * hashBits := by
  dsimp [gavidDisperseCommBits]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfrag : (∑ p : P, Fintype.card P * (C.fragSize p * qBits)) =
      Fintype.card P * m * qBits := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, C.sum_fragSize]; ring
  rw [hfrag]; ring

/-- Expansion-ratio identity for the code length: `(m : ℝ) = (1 + C.overhead) * k` for `0 < k`. -/
theorem linearCode_length_eq_one_add_overhead_mul {F P : Type*} [Field F] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (hk : 0 < k) :
    (m : ℝ) = (1 + C.overhead) * (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [add_comm, C.overhead_add_one hk, div_mul_cancel₀ _ hk0]

/-- Total storage complexity of `GAVID` across all servers. -/
@[expose] noncomputable def gavidStorageBits {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) : ℕ :=
  ∑ p : P, (C.fragSize p * qBits + Fintype.card P * hashBits)

/-- Closed-form storage complexity identity: `m * qBits + n^2 * hashBits`. -/
theorem gavidStorageBits_eq {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) :
    gavidStorageBits C qBits hashBits =
      m * qBits + Fintype.card P * Fintype.card P * hashBits := by
  dsimp [gavidStorageBits]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, C.sum_fragSize, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]; ring

/-- Message complexity of `GAVID` `Retrieve`: `2 * n`. -/
@[expose] def gavidRetrieveMsgCount (n : ℕ) : ℕ := 2 * n

/-- Total communication complexity of `GAVID` `Retrieve`. -/
@[expose] noncomputable def gavidRetrieveCommBits {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) : ℕ :=
  gavidStorageBits C qBits hashBits

/-- Closed-form communication complexity of `GAVID` `Retrieve`. -/
theorem gavidRetrieveCommBits_eq {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) :
    gavidRetrieveCommBits C qBits hashBits =
      m * qBits + Fintype.card P * Fintype.card P * hashBits :=
  gavidStorageBits_eq C qBits hashBits

/-- Left-child index bound `j < 2 ^ (l + 1)` for `j : Fin (2 ^ l)`. -/
theorem merkleLeftChild_lt {l : ℕ} (j : Fin (2 ^ l)) : j.1 < 2 ^ (l + 1) := by
  have := j.2; have := Nat.pow_succ l; omega

/-- Right-child index bound `2 ^ l + j < 2 ^ (l + 1)` for `j : Fin (2 ^ l)`. -/
theorem merkleRightChild_lt {l : ℕ} (j : Fin (2 ^ l)) : 2 ^ l + j.1 < 2 ^ (l + 1) := by
  have := j.2; have := Nat.pow_succ l; omega

/-- Shifted right-subtree index bound `x - 2 ^ l < 2 ^ l` when `¬ x < 2 ^ l`. -/
theorem merkleSubPow_lt {l : ℕ} (x : Fin (2 ^ (l + 1))) (hx : ¬ x.1 < 2 ^ l) :
    x.1 - 2 ^ l < 2 ^ l := by
  have := x.2; have := Nat.pow_succ l; omega

/-- Embedding bound `i < 2 ^ Nat.clog 2 n` embedding `Fin n` into the padded Merkle leaf range. -/
theorem fin_lt_pow_clog_two {n : ℕ} (i : Fin n) : i.1 < 2 ^ Nat.clog 2 n :=
  lt_of_lt_of_le i.2 (Nat.le_pow_clog (by decide) n)

/-- Complete binary Merkle tree evaluation of depth `l` on `leaves : Fin (2 ^ l) → Digest`. -/
@[expose] def merkleEval {Digest : Type*} (H_node : Digest × Digest → Digest) :
    ∀ l : ℕ, (Fin (2 ^ l) → Digest) → Digest
  | 0, leaves => leaves ⟨0, Nat.zero_lt_one⟩
  | l + 1, leaves =>
    let left : Fin (2 ^ l) → Digest := fun j ↦ leaves ⟨j.1, merkleLeftChild_lt j⟩
    let right : Fin (2 ^ l) → Digest := fun j ↦ leaves ⟨2 ^ l + j.1, merkleRightChild_lt j⟩
    H_node (merkleEval H_node l left, merkleEval H_node l right)

/-- Sibling-path authentication proof `[label(w₁), ..., label(w_l)]` for leaf `x : Fin (2 ^ l)`. -/
@[expose] def merkleProof {Digest : Type*} (H_node : Digest × Digest → Digest) :
    ∀ l : ℕ, (Fin (2 ^ l) → Digest) → Fin (2 ^ l) → (Fin l → Digest)
  | 0, _, _ => Fin.elim0
  | l + 1, leaves, x =>
    let left : Fin (2 ^ l) → Digest := fun j ↦ leaves ⟨j.1, merkleLeftChild_lt j⟩
    let right : Fin (2 ^ l) → Digest := fun j ↦ leaves ⟨2 ^ l + j.1, merkleRightChild_lt j⟩
    if hx : x.1 < 2 ^ l then
      Fin.cons (merkleEval H_node l right) (merkleProof H_node l left ⟨x.1, hx⟩)
    else
      Fin.cons (merkleEval H_node l left)
        (merkleProof H_node l right ⟨x.1 - 2 ^ l, merkleSubPow_lt x hx⟩)

/-- Recomputes the Merkle root from leaf digest `d`, leaf index `x`, and fingerprint `fp`. -/
@[expose] def merkleRecompute {Digest : Type*} (H_node : Digest × Digest → Digest) :
    ∀ l : ℕ, Fin (2 ^ l) → Digest → (Fin l → Digest) → Digest
  | 0, _, d, _ => d
  | l + 1, x, d, fp =>
    if hx : x.1 < 2 ^ l then
      H_node (merkleRecompute H_node l ⟨x.1, hx⟩ d (Fin.tail fp), fp 0)
    else
      H_node (fp 0,
        merkleRecompute H_node l ⟨x.1 - 2 ^ l, merkleSubPow_lt x hx⟩ d (Fin.tail fp))

/-- Completeness of `merkleRecompute`: recomputing from `leaves x` and `merkleProof` yields
`merkleEval`. -/
theorem merkleRecompute_proof {Digest : Type*} (H_node : Digest × Digest → Digest) :
    ∀ (l : ℕ) (leaves : Fin (2 ^ l) → Digest) (x : Fin (2 ^ l)),
      merkleRecompute H_node l x (leaves x) (merkleProof H_node l leaves x) =
        merkleEval H_node l leaves
  | 0, leaves, x => by
    obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp x.2); rfl
  | l + 1, leaves, x => by
    dsimp only [merkleProof, merkleRecompute, merkleEval]; split_ifs with hx
    · simp only [Fin.cons_zero, Fin.tail_cons]
      exact congrArg H_node (Prod.ext
        (merkleRecompute_proof H_node l (fun j ↦ leaves ⟨j.1, merkleLeftChild_lt j⟩) ⟨x.1, hx⟩) rfl)
    · simp only [Fin.cons_zero, Fin.tail_cons]
      have hr : leaves x = leaves ⟨2 ^ l + (x.1 - 2 ^ l),
          merkleRightChild_lt ⟨x.1 - 2 ^ l, merkleSubPow_lt x hx⟩⟩ :=
        congrArg leaves (Fin.ext (by dsimp only; omega))
      rw [hr]
      exact congrArg H_node (Prod.ext rfl
        (merkleRecompute_proof H_node l (fun j ↦ leaves ⟨2 ^ l + j.1, merkleRightChild_lt j⟩)
          ⟨x.1 - 2 ^ l, merkleSubPow_lt x hx⟩))

/-- Collision-binding of `merkleRecompute` when `H_node` is injective. -/
theorem eq_of_merkleRecompute {Digest : Type*} (H_node : Digest × Digest → Digest)
    (hNode : Function.Injective H_node) :
    ∀ (l : ℕ) (leaves : Fin (2 ^ l) → Digest) (x : Fin (2 ^ l)) (d : Digest) (fp : Fin l → Digest),
      merkleRecompute H_node l x d fp = merkleEval H_node l leaves → d = leaves x
  | 0, leaves, x, d, _, h => by
    obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp x.2); exact h
  | l + 1, leaves, x, d, fp, h => by
    dsimp only [merkleRecompute, merkleEval] at h; split_ifs at h with hx
    · exact eq_of_merkleRecompute H_node hNode l _ ⟨x.1, hx⟩ d (Fin.tail fp)
        (Prod.ext_iff.mp (hNode h)).1
    · refine (eq_of_merkleRecompute H_node hNode l _ ⟨x.1 - 2 ^ l, merkleSubPow_lt x hx⟩ d
        (Fin.tail fp) (Prod.ext_iff.mp (hNode h)).2).trans
        (congrArg leaves (Fin.ext (by dsimp only; omega)))

/-- Leaf digest vector of size `2 ^ Nat.clog 2 n` padded with `defaultDigest` for `x ≥ n`. -/
@[expose] def merklePaddedLeaves {n : ℕ} {Frag : Fin n → Type*} {Digest : Type*}
    (H_leaf : ∀ i : Fin n, Option (Frag i) → Digest) (defaultDigest : Digest)
    (g : ∀ i : Fin n, Option (Frag i)) : Fin (2 ^ Nat.clog 2 n) → Digest :=
  fun x ↦ if h : x.1 < n then H_leaf ⟨x.1, h⟩ (g ⟨x.1, h⟩) else defaultDigest

/-- Merkle root digest `H_r` of fragment vector `g` over `Fin n` servers. -/
@[expose] def merkleRoot {n : ℕ} {Frag : Fin n → Type*} {Digest : Type*}
    (H_leaf : ∀ i : Fin n, Option (Frag i) → Digest) (H_node : Digest × Digest → Digest)
    (defaultDigest : Digest) (g : ∀ i : Fin n, Option (Frag i)) : Digest :=
  merkleEval H_node (Nat.clog 2 n) (merklePaddedLeaves H_leaf defaultDigest g)

/-- Merkle authentication fingerprint of length `Nat.clog 2 n` for server `i : Fin n`. -/
@[expose] def merkleFingerprint {n : ℕ} {Frag : Fin n → Type*} {Digest : Type*}
    (H_leaf : ∀ i : Fin n, Option (Frag i) → Digest) (H_node : Digest × Digest → Digest)
    (defaultDigest : Digest) (g : ∀ i : Fin n, Option (Frag i)) (i : Fin n) :
    Fin (Nat.clog 2 n) → Digest :=
  merkleProof H_node (Nat.clog 2 n) (merklePaddedLeaves H_leaf defaultDigest g)
    ⟨i.1, fin_lt_pow_clog_two i⟩

/-- Merkle verification returning `true` iff recomputing from `d` and `fp` equals `root`. -/
@[expose] def merkleVerify {n : ℕ} {Digest : Type*} [DecidableEq Digest]
    (H_node : Digest × Digest → Digest) (i : Fin n) (d : Digest)
    (fp : Fin (Nat.clog 2 n) → Digest) (root : Digest) : Bool :=
  decide (merkleRecompute H_node (Nat.clog 2 n) ⟨i.1, fin_lt_pow_clog_two i⟩ d fp = root)

/-- Merkle completeness: verifying `H_leaf i (g i)` against `merkleFingerprint` and `merkleRoot`
always returns `true`. -/
theorem merkleVerify_self {n : ℕ} {Frag : Fin n → Type*} {Digest : Type*} [DecidableEq Digest]
    (H_leaf : ∀ i : Fin n, Option (Frag i) → Digest) (H_node : Digest × Digest → Digest)
    (defaultDigest : Digest) (g : ∀ i : Fin n, Option (Frag i)) (i : Fin n) :
    merkleVerify H_node i (H_leaf i (g i))
      (merkleFingerprint H_leaf H_node defaultDigest g i)
      (merkleRoot H_leaf H_node defaultDigest g) = true := by
  dsimp [merkleVerify, merkleFingerprint, merkleRoot]; rw [decide_eq_true_iff]
  have hleaf : H_leaf i (g i) =
      merklePaddedLeaves H_leaf defaultDigest g ⟨i.1, fin_lt_pow_clog_two i⟩ := by
    simp [merklePaddedLeaves, i.2]
  rw [hleaf]; exact merkleRecompute_proof H_node (Nat.clog 2 n) _ _

/-- Merkle collision-binding: if `H_leaf i` and `H_node` are injective, any fragment passing
`merkleVerify` against `merkleRoot ... g` equals `g i`. -/
theorem eq_of_merkleVerify {n : ℕ} {Frag : Fin n → Type*} {Digest : Type*} [DecidableEq Digest]
    (H_leaf : ∀ i : Fin n, Option (Frag i) → Digest) (H_node : Digest × Digest → Digest)
    (defaultDigest : Digest) (hLeaf : ∀ i : Fin n, Function.Injective (H_leaf i))
    (hNode : Function.Injective H_node) (g : ∀ i : Fin n, Option (Frag i))
    (i : Fin n) (g' : Option (Frag i)) (fp : Fin (Nat.clog 2 n) → Digest)
    (hv : merkleVerify H_node i (H_leaf i g') fp
      (merkleRoot H_leaf H_node defaultDigest g) = true) :
    g' = g i := by
  dsimp [merkleVerify, merkleRoot] at hv; rw [decide_eq_true_iff] at hv
  have hdig := eq_of_merkleRecompute H_node hNode (Nat.clog 2 n)
    (merklePaddedLeaves H_leaf defaultDigest g) ⟨i.1, fin_lt_pow_clog_two i⟩ (H_leaf i g') fp hv
  simp only [merklePaddedLeaves, i.2, ↓reduceDIte] at hdig; exact hLeaf i hdig

/-- Protocol instance of Merkle-authenticated `GAVID-H` over `Fin n` servers. -/
structure GavidHProtocol (n : ℕ) (File Digest : Type*) (Frag : Fin n → Type*) where
  /-- Byzantine quorum family `𝒬`. -/
  quorums : Set (Set (Fin n))
  /-- Fail-prone system `ℱ`. -/
  failProne : Set (Set (Fin n))
  /-- Underlying monotone erasure code `C`. -/
  code : MonotoneErasureCode (Fin n) File Frag
  /-- Leaf digest function `H_leaf i : Option (Frag i) → Digest`. -/
  leafHash : ∀ i : Fin n, Option (Frag i) → Digest
  /-- Binary Merkle node compression function `H_node : Digest × Digest → Digest`. -/
  nodeHash : Digest × Digest → Digest
  /-- Padding digest assigned to unused Merkle leaves `i ≥ n`. -/
  defaultDigest : Digest
  /-- Designated dealer server. -/
  dealer : Fin n
  /-- Input file held by the dealer. -/
  dealerInput : File

/-- Merkle root digest `H_r` associated with file `f` under `proto`. -/
@[expose] def GavidHProtocol.rootHash {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    (proto : GavidHProtocol n File Digest Frag) (f : File) : Digest :=
  merkleRoot proto.leafHash proto.nodeHash proto.defaultDigest (proto.code.encode f)

/-- Sibling authentication fingerprint `FP(i)` of length `Nat.clog 2 n` for server `i` and `f`. -/
@[expose] def GavidHProtocol.fingerprint {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    (proto : GavidHProtocol n File Digest Frag) (f : File) (i : Fin n) :
    Fin (Nat.clog 2 n) → Digest :=
  merkleFingerprint proto.leafHash proto.nodeHash proto.defaultDigest (proto.code.encode f) i

/-- Coordinate evaluation of `GavidHProtocol.fingerprint`. -/
@[simp] theorem GavidHProtocol.fingerprint_apply {n : ℕ} {File Digest : Type*}
    {Frag : Fin n → Type*} (proto : GavidHProtocol n File Digest Frag) (f : File) (i : Fin n)
    (j : Fin (Nat.clog 2 n)) :
    proto.fingerprint f i j =
      merkleFingerprint proto.leafHash proto.nodeHash proto.defaultDigest
        (proto.code.encode f) i j := rfl

/-- Verifying `proto.code.encode f i` with `proto.fingerprint f i` against `proto.rootHash f`
always succeeds. -/
theorem GavidHProtocol.merkleVerify_self {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] (proto : GavidHProtocol n File Digest Frag) (f : File) (i : Fin n) :
    merkleVerify proto.nodeHash i (proto.leafHash i (proto.code.encode f i))
      (proto.fingerprint f i) (proto.rootHash f) = true :=
  Papers.arxiv_2605_22426.merkleVerify_self proto.leafHash proto.nodeHash
    proto.defaultDigest (proto.code.encode f) i

/-- Under injective leaf and internal-node hashes, any fragment passing `merkleVerify` against
`proto.rootHash f` at server `i` equals `proto.code.encode f i`. -/
theorem GavidHProtocol.eq_of_merkleVerify {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] (proto : GavidHProtocol n File Digest Frag)
    (hLeaf : ∀ i : Fin n, Function.Injective (proto.leafHash i))
    (hNode : Function.Injective proto.nodeHash)
    (f : File) (i : Fin n) (g' : Option (Frag i)) (fp : Fin (Nat.clog 2 n) → Digest)
    (hv : merkleVerify proto.nodeHash i (proto.leafHash i g') fp (proto.rootHash f) = true) :
    g' = proto.code.encode f i :=
  Papers.arxiv_2605_22426.eq_of_merkleVerify proto.leafHash proto.nodeHash
    proto.defaultDigest hLeaf hNode (proto.code.encode f) i g' fp hv

/-- Causal trace of `GAVID-H` `Disperse` and `Retrieve` over authenticated fair channels, keyed by
Merkle root digests `H_r : Digest` with per-fragment sibling fingerprints verified via
`merkleVerify`. -/
structure GavidHExec {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] (proto : GavidHProtocol n File Digest Frag) where
  /-- Admissible set of corrupted servers controlled by the adversary. -/
  corrupted : Set (Fin n)
  /-- Admissibility of `corrupted` under `proto.failProne`. -/
  corrupted_admissible : IsAdmissibleFaultSet proto.failProne corrupted
  /-- Causal step index when honest server `p` broadcasts `(echo, H_r, fp, g_p)`. -/
  echoSentAt : (p : Fin n) → Digest → (Fin (Nat.clog 2 n) → Digest) → Option (Frag p) → Option ℕ
  /-- At most one `echo` is ever sent by an honest server. -/
  honest_echo_unique : ∀ p ∉ corrupted, ∀ H₁ fp₁ g₁ t₁ H₂ fp₂ g₂ t₂,
    echoSentAt p H₁ fp₁ g₁ = some t₁ → echoSentAt p H₂ fp₂ g₂ = some t₂ →
    H₁ = H₂ ∧ fp₁ = fp₂ ∧ g₁ = g₂
  /-- Fair delivery of an honest dealer's `send` triggers every honest server's `echo`. -/
  fair_dealer_send : proto.dealer ∉ corrupted → ∀ p ∉ corrupted,
    ∃ t, echoSentAt p (proto.rootHash proto.dealerInput)
      (proto.fingerprint proto.dealerInput p) (proto.code.encode proto.dealerInput p) = some t
  /-- Subset `E_i[H_r]` of accepted `echo` senders for root digest `H_r` at honest server `i`. -/
  echoAccepted : Fin n → Digest → Set (Fin n)
  /-- Fragment stored in `A_i[H_r]` for sender `s`. -/
  acceptedFrag : Fin n → Digest → (s : Fin n) → Option (Frag s)
  /-- Sibling fingerprint stored alongside `acceptedFrag` for sender `s` and root `H_r`. -/
  acceptedFp : Fin n → Digest → (s : Fin n) → Fin (Nat.clog 2 n) → Digest
  /-- Valid Merkle proof invariant for `echoAccepted`. -/
  echoAccepted_valid : ∀ p ∉ corrupted, ∀ H_r s, s ∈ echoAccepted p H_r →
    merkleVerify proto.nodeHash s (proto.leafHash s (acceptedFrag p H_r s))
      (acceptedFp p H_r s) H_r = true
  /-- Authenticated fair delivery of honest `echo` messages. -/
  echoAccepted_honest_iff : ∀ p ∉ corrupted, ∀ s ∉ corrupted, ∀ H_r,
    s ∈ echoAccepted p H_r ↔ ∃ fp g t, echoSentAt s H_r fp g = some t
  /-- Causal step at which honest server `p` broadcasts `(ready, H_r, fp, g_bar)`. -/
  readySentAt : (p : Fin n) → Digest → (Fin (Nat.clog 2 n) → Digest) → Option (Frag p) → Option ℕ
  /-- Every `(ready, H_r, fp, g)` sent by an honest server passes `merkleVerify`. -/
  honest_ready_valid : ∀ p ∉ corrupted, ∀ H_r fp g t,
    readySentAt p H_r fp g = some t →
    merkleVerify proto.nodeHash p (proto.leafHash p g) fp H_r = true
  /-- Subset `R_i[H_r]` of accepted `ready` senders for root digest `H_r` at honest server `i`. -/
  readyAccepted : Fin n → Digest → Set (Fin n)
  /-- Valid Merkle proof invariant for `readyAccepted`. -/
  readyAccepted_valid : ∀ p ∉ corrupted, ∀ H_r s, s ∈ readyAccepted p H_r →
    merkleVerify proto.nodeHash s (proto.leafHash s (acceptedFrag p H_r s))
      (acceptedFp p H_r s) H_r = true
  /-- Authenticated fair delivery of honest `ready` messages. -/
  readyAccepted_honest_iff : ∀ p ∉ corrupted, ∀ s ∉ corrupted, ∀ H_r,
    s ∈ readyAccepted p H_r ↔ ∃ fp g t, readySentAt s H_r fp g = some t
  /-- Causal trigger for sending `ready` with re-encoded file `fbar` matching `H_r`. -/
  readySent_trigger : ∀ p ∉ corrupted, ∀ H_r fp g t,
    readySentAt p H_r fp g = some t →
    ∃ fbar : File, proto.rootHash fbar = H_r ∧
      fp = proto.fingerprint fbar p ∧ g = proto.code.encode fbar p ∧
      ((∃ Q ∈ proto.quorums, Q ⊆ echoAccepted p H_r) ∨
        (∃ K ∈ kernelSystem proto.quorums,
          ∀ s ∈ K, s ∈ readyAccepted p H_r ∧
            (s ∉ corrupted → ∃ fp' g' t', t' < t ∧ readySentAt s H_r fp' g' = some t')))
  /-- Fair `ready` emission rule when a decoded file `fbar` hashes to Merkle root `H_r`. -/
  fair_ready_rule : ∀ p ∉ corrupted, ∀ H_r,
    ((∃ Q ∈ proto.quorums, Q ⊆ echoAccepted p H_r) ∨
      (∃ K ∈ kernelSystem proto.quorums, K ⊆ readyAccepted p H_r)) →
    (∃ fbar : File, proto.code.decode (fun l ↦
        if l ∈ echoAccepted p H_r ∪ readyAccepted p H_r
        then acceptedFrag p H_r l else none) = some fbar ∧ proto.rootHash fbar = H_r) →
    ∃ fp g t, readySentAt p H_r fp g = some t
  /-- Stored `(H_r, FP(p), g_p)` triple upon completing `GAVID-H` dispersal at server `p`. -/
  storedEntry : (p : Fin n) → Option (Digest × (Fin (Nat.clog 2 n) → Digest) × Option (Frag p))
  /-- Honest server `p` stores `(H_r, fp, gp)` after a reliable `ready` set and `ready` sent. -/
  storedEntry_spec : ∀ p ∉ corrupted, ∀ H_r fp gp,
    storedEntry p = some (H_r, fp, gp) →
    IsReliableSet proto.quorums proto.failProne (readyAccepted p H_r) ∧
      ∃ t, readySentAt p H_r fp gp = some t
  /-- Fair completion: a reliable set of `ready`s together with `ready` sent yields storage. -/
  fair_store : ∀ p ∉ corrupted, ∀ H_r fp g t,
    IsReliableSet proto.quorums proto.failProne (readyAccepted p H_r) →
    readySentAt p H_r fp g = some t → (storedEntry p).isSome
  /-- Fragments collected by honest retriever `q` during retrieval for root digest `H_r`. -/
  retrieveFrag : Fin n → Digest → (l : Fin n) → Option (Frag l)
  /-- Sibling fingerprints collected by honest retriever `q` for root digest `H_r`. -/
  retrieveFp : Fin n → Digest → (l : Fin n) → Fin (Nat.clog 2 n) → Digest
  /-- Servers from which honest retriever `q` accepted Merkle-verified fragments for `H_r`. -/
  retrieveSet : Fin n → Digest → Set (Fin n)
  /-- Merkle proof validity for fragments accepted during retrieval. -/
  retrieveSet_valid : ∀ q ∉ corrupted, ∀ H_r l, l ∈ retrieveSet q H_r →
    merkleVerify proto.nodeHash l (proto.leafHash l (retrieveFrag q H_r l))
      (retrieveFp q H_r l) H_r = true
  /-- Authenticated delivery during retrieval for honest senders. -/
  retrieveSet_honest_auth : ∀ q ∉ corrupted, ∀ l ∉ corrupted, ∀ H_r,
    l ∈ retrieveSet q H_r → storedEntry l = some (H_r, retrieveFp q H_r l, retrieveFrag q H_r l)
  /-- Root digest `H_r` selected by honest retriever `q` once a kernel is reached. -/
  retrieveChosen : Fin n → Option Digest
  /-- Fair retrieval trigger once an honest kernel stores `H_r`. -/
  retrieveChosen_spec : ∀ q ∉ corrupted,
    ((∃ H_r, ∃ K ∈ kernelSystem proto.quorums, K ⊆ Set.univ \ corrupted ∧
        ∀ l ∈ K, ∃ fpl gl, storedEntry l = some (H_r, fpl, gl)) →
      (retrieveChosen q).isSome) ∧
    (∀ H_r, retrieveChosen q = some H_r →
      ∃ K ∈ kernelSystem proto.quorums, K ⊆ retrieveSet q H_r)

/-- File reconstructed by server `q` during `GAVID-H` retrieval upon `retrieveChosen q`. -/
@[expose] noncomputable def GavidHExec.retrieveFile {n : ℕ} {File Digest : Type*}
    {Frag : Fin n → Type*} [DecidableEq Digest] {proto : GavidHProtocol n File Digest Frag}
    (ex : GavidHExec proto) (q : Fin n) : Option File :=
  match ex.retrieveChosen q with
  | none => none
  | some H_r => proto.code.decode (fun l ↦
      if l ∈ ex.retrieveSet q H_r then ex.retrieveFrag q H_r l else none)

/-- Dispersal outcome of server `p` in `ex`. -/
@[expose] def GavidHExec.disperseOutcome {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] {proto : GavidHProtocol n File Digest Frag}
    (ex : GavidHExec proto) (p : Fin n) : DisperseOutcome :=
  if (ex.storedEntry p).isSome then .stored else .pending

/-- Server `p` has dispersal outcome `.stored` in `ex` iff `(ex.storedEntry p).isSome`. -/
@[simp] theorem GavidHExec.disperseOutcome_eq_stored_iff {n : ℕ} {File Digest : Type*}
    {Frag : Fin n → Type*} [DecidableEq Digest] {proto : GavidHProtocol n File Digest Frag}
    (ex : GavidHExec proto) (p : Fin n) :
    ex.disperseOutcome p = .stored ↔ (ex.storedEntry p).isSome := by
  dsimp [GavidHExec.disperseOutcome]; split_ifs with h <;> simp [h]

/-- Projects a concrete `GavidHExec proto` execution to an abstract `DispersalRun (Fin n) File`. -/
@[expose] noncomputable def GavidHExec.toDispersalRun {n : ℕ} {File Digest : Type*}
    {Frag : Fin n → Type*} [DecidableEq Digest] {proto : GavidHProtocol n File Digest Frag}
    (ex : GavidHExec proto) : DispersalRun (Fin n) File where
  corrupted := ex.corrupted
  dealer := proto.dealer
  dealerInput := proto.dealerInput
  disperseOutcome := ex.disperseOutcome
  retrieveOutput := ex.retrieveFile

/-- Fair `GavidHExec` witness delivering all honest Merkle-authenticated messages in two causal
rounds and storing `(H_r, FP(p), g_p)` at every uncorrupted server. -/
theorem exists_gavidHExec_honest {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] (proto : GavidHProtocol n File Digest Frag)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    {B : Set (Fin n)} (hB : IsAdmissibleFaultSet proto.failProne B) :
    ∃ ex : GavidHExec proto, ex.corrupted = B ∧
      (∀ p ∉ B, ex.storedEntry p =
          some (proto.rootHash proto.dealerInput,
            proto.fingerprint proto.dealerInput p,
            proto.code.encode proto.dealerInput p) ∧
        ex.disperseOutcome p = .stored) := by
  classical
  let H₀ := proto.rootHash proto.dealerInput
  let fp₀ := proto.fingerprint proto.dealerInput
  let g₀ := proto.code.encode proto.dealerInput
  have hHonRel := isReliableSet_compl_of_subset hBQS hB
  rcases hBQS.exists_quorum_disjoint hB with ⟨Q₀, hQ₀, hdisj⟩
  have hQ₀sub : Q₀ ⊆ Set.univ \ B :=
    fun p hpQ ↦ ⟨trivial, fun hpB ↦ Set.disjoint_left.mp hdisj hpB hpQ⟩
  rcases exists_kernel_subset_of_mem_quorum hBQS hQ₀ with ⟨K₀, hK₀, hK₀Q⟩
  refine ⟨{
    corrupted := B
    corrupted_admissible := hB
    echoSentAt := fun p H_r fp g ↦
      if p ∉ B ∧ H_r = H₀ ∧ fp = fp₀ p ∧ g = g₀ p then some 0 else none
    honest_echo_unique := fun p _ H₁ fp₁ g₁ _ H₂ fp₂ g₂ _ h₁ h₂ ↦ by
      by_cases c₁ : p ∉ B ∧ H₁ = H₀ ∧ fp₁ = fp₀ p ∧ g₁ = g₀ p
      · by_cases c₂ : p ∉ B ∧ H₂ = H₀ ∧ fp₂ = fp₀ p ∧ g₂ = g₀ p
        · exact ⟨c₁.2.1.trans c₂.2.1.symm, c₁.2.2.1.trans c₂.2.2.1.symm,
            c₁.2.2.2.trans c₂.2.2.2.symm⟩
        · simp [c₂] at h₂
      · simp [c₁] at h₁
    fair_dealer_send := fun _ p hp ↦ ⟨0, by simp [hp, H₀, fp₀, g₀]⟩
    echoAccepted := fun _ H_r ↦ if H_r = H₀ then Set.univ \ B else ∅
    acceptedFrag := fun _ _ s ↦ g₀ s
    acceptedFp := fun _ _ s ↦ fp₀ s
    echoAccepted_valid := fun _ _ _ s hs ↦ by
      split_ifs at hs with hH
      · subst hH; exact proto.merkleVerify_self proto.dealerInput s
      · cases hs
    echoAccepted_honest_iff := fun _ _ s hs H_r ↦ by
      by_cases hH : H_r = H₀
      · subst hH; simp only [ite_true, Set.mem_sdiff, Set.mem_univ, true_and]
        exact ⟨fun hsb ↦ ⟨fp₀ s, g₀ s, 0, by simp [hsb]⟩, fun _ ↦ hs⟩
      · simp only [hH, ite_false, Set.mem_empty_iff_false, false_iff, not_exists]
        intro fp g t h; split_ifs at h with c; exact c.2.1
    readySentAt := fun p H_r fp g ↦
      if p ∉ B ∧ H_r = H₀ ∧ fp = fp₀ p ∧ g = g₀ p then some 1 else none
    honest_ready_valid := fun p _ _ _ _ _ h ↦ by
      split_ifs at h with c; rcases c with ⟨_, rfl, rfl, rfl⟩
      exact proto.merkleVerify_self proto.dealerInput p
    readyAccepted := fun _ H_r ↦ if H_r = H₀ then Set.univ \ B else ∅
    readyAccepted_valid := fun _ _ _ s hs ↦ by
      split_ifs at hs with hH
      · subst hH; exact proto.merkleVerify_self proto.dealerInput s
      · cases hs
    readyAccepted_honest_iff := fun _ _ s hs H_r ↦ by
      by_cases hH : H_r = H₀
      · subst hH; simp only [ite_true, Set.mem_sdiff, Set.mem_univ, true_and]
        exact ⟨fun hsb ↦ ⟨fp₀ s, g₀ s, 1, by simp [hsb]⟩, fun _ ↦ hs⟩
      · simp only [hH, ite_false, Set.mem_empty_iff_false, false_iff, not_exists]
        intro fp g t h; split_ifs at h with c; exact c.2.1
    readySent_trigger := fun p _ H_r fp g _ h ↦ by
      by_cases c : p ∉ B ∧ H_r = H₀ ∧ fp = fp₀ p ∧ g = g₀ p
      · rcases c with ⟨_, rfl, rfl, rfl⟩
        exact ⟨proto.dealerInput, rfl, rfl, rfl, Or.inl ⟨Q₀, hQ₀, by simpa using hQ₀sub⟩⟩
      · simp [c] at h
    fair_ready_rule := fun p hp H_r htrig _ ↦ by
      by_cases hH : H_r = H₀
      · subst hH; exact ⟨fp₀ p, g₀ p, 1, by simp [hp]⟩
      · exfalso; rcases htrig with ⟨Q, hQ, hQsub⟩ | ⟨K', hK', hK'sub⟩
        · exact (hBQS.nonempty_of_mem_quorum hQ).ne_empty
            (Set.eq_empty_of_subset (by simpa [hH] using hQsub) rfl)
        · have hK'0 : K' = ∅ := Set.eq_empty_of_subset (by simpa [hH] using hK'sub) rfl
          rcases hBQS.quorum_nonempty with ⟨Q', hQ'⟩
          rcases (hK'0 ▸ hK').prop Q' hQ' with ⟨x, hx, _⟩; exact hx
    storedEntry := fun p ↦ if p ∉ B then some (H₀, fp₀ p, g₀ p) else none
    storedEntry_spec := fun p hp _ _ _ h ↦ by
      simp only [hp, not_false_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by simpa using hHonRel, 1, by simp [hp]⟩
    fair_store := fun p hp _ _ _ _ _ _ ↦ by simp [hp]
    retrieveFrag := fun _ _ l ↦ g₀ l
    retrieveFp := fun _ _ l ↦ fp₀ l
    retrieveSet := fun _ H_r ↦ if H_r = H₀ then Set.univ \ B else ∅
    retrieveSet_valid := fun _ _ _ l hl ↦ by
      split_ifs at hl with hH
      · subst hH; exact proto.merkleVerify_self proto.dealerInput l
      · cases hl
    retrieveSet_honest_auth := fun _ _ _ _ _ hmem ↦ by
      split_ifs at hmem with hH
      · subst hH; simp [hmem.2]
      · cases hmem
    retrieveChosen := fun _ ↦ some H₀
    retrieveChosen_spec := fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ hH ↦ by
      rcases Option.some.inj hH with rfl
      exact ⟨K₀, hK₀, by simpa using hK₀Q.trans hQ₀sub⟩⟩
  }, rfl, fun p hp ↦ by simp [GavidHExec.disperseOutcome, hp, H₀, fp₀, g₀]⟩

/-- Fair `GavidHExec` witness for a corrupted dealer in which the dealer sends nothing and no
honest server stores any entry. -/
theorem exists_gavidHExec_byzantine {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] (proto : GavidHProtocol n File Digest Frag)
    {B : Set (Fin n)} (hB : IsAdmissibleFaultSet proto.failProne B) (hdealer : proto.dealer ∈ B)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne) :
    ∃ ex : GavidHExec proto, ex.corrupted = B ∧ ∀ p ∉ B, ex.storedEntry p = none := by
  have hQne : ∀ Q ∈ proto.quorums, Q.Nonempty := fun _ hQ ↦ hBQS.nonempty_of_mem_quorum hQ
  have hKne : ∀ K ∈ kernelSystem proto.quorums, K.Nonempty := fun K hK ↦ by
    rcases hBQS.quorum_nonempty with ⟨Q, hQ⟩; rcases hK.prop Q hQ with ⟨p, hpK, _⟩; exact ⟨p, hpK⟩
  refine ⟨{
    corrupted := B, corrupted_admissible := hB
    echoSentAt := fun _ _ _ _ ↦ none
    honest_echo_unique := fun _ _ _ _ _ _ _ _ _ _ h₁ _ ↦ by cases h₁
    fair_dealer_send := fun hnd _ _ ↦ absurd hdealer hnd
    echoAccepted := fun _ _ ↦ ∅, acceptedFrag := fun _ _ _ ↦ none
    acceptedFp := fun _ _ _ _ ↦ proto.defaultDigest
    echoAccepted_valid := fun _ _ _ _ hs ↦ by cases hs
    echoAccepted_honest_iff := fun _ _ _ _ _ ↦ by simp
    readySentAt := fun _ _ _ _ ↦ none
    honest_ready_valid := fun _ _ _ _ _ _ h ↦ by cases h
    readyAccepted := fun _ _ ↦ ∅
    readyAccepted_valid := fun _ _ _ _ hs ↦ by cases hs
    readyAccepted_honest_iff := fun _ _ _ _ _ ↦ by simp
    readySent_trigger := fun _ _ _ _ _ _ h ↦ by cases h
    fair_ready_rule := fun _ _ _ htrig _ ↦ by
      rcases htrig with ⟨Q, hQ, hQsub⟩ | ⟨K, hK, hKsub⟩
      · exact absurd (Set.eq_empty_of_subset hQsub rfl) (hQne Q hQ).ne_empty
      · exact absurd (Set.eq_empty_of_subset hKsub rfl) (hKne K hK).ne_empty
    storedEntry := fun _ ↦ none
    storedEntry_spec := fun _ _ _ _ _ h ↦ by cases h
    fair_store := fun _ _ _ _ _ _ _ h ↦ by cases h
    retrieveFrag := fun _ _ _ ↦ none, retrieveFp := fun _ _ _ _ ↦ proto.defaultDigest
    retrieveSet := fun _ _ ↦ ∅
    retrieveSet_valid := fun _ _ _ _ hl ↦ by cases hl
    retrieveSet_honest_auth := fun _ _ _ _ _ hmem ↦ by cases hmem
    retrieveChosen := fun _ ↦ none
    retrieveChosen_spec := fun _ _ ↦
      ⟨fun ⟨_, K, hK, _, hl⟩ ↦ (by
        rcases hKne K hK with ⟨p, hp⟩; rcases hl p hp with ⟨_, _, hst⟩; cases hst),
      fun _ h ↦ by cases h⟩
  }, rfl, fun _ _ ↦ rfl⟩

/-- Uniqueness of Merkle root digests (`H₁ = H₂`) across honest `ready` messages in `GAVID-H`,
proved without hash injectivity by strong induction on causal step indices. -/
theorem gavidH_ready_unique_root {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] {proto : GavidHProtocol n File Digest Frag}
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne) (ex : GavidHExec proto)
    {p₁ p₂ : Fin n} (hp₁ : p₁ ∉ ex.corrupted) (hp₂ : p₂ ∉ ex.corrupted)
    {H₁ H₂ : Digest} {fp₁ fp₂ : Fin (Nat.clog 2 n) → Digest}
    {g₁ : Option (Frag p₁)} {g₂ : Option (Frag p₂)} {t₁ t₂ : ℕ}
    (hr₁ : ex.readySentAt p₁ H₁ fp₁ g₁ = some t₁) (hr₂ : ex.readySentAt p₂ H₂ fp₂ g₂ = some t₂) :
    H₁ = H₂ := by
  suffices key : ∀ m : ℕ, ∀ (a b : Fin n), a ∉ ex.corrupted → b ∉ ex.corrupted →
      ∀ (Ha Hb : Digest) (fpa fpb : Fin (Nat.clog 2 n) → Digest)
        (ga : Option (Frag a)) (gb : Option (Frag b)) (ta tb : ℕ),
      ta + tb = m → ex.readySentAt a Ha fpa ga = some ta →
      ex.readySentAt b Hb fpb gb = some tb → Ha = Hb from
    key (t₁ + t₂) p₁ p₂ hp₁ hp₂ H₁ H₂ fp₁ fp₂ g₁ g₂ t₁ t₂ rfl hr₁ hr₂
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b ha hb Ha Hb fpa fpb ga gb ta tb hsum hra hrb
    rcases ex.readySent_trigger a ha Ha fpa ga ta hra with ⟨_, _, _, _, htrigA⟩
    rcases ex.readySent_trigger b hb Hb fpb gb tb hrb with ⟨_, _, _, _, htrigB⟩
    rcases htrigA with ⟨Qa, hQa, hQasub⟩ | ⟨Ka, hKa, hKasub⟩
    · rcases htrigB with ⟨Qb, hQb, hQbsub⟩ | ⟨Kb, hKb, hKbsub⟩
      · rcases hBQS.exists_honest_mem_inter ex.corrupted_admissible hQa hQb with
          ⟨r, ⟨hrQa, hrQb⟩, hrh⟩
        rcases (ex.echoAccepted_honest_iff a ha r hrh Ha).mp (hQasub hrQa) with ⟨fpa', ga', tA, htA⟩
        rcases (ex.echoAccepted_honest_iff b hb r hrh Hb).mp (hQbsub hrQb) with ⟨fpb', gb', tB, htB⟩
        exact (ex.honest_echo_unique r hrh Ha fpa' ga' tA Hb fpb' gb' tB htA htB).1
      · rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hKb with ⟨s, hsK, hsh⟩
        rcases (hKbsub s hsK).2 hsh with ⟨fpb', gb', tb', htb', hrb'⟩
        exact ih (ta + tb') (by omega) a s ha hsh Ha Hb fpa fpb' ga gb' ta tb' rfl hra hrb'
    · rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hKa with ⟨s, hsK, hsh⟩
      rcases (hKasub s hsK).2 hsh with ⟨fpa', ga', ta', hta', hra'⟩
      exact ih (ta' + tb) (by omega) s b hsh hb Ha Hb fpa' fpb ga' gb ta' tb rfl hra' hrb

private theorem decode_of_agree_kernel_set {P File : Type*} {Frag : P → Type*}
    {𝒬 : Set (Set P)} {C : MonotoneErasureCode P File Frag}
    (hcomp : C.IsComplete (kernelSystem 𝒬)) (hmono : C.IsMonotoneDecoding)
    (fbar : File) (S : Set P) (u : ∀ p : P, Option (Frag p))
    (hKS : ∃ K ∈ kernelSystem 𝒬, K ⊆ S)
    (hu_mem : ∀ l ∈ S, u l = C.encode fbar l) (hu_not : ∀ l ∉ S, u l = none) :
    C.decode u = some fbar := by
  classical
  rcases hKS with ⟨K, hK, hKsub⟩
  have hu_eq : u = restrictFragments (C.encode fbar) S := funext fun l ↦ by
    by_cases hl : l ∈ S
    · rw [hu_mem l hl, restrictFragments_of_mem _ hl]
    · rw [hu_not l hl, restrictFragments_of_not_mem _ hl]
  rw [hu_eq]; exact hmono (hcomp K hK) hKsub fbar

/-- Security of Merkle-authenticated `GAVID-H`: given a Byzantine quorum system `(𝒬, ℱ)` on
`Fin n`, a monotone erasure code complete for `kernelSystem 𝒬` with monotone decoding, and
injective leaf and internal-node hash functions, `GAVID-H` satisfies `IsGavidScheme`. -/
theorem gavidH_isGavidScheme {n : ℕ} {File Digest : Type*} {Frag : Fin n → Type*}
    [DecidableEq Digest] (proto : GavidHProtocol n File Digest Frag)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    (hcomp : proto.code.IsComplete (kernelSystem proto.quorums))
    (hmono : proto.code.IsMonotoneDecoding)
    (hLeaf : ∀ i : Fin n, Function.Injective (proto.leafHash i))
    (hNode : Function.Injective proto.nodeHash) :
    IsGavidScheme proto.quorums proto.failProne
      (fun r ↦ ∃ ex : GavidHExec proto, ex.toDispersalRun = r) := by
  classical
  rintro r ⟨ex, rfl⟩ _
  have hStored_ready : ∀ p ∉ ex.corrupted, ex.disperseOutcome p = .stored →
      ∃ H_r fp gp t, ex.storedEntry p = some (H_r, fp, gp) ∧
        IsReliableSet proto.quorums proto.failProne (ex.readyAccepted p H_r) ∧
        ex.readySentAt p H_r fp gp = some t := by
    intro p hp hst
    obtain ⟨⟨H_r, fp, gp⟩, hentry⟩ := Option.isSome_iff_exists.mp
      ((GavidHExec.disperseOutcome_eq_stored_iff ex p).mp hst)
    obtain ⟨hrel, t, hready⟩ := ex.storedEntry_spec p hp H_r fp gp hentry
    exact ⟨H_r, fp, gp, t, hentry, hrel, hready⟩
  have hAll_ready_store : ∀ (H_r : Digest),
      (∀ q ∉ ex.corrupted, ∃ fpq gq tq, ex.readySentAt q H_r fpq gq = some tq) →
      ∀ q ∉ ex.corrupted, ex.disperseOutcome q = .stored := by
    intro H_r hready q hq
    obtain ⟨fpq, gq, tq, hqt⟩ := hready q hq
    have hHonSub : Set.univ \ ex.corrupted ⊆ ex.readyAccepted q H_r :=
      fun s hs ↦ (ex.readyAccepted_honest_iff q hq s hs.2 H_r).mpr (hready s hs.2)
    have hRelQ := (isReliableSet_compl_of_subset hBQS ex.corrupted_admissible).mono hHonSub
    exact (ex.disperseOutcome_eq_stored_iff q).mpr (ex.fair_store q hq H_r fpq gq tq hRelQ hqt)
  have hReady_from_trigger : ∀ (f₀ : File) (q : Fin n), q ∉ ex.corrupted →
      ((∃ Q ∈ proto.quorums, Q ⊆ ex.echoAccepted q (proto.rootHash f₀)) ∨
        (∃ K ∈ kernelSystem proto.quorums, K ⊆ ex.readyAccepted q (proto.rootHash f₀))) →
      ∃ fpq gq tq, ex.readySentAt q (proto.rootHash f₀) fpq gq = some tq := by
    intro f₀ q hq htrig
    refine ex.fair_ready_rule q hq (proto.rootHash f₀) htrig ⟨f₀, ?_, rfl⟩
    have hKsub : ∃ K ∈ kernelSystem proto.quorums,
        K ⊆ ex.echoAccepted q (proto.rootHash f₀) ∪ ex.readyAccepted q (proto.rootHash f₀) := by
      rcases htrig with ⟨Q, hQ, hQsub⟩ | ⟨K, hK, hKsub⟩
      · rcases exists_kernel_subset_of_mem_quorum hBQS hQ with ⟨K, hK, hKQ⟩
        exact ⟨K, hK, hKQ.trans (hQsub.trans Set.subset_union_left)⟩
      · exact ⟨K, hK, hKsub.trans Set.subset_union_right⟩
    refine decode_of_agree_kernel_set hcomp hmono f₀ _ _ hKsub (fun l hl ↦ ?_)
      (fun l hl ↦ by simp [hl])
    simp only [hl, ↓reduceIte]; rcases hl with hl | hl
    · exact proto.eq_of_merkleVerify hLeaf hNode f₀ l _ _ (ex.echoAccepted_valid q hq _ l hl)
    · exact proto.eq_of_merkleVerify hLeaf hNode f₀ l _ _ (ex.readyAccepted_valid q hq _ l hl)
  have hDealer_allReady : proto.dealer ∉ ex.corrupted → ∀ q ∉ ex.corrupted,
      ∃ fpq gq tq, ex.readySentAt q (proto.rootHash proto.dealerInput) fpq gq = some tq := by
    intro hdealer q hq
    apply hReady_from_trigger proto.dealerInput q hq; left
    rcases hBQS.exists_quorum_disjoint ex.corrupted_admissible with ⟨Q, hQ, hdisj⟩
    refine ⟨Q, hQ, fun s hsQ ↦ ?_⟩
    have hsh : s ∉ ex.corrupted := fun hsc ↦ Set.disjoint_left.mp hdisj hsc hsQ
    rcases ex.fair_dealer_send hdealer s hsh with ⟨t, ht⟩
    exact (ex.echoAccepted_honest_iff q hq s hsh _).mpr ⟨_, _, t, ht⟩
  have hRetrieve_decode : ∀ (q : Fin n), q ∉ ex.corrupted → ∀ H_ch,
      ex.retrieveChosen q = some H_ch →
      ∃ s' ∉ ex.corrupted, ∃ fps' gs' ts' f_ch,
        ex.readySentAt s' H_ch fps' gs' = some ts' ∧ proto.rootHash f_ch = H_ch ∧
        ∀ f, proto.rootHash f = H_ch → ex.retrieveFile q = some f := by
    intro q hq H_ch hCh
    obtain ⟨K', hK', hK'sub⟩ := (ex.retrieveChosen_spec q hq).2 H_ch hCh
    rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hK' with ⟨s', hs'K', hs'h⟩
    have hsts' := ex.retrieveSet_honest_auth q hq s' hs'h H_ch (hK'sub hs'K')
    obtain ⟨_, ts', hreadys'⟩ := ex.storedEntry_spec s' hs'h H_ch _ _ hsts'
    obtain ⟨f_ch, hf_chH, _, _, _⟩ := ex.readySent_trigger s' hs'h H_ch _ _ ts' hreadys'
    refine ⟨s', hs'h, _, _, ts', f_ch, hreadys', hf_chH, fun f hfH ↦ ?_⟩
    dsimp [GavidHExec.retrieveFile]; rw [hCh]
    exact decode_of_agree_kernel_set hcomp hmono f (ex.retrieveSet q H_ch) _ ⟨K', hK', hK'sub⟩
      (fun l hl ↦ by
        simp only [hl, ↓reduceIte]
        exact proto.eq_of_merkleVerify hLeaf hNode f l _ _
          (by rw [hfH]; exact ex.retrieveSet_valid q hq H_ch l hl))
      (fun l hl ↦ by simp [hl])
  refine ⟨fun hdealer ↦ hAll_ready_store _ (hDealer_allReady hdealer), ?_, ?_, ?_⟩
  · rintro ⟨p, hp, hst⟩
    obtain ⟨H_r, fpp, gp, tp, _, hRel, hready_p⟩ := hStored_ready p hp hst
    obtain ⟨f₀, rfl, _, _, _⟩ := ex.readySent_trigger p hp H_r fpp gp tp hready_p
    obtain ⟨K, hK, hKsub⟩ := hRel.exists_kernel_subset_diff ex.corrupted_admissible
    refine hAll_ready_store (proto.rootHash f₀) fun q hq ↦
      hReady_from_trigger f₀ q hq (Or.inr ⟨K, hK, fun s hsK ↦ ?_⟩)
    have hsh : s ∉ ex.corrupted := (hKsub hsK).2
    exact (ex.readyAccepted_honest_iff q hq s hsh _).mpr
      ((ex.readyAccepted_honest_iff p hp s hsh _).mp (hKsub hsK).1)
  · rintro ⟨K, hK, hKsub, hKstored⟩ q hq
    rcases hBQS.quorum_nonempty with ⟨Q₀, hQ₀⟩
    rcases hK.prop Q₀ hQ₀ with ⟨p₀, hp₀K, _⟩
    have hp₀h : p₀ ∉ ex.corrupted := (hKsub hp₀K).2
    obtain ⟨H₀, fp₀, gp₀, t₀, _, _, hready₀⟩ := hStored_ready p₀ hp₀h (hKstored p₀ hp₀K)
    have hK_stored_H₀ : ∀ l ∈ K, ∃ fpl gl, ex.storedEntry l = some (H₀, fpl, gl) := fun l hlK ↦ by
      have hlh : l ∉ ex.corrupted := (hKsub hlK).2
      obtain ⟨Hl, fpl, gpl, tl, hstl, _, hreadyl⟩ := hStored_ready l hlh (hKstored l hlK)
      exact ⟨fpl, gpl, gavidH_ready_unique_root hBQS ex hlh hp₀h hreadyl hready₀ ▸ hstl⟩
    obtain ⟨H_ch, hCh⟩ := Option.isSome_iff_exists.mp
      ((ex.retrieveChosen_spec q hq).1 ⟨H₀, K, hK, hKsub, hK_stored_H₀⟩)
    obtain ⟨_, _, _, _, _, f_ch, _, hf_chH, hdec⟩ := hRetrieve_decode q hq H_ch hCh
    simp [GavidHExec.toDispersalRun, hdec f_ch hf_chH]
  · rintro ⟨K, hK, hKsub, hKstored⟩
    rcases hBQS.quorum_nonempty with ⟨Q₀, hQ₀⟩
    rcases hK.prop Q₀ hQ₀ with ⟨p₀, hp₀K, _⟩
    have hp₀h : p₀ ∉ ex.corrupted := (hKsub hp₀K).2
    obtain ⟨H₀, fp₀, gp₀, t₀, _, _, hready₀⟩ := hStored_ready p₀ hp₀h (hKstored p₀ hp₀K)
    obtain ⟨f₀, hf₀H, _, _, _⟩ := ex.readySent_trigger p₀ hp₀h H₀ fp₀ gp₀ t₀ hready₀
    refine ⟨f₀, fun hdealer ↦ ?_, fun q hq f' hret ↦ ?_⟩
    · rcases hDealer_allReady hdealer p₀ hp₀h with ⟨fpd, gd, td, hready_d⟩
      have hH_eq := hf₀H.trans (gavidH_ready_unique_root hBQS ex hp₀h hp₀h hready₀ hready_d)
      have hK_agree : restrictFragments (proto.code.encode f₀) K =
          restrictFragments (proto.code.encode proto.dealerInput) K := funext fun l ↦ by
        by_cases hl : l ∈ K
        · rw [restrictFragments_of_mem _ hl, restrictFragments_of_mem _ hl]
          exact proto.eq_of_merkleVerify hLeaf hNode proto.dealerInput l _ _
            (by rw [← hH_eq]; exact proto.merkleVerify_self f₀ l)
        · rw [restrictFragments_of_not_mem _ hl, restrictFragments_of_not_mem _ hl]
      have hdec₀ : proto.code.decode (restrictFragments (proto.code.encode f₀) K) = some f₀ :=
        hcomp K hK f₀
      have hdec_in :
          proto.code.decode (restrictFragments (proto.code.encode proto.dealerInput) K) =
          some proto.dealerInput := hcomp K hK proto.dealerInput
      rw [hK_agree, hdec_in] at hdec₀
      exact (Option.some.inj hdec₀).symm
    · change ex.retrieveFile q = some f' at hret
      cases hCh : ex.retrieveChosen q with
      | none => simp [GavidHExec.retrieveFile, hCh] at hret
      | some H_ch =>
        obtain ⟨s', hs'h, _, _, _, _, hreadys', _, hdec⟩ := hRetrieve_decode q hq H_ch hCh
        have hf₀_eq := hf₀H.trans (gavidH_ready_unique_root hBQS ex hp₀h hs'h hready₀ hreadys')
        exact Option.some.inj ((hdec f₀ hf₀_eq).symm.trans hret)

/-- Specialization of `GavidHProtocol` to an `[m, k]`-linear monotone erasure code `C`. -/
@[expose] noncomputable def linearGavidHProtocol {F Digest : Type*} [Field F] {n k m : ℕ}
    (𝒬 ℱ : Set (Set (Fin n))) (C : LinearMonotoneErasureCode F (Fin n) k m)
    (H_leaf : ∀ i : Fin n, Option (C.NodeCols i → F) → Digest)
    (H_node : Digest × Digest → Digest) (defaultDigest : Digest)
    (dealer : Fin n) (dealerInput : Fin k → F) :
    GavidHProtocol n (Fin k → F) Digest (fun i ↦ C.NodeCols i → F) where
  quorums := 𝒬
  failProne := ℱ
  code := C.toMonotoneErasureCode
  leafHash := H_leaf
  nodeHash := H_node
  defaultDigest := defaultDigest
  dealer := dealer
  dealerInput := dealerInput

/-- Linear monotone erasure code instantiation of `GAVID-H` security under
`C.IsComplete (kernelSystem 𝒬)` and injective leaf and internal-node hashes. -/
theorem linearGavidH_isGavidScheme {F Digest : Type*} [Field F] [DecidableEq Digest]
    {n k m : ℕ} (𝒬 ℱ : Set (Set (Fin n))) (C : LinearMonotoneErasureCode F (Fin n) k m)
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) (hcomp : C.IsComplete (kernelSystem 𝒬))
    (H_leaf : ∀ i : Fin n, Option (C.NodeCols i → F) → Digest)
    (H_node : Digest × Digest → Digest) (defaultDigest : Digest)
    (hLeaf : ∀ i : Fin n, Function.Injective (H_leaf i)) (hNode : Function.Injective H_node)
    (dealer : Fin n) (dealerInput : Fin k → F) :
    IsGavidScheme 𝒬 ℱ
      (fun r ↦ ∃ ex : GavidHExec
          (linearGavidHProtocol 𝒬 ℱ C H_leaf H_node defaultDigest dealer dealerInput),
        ex.toDispersalRun = r) :=
  gavidH_isGavidScheme
    (linearGavidHProtocol 𝒬 ℱ C H_leaf H_node defaultDigest dealer dealerInput)
    hBQS hcomp C.isMonotoneDecoding hLeaf hNode

/-- Total communication bits of `GAVID-H` `Disperse` summed over all servers. -/
@[expose] noncomputable def gavidHDisperseCommBits {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) : ℕ :=
  ∑ p : P, (Fintype.card P * (C.fragSize p * qBits) +
    Fintype.card P * (Nat.clog 2 (Fintype.card P) + 1) * hashBits)

/-- Closed-form algebraic identity for `GAVID-H` `Disperse` communication bits:
`n * m * qBits + n^2 * (Nat.clog 2 n + 1) * hashBits`. -/
theorem gavidHDisperseCommBits_eq {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) :
    gavidHDisperseCommBits C qBits hashBits =
      Fintype.card P * m * qBits +
        Fintype.card P * Fintype.card P * (Nat.clog 2 (Fintype.card P) + 1) * hashBits := by
  dsimp [gavidHDisperseCommBits]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfrag : (∑ p : P, Fintype.card P * (C.fragSize p * qBits)) =
      Fintype.card P * m * qBits := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, C.sum_fragSize]; ring
  rw [hfrag]; ring

/-- Total storage bits of `GAVID-H` summed over all servers. -/
@[expose] noncomputable def gavidHStorageBits {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) : ℕ :=
  ∑ p : P, (C.fragSize p * qBits + (Nat.clog 2 (Fintype.card P) + 1) * hashBits)

/-- Closed-form storage complexity identity for `GAVID-H`:
`m * qBits + n * (Nat.clog 2 n + 1) * hashBits`. -/
theorem gavidHStorageBits_eq {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) :
    gavidHStorageBits C qBits hashBits =
      m * qBits + Fintype.card P * (Nat.clog 2 (Fintype.card P) + 1) * hashBits := by
  dsimp [gavidHStorageBits]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, C.sum_fragSize, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]; ring

/-- Total communication bits of `GAVID-H` `Retrieve`. -/
@[expose] noncomputable def gavidHRetrieveCommBits {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) : ℕ :=
  gavidHStorageBits C qBits hashBits

/-- Closed-form communication complexity identity for `GAVID-H` `Retrieve`:
`m * qBits + n * (Nat.clog 2 n + 1) * hashBits`. -/
theorem gavidHRetrieveCommBits_eq {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) (qBits hashBits : ℕ) :
    gavidHRetrieveCommBits C qBits hashBits =
      m * qBits + Fintype.card P * (Nat.clog 2 (Fintype.card P) + 1) * hashBits :=
  gavidHStorageBits_eq C qBits hashBits

/-- Arithmetic bound `Nat.clog 2 n + 1 < n` for all `4 ≤ n`. -/
theorem clog_two_add_one_lt_self {n : ℕ} (hn : 4 ≤ n) : Nat.clog 2 n + 1 < n := by
  have hpow : ∀ t : ℕ, 2 ≤ t → t + 2 ≤ 2 ^ t := by
    intro t ht; induction t with
    | zero => omega
    | succ t ih =>
      rcases le_or_gt 2 t with h2 | h2
      · have := ih h2; rw [Nat.pow_succ]; omega
      · obtain rfl : t = 1 := by omega
        decide
  have hclog : Nat.clog 2 n ≤ n - 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by have := hpow (n - 2) (by omega); omega)
  omega

/-- Strict communication reduction of `GAVID-H` `Disperse` over `GAVID` `Disperse` when
`4 ≤ Fintype.card P` and `0 < hashBits`. -/
theorem gavidHDisperseCommBits_lt_gavid {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) {qBits hashBits : ℕ}
    (hn : 4 ≤ Fintype.card P) (hh : 0 < hashBits) :
    gavidHDisperseCommBits C qBits hashBits < gavidDisperseCommBits C qBits hashBits := by
  rw [gavidDisperseCommBits_eq, gavidHDisperseCommBits_eq]
  have hclog := clog_two_add_one_lt_self hn
  have hnn : 0 < Fintype.card P * Fintype.card P := Nat.mul_pos (by omega) (by omega)
  have hmul : Fintype.card P * Fintype.card P * (Nat.clog 2 (Fintype.card P) + 1) * hashBits <
      Fintype.card P * Fintype.card P * Fintype.card P * hashBits := by
    rw [Nat.mul_assoc (Fintype.card P * Fintype.card P),
      Nat.mul_assoc (Fintype.card P * Fintype.card P)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hclog hh) hnn
  omega

/-- Strict storage reduction of `GAVID-H` over `GAVID` when `4 ≤ Fintype.card P` and
`0 < hashBits`. -/
theorem gavidHStorageBits_lt_gavid {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) {qBits hashBits : ℕ}
    (hn : 4 ≤ Fintype.card P) (hh : 0 < hashBits) :
    gavidHStorageBits C qBits hashBits < gavidStorageBits C qBits hashBits := by
  rw [gavidStorageBits_eq, gavidHStorageBits_eq]
  have hclog := clog_two_add_one_lt_self hn
  have hmul : Fintype.card P * (Nat.clog 2 (Fintype.card P) + 1) * hashBits <
      Fintype.card P * Fintype.card P * hashBits := by
    rw [Nat.mul_assoc (Fintype.card P), Nat.mul_assoc (Fintype.card P)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hclog hh) (by omega)
  omega

/-- Strict `Retrieve` communication reduction of `GAVID-H` over `GAVID` when `4 ≤ Fintype.card P`
and `0 < hashBits`. -/
theorem gavidHRetrieveCommBits_lt_gavid {F P : Type*} [Field F] [Fintype P] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) {qBits hashBits : ℕ}
    (hn : 4 ≤ Fintype.card P) (hh : 0 < hashBits) :
    gavidHRetrieveCommBits C qBits hashBits < gavidRetrieveCommBits C qBits hashBits := by
  rw [gavidRetrieveCommBits_eq, gavidHRetrieveCommBits_eq]
  have hclog := clog_two_add_one_lt_self hn
  have hmul : Fintype.card P * (Nat.clog 2 (Fintype.card P) + 1) * hashBits <
      Fintype.card P * Fintype.card P * hashBits := by
    rw [Nat.mul_assoc (Fintype.card P), Nat.mul_assoc (Fintype.card P)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hclog hh) (by omega)
  omega

end ComplexityAndGavidH

/-! ### Section 8.5: Communication-efficient Byzantine reliable broadcast -/

/-- Specification of Byzantine reliable broadcast (Validity, Totality, and Consistency) over server
set `P` and fail-prone system `ℱ`. -/
@[expose] def IsByzantineReliableBroadcast {P File : Type*} (ℱ : Set (Set P))
    (corrupted : Set P) (dealer : P) (dealerInput : File) (deliver : P → Option File) : Prop :=
  IsAdmissibleFaultSet ℱ corrupted →
    (dealer ∉ corrupted → ∀ p ∉ corrupted, deliver p = some dealerInput) ∧
    ((∃ p ∉ corrupted, (deliver p).isSome) → ∀ q ∉ corrupted, (deliver q).isSome) ∧
    (∀ p ∉ corrupted, ∀ q ∉ corrupted, ∀ f₁ f₂,
      deliver p = some f₁ → deliver q = some f₂ → f₁ = f₂)

/-- Output delivered by server `p` in the reliable broadcast derived from `GAVID` `Disperse`: upon
receiving valid `ready` fragments from reliable set `ex.readyAccepted p D`, server `p` decodes and
delivers the resulting message. -/
@[expose] noncomputable def gavidBroadcastOutput {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} (ex : GavidExec proto) (p : P) : Option File :=
  match ex.storedPair p with
  | none => none
  | some (D, _) =>
    proto.code.decode (fun l ↦
      if l ∈ ex.readyAccepted p D then ex.acceptedFrag p D l else none)

/-- Reliable broadcast correctness: under `IsByzantineQuorumSystem`, a monotone erasure code
complete for `kernelSystem 𝒬` with monotone decoding, and `TraceCollisionFree ex`,
`gavidBroadcastOutput ex` implements Byzantine reliable broadcast. -/
theorem gavidBroadcast_isReliableBroadcast {P File Digest : Type*} {Frag : P → Type*} [Finite P]
    (proto : GavidProtocol P File Digest Frag)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    (hcomp : proto.code.IsComplete (kernelSystem proto.quorums))
    (hmono : proto.code.IsMonotoneDecoding)
    (ex : GavidExec proto) (hCF : TraceCollisionFree ex) :
    IsByzantineReliableBroadcast proto.failProne ex.corrupted proto.dealer proto.dealerInput
      (gavidBroadcastOutput ex) := by
  intro _
  have hMain := gavid_isGavidScheme_on_trace proto hBQS hcomp hmono ex hCF
  have hDecode_stored : ∀ p ∉ ex.corrupted, ∀ D gp, ex.storedPair p = some (D, gp) →
      ∃ fbar : File, proto.verifyVec fbar = D ∧ gavidBroadcastOutput ex p = some fbar ∧
        ∃ g t, ex.readySentAt p D g = some t := by
    intro p hp D gp hpair
    obtain ⟨hRel, g, t, hready, _⟩ := ex.storedPair_spec p hp D gp hpair
    obtain ⟨fbar, hfbarD, _, _⟩ := ex.readySent_trigger p hp D g t hready
    obtain ⟨K, hK, hKsub⟩ := hRel.exists_kernel_subset_diff ex.corrupted_admissible
    refine ⟨fbar, hfbarD, ?_, g, t, hready⟩
    dsimp [gavidBroadcastOutput]; rw [hpair]; dsimp only
    exact decode_of_agree_kernel_set hcomp hmono fbar (ex.readyAccepted p D) _
      ⟨K, hK, hKsub.trans Set.sdiff_subset⟩
      (fun l hl ↦ by
        simp only [hl, ↓reduceIte]
        exact hCF.eq_of_readyAccepted hp hl
          ((ex.readyAccepted_valid p hp D l hl).trans (congrFun hfbarD.symm l)))
      (fun l hl ↦ by simp [hl])
  have hKernel_agree : ∀ (f₁ f₂ : File), proto.verifyVec f₁ = proto.verifyVec f₂ → f₁ = f₂ := by
    intro f₁ f₂ hD
    rcases (isNontrivialAccessStructure_kernelSystem hBQS).nonempty with ⟨K, hK⟩
    have hEq : restrictFragments (proto.code.encode f₁) K =
        restrictFragments (proto.code.encode f₂) K := funext fun l ↦ by
      by_cases hl : l ∈ K
      · rw [restrictFragments_of_mem _ hl, restrictFragments_of_mem _ hl]
        exact hCF.eq_of_encode l (congrFun hD l)
      · rw [restrictFragments_of_not_mem _ hl, restrictFragments_of_not_mem _ hl]
    have h1 : proto.code.decode (restrictFragments (proto.code.encode f₁) K) = some f₁ :=
      hcomp K hK f₁
    have h2 : proto.code.decode (restrictFragments (proto.code.encode f₂) K) = some f₂ :=
      hcomp K hK f₂
    rw [hEq, h2] at h1
    exact (Option.some.inj h1).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hdealer p hp
    obtain ⟨⟨D, gp⟩, hpair⟩ := Option.isSome_iff_exists.mp
      ((ex.disperseOutcome_eq_stored_iff p).mp (hMain.1 hdealer p hp))
    obtain ⟨fbar, hfbarD, hdel, g, t, hready⟩ := hDecode_stored p hp D gp hpair
    have hD_dealer : D = proto.verifyVec proto.dealerInput := by
      rcases hBQS.exists_quorum_disjoint ex.corrupted_admissible with ⟨Q, hQ, hdisj⟩
      rcases exists_kernel_subset_of_mem_quorum hBQS hQ with ⟨K, hK, hKQ⟩
      have hQacc : Q ⊆ ex.echoAccepted p (proto.verifyVec proto.dealerInput) := fun s hsQ ↦ by
        have hsh : s ∉ ex.corrupted := fun hsc ↦ Set.disjoint_left.mp hdisj hsc hsQ
        rcases ex.fair_dealer_send hdealer s hsh with ⟨ts, hts⟩
        exact (ex.echoAccepted_honest_iff p hp s hsh _).mpr ⟨_, ts, hts⟩
      have hreadyD :
          ∃ g' t', ex.readySentAt p (proto.verifyVec proto.dealerInput) g' = some t' := by
        refine ex.fair_ready_rule p hp (proto.verifyVec proto.dealerInput) (Or.inl ⟨Q, hQ, hQacc⟩)
          ⟨proto.dealerInput, ?_, rfl⟩
        exact decode_of_agree_kernel_set hcomp hmono proto.dealerInput
          (ex.echoAccepted p (proto.verifyVec proto.dealerInput) ∪
            ex.readyAccepted p (proto.verifyVec proto.dealerInput)) _
          ⟨K, hK, hKQ.trans (hQacc.trans Set.subset_union_left)⟩
          (fun l hl ↦ by
            simp only [hl, ↓reduceIte]; rcases hl with hl | hl
            · exact hCF.eq_of_echoAccepted hp hl (ex.echoAccepted_valid p hp _ l hl)
            · exact hCF.eq_of_readyAccepted hp hl (ex.readyAccepted_valid p hp _ l hl))
          (fun l hl ↦ by simp [hl])
      rcases hreadyD with ⟨g', t', hreadyD⟩
      exact gavid_ready_unique_verifyVec hBQS ex hp hp hready hreadyD
    rw [hdel, hKernel_agree fbar proto.dealerInput (hfbarD.trans hD_dealer)]
  · rintro ⟨p, hp, hsome⟩ q hq
    have hp_stored : ex.disperseOutcome p = .stored := by
      rw [GavidExec.disperseOutcome_eq_stored_iff]
      dsimp [gavidBroadcastOutput] at hsome
      cases hst : ex.storedPair p with
      | none => rw [hst] at hsome; cases hsome
      | some _ => rfl
    obtain ⟨⟨Dq, gpq⟩, hqpair⟩ := Option.isSome_iff_exists.mp
      ((ex.disperseOutcome_eq_stored_iff q).mp (hMain.2.1 ⟨p, hp, hp_stored⟩ q hq))
    obtain ⟨_, _, hqdel, _⟩ := hDecode_stored q hq Dq gpq hqpair
    rw [hqdel]; rfl
  · intro p hp q hq f₁ f₂ h₁ h₂
    dsimp [gavidBroadcastOutput] at h₁ h₂
    cases hpst : ex.storedPair p with
    | none => rw [hpst] at h₁; cases h₁
    | some pval =>
      cases hqst : ex.storedPair q with
      | none => rw [hqst] at h₂; cases h₂
      | some qval =>
        obtain ⟨Dp, gpp⟩ := pval; obtain ⟨Dq, gpq⟩ := qval
        obtain ⟨fp, hfpD, hpdel, gp, tp, hpread⟩ := hDecode_stored p hp Dp gpp hpst
        obtain ⟨fq, hfqD, hqdel, gq, tq, hqread⟩ := hDecode_stored q hq Dq gpq hqst
        rcases Option.some.inj (hpdel.symm.trans h₁) with rfl
        rcases Option.some.inj (hqdel.symm.trans h₂) with rfl
        exact hKernel_agree fp fq
          (hfpD.trans ((gavid_ready_unique_verifyVec hBQS ex hp hq hpread hqread).trans hfqD.symm))

end Papers.arxiv_2605_22426
