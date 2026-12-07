module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Farsiabi, Hamid Ebrahimzad, Masoud
   Ardakani, Chuandong Li, "Fast Successive-Cancellation Decoding of 2 x 2 Kernel Non-Binary
   Polar Codes: Identification, Decoding and Simplification", arXiv:2401.07433 (v1),
   https://arxiv.org/abs/2401.07433. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07433.BasicSpecialNodes

/-!
# Composite Special Nodes: Type-II, Type-III, Type-IV, Type-V, GM-REP, and GM-PC

This module formalizes Sections IV.F–IV.K of Farsiabi et al. (`arXiv:2401.07433v1`), covering
the composite and generalized special nodes of $2 \times 2$-kernel non-binary polar codes:

* **Section IV.J (GM-REP)**: `IsGMRepNode`, recursive tree characterization `isGMRepNode_succ_iff`,
  **Theorem 7** (`gmRep_nodeCodeword_eq`), `gmRepDecode` (Eqs. 43–45), block
  factorization `gmRepDecode_block_apply`, and ML optimality propagation `gmRepDecode_optimal`.
* **Section IV.F (Type-II)**: `IsTypeIINode`, M-SPC identification of the rightmost level-`2`
  descendant, **Theorem 3** (`typeII_nodeCodeword_eq` and
  `typeII_source_mem_singleParityCheckCode`), `typeIIDecode` (Eqs. 34–36), and normalized SPC
  code membership.
* **Section IV.I (Type-V)**: `IsTypeVNode` (with `3 ≤ s`, repairing the typo `s ≥ 2` at L594),
  M-REP/M-SPC child structure of the rightmost level-`3` descendant, **Theorem 6**
  (`typeV_nodeCodeword_eq`), `typeVSourceDecode`, and `typeVDecode` (Eqs. 40–42).
* **Remark 4**: `isTypeINode_imp_isGMRepNode`, `isTypeIINode_imp_isGMRepNode`, and
  `isTypeVNode_imp_isGMRepNode` (for `s' < s`; at `s = s'` the node already equals its source node).
* **Section IV.K (GM-PC)**: `IsGMPCNode`, recursive characterization `isGMPCNode_succ_iff`,
  repaired block-size-$2^{s'}$ weight vector `gmpcWeights`, algebraic projection identity
  `gmPc_projection_sum_eq`, **Theorem 8** (`gmPc_weighted_sum_eq`),
  `gmPcParityLLR`, `gmPcCosetSPCDecode`, `gmPcDecode`, and coset parity verification.
* **Section IV.G (Type-III)**: `IsTypeIIINode`, **Theorem 4** (`typeIII_even_mem_spc` and
  `typeIII_odd_mem_spc`), `typeIIIDecode`, and SPC membership of decoded slices.
* **Section IV.H (Type-IV)**: `IsTypeIVNode`, `typeIVWeights`, **Theorem 5**
  (`typeIV_weighted_sum_eq`), `typeIVDecode`, and coset parity satisfaction.
* **Remark 6**: `isTypeIIINode_imp_isGMPCNode` and `isTypeIVNode_imp_isGMPCNode`.
-/

public section

namespace Papers.arxiv_2401_07433

open scoped Matrix

section TreeRecursionHelpers

variable {F : Type*}

/-- Left-child node index bound `2 * ν < 2^(n - s)` when `ν < 2^(n - (s + 1))`. -/
theorem child_lt_left {n ν s : ℕ} (hs : s + 1 ≤ n) (hν : ν < 2 ^ (n - (s + 1))) :
    2 * ν < 2 ^ (n - s) := by
  have hpow : 2 ^ (n - s) = 2 * 2 ^ (n - (s + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- Right-child node index bound `2 * ν + 1 < 2^(n - s)` when `ν < 2^(n - (s + 1))`. -/
theorem child_lt_right {n ν s : ℕ} (hs : s + 1 ≤ n) (hν : ν < 2 ^ (n - (s + 1))) :
    2 * ν + 1 < 2 ^ (n - s) := by
  have hpow : 2 ^ (n - s) = 2 * 2 ^ (n - (s + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

theorem mem_activeNodeSet_congr_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν₁ s₁ ν₂ s₂ : ℕ} {i₁ : Fin (2 ^ s₁)} {i₂ : Fin (2 ^ s₂)}
    (heq : 2 ^ s₁ * ν₁ + i₁.1 = 2 ^ s₂ * ν₂ + i₂.1) :
    i₁ ∈ activeNodeSet infoSet ν₁ s₁ ↔ i₂ ∈ activeNodeSet infoSet ν₂ s₂ := by
  rw [mem_activeNodeSet_iff, mem_activeNodeSet_iff]
  constructor <;> rintro ⟨hlt, hm⟩
  · refine ⟨by omega, ?_⟩
    convert hm using 1
    exact Fin.ext heq.symm
  · refine ⟨by omega, ?_⟩
    convert hm using 1
    exact Fin.ext heq

private lemma mem_activeNodeSet_left_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (j : Fin (2 ^ s)) :
    j ∈ activeNodeSet infoSet (2 * ν) s ↔
      (halfSumEquiv s).symm (.inl j) ∈ activeNodeSet infoSet ν (s + 1) :=
  mem_activeNodeSet_congr_iff (by rw [halfSumEquiv_symm_inl, pow_succ']; ring)

private lemma mem_activeNodeSet_right_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (j : Fin (2 ^ s)) :
    j ∈ activeNodeSet infoSet (2 * ν + 1) s ↔
      (halfSumEquiv s).symm (.inr j) ∈ activeNodeSet infoSet ν (s + 1) :=
  mem_activeNodeSet_congr_iff (by rw [halfSumEquiv_symm_inr, pow_succ']; ring)

theorem mem_frozenNodeSet_left_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (j : Fin (2 ^ s)) :
    j ∈ frozenNodeSet infoSet (2 * ν) s ↔
      (halfSumEquiv s).symm (.inl j) ∈ frozenNodeSet infoSet ν (s + 1) := by
  rw [mem_frozenNodeSet_iff, mem_frozenNodeSet_iff]
  have heq : 2 ^ s * (2 * ν) + j.1 =
      2 ^ (s + 1) * ν + ((halfSumEquiv s).symm (.inl j)).1 := by
    rw [halfSumEquiv_symm_inl, pow_succ']
    ring
  constructor <;> rintro ⟨hlt, hm⟩
  · refine ⟨by omega, fun h ↦ hm ?_⟩
    convert h using 1
    exact Fin.ext heq
  · refine ⟨by omega, fun h ↦ hm ?_⟩
    convert h using 1
    exact Fin.ext heq.symm

theorem mem_frozenNodeSet_right_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (j : Fin (2 ^ s)) :
    j ∈ frozenNodeSet infoSet (2 * ν + 1) s ↔
      (halfSumEquiv s).symm (.inr j) ∈ frozenNodeSet infoSet ν (s + 1) := by
  rw [mem_frozenNodeSet_iff, mem_frozenNodeSet_iff]
  have heq : 2 ^ s * (2 * ν + 1) + j.1 =
      2 ^ (s + 1) * ν + ((halfSumEquiv s).symm (.inr j)).1 := by
    rw [halfSumEquiv_symm_inr, pow_succ']
    ring
  constructor <;> rintro ⟨hlt, hm⟩
  · refine ⟨by omega, fun h ↦ hm ?_⟩
    convert h using 1
    exact Fin.ext heq
  · refine ⟨by omega, fun h ↦ hm ?_⟩
    convert h using 1
    exact Fin.ext heq.symm

theorem mem_frozenNodeSet_iff_notMem_activeNodeSet {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (i : Fin (2 ^ s)) :
    i ∈ frozenNodeSet infoSet ν s ↔ i ∉ activeNodeSet infoSet ν s := by
  rw [mem_frozenNodeSet_iff, mem_activeNodeSet_iff]
  have hlt := node_leaf_lt hsn hν i
  exact ⟨fun ⟨_, hm⟩ ⟨_, ha⟩ ↦ hm ha, fun h ↦ ⟨hlt, fun ha ↦ h ⟨hlt, ha⟩⟩⟩

/-- Recursive relation between `nodeCodeword` at `(ν, s + 1)` and the child codewords at
`(2 * ν, s)` and `(2 * ν + 1, s)`:
$\mathbf{c}^{(\nu, s + 1)^T} = [\mu \mathbf{c}^{(2\nu, s)^T} + \gamma \mathbf{c}^{(2\nu + 1, s)^T},
\delta \mathbf{c}^{(2\nu + 1, s)^T}]$. -/
theorem nodeCodeword_succ_eq_upwardCombine [CommSemiring F] {n : ℕ}
    (μ γ δ : F) (u : Fin (2 ^ n) → F) {ν s : ℕ} (hs : s + 1 ≤ n)
    (hν : ν < 2 ^ (n - (s + 1))) :
    nodeCodeword μ γ δ u ν (s + 1) hs hν =
      upwardCombine μ γ δ
        (nodeCodeword μ γ δ u (2 * ν) s (Nat.le_of_succ_le hs) (child_lt_left hs hν))
        (nodeCodeword μ γ δ u (2 * ν + 1) s (Nat.le_of_succ_le hs) (child_lt_right hs hν)) := by
  have hsn : s ≤ n := Nat.le_of_succ_le hs
  have hνL := child_lt_left hs hν
  have hνR := child_lt_right hs hν
  have hsliceL : ∀ i : Fin (2 ^ s),
      nodeInputSlice u ν (s + 1) hs hν ((halfSumEquiv s).symm (.inl i)) =
        nodeInputSlice u (2 * ν) s hsn hνL i := fun i ↦ by
    rw [nodeInputSlice_apply, nodeInputSlice_apply]
    congr 1
    ext
    simp only [halfSumEquiv_symm_inl, pow_succ']
    ring
  have hsliceR : ∀ i : Fin (2 ^ s),
      nodeInputSlice u ν (s + 1) hs hν ((halfSumEquiv s).symm (.inr i)) =
        nodeInputSlice u (2 * ν + 1) s hsn hνR i := fun i ↦ by
    rw [nodeInputSlice_apply, nodeInputSlice_apply]
    congr 1
    ext
    simp only [halfSumEquiv_symm_inr, pow_succ']
    ring
  have hsub := polarGen_submatrix_halfSumEquiv μ γ δ s
  ext x
  obtain ⟨y, rfl⟩ := (halfSumEquiv s).symm.surjective x
  rw [nodeCodeword_def, Matrix.vecMul, dotProduct, ← Equiv.sum_comp (halfSumEquiv s).symm,
    Fintype.sum_sum_type]
  cases y with
  | inl j =>
    rw [upwardCombine_symm_inl, nodeCodeword_def, nodeCodeword_def, Matrix.vecMul, Matrix.vecMul,
      dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry := congrFun (congrFun hsub (.inl i)) (.inl j)
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
        smul_eq_mul] at hentry
      rw [hsliceL i, hentry]
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry := congrFun (congrFun hsub (.inr i)) (.inl j)
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        smul_eq_mul] at hentry
      rw [hsliceR i, hentry]
      ring
  | inr j =>
    rw [upwardCombine_symm_inr, nodeCodeword_def, Matrix.vecMul, dotProduct, Finset.mul_sum]
    have hzero :
        ∑ i : Fin (2 ^ s),
          nodeInputSlice u ν (s + 1) hs hν ((halfSumEquiv s).symm (.inl i)) *
            polarGen μ γ δ (s + 1) ((halfSumEquiv s).symm (.inl i))
              ((halfSumEquiv s).symm (.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hentry := congrFun (congrFun hsub (.inl i)) (.inr j)
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at hentry
      rw [hentry, mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry := congrFun (congrFun hsub (.inr i)) (.inr j)
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      smul_eq_mul] at hentry
    rw [hsliceR i, hentry]
    ring

/-- Index bound for the rightmost level-`s'` descendant `(2^(s - s') * (ν + 1) - 1, s')` of a
valid node `(ν, s)`. -/
theorem rightmost_descendant_lt {n ν s s' : ℕ} (hs' : s' ≤ s) (hsn : s ≤ n)
    (hν : ν < 2 ^ (n - s)) :
    2 ^ (s - s') * (ν + 1) - 1 < 2 ^ (n - s') := by
  have hpow : 2 ^ (n - s') = 2 ^ (s - s') * 2 ^ (n - s) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ (s - s') := Nat.two_pow_pos _
  have hle : 2 ^ (s - s') * (ν + 1) ≤ 2 ^ (n - s') := by
    rw [hpow]
    exact Nat.mul_le_mul_left _ hν
  have hge1 : 1 ≤ 2 ^ (s - s') * (ν + 1) := Nat.mul_pos hpos (Nat.succ_pos ν)
  omega

/-- Index bound for the leftmost level-`s'` descendant `(2^(s - s') * ν, s')` of a valid node
`(ν, s)`. -/
theorem leftmost_descendant_lt {n ν s s' : ℕ} (hs' : s' ≤ s) (hsn : s ≤ n)
    (hν : ν < 2 ^ (n - s)) :
    2 ^ (s - s') * ν < 2 ^ (n - s') := by
  have hpow : 2 ^ (n - s') = 2 ^ (s - s') * 2 ^ (n - s) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_left hν (Nat.two_pow_pos _)

private lemma rightmost_leaf_eq {ν s s' : ℕ} (hs' : s' ≤ s) (j : Fin (2 ^ s')) :
    2 ^ s' * (2 ^ (s - s') * (ν + 1) - 1) + j.1 =
      2 ^ s * ν + (2 ^ s - 2 ^ s' + j.1) := by
  have hpow : 2 ^ s' * 2 ^ (s - s') = 2 ^ s := by
    rw [← pow_add]
    congr 1
    omega
  have hle : 2 ^ s' ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs'
  have hge1 : 1 ≤ 2 ^ (s - s') * (ν + 1) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos ν)
  have hmul : 2 ^ s' * (2 ^ (s - s') * (ν + 1) - 1) =
      2 ^ s * (ν + 1) - 2 ^ s' := by
    rw [Nat.mul_sub_one, ← mul_assoc, hpow]
  have hexpand : 2 ^ s * (ν + 1) = 2 ^ s * ν + 2 ^ s := by ring
  omega

/-- Block index bound `2^s' * k + j < 2^s` for `k < 2^(s - s')` and `j < 2^s'`. -/
theorem block_idx_lt {s s' : ℕ} (hs' : s' ≤ s) (k : Fin (2 ^ (s - s')))
    (j : Fin (2 ^ s')) :
    2 ^ s' * k.1 + j.1 < 2 ^ s := by
  have hpow : 2 ^ s = 2 ^ s' * 2 ^ (s - s') := by
    rw [← pow_add]
    congr 1
    omega
  have hk := k.isLt
  have hj := j.isLt
  nlinarith

end TreeRecursionHelpers

section GMRepNode

variable {F : Type*}

/-- **Section IV.J**: A node `(ν, s)` is a generalized multiplicative repetition (GM-REP) node
with rightmost source descendant at level `s' < s` if every active index of `(ν, s)` lies in the
final block `[2^s - 2^s', 2^s - 1]` (equivalently, all left descendants down to level `s'` are
Rate-0 nodes). -/
def IsGMRepNode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s s' : ℕ) : Prop :=
  s' < s ∧ ∀ i : Fin (2 ^ s), i ∈ activeNodeSet infoSet ν s → 2 ^ s - 2 ^ s' ≤ i.1

theorem isGMRepNode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s s' : ℕ} :
    IsGMRepNode infoSet ν s s' ↔
      s' < s ∧ ∀ i : Fin (2 ^ s), i ∈ activeNodeSet infoSet ν s → 2 ^ s - 2 ^ s' ≤ i.1 := by
  unfold IsGMRepNode
  exact Iff.rfl

/-- Recursive binary-tree characterization of `IsGMRepNode` (Fig. 3a): `(ν, s + 1)` is a GM-REP
node with source level `s'` iff its left child `(2 * ν, s)` is Rate-0 and either `s = s'` (so the
right child `(2 * ν + 1, s)` is the source node itself) or `(2 * ν + 1, s)` is a GM-REP node with
source level `s'`. -/
theorem isGMRepNode_succ_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s s' : ℕ} :
    IsGMRepNode infoSet ν (s + 1) s' ↔
      IsRate0Node infoSet (2 * ν) s ∧ (s = s' ∨ IsGMRepNode infoSet (2 * ν + 1) s s') := by
  rw [isGMRepNode_iff, isRate0Node_iff]
  constructor
  · rintro ⟨hlt, hact⟩
    have hs'_le : s' ≤ s := by omega
    have hpow_le : 2 ^ s' ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs'_le
    have hpow_succ : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ']; ring
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_, ?_⟩
    · have hj' := hact _ ((mem_activeNodeSet_left_iff j).mp hj)
      rw [halfSumEquiv_symm_inl] at hj'
      have hjlt := j.isLt
      omega
    · rcases eq_or_lt_of_le hs'_le with rfl | hlt'
      · exact Or.inl rfl
      · refine Or.inr (isGMRepNode_iff.mpr ⟨hlt', fun j hj ↦ ?_⟩)
        have hj' := hact _ ((mem_activeNodeSet_right_iff j).mp hj)
        rw [halfSumEquiv_symm_inr] at hj'
        omega
  · rintro ⟨h0, hR⟩
    have hs'_le : s' ≤ s := by
      rcases hR with rfl | hg
      · exact le_rfl
      · exact (isGMRepNode_iff.mp hg).1.le
    have hpow_le : 2 ^ s' ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs'_le
    have hpow_succ : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ']; ring
    refine ⟨by omega, fun x hx ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (halfSumEquiv s).symm.surjective x
    cases y with
    | inl j =>
      have hj : j ∈ activeNodeSet infoSet (2 * ν) s := (mem_activeNodeSet_left_iff j).mpr hx
      rw [h0] at hj
      exact (Finset.notMem_empty _ hj).elim
    | inr j =>
      rw [halfSumEquiv_symm_inr]
      rcases hR with rfl | hg
      · omega
      · have hj : j ∈ activeNodeSet infoSet (2 * ν + 1) s :=
          (mem_activeNodeSet_right_iff j).mpr hx
        have hge := (isGMRepNode_iff.mp hg).2 j hj
        omega

private theorem gmRep_nodeCodeword_add [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {s' : ℕ} :
    ∀ (d : ℕ) (ν : ℕ) (hsn : s' + d ≤ n) (hν : ν < 2 ^ (n - (s' + d))),
      (∀ i : Fin (2 ^ (s' + d)),
        i ∈ activeNodeSet infoSet ν (s' + d) → 2 ^ (s' + d) - 2 ^ s' ≤ i.1) →
      ∀ (k : Fin (2 ^ d)) (j : Fin (2 ^ s')),
      nodeCodeword μ γ δ u ν (s' + d) hsn hν
          ⟨2 ^ s' * k.1 + j.1, by
            have hk := k.isLt; have hj := j.isLt
            have hp : 2 ^ (s' + d) = 2 ^ s' * 2 ^ d := pow_add 2 s' d
            nlinarith⟩ =
        polarLastRow μ γ δ d k *
          nodeCodeword μ γ δ u (2 ^ d * (ν + 1) - 1) s' (by omega)
            (by
              have hle : s' ≤ s' + d := Nat.le_add_right s' d
              have hr := rightmost_descendant_lt hle hsn hν
              simpa [Nat.add_sub_cancel_left] using hr) j := by
  intro d
  induction d with
  | zero =>
    intro ν hsn hν _ k j
    have hk0 : k = 0 := Fin.ext (by have hk := k.isLt; simp only [pow_zero] at hk; omega)
    subst hk0
    have hlast0 : polarLastRow μ γ δ 0 0 = 1 := by
      rw [polarLastRow_def, polarGen_zero]
      rfl
    have hν_eq : 2 ^ 0 * (ν + 1) - 1 = ν := by omega
    simp only [Nat.add_zero, Fin.val_zero, mul_zero, zero_add, hlast0, one_mul]
    congr 1
    exact hν_eq.symm
  | succ d ih =>
    intro ν hsn hν hact k j
    have hstep : s' + (d + 1) = (s' + d) + 1 := by omega
    have hgmr : IsGMRepNode infoSet ν ((s' + d) + 1) s' :=
      isGMRepNode_iff.mpr ⟨by omega, hact⟩
    obtain ⟨h0, hR⟩ := isGMRepNode_succ_iff.mp hgmr
    have hactR : ∀ i : Fin (2 ^ (s' + d)),
        i ∈ activeNodeSet infoSet (2 * ν + 1) (s' + d) → 2 ^ (s' + d) - 2 ^ s' ≤ i.1 := by
      rcases hR with heq | hgR
      · intro i _
        have hd0 : d = 0 := by omega
        subst hd0
        simp
      · exact (isGMRepNode_iff.mp hgR).2
    have hm_n : s' + d ≤ n := by omega
    have hνL := child_lt_left hsn hν
    have hνR := child_lt_right hsn hν
    have hcL := nodeCodeword_eq_zero_of_isRate0Node hu μ γ δ hm_n hνL h0
    let k₂ : Fin (2 ^ d) := (bitSplitEquiv d k).2
    have hk_decomp : k.1 = (bitSplitEquiv d k).1.1 * 2 ^ d + k₂.1 := by
      have hleft : ((bitSplitEquiv d).symm (bitSplitEquiv d k)).1 = k.1 :=
        congrArg Fin.val ((bitSplitEquiv d).left_inv k)
      rw [bitSplitEquiv_symm_val] at hleft
      exact hleft.symm
    let y : Fin (2 ^ (s' + d)) := ⟨2 ^ s' * k₂.1 + j.1, by
      have hk2 := k₂.isLt; have hj := j.isLt
      have hp : 2 ^ (s' + d) = 2 ^ s' * 2 ^ d := pow_add 2 s' d
      nlinarith⟩
    have hidx_decomp : 2 ^ s' * k.1 + j.1 = (bitSplitEquiv d k).1.1 * 2 ^ (s' + d) + y.1 := by
      dsimp only [y]
      rw [hk_decomp, pow_add 2 s' d]
      ring
    have hν_src_eq : 2 ^ d * (2 * ν + 1 + 1) - 1 = 2 ^ (d + 1) * (ν + 1) - 1 := by
      have hmul : 2 ^ d * (2 * ν + 1 + 1) = 2 ^ (d + 1) * (ν + 1) := by
        rw [pow_succ]
        ring
      rw [hmul]
    have hih := ih (2 * ν + 1) hm_n hνR hactR k₂ j
    have hsrc_congr :
        nodeCodeword μ γ δ u (2 ^ d * (2 * ν + 1 + 1) - 1) s' (by omega)
            (by
              have hle : s' ≤ s' + d := Nat.le_add_right s' d
              have hr := rightmost_descendant_lt hle hm_n hνR
              simpa [Nat.add_sub_cancel_left] using hr) j =
          nodeCodeword μ γ δ u (2 ^ (d + 1) * (ν + 1) - 1) s' (by omega)
            (by
              have hle : s' ≤ s' + (d + 1) := Nat.le_add_right s' (d + 1)
              have hr := rightmost_descendant_lt hle hsn hν
              simpa [Nat.add_sub_cancel_left] using hr) j := by
      congr 1
    rw [hsrc_congr] at hih
    change nodeCodeword μ γ δ u ν ((s' + d) + 1) hsn hν _ = _
    rw [nodeCodeword_succ_eq_upwardCombine, hcL, polarLastRow_succ μ γ δ d k]
    have hlt_top : 2 ^ s' * k.1 + j.1 < 2 ^ ((s' + d) + 1) := by
      have hk := k.isLt; have hj := j.isLt
      have hp : 2 ^ ((s' + d) + 1) = 2 ^ s' * 2 ^ (d + 1) := by
        rw [← pow_add, Nat.add_assoc]
      nlinarith
    rcases hb : (bitSplitEquiv d k).1 with ⟨vb, hvb⟩
    rw [hb] at hidx_decomp
    interval_cases vb
    · have hidx_inl : (⟨2 ^ s' * k.1 + j.1, hlt_top⟩ : Fin (2 ^ ((s' + d) + 1))) =
          (halfSumEquiv (s' + d)).symm (.inl y) := by
        ext
        simp [halfSumEquiv_symm_inl, hidx_decomp]
      rw [hidx_inl, upwardCombine_symm_inl, Pi.zero_apply, mul_zero, zero_add]
      simp only [Fin.mk_zero, ↓reduceIte]
      change γ * _ = γ * polarLastRow μ γ δ d k₂ * _
      rw [hih, mul_assoc]
    · have hidx_inr : (⟨2 ^ s' * k.1 + j.1, hlt_top⟩ : Fin (2 ^ ((s' + d) + 1))) =
          (halfSumEquiv (s' + d)).symm (.inr y) := by
        ext
        simp [halfSumEquiv_symm_inr, hidx_decomp]
      rw [hidx_inr, upwardCombine_symm_inr]
      have hne : (⟨1, hvb⟩ : Fin 2) ≠ 0 := by simp
      simp only [hne, ↓reduceIte]
      change δ * _ = δ * polarLastRow μ γ δ d k₂ * _
      rw [hih, mul_assoc]

private lemma polarLastRow_cast [Zero F] [One F] [Mul F] (μ γ δ : F) {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (k : Fin (2 ^ m₁)) :
    polarLastRow μ γ δ m₁ k =
      polarLastRow μ γ δ m₂ ⟨k.1, by simpa [hm] using k.isLt⟩ := by
  subst hm
  rfl

/-- Helper form of Theorem 7 holding for `s' ≤ s` (including `s = s'`). -/
theorem gmRep_nodeCodeword_le [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s s' : ℕ} (hs' : s' ≤ s) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (hact : ∀ i : Fin (2 ^ s), i ∈ activeNodeSet infoSet ν s → 2 ^ s - 2 ^ s' ≤ i.1)
    (k : Fin (2 ^ (s - s'))) (j : Fin (2 ^ s')) :
    nodeCodeword μ γ δ u ν s hsn hν ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs' k j⟩ =
      polarLastRow μ γ δ (s - s') k *
        nodeCodeword μ γ δ u (2 ^ (s - s') * (ν + 1) - 1) s'
          (le_trans hs' hsn) (rightmost_descendant_lt hs' hsn hν) j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs'
  have hd : s' + d - s' = d := Nat.add_sub_cancel_left s' d
  let k' : Fin (2 ^ d) := ⟨k.1, by simpa [hd] using k.isLt⟩
  have hmain := gmRep_nodeCodeword_add hu μ γ δ d ν hsn hν hact k' j
  have hlast : polarLastRow μ γ δ (s' + d - s') k = polarLastRow μ γ δ d k' :=
    polarLastRow_cast μ γ δ hd k
  have hsrc :
      nodeCodeword μ γ δ u (2 ^ d * (ν + 1) - 1) s'
          (le_trans (Nat.le_add_right s' d) hsn)
          (by
            have hle : s' ≤ s' + d := Nat.le_add_right s' d
            have hr := rightmost_descendant_lt hle hsn hν
            simpa [Nat.add_sub_cancel_left] using hr) j =
        nodeCodeword μ γ δ u (2 ^ (s' + d - s') * (ν + 1) - 1) s'
          (le_trans hs' hsn) (rightmost_descendant_lt hs' hsn hν) j := by
    congr 1
    rw [hd]
  rw [hlast, ← hsrc]
  exact hmain

/-- **Theorem 7**: At a GM-REP node `(ν, s)` with rightmost source node
`(2^(s - s') * (ν + 1) - 1, s')` at level `s' < s`, the output codeword `nodeCodeword` decomposes
into `2^(s - s')` scalar multiples of the source codeword `c^{(s')}` scaled by the entries of
`polarLastRow μ γ δ (s - s')`. -/
theorem gmRep_nodeCodeword_eq [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s s' : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (hgmr : IsGMRepNode infoSet ν s s')
    (k : Fin (2 ^ (s - s'))) (j : Fin (2 ^ s')) :
    nodeCodeword μ γ δ u ν s hsn hν
        ⟨2 ^ s' * k.1 + j.1, block_idx_lt (isGMRepNode_iff.mp hgmr).1.le k j⟩ =
      polarLastRow μ γ δ (s - s') k *
        nodeCodeword μ γ δ u (2 ^ (s - s') * (ν + 1) - 1) s'
          (le_trans (isGMRepNode_iff.mp hgmr).1.le hsn)
          (rightmost_descendant_lt (isGMRepNode_iff.mp hgmr).1.le hsn hν) j :=
  gmRep_nodeCodeword_le hu μ γ δ (isGMRepNode_iff.mp hgmr).1.le hsn hν
    (isGMRepNode_iff.mp hgmr).2 k j

/-- Input LLR matrix $\mathbf{L}^{(s')}$ accumulated for the source node of a GM-REP node
(Eqs. 43–44): permutes column `i` by `(polarLastRow μ γ δ (s - s') ⟨i / 2^s', ...⟩)⁻¹` and sums
over blocks `k : Fin (2 ^ (s - s'))`. -/
def gmRepSourceLLR [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' ≤ s)
    (L : Fin (2 ^ s) → (F → ℝ)) (j : Fin (2 ^ s')) (θ : F) : ℝ :=
  ∑ k : Fin (2 ^ (s - s')),
    permMul (polarLastRow μ γ δ (s - s') k)⁻¹
      (L ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs' k j⟩) θ

theorem gmRepSourceLLR_def [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' ≤ s)
    (L : Fin (2 ^ s) → (F → ℝ)) (j : Fin (2 ^ s')) (θ : F) :
    gmRepSourceLLR μ γ δ s s' hs' L j θ =
      ∑ k : Fin (2 ^ (s - s')),
        permMul (polarLastRow μ γ δ (s - s') k)⁻¹
          (L ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs' k j⟩) θ := by
  unfold gmRepSourceLLR
  rfl

/-- Fast GM-REP node decoder (Section IV.J, Eqs. 43–45): accumulates `gmRepSourceLLR`, applies
`sourceDecode` at level `s'`, and scales block `i / 2^s'` by `polarLastRow μ γ δ (s - s')`. -/
def gmRepDecode [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' < s)
    (sourceDecode : (Fin (2 ^ s') → (F → ℝ)) → (Fin (2 ^ s') → F))
    (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) : F :=
  let k : Fin (2 ^ (s - s')) := ⟨i.1 / 2 ^ s', by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
    have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    exact i.isLt⟩
  let j : Fin (2 ^ s') := ⟨i.1 % 2 ^ s', Nat.mod_lt _ (Nat.two_pow_pos s')⟩
  polarLastRow μ γ δ (s - s') k * sourceDecode (gmRepSourceLLR μ γ δ s s' hs'.le L) j

theorem gmRepDecode_def [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' < s)
    (sourceDecode : (Fin (2 ^ s') → (F → ℝ)) → (Fin (2 ^ s') → F))
    (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) :
    gmRepDecode μ γ δ s s' hs' sourceDecode L i =
      polarLastRow μ γ δ (s - s')
        ⟨i.1 / 2 ^ s', by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
          have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by rw [← pow_add]; congr 1; omega
          rw [hpow]; exact i.isLt⟩ *
        sourceDecode (gmRepSourceLLR μ γ δ s s' hs'.le L)
          ⟨i.1 % 2 ^ s', Nat.mod_lt _ (Nat.two_pow_pos s')⟩ := by
  unfold gmRepDecode
  rfl

/-- Block factorization formula (Eq. 45) for `gmRepDecode` at block `k` and offset `j`. -/
@[simp]
theorem gmRepDecode_block_apply [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' < s)
    (sourceDecode : (Fin (2 ^ s') → (F → ℝ)) → (Fin (2 ^ s') → F))
    (L : Fin (2 ^ s) → (F → ℝ)) (k : Fin (2 ^ (s - s'))) (j : Fin (2 ^ s')) :
    gmRepDecode μ γ δ s s' hs' sourceDecode L ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs'.le k j⟩ =
      polarLastRow μ γ δ (s - s') k *
        sourceDecode (gmRepSourceLLR μ γ δ s s' hs'.le L) j := by
  rw [gmRepDecode_def]
  have hdiv : (2 ^ s' * k.1 + j.1) / 2 ^ s' = k.1 := by
    rw [Nat.mul_add_div (Nat.two_pow_pos s'), Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (2 ^ s' * k.1 + j.1) % 2 ^ s' = j.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 2
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Whenever `sourceDecode` minimizes total LLR cost over a candidate set of source codewords,
`gmRepDecode` minimizes total LLR cost over all GM-REP block-scaled codewords induced by it. -/
theorem gmRepDecode_optimal [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' < s)
    (sourceDecode : (Fin (2 ^ s') → (F → ℝ)) → (Fin (2 ^ s') → F))
    (L : Fin (2 ^ s) → (F → ℝ)) (cSrc : Fin (2 ^ s') → F)
    (hopt : ∑ j : Fin (2 ^ s'),
        gmRepSourceLLR μ γ δ s s' hs'.le L j
          (sourceDecode (gmRepSourceLLR μ γ δ s s' hs'.le L) j) ≤
      ∑ j : Fin (2 ^ s'), gmRepSourceLLR μ γ δ s s' hs'.le L j (cSrc j)) :
    ∑ i : Fin (2 ^ s), L i (gmRepDecode μ γ δ s s' hs' sourceDecode L i) ≤
      ∑ i : Fin (2 ^ s), L i
        (polarLastRow μ γ δ (s - s')
          ⟨i.1 / 2 ^ s', by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
            have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by rw [← pow_add]; congr 1; omega
            rw [hpow]; exact i.isLt⟩ *
          cSrc ⟨i.1 % 2 ^ s', Nat.mod_lt _ (Nat.two_pow_pos s')⟩) := by
  let blockEquiv : Fin (2 ^ (s - s')) × Fin (2 ^ s') ≃ Fin (2 ^ s) :=
    { toFun := fun p ↦ ⟨2 ^ s' * p.1.1 + p.2.1, block_idx_lt hs'.le p.1 p.2⟩
      invFun := fun i ↦
        (⟨i.1 / 2 ^ s', by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
          have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by rw [← pow_add]; congr 1; omega
          rw [hpow]; exact i.isLt⟩,
         ⟨i.1 % 2 ^ s', Nat.mod_lt _ (Nat.two_pow_pos s')⟩)
      left_inv := fun ⟨k, j⟩ ↦ Prod.ext
        (Fin.ext (by
          dsimp only
          rw [Nat.mul_add_div (Nat.two_pow_pos s'), Nat.div_eq_of_lt j.isLt, add_zero]))
        (Fin.ext (by
          dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
      right_inv := fun i ↦ Fin.ext (by dsimp only; exact Nat.div_add_mod i.1 (2 ^ s')) }
  rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type_right,
    ← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type_right]
  have hlhs : ∀ j : Fin (2 ^ s'),
      (∑ k : Fin (2 ^ (s - s')),
        L (blockEquiv (k, j)) (gmRepDecode μ γ δ s s' hs' sourceDecode L (blockEquiv (k, j)))) =
      gmRepSourceLLR μ γ δ s s' hs'.le L j
        (sourceDecode (gmRepSourceLLR μ γ δ s s' hs'.le L) j) := by
    intro j
    rw [gmRepSourceLLR_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change L ⟨2 ^ s' * k.1 + j.1, _⟩
        (gmRepDecode μ γ δ s s' hs' sourceDecode L ⟨2 ^ s' * k.1 + j.1, _⟩) = _
    rw [gmRepDecode_block_apply, permMul_apply, inv_inv]
  have hrhs : ∀ j : Fin (2 ^ s'),
      (∑ k : Fin (2 ^ (s - s')),
        L (blockEquiv (k, j))
          (polarLastRow μ γ δ (s - s') (blockEquiv.symm (blockEquiv (k, j))).1 *
            cSrc (blockEquiv.symm (blockEquiv (k, j))).2)) =
      gmRepSourceLLR μ γ δ s s' hs'.le L j (cSrc j) := by
    intro j
    rw [gmRepSourceLLR_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Equiv.symm_apply_apply, permMul_apply, inv_inv]
    rfl
  simp_rw [hlhs]
  refine le_trans hopt (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (hrhs j).symm

end GMRepNode

section TypeIINode

variable {F : Type*}

private lemma mem_activeNodeSet_rightmost_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s s' : ℕ} (hs' : s' ≤ s) (j : Fin (2 ^ s')) :
    j ∈ activeNodeSet infoSet (2 ^ (s - s') * (ν + 1) - 1) s' ↔
      ⟨2 ^ s - 2 ^ s' + j.1, by
        have hj := j.isLt
        have hle : 2 ^ s' ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs'
        omega⟩ ∈ activeNodeSet infoSet ν s :=
  mem_activeNodeSet_congr_iff (rightmost_leaf_eq (ν := ν) hs' j)

/-- **Section IV.F**: A node `(ν, s)` (`2 ≤ s`) is a Type-II node if
`activeNodeSet infoSet ν s = {2^s - 3, 2^s - 2, 2^s - 1}`. -/
def IsTypeIINode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  2 ≤ s ∧
    activeNodeSet infoSet ν s =
      {⟨2 ^ s - 3, by have h := Nat.two_pow_pos s; omega⟩,
       ⟨2 ^ s - 2, by have h := Nat.two_pow_pos s; omega⟩,
       ⟨2 ^ s - 1, by have h := Nat.two_pow_pos s; omega⟩}

theorem isTypeIINode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsTypeIINode infoSet ν s ↔
      2 ≤ s ∧
        activeNodeSet infoSet ν s =
          {⟨2 ^ s - 3, by have h := Nat.two_pow_pos s; omega⟩,
           ⟨2 ^ s - 2, by have h := Nat.two_pow_pos s; omega⟩,
           ⟨2 ^ s - 1, by have h := Nat.two_pow_pos s; omega⟩} := by
  unfold IsTypeIINode
  exact Iff.rfl

/-- For any valid Type-II node `(ν, s)`, its rightmost level-`2` descendant
`(2^(s - 2) * (ν + 1) - 1, 2)` is a length-`4` M-SPC node (`IsMSPCNode`). -/
theorem typeII_source_isMSPCNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (ht2 : IsTypeIINode infoSet ν s) :
    IsMSPCNode infoSet (2 ^ (s - 2) * (ν + 1) - 1) 2 := by
  obtain ⟨hs, hact⟩ := isTypeIINode_iff.mp ht2
  rw [isMSPCNode_iff]
  refine ⟨by decide, ?_⟩
  have hs2_n : 2 ≤ n := le_trans hs hsn
  have hν2 := rightmost_descendant_lt hs hsn hν
  have hpow4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  ext j
  rw [mem_frozenNodeSet_iff_notMem_activeNodeSet hs2_n hν2 j,
    mem_activeNodeSet_rightmost_iff hs j, hact]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  fin_cases j <;> simp <;> omega

/-- **Theorem 3a (`\label{theo_T2}`, Eq. `\label{eq_T2}`)**: At a Type-II node `(ν, s)`, the output
codeword `nodeCodeword` factors into `polarLastRow μ γ δ (s - 2)` times the length-`4` codeword
`c^{(2)}` of its rightmost level-`2` descendant `(2^(s - 2) * (ν + 1) - 1, 2)`. -/
theorem typeII_nodeCodeword_eq [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (ht2 : IsTypeIINode infoSet ν s) (k : Fin (2 ^ (s - 2))) (j : Fin (2 ^ 2)) :
    nodeCodeword μ γ δ u ν s hsn hν
        ⟨4 * k.1 + j.1, block_idx_lt (isTypeIINode_iff.mp ht2).1 k j⟩ =
      polarLastRow μ γ δ (s - 2) k *
        nodeCodeword μ γ δ u (2 ^ (s - 2) * (ν + 1) - 1) 2
          (le_trans (isTypeIINode_iff.mp ht2).1 hsn)
          (rightmost_descendant_lt (isTypeIINode_iff.mp ht2).1 hsn hν) j := by
  obtain ⟨hs, hact⟩ := isTypeIINode_iff.mp ht2
  have hbound : ∀ i : Fin (2 ^ s), i ∈ activeNodeSet infoSet ν s → 2 ^ s - 2 ^ 2 ≤ i.1 := by
    intro i hi
    rw [hact] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
    have hpow4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
    rcases hi with h | h | h <;> omega
  exact gmRep_nodeCodeword_le hu μ γ δ hs hsn hν hbound k j

/-- **Theorem 3b (`\label{theo_T2}`, M-SPC check)**: The normalized length-`4` source codeword of a
Type-II node belongs to `TauCeti.singleParityCheckCode F (Fin (2 ^ 2))` (equivalently
`∑ j : Fin 4, g_0^{(2)^{-1}}_j c^{(2)}_j = 0`). -/
theorem typeII_source_mem_singleParityCheckCode [Field F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (ht2 : IsTypeIINode infoSet ν s) :
    normNodeCodeword μ γ δ u (2 ^ (s - 2) * (ν + 1) - 1) 2
        (le_trans (isTypeIINode_iff.mp ht2).1 hsn)
        (rightmost_descendant_lt (isTypeIINode_iff.mp ht2).1 hsn hν) ∈
      TauCeti.singleParityCheckCode F (Fin (2 ^ 2)) :=
  normNodeCodeword_mem_singleParityCheckCode hu hμ hδ
    (le_trans (isTypeIINode_iff.mp ht2).1 hsn)
    (rightmost_descendant_lt (isTypeIINode_iff.mp ht2).1 hsn hν)
    (typeII_source_isMSPCNode hsn hν ht2)

/-- Explicit weighted sum form of the M-SPC equation in Theorem 3:
$\sum_{j=0}^{3} g_{0,j}^{(2)^{-1}} c^{(2)}_j = 0$. -/
theorem typeII_source_parity_sum_eq_zero [Field F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (ht2 : IsTypeIINode infoSet ν s) :
    ∑ j : Fin (2 ^ 2),
      polarInvFirstCol μ γ δ 2 j *
        nodeCodeword μ γ δ u (2 ^ (s - 2) * (ν + 1) - 1) 2
          (le_trans (isTypeIINode_iff.mp ht2).1 hsn)
          (rightmost_descendant_lt (isTypeIINode_iff.mp ht2).1 hsn hν) j = 0 := by
  have hmem := typeII_source_mem_singleParityCheckCode (γ := γ) hu hμ hδ hsn hν ht2
  rw [TauCeti.mem_singleParityCheckCode, normNodeCodeword_eq_diagonal_mulVec] at hmem
  simpa [Matrix.mulVec_diagonal] using hmem

/-- Fast Type-II node decoder (Section IV.F, Eqs. 34–36): accumulates the length-`4` LLR matrix
`gmRepSourceLLR μ γ δ s 2 hs L`, decodes it via `mSpcDecode μ γ δ 2`, and scales block `i / 4` by
`polarLastRow μ γ δ (s - 2)`. -/
noncomputable def typeIIDecode [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 2 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) : F :=
  let k : Fin (2 ^ (s - 2)) := ⟨i.1 / 4, by
    change i.1 / 2 ^ 2 < 2 ^ (s - 2)
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    have hpow : 2 ^ (s - 2) * 2 ^ 2 = 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [hpow]; exact i.isLt⟩
  let j : Fin (2 ^ 2) := ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩
  polarLastRow μ γ δ (s - 2) k *
    mSpcDecode μ γ δ 2 (by decide) (gmRepSourceLLR μ γ δ s 2 hs L) j

theorem typeIIDecode_def [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 2 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) :
    typeIIDecode μ γ δ s hs L i =
      polarLastRow μ γ δ (s - 2)
        ⟨i.1 / 4, by
          change i.1 / 2 ^ 2 < 2 ^ (s - 2)
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          have hpow : 2 ^ (s - 2) * 2 ^ 2 = 2 ^ s := by rw [← pow_add]; congr 1; omega
          rw [hpow]; exact i.isLt⟩ *
        mSpcDecode μ γ δ 2 (by decide) (gmRepSourceLLR μ γ δ s 2 hs L)
          ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ := by
  unfold typeIIDecode
  rfl

/-- For `2 < s`, `typeIIDecode` is definitionally `gmRepDecode` specialized to `s' = 2` and
`mSpcDecode μ γ δ 2`. -/
@[simp]
theorem typeIIDecode_eq_gmRepDecode [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 2 < s) (L : Fin (2 ^ s) → (F → ℝ)) :
    typeIIDecode μ γ δ s hs.le L =
      gmRepDecode μ γ δ s 2 hs (mSpcDecode μ γ δ 2 (by decide)) L := by
  rfl

@[simp]
theorem typeIIDecode_block_apply [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 2 ≤ s) (L : Fin (2 ^ s) → (F → ℝ))
    (k : Fin (2 ^ (s - 2))) (j : Fin (2 ^ 2)) :
    typeIIDecode μ γ δ s hs L ⟨4 * k.1 + j.1, block_idx_lt hs k j⟩ =
      polarLastRow μ γ δ (s - 2) k *
        mSpcDecode μ γ δ 2 (by decide) (gmRepSourceLLR μ γ δ s 2 hs L) j := by
  rw [typeIIDecode_def]
  have hj : j.1 < 4 := j.isLt
  have hdiv : (4 * k.1 + j.1) / 4 = k.1 := by omega
  have hmod : (4 * k.1 + j.1) % 4 = j.1 := by omega
  congr 2
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Over characteristic-`2` fields (`μ, γ, δ ≠ 0`), every normalized length-`4` block of
`typeIIDecode` belongs to `TauCeti.singleParityCheckCode F (Fin (2 ^ 2))`. -/
theorem norm_typeIIDecode_block_mem_singleParityCheckCode [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (s : ℕ) (hs : 2 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) (k : Fin (2 ^ (s - 2))) :
    (Matrix.diagonal (polarInvFirstCol μ γ δ 2) *ᵥ
      fun j : Fin (2 ^ 2) ↦ typeIIDecode μ γ δ s hs L ⟨4 * k.1 + j.1, block_idx_lt hs k j⟩) ∈
        TauCeti.singleParityCheckCode F (Fin (2 ^ 2)) := by
  have hspc := norm_mSpcDecode_mem_singleParityCheckCode hμ hγ hδ 2 (by decide)
    (gmRepSourceLLR μ γ δ s 2 hs L)
  have heq :
      (Matrix.diagonal (polarInvFirstCol μ γ δ 2) *ᵥ
        fun j : Fin (2 ^ 2) ↦ typeIIDecode μ γ δ s hs L ⟨4 * k.1 + j.1, block_idx_lt hs k j⟩) =
      polarLastRow μ γ δ (s - 2) k •
        (Matrix.diagonal (polarInvFirstCol μ γ δ 2) *ᵥ
          mSpcDecode μ γ δ 2 (by decide) (gmRepSourceLLR μ γ δ s 2 hs L)) := by
    ext j
    simp only [Matrix.mulVec_diagonal, typeIIDecode_block_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ hspc

end TypeIINode

section TypeVNode

variable {F : Type*}

/-- **Section IV.I**: A node `(ν, s)` (`3 ≤ s`) is a Type-V node if
`activeNodeSet infoSet ν s = {2^s - 5, 2^s - 3, 2^s - 2, 2^s - 1}`.
Note: `3 ≤ s` repairs the printed bound `s ≥ 2` at `NBPC_fastSCDec.tex` L594 (`2^2 - 5 < 0`). -/
def IsTypeVNode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  3 ≤ s ∧
    activeNodeSet infoSet ν s =
      {⟨2 ^ s - 5, by have h := Nat.two_pow_pos s; omega⟩,
       ⟨2 ^ s - 3, by have h := Nat.two_pow_pos s; omega⟩,
       ⟨2 ^ s - 2, by have h := Nat.two_pow_pos s; omega⟩,
       ⟨2 ^ s - 1, by have h := Nat.two_pow_pos s; omega⟩}

theorem isTypeVNode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsTypeVNode infoSet ν s ↔
      3 ≤ s ∧
        activeNodeSet infoSet ν s =
          {⟨2 ^ s - 5, by have h := Nat.two_pow_pos s; omega⟩,
           ⟨2 ^ s - 3, by have h := Nat.two_pow_pos s; omega⟩,
           ⟨2 ^ s - 2, by have h := Nat.two_pow_pos s; omega⟩,
           ⟨2 ^ s - 1, by have h := Nat.two_pow_pos s; omega⟩} := by
  unfold IsTypeVNode
  exact Iff.rfl

/-- For a Type-V node `(ν, s)`, the left child `(2 * ν_r, 2)` of its rightmost level-`3`
descendant `ν_r = 2^(s - 3) * (ν + 1) - 1` is a length-`4` M-REP node (`IsMRepNode`). -/
theorem typeV_source_left_isMRepNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (ht5 : IsTypeVNode infoSet ν s) :
    IsMRepNode infoSet (2 * (2 ^ (s - 3) * (ν + 1) - 1)) 2 := by
  obtain ⟨hs, hact⟩ := isTypeVNode_iff.mp ht5
  rw [isMRepNode_iff]
  have hpow8 : 8 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  ext j
  rw [mem_activeNodeSet_left_iff j, mem_activeNodeSet_rightmost_iff hs, hact]
  simp only [halfSumEquiv_symm_inl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  fin_cases j <;> simp <;> omega

/-- For any valid Type-V node `(ν, s)`, the right child `(2 * ν_r + 1, 2)` of its rightmost
level-`3` descendant `ν_r = 2^(s - 3) * (ν + 1) - 1` is a length-`4` M-SPC node (`IsMSPCNode`). -/
theorem typeV_source_right_isMSPCNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (ht5 : IsTypeVNode infoSet ν s) :
    IsMSPCNode infoSet (2 * (2 ^ (s - 3) * (ν + 1) - 1) + 1) 2 := by
  obtain ⟨hs, hact⟩ := isTypeVNode_iff.mp ht5
  rw [isMSPCNode_iff]
  refine ⟨by decide, ?_⟩
  have hs3_n : 3 ≤ n := le_trans hs hsn
  have hν3 := rightmost_descendant_lt hs hsn hν
  have hs2_n : 2 ≤ n := by omega
  have hνR : 2 * (2 ^ (s - 3) * (ν + 1) - 1) + 1 < 2 ^ (n - 2) := child_lt_right hs3_n hν3
  have hpow8 : 8 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  ext j
  rw [mem_frozenNodeSet_iff_notMem_activeNodeSet hs2_n hνR j,
    mem_activeNodeSet_right_iff j, mem_activeNodeSet_rightmost_iff hs, hact]
  simp only [halfSumEquiv_symm_inr, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  fin_cases j <;> simp <;> omega

/-- **Theorem 6**: At a Type-V node `(ν, s)`, the output codeword `nodeCodeword`
factors into `polarLastRow μ γ δ (s - 3)` times the length-`8` codeword `c^{(r)}` of its rightmost
level-`3` descendant `(2^(s - 3) * (ν + 1) - 1, 3)` (whose left and right children are M-REP and
M-SPC nodes). -/
theorem typeV_nodeCodeword_eq [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (ht5 : IsTypeVNode infoSet ν s) (k : Fin (2 ^ (s - 3))) (j : Fin (2 ^ 3)) :
    nodeCodeword μ γ δ u ν s hsn hν
        ⟨8 * k.1 + j.1, block_idx_lt (isTypeVNode_iff.mp ht5).1 k j⟩ =
      polarLastRow μ γ δ (s - 3) k *
        nodeCodeword μ γ δ u (2 ^ (s - 3) * (ν + 1) - 1) 3
          (le_trans (isTypeVNode_iff.mp ht5).1 hsn)
          (rightmost_descendant_lt (isTypeVNode_iff.mp ht5).1 hsn hν) j := by
  obtain ⟨hs, hact⟩ := isTypeVNode_iff.mp ht5
  have hbound : ∀ i : Fin (2 ^ s), i ∈ activeNodeSet infoSet ν s → 2 ^ s - 2 ^ 3 ≤ i.1 := by
    intro i hi
    rw [hact] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
    have hpow8 : 8 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
    rcases hi with h | h | h | h <;> omega
  exact gmRep_nodeCodeword_le hu μ γ δ hs hsn hν hbound k j

/-- Concatenated length-`8` `(M-REP)-(M-SPC)` source decoder for a Type-V node: applies `cnRule`
to compute the length-`4` left-child LLRs, decodes the left child via `mRepDecode`, performs
`vnUpdate` to form the right-child LLRs, decodes the right child via `mSpcDecode`, and combines
them via `upwardCombine`. -/
noncomputable def typeVSourceDecode [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (Lr : Fin (2 ^ 3) → (F → ℝ)) : Fin (2 ^ 3) → F :=
  let lL (k : Fin (2 ^ 2)) : F → ℝ :=
    cnRule μ γ δ
      (Lr ((halfSumEquiv 2).symm (.inl k)))
      (Lr ((halfSumEquiv 2).symm (.inr k)))
  let χL := mRepDecode μ γ δ 2 lL
  let lR (k : Fin (2 ^ 2)) : F → ℝ :=
    vnUpdate μ γ δ (χL k)
      (Lr ((halfSumEquiv 2).symm (.inl k)))
      (Lr ((halfSumEquiv 2).symm (.inr k)))
  let χR := mSpcDecode μ γ δ 2 (by decide) lR
  upwardCombine μ γ δ χL χR

theorem typeVSourceDecode_def [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (Lr : Fin (2 ^ 3) → (F → ℝ)) :
    typeVSourceDecode cnRule μ γ δ Lr =
      let lL (k : Fin (2 ^ 2)) : F → ℝ :=
        cnRule μ γ δ
          (Lr ((halfSumEquiv 2).symm (.inl k)))
          (Lr ((halfSumEquiv 2).symm (.inr k)))
      let χL := mRepDecode μ γ δ 2 lL
      let lR (k : Fin (2 ^ 2)) : F → ℝ :=
        vnUpdate μ γ δ (χL k)
          (Lr ((halfSumEquiv 2).symm (.inl k)))
          (Lr ((halfSumEquiv 2).symm (.inr k)))
      upwardCombine μ γ δ χL (mSpcDecode μ γ δ 2 (by decide) lR) := by
  unfold typeVSourceDecode
  rfl

/-- Fast Type-V node decoder (Section IV.I, Eqs. 40–42): accumulates the length-`8` LLR matrix
`gmRepSourceLLR μ γ δ s 3 hs L`, runs `typeVSourceDecode`, and scales block `i / 8` by
`polarLastRow μ γ δ (s - 3)`. -/
noncomputable def typeVDecode [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s : ℕ) (hs : 3 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) : F :=
  let k : Fin (2 ^ (s - 3)) := ⟨i.1 / 8, by
    change i.1 / 2 ^ 3 < 2 ^ (s - 3)
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    have hpow : 2 ^ (s - 3) * 2 ^ 3 = 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [hpow]; exact i.isLt⟩
  let j : Fin (2 ^ 3) := ⟨i.1 % 8, Nat.mod_lt _ (by decide)⟩
  polarLastRow μ γ δ (s - 3) k *
    typeVSourceDecode cnRule μ γ δ (gmRepSourceLLR μ γ δ s 3 hs L) j

theorem typeVDecode_def [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s : ℕ) (hs : 3 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) :
    typeVDecode cnRule μ γ δ s hs L i =
      polarLastRow μ γ δ (s - 3)
        ⟨i.1 / 8, by
          change i.1 / 2 ^ 3 < 2 ^ (s - 3)
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          have hpow : 2 ^ (s - 3) * 2 ^ 3 = 2 ^ s := by rw [← pow_add]; congr 1; omega
          rw [hpow]; exact i.isLt⟩ *
        typeVSourceDecode cnRule μ γ δ (gmRepSourceLLR μ γ δ s 3 hs L)
          ⟨i.1 % 8, Nat.mod_lt _ (by decide)⟩ := by
  unfold typeVDecode
  rfl

/-- For `3 < s`, `typeVDecode` is definitionally `gmRepDecode` specialized to `s' = 3` and
`typeVSourceDecode`. -/
@[simp]
theorem typeVDecode_eq_gmRepDecode [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s : ℕ) (hs : 3 < s) (L : Fin (2 ^ s) → (F → ℝ)) :
    typeVDecode cnRule μ γ δ s hs.le L =
      gmRepDecode μ γ δ s 3 hs (typeVSourceDecode cnRule μ γ δ) L := by
  rfl

@[simp]
theorem typeVDecode_block_apply [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s : ℕ) (hs : 3 ≤ s) (L : Fin (2 ^ s) → (F → ℝ))
    (k : Fin (2 ^ (s - 3))) (j : Fin (2 ^ 3)) :
    typeVDecode cnRule μ γ δ s hs L ⟨8 * k.1 + j.1, block_idx_lt hs k j⟩ =
      polarLastRow μ γ δ (s - 3) k *
        typeVSourceDecode cnRule μ γ δ (gmRepSourceLLR μ γ δ s 3 hs L) j := by
  rw [typeVDecode_def]
  have hj : j.1 < 8 := j.isLt
  have hdiv : (8 * k.1 + j.1) / 8 = k.1 := by omega
  have hmod : (8 * k.1 + j.1) % 8 = j.1 := by omega
  congr 2
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

end TypeVNode

section GMRepSpecializations

/-- **Remark 4 (Type-I case)**: Every Type-I node at level `1 < s` is a GM-REP node with Rate-1
source level `s' = 1` (at `s = 1`, the Type-I node already coincides with the length-`2` Rate-1
source node itself). -/
theorem isTypeINode_imp_isGMRepNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (ht1 : IsTypeINode infoSet ν s) (hs : 1 < s) :
    IsGMRepNode infoSet ν s 1 := by
  obtain ⟨_, hact⟩ := isTypeINode_iff.mp ht1
  refine isGMRepNode_iff.mpr ⟨hs, fun i hi ↦ ?_⟩
  rw [hact] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
  rcases hi with h | h <;> omega

/-- **Remark 4 (Type-II case)**: Every Type-II node at level `2 < s` is a GM-REP node with M-SPC
source level `s' = 2` (at `s = 2`, the Type-II node already coincides with the length-`4` M-SPC
source node itself). -/
theorem isTypeIINode_imp_isGMRepNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (ht2 : IsTypeIINode infoSet ν s) (hs : 2 < s) :
    IsGMRepNode infoSet ν s 2 := by
  obtain ⟨_, hact⟩ := isTypeIINode_iff.mp ht2
  have hpow4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs.le
  refine isGMRepNode_iff.mpr ⟨hs, fun i hi ↦ ?_⟩
  rw [hact] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
  rcases hi with h | h | h <;> omega

/-- **Remark 4 (Type-V case)**: Every Type-V node at level `3 < s` is a GM-REP node with
concatenated `(M-REP)-(M-SPC)` source level `s' = 3` (at `s = 3`, the Type-V node already
coincides with the length-`8` source node itself). -/
theorem isTypeVNode_imp_isGMRepNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (ht5 : IsTypeVNode infoSet ν s) (hs : 3 < s) :
    IsGMRepNode infoSet ν s 3 := by
  obtain ⟨_, hact⟩ := isTypeVNode_iff.mp ht5
  have hpow8 : 8 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs.le
  refine isGMRepNode_iff.mpr ⟨hs, fun i hi ↦ ?_⟩
  rw [hact] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
  rcases hi with h | h | h | h <;> omega

end GMRepSpecializations

end Papers.arxiv_2401_07433

