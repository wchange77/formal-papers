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

public import Papers.arxiv_2401_07433.CompositeSpecialNodes

/-!
# Parity-Check Composite Special Nodes: GM-PC, Type-III, and Type-IV

This module formalizes Sections IV.G, IV.H, and IV.K of Farsiabi et al. (`arXiv:2401.07433v1`),
covering the parity-check composite and generalized special nodes of $2 \times 2$-kernel
non-binary polar codes:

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

section GMPCNode

variable {F : Type*}

private lemma mem_frozenNodeSet_leftmost_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s s' : ℕ} (hs' : s' ≤ s) (j : Fin (2 ^ s')) :
    j ∈ frozenNodeSet infoSet (2 ^ (s - s') * ν) s' ↔
      ⟨j.1, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide) hs')⟩ ∈
        frozenNodeSet infoSet ν s := by
  rw [mem_frozenNodeSet_iff, mem_frozenNodeSet_iff]
  have hpow : 2 ^ s' * (2 ^ (s - s') * ν) = 2 ^ s * ν := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hs']
  have heq : 2 ^ s' * (2 ^ (s - s') * ν) + j.1 = 2 ^ s * ν + j.1 := by rw [hpow]
  constructor <;> rintro ⟨hlt, hm⟩
  · refine ⟨by simp only; omega, fun h ↦ hm ?_⟩
    convert h using 1
    exact Fin.ext heq
  · refine ⟨by simp only at hlt; omega, fun h ↦ hm ?_⟩
    convert h using 1
    exact Fin.ext heq.symm

/-- **Section IV.K**: A node `(ν, s)` is a generalized multiplicative parity-check (GM-PC) node
with leftmost parity descendant at level `s' < s` if every frozen index of `(ν, s)` lies in
`[0, 2^s' - 1]` (equivalently, all right descendants down to level `s'` are Rate-1 nodes). -/
def IsGMPCNode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s s' : ℕ) : Prop :=
  s' < s ∧ ∀ i : Fin (2 ^ s), i ∈ frozenNodeSet infoSet ν s → i.1 < 2 ^ s'

theorem isGMPCNode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s s' : ℕ} :
    IsGMPCNode infoSet ν s s' ↔
      s' < s ∧ ∀ i : Fin (2 ^ s), i ∈ frozenNodeSet infoSet ν s → i.1 < 2 ^ s' := by
  unfold IsGMPCNode
  exact Iff.rfl

/-- Recursive binary-tree characterization of `IsGMPCNode` (Fig. 3b): `(ν, s + 1)` is a GM-PC
node with parity level `s'` iff its right child `(2 * ν + 1, s)` is Rate-1 and either `s = s'`
(so the left child `(2 * ν, s)` is the parity node itself) or `(2 * ν, s)` is a GM-PC node with
parity level `s'`. -/
theorem isGMPCNode_succ_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s s' : ℕ} :
    IsGMPCNode infoSet ν (s + 1) s' ↔
      IsRate1Node infoSet (2 * ν + 1) s ∧ (s = s' ∨ IsGMPCNode infoSet (2 * ν) s s') := by
  rw [isGMPCNode_iff, isRate1Node_iff]
  constructor
  · rintro ⟨hlt, hfroz⟩
    have hs'_le : s' ≤ s := by omega
    have hpow_le : 2 ^ s' ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs'_le
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_, ?_⟩
    · have hj' := hfroz _ ((mem_frozenNodeSet_right_iff j).mp hj)
      rw [halfSumEquiv_symm_inr] at hj'
      omega
    · rcases eq_or_lt_of_le hs'_le with rfl | hlt'
      · exact Or.inl rfl
      · refine Or.inr (isGMPCNode_iff.mpr ⟨hlt', fun j hj ↦ ?_⟩)
        have hj' := hfroz _ ((mem_frozenNodeSet_left_iff j).mp hj)
        rw [halfSumEquiv_symm_inl] at hj'
        exact hj'
  · rintro ⟨h1, hL⟩
    have hs'_le : s' ≤ s := by
      rcases hL with rfl | hg
      · exact le_rfl
      · exact (isGMPCNode_iff.mp hg).1.le
    refine ⟨by omega, fun x hx ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (halfSumEquiv s).symm.surjective x
    cases y with
    | inl j =>
      rw [halfSumEquiv_symm_inl]
      rcases hL with rfl | hg
      · exact j.isLt
      · exact (isGMPCNode_iff.mp hg).2 j ((mem_frozenNodeSet_left_iff j).mpr hx)
    | inr j =>
      have hj : j ∈ frozenNodeSet infoSet (2 * ν + 1) s :=
        (mem_frozenNodeSet_right_iff j).mpr hx
      rw [h1] at hj
      exact (Finset.notMem_empty _ hj).elim

/-- At a valid GM-PC node `(ν, s)` with parity level `s'`, every leaf at local offset `2^s' ≤ i`
belongs to `infoSet` (all right descendants down to level `s'` are Rate-1). -/
theorem gmPc_leaf_mem_infoSet {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s s' : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (hgmpc : IsGMPCNode infoSet ν s s')
    {i : Fin (2 ^ s)} (hi : 2 ^ s' ≤ i.1) :
    ⟨2 ^ s * ν + i.1, node_leaf_lt hsn hν i⟩ ∈ infoSet := by
  by_contra hnot
  have hf : i ∈ frozenNodeSet infoSet ν s :=
    mem_frozenNodeSet_iff.mpr ⟨node_leaf_lt hsn hν i, hnot⟩
  have hlt := (isGMPCNode_iff.mp hgmpc).2 i hf
  omega

/-- Repaired block-size-$2^{s'}$ weight vector $\overline{\overline{\mathbf{g}}}$ for a GM-PC node:
entry `m` equals `polarInvFirstCol μ γ δ (s - s') ⟨m / 2^s', ...⟩` (each entry of
$\mathbf{g}_0^{(s - s')^{-1}}$ repeated $2^{s'}$ times for total length $2^{s - s'} \cdot 2^{s'}
= 2^s$, repairing the typo $\mathbf{1}_{2^{s - s'} \times 1}$ at `NBPC_fastSCDec.tex` L661). -/
def gmpcWeights [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' ≤ s) (m : Fin (2 ^ s)) : F :=
  polarInvFirstCol μ γ δ (s - s') ⟨m.1 / 2 ^ s', by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
    have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [hpow]; exact m.isLt⟩

theorem gmpcWeights_def [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' ≤ s) (m : Fin (2 ^ s)) :
    gmpcWeights μ γ δ s s' hs' m =
      polarInvFirstCol μ γ δ (s - s') ⟨m.1 / 2 ^ s', by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
        have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by rw [← pow_add]; congr 1; omega
        rw [hpow]; exact m.isLt⟩ := by
  unfold gmpcWeights
  rfl

@[simp]
theorem gmpcWeights_block_apply [Field F] (μ γ δ : F) (s s' : ℕ) (hs' : s' ≤ s)
    (k : Fin (2 ^ (s - s'))) (j : Fin (2 ^ s')) :
    gmpcWeights μ γ δ s s' hs' ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs' k j⟩ =
      polarInvFirstCol μ γ δ (s - s') k := by
  rw [gmpcWeights_def]
  congr 1
  ext
  dsimp only
  rw [Nat.mul_add_div (Nat.two_pow_pos s'), Nat.div_eq_of_lt j.isLt, add_zero]

private theorem gmPc_projection_sum_add [Field F] {n : ℕ}
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (u : Fin (2 ^ n) → F) {s' : ℕ} :
    ∀ (d : ℕ) (ν : ℕ) (hsn : s' + d ≤ n) (hν : ν < 2 ^ (n - (s' + d))) (j : Fin (2 ^ s')),
      ∑ k : Fin (2 ^ d),
        polarInvFirstCol μ γ δ d k *
          nodeCodeword μ γ δ u ν (s' + d) hsn hν
            ⟨2 ^ s' * k.1 + j.1, by
              have hk := k.isLt; have hj := j.isLt
              have hp : 2 ^ (s' + d) = 2 ^ s' * 2 ^ d := pow_add 2 s' d
              nlinarith⟩ =
        nodeCodeword μ γ δ u (2 ^ d * ν) s' (by omega)
          (by
            have hle : s' ≤ s' + d := Nat.le_add_right s' d
            have hl := leftmost_descendant_lt hle hsn hν
            simpa [Nat.add_sub_cancel_left] using hl) j := by
  intro d
  induction d with
  | zero =>
    intro ν hsn hν j
    have h0 : polarInvFirstCol μ γ δ 0 0 = 1 := by
      rw [polarInvFirstCol_def, polarGenInv_def, kronPowFin_zero]
      rfl
    have huniq : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by decide
    rw [huniq, Finset.sum_singleton, h0, one_mul]
    simp only [Nat.add_zero, Fin.val_zero, mul_zero, zero_add]
    congr 1
    omega
  | succ d ih =>
    intro ν hsn hν j
    have hm_n : s' + d ≤ n := by omega
    have hνL := child_lt_left hsn hν
    have hνR := child_lt_right hsn hν
    rw [← Equiv.sum_comp (halfSumEquiv d).symm, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    have hterm : ∀ r : Fin (2 ^ d),
        (let k0 := (halfSumEquiv d).symm (.inl r)
         let k1 := (halfSumEquiv d).symm (.inr r)
         polarInvFirstCol μ γ δ (d + 1) k0 *
           nodeCodeword μ γ δ u ν ((s' + d) + 1) hsn hν
             ⟨2 ^ s' * k0.1 + j.1, by
               have hk := k0.isLt; have hj := j.isLt
               have hp : 2 ^ ((s' + d) + 1) = 2 ^ s' * 2 ^ (d + 1) := by
                 rw [← pow_add, Nat.add_assoc]
               nlinarith⟩ +
         polarInvFirstCol μ γ δ (d + 1) k1 *
           nodeCodeword μ γ δ u ν ((s' + d) + 1) hsn hν
             ⟨2 ^ s' * k1.1 + j.1, by
               have hk := k1.isLt; have hj := j.isLt
               have hp : 2 ^ ((s' + d) + 1) = 2 ^ s' * 2 ^ (d + 1) := by
                 rw [← pow_add, Nat.add_assoc]
               nlinarith⟩) =
        polarInvFirstCol μ γ δ d r *
          nodeCodeword μ γ δ u (2 * ν) (s' + d) hm_n hνL
            ⟨2 ^ s' * r.1 + j.1, by
              have hr := r.isLt; have hj := j.isLt
              have hp : 2 ^ (s' + d) = 2 ^ s' * 2 ^ d := pow_add 2 s' d
              nlinarith⟩ := by
      intro r
      dsimp only
      let y : Fin (2 ^ (s' + d)) := ⟨2 ^ s' * r.1 + j.1, by
        have hr := r.isLt; have hj := j.isLt
        have hp : 2 ^ (s' + d) = 2 ^ s' * 2 ^ d := pow_add 2 s' d
        nlinarith⟩
      have hsplit_inl1 : (bitSplitEquiv d ((halfSumEquiv d).symm (.inl r))).1 = 0 := by
        ext; simp only [bitSplitEquiv_fst_val, halfSumEquiv_symm_inl]
        exact Nat.div_eq_of_lt r.isLt
      have hsplit_inl2 : (bitSplitEquiv d ((halfSumEquiv d).symm (.inl r))).2 = r := by
        ext; simp only [bitSplitEquiv_snd_val, halfSumEquiv_symm_inl]
        exact Nat.mod_eq_of_lt r.isLt
      have hsplit_inr1 : (bitSplitEquiv d ((halfSumEquiv d).symm (.inr r))).1 = 1 := by
        ext; simp only [bitSplitEquiv_fst_val, halfSumEquiv_symm_inr, Fin.val_one]
        have hm : 2 ^ d + r.1 = 2 ^ d * 1 + r.1 := by ring
        rw [hm, Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt r.isLt, add_zero]
      have hsplit_inr2 : (bitSplitEquiv d ((halfSumEquiv d).symm (.inr r))).2 = r := by
        ext; simp only [bitSplitEquiv_snd_val, halfSumEquiv_symm_inr]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
      have hidx0 : (⟨2 ^ s' * ((halfSumEquiv d).symm (.inl r)).1 + j.1, by
          have hk := ((halfSumEquiv d).symm (.inl r)).isLt; have hj := j.isLt
          have hp : 2 ^ ((s' + d) + 1) = 2 ^ s' * 2 ^ (d + 1) := by
            rw [← pow_add, Nat.add_assoc]
          nlinarith⟩ : Fin (2 ^ ((s' + d) + 1))) = (halfSumEquiv (s' + d)).symm (.inl y) := by
        ext
        simp [halfSumEquiv_symm_inl, y]
      have hidx1 : (⟨2 ^ s' * ((halfSumEquiv d).symm (.inr r)).1 + j.1, by
          have hk := ((halfSumEquiv d).symm (.inr r)).isLt; have hj := j.isLt
          have hp : 2 ^ ((s' + d) + 1) = 2 ^ s' * 2 ^ (d + 1) := by
            rw [← pow_add, Nat.add_assoc]
          nlinarith⟩ : Fin (2 ^ ((s' + d) + 1))) = (halfSumEquiv (s' + d)).symm (.inr y) := by
        ext
        simp only [halfSumEquiv_symm_inr, y]
        rw [pow_add 2 s' d]
        ring
      rw [polarInvFirstCol_succ, polarInvFirstCol_succ, hsplit_inl1, hsplit_inl2,
        hsplit_inr1, hsplit_inr2, hidx0, hidx1, nodeCodeword_succ_eq_upwardCombine,
        upwardCombine_symm_inl, upwardCombine_symm_inr]
      have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h1ne0]
      field_simp [hμ, hδ]
      ring
    refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ hterm r) ?_
    rw [ih (2 * ν) hm_n hνL j]
    congr 1
    rw [pow_succ]
    ring

private lemma polarInvFirstCol_cast [Field F] (μ γ δ : F) {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (k : Fin (2 ^ m₁)) :
    polarInvFirstCol μ γ δ m₁ k =
      polarInvFirstCol μ γ δ m₂ ⟨k.1, by simpa [hm] using k.isLt⟩ := by
  subst hm
  rfl

/-- Unconditional algebraic projection identity underlying Theorem 8: over ANY
field `F` (`μ, δ ≠ 0`) and for ANY input vector `u`, the weighted stride-`2^s'` sums of
`nodeCodeword μ γ δ u ν s` with `gmpcWeights` equal the codeword `nodeCodeword` of the leftmost
level-`s'` descendant `(2^(s - s') * ν, s')`. -/
theorem gmPc_projection_sum_eq [Field F] {n : ℕ}
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (u : Fin (2 ^ n) → F)
    {ν s s' : ℕ} (hs' : s' ≤ s) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (j : Fin (2 ^ s')) :
    ∑ k : Fin (2 ^ (s - s')),
      gmpcWeights μ γ δ s s' hs' ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs' k j⟩ *
        nodeCodeword μ γ δ u ν s hsn hν ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs' k j⟩ =
      nodeCodeword μ γ δ u (2 ^ (s - s') * ν) s'
        (le_trans hs' hsn) (leftmost_descendant_lt hs' hsn hν) j := by
  simp_rw [gmpcWeights_block_apply]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs'
  have hd : s' + d - s' = d := Nat.add_sub_cancel_left s' d
  let e : Fin (2 ^ d) ≃ Fin (2 ^ (s' + d - s')) :=
    { toFun := fun k ↦ ⟨k.1, by simp only [hd]; exact k.isLt⟩
      invFun := fun k ↦ ⟨k.1, by convert k.isLt using 2; exact hd.symm⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  rw [← Equiv.sum_comp e]
  have hsum :
      (∑ k : Fin (2 ^ d),
        polarInvFirstCol μ γ δ (s' + d - s') (e k) *
          nodeCodeword μ γ δ u ν (s' + d) hsn hν
            ⟨2 ^ s' * (e k).1 + j.1, block_idx_lt hs' (e k) j⟩) =
      ∑ k : Fin (2 ^ d),
        polarInvFirstCol μ γ δ d k *
          nodeCodeword μ γ δ u ν (s' + d) hsn hν
            ⟨2 ^ s' * k.1 + j.1, by
              have hk := k.isLt; have hj := j.isLt
              have hp : 2 ^ (s' + d) = 2 ^ s' * 2 ^ d := pow_add 2 s' d
              nlinarith⟩ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hw := polarInvFirstCol_cast μ γ δ hd (e k)
    exact congrArg₂ (· * ·) hw rfl
  rw [hsum, gmPc_projection_sum_add hμ hδ u d ν hsn hν j]
  congr 1
  rw [hd]

/-- **Theorem 8**: At a valid GM-PC node `(ν, s)` with parity level `s' < s`
and polar input `u` (`IsPolarInput infoSet u`), (1) the `2^s'` stride-`2^s'` weighted sums of
`nodeCodeword μ γ δ u ν s` equal the parity-node codeword `nodeCodeword` at `(2^(s - s') * ν, s')`,
(2) all leaf positions of `(ν, s)` at offset `≥ 2^s'` are unconstrained information positions in
`infoSet`, and (3) every frozen leaf `< 2^s'` of the parity node has zero input symbol. -/
theorem gmPc_weighted_sum_eq [Field F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s s' : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (hgmpc : IsGMPCNode infoSet ν s s') :
    (∀ j : Fin (2 ^ s'),
      ∑ k : Fin (2 ^ (s - s')),
        gmpcWeights μ γ δ s s' (isGMPCNode_iff.mp hgmpc).1.le
            ⟨2 ^ s' * k.1 + j.1, block_idx_lt (isGMPCNode_iff.mp hgmpc).1.le k j⟩ *
          nodeCodeword μ γ δ u ν s hsn hν
            ⟨2 ^ s' * k.1 + j.1, block_idx_lt (isGMPCNode_iff.mp hgmpc).1.le k j⟩ =
        nodeCodeword μ γ δ u (2 ^ (s - s') * ν) s'
          (le_trans (isGMPCNode_iff.mp hgmpc).1.le hsn)
          (leftmost_descendant_lt (isGMPCNode_iff.mp hgmpc).1.le hsn hν) j) ∧
    (∀ i : Fin (2 ^ s), 2 ^ s' ≤ i.1 → ⟨2 ^ s * ν + i.1, node_leaf_lt hsn hν i⟩ ∈ infoSet) ∧
    (∀ j : Fin (2 ^ s'), j ∈ frozenNodeSet infoSet (2 ^ (s - s') * ν) s' →
      nodeInputSlice u (2 ^ (s - s') * ν) s'
        (le_trans (isGMPCNode_iff.mp hgmpc).1.le hsn)
        (leftmost_descendant_lt (isGMPCNode_iff.mp hgmpc).1.le hsn hν) j = 0) := by
  refine ⟨fun j ↦ gmPc_projection_sum_eq hμ hδ u (isGMPCNode_iff.mp hgmpc).1.le hsn hν j,
    fun i hi ↦ gmPc_leaf_mem_infoSet hsn hν hgmpc hi, fun j hj ↦ ?_⟩
  rw [nodeInputSlice_apply]
  apply (isPolarInput_iff.mp hu)
  intro hmem
  obtain ⟨_, hnot⟩ := mem_frozenNodeSet_iff.mp hj
  exact hnot hmem

/-- Iterated left-spine check-node LLR propagation from level `s` down to the parity node at level
`s' ≤ s` in a GM-PC node. -/
def gmPcParityLLR (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) : (s s' : ℕ) → s' ≤ s → (Fin (2 ^ s) → (F → ℝ)) → Fin (2 ^ s') → (F → ℝ)
  | 0, s', hs', L => fun j ↦
      L ⟨j.1, calc j.1 < 2 ^ s' := j.isLt
        _ = 2 ^ 0 := by congr 1; omega⟩
  | s + 1, s', hs', L =>
      if h : s' = s + 1 then
        fun j ↦ L ⟨j.1, calc j.1 < 2 ^ s' := j.isLt
          _ = 2 ^ (s + 1) := by rw [h]⟩
      else
        gmPcParityLLR cnRule μ γ δ s s' (by omega) fun k ↦
          cnRule μ γ δ
            (L ((halfSumEquiv s).symm (.inl k)))
            (L ((halfSumEquiv s).symm (.inr k)))

/-- Weighted coset SPC decoder for a length-`m` (`2 ≤ m`) equation $\sum_{k=0}^{m-1} w_k x_k = p$:
permutes LLR columns by `w_k`, shifts column `0` by `permAdd p`, runs `improvedNBSPCDecode`, and
inverts the shift and scaling. -/
noncomputable def gmPcCosetSPCDecode [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) (w : Fin m → F) (p : F) (L : Fin m → (F → ℝ)) (k : Fin m) : F :=
  let k0 : Fin m := ⟨0, by omega⟩
  let Lcoset : Fin m → (F → ℝ) := fun r ↦
    if r = k0 then permAdd p (permMul (w r) (L r)) else permMul (w r) (L r)
  let z : Fin m → F := improvedNBSPCDecode hm Lcoset
  (w k)⁻¹ * (if k = k0 then z k + p else z k)

theorem gmPcCosetSPCDecode_def [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) (w : Fin m → F) (p : F) (L : Fin m → (F → ℝ)) (k : Fin m) :
    gmPcCosetSPCDecode hm w p L k =
      let k0 : Fin m := ⟨0, by omega⟩
      let z := improvedNBSPCDecode hm fun r ↦
        if r = k0 then permAdd p (permMul (w r) (L r)) else permMul (w r) (L r)
      (w k)⁻¹ * (if k = k0 then z k + p else z k) := by
  unfold gmPcCosetSPCDecode
  rfl

/-- Over characteristic-`2` fields with nonzero weights `w`, `gmPcCosetSPCDecode` always satisfies
the target coset parity equation $\sum_{k=0}^{m-1} w_k \hat{x}_k = p$. -/
theorem sum_mul_gmPcCosetSPCDecode_eq [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {m : ℕ} (hm : 2 ≤ m) {w : Fin m → F} (hw : ∀ k, w k ≠ 0) (p : F)
    (L : Fin m → (F → ℝ)) :
    ∑ k : Fin m, w k * gmPcCosetSPCDecode hm w p L k = p := by
  let k0 : Fin m := ⟨0, by omega⟩
  let Lcoset : Fin m → (F → ℝ) := fun r ↦
    if r = k0 then permAdd p (permMul (w r) (L r)) else permMul (w r) (L r)
  let z : Fin m → F := improvedNBSPCDecode hm Lcoset
  have hz : ∑ k : Fin m, z k = 0 := by
    have hmem := improvedNBSPCDecode_mem_singleParityCheckCode hm Lcoset
    rwa [TauCeti.mem_singleParityCheckCode] at hmem
  have hcancel : ∀ k : Fin m,
      w k * gmPcCosetSPCDecode hm w p L k = (if k = k0 then z k + p else z k) := fun k ↦ by
    rw [gmPcCosetSPCDecode_def, ← mul_assoc, mul_inv_cancel₀ (hw k), one_mul]
  simp_rw [hcancel]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  simp only [↓reduceIte]
  have herase : ∑ x ∈ Finset.univ.erase k0, (if x = k0 then z x + p else z x) =
      ∑ x ∈ Finset.univ.erase k0, z x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : x ≠ k0 := (Finset.mem_erase.mp hx).1
    simp [hne]
  rw [herase, add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ k0), hz, zero_add]

/-- Fast GM-PC node decoder (Section IV.K and Section VI): propagates LLRs to the parity node via
`gmPcParityLLR`, decodes the parity estimate via `parityDecode`, and solves the `2^s'` parallel
length-`2^(s - s')` weighted coset SPC equations via `gmPcCosetSPCDecode`. -/
noncomputable def gmPcDecode [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s s' : ℕ) (hs' : s' < s)
    (parityDecode : (Fin (2 ^ s') → (F → ℝ)) → (Fin (2 ^ s') → F))
    (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) : F :=
  let parityEst := parityDecode (gmPcParityLLR cnRule μ γ δ s s' hs'.le L)
  have hm : 2 ≤ 2 ^ (s - s') := by
    have h1 : 2 ^ 1 ≤ 2 ^ (s - s') := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let j : Fin (2 ^ s') := ⟨i.1 % 2 ^ s', Nat.mod_lt _ (Nat.two_pow_pos s')⟩
  let k : Fin (2 ^ (s - s')) := ⟨i.1 / 2 ^ s', by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
    have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [hpow]; exact i.isLt⟩
  gmPcCosetSPCDecode hm (polarInvFirstCol μ γ δ (s - s')) (parityEst j)
    (fun r ↦ L ⟨2 ^ s' * r.1 + j.1, block_idx_lt hs'.le r j⟩) k

@[simp]
theorem gmPcDecode_block_apply [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s s' : ℕ) (hs' : s' < s)
    (parityDecode : (Fin (2 ^ s') → (F → ℝ)) → (Fin (2 ^ s') → F))
    (L : Fin (2 ^ s) → (F → ℝ)) (k : Fin (2 ^ (s - s'))) (j : Fin (2 ^ s')) :
    gmPcDecode cnRule μ γ δ s s' hs' parityDecode L
        ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs'.le k j⟩ =
      gmPcCosetSPCDecode
        (by
          have h1 : 2 ^ 1 ≤ 2 ^ (s - s') := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
        (polarInvFirstCol μ γ δ (s - s'))
        (parityDecode (gmPcParityLLR cnRule μ γ δ s s' hs'.le L) j)
        (fun r ↦ L ⟨2 ^ s' * r.1 + j.1, block_idx_lt hs'.le r j⟩) k := by
  unfold gmPcDecode
  have hdiv : (2 ^ s' * k.1 + j.1) / 2 ^ s' = k.1 := by
    rw [Nat.mul_add_div (Nat.two_pow_pos s'), Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (2 ^ s' * k.1 + j.1) % 2 ^ s' = j.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hj_eq : (⟨(2 ^ s' * k.1 + j.1) % 2 ^ s',
      Nat.mod_lt _ (Nat.two_pow_pos s')⟩ : Fin (2 ^ s')) = j := Fin.ext hmod
  have hk_eq : (⟨(2 ^ s' * k.1 + j.1) / 2 ^ s', by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s')]
      have hpow : 2 ^ (s - s') * 2 ^ s' = 2 ^ s := by rw [← pow_add]; congr 1; omega
      rw [hpow]; exact block_idx_lt hs'.le k j⟩ : Fin (2 ^ (s - s'))) = k := Fin.ext hdiv
  dsimp only
  rw [hj_eq]
  congr 1
  ext r
  simp only [hmod]

/-- Over characteristic-`2` fields (`μ, γ, δ ≠ 0`), the output of `gmPcDecode` satisfies all
`2^s'` weighted GM-PC parity equations against the decoded parity estimate. -/
theorem gmPcDecode_weighted_sum_eq [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (s s' : ℕ) (hs' : s' < s)
    (parityDecode : (Fin (2 ^ s') → (F → ℝ)) → (Fin (2 ^ s') → F))
    (L : Fin (2 ^ s) → (F → ℝ)) (j : Fin (2 ^ s')) :
    ∑ k : Fin (2 ^ (s - s')),
      gmpcWeights μ γ δ s s' hs'.le ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs'.le k j⟩ *
        gmPcDecode cnRule μ γ δ s s' hs' parityDecode L
          ⟨2 ^ s' * k.1 + j.1, block_idx_lt hs'.le k j⟩ =
      parityDecode (gmPcParityLLR cnRule μ γ δ s s' hs'.le L) j := by
  simp_rw [gmpcWeights_block_apply, gmPcDecode_block_apply]
  exact sum_mul_gmPcCosetSPCDecode_eq _ (polarInvFirstCol_ne_zero hμ hγ hδ (s - s')) _ _

end GMPCNode

section TypeIIINode

variable {F : Type*}

/-- **Section IV.G**: A node `(ν, s)` (`2 ≤ s`) is a Type-III node if
`frozenNodeSet infoSet ν s = {0, 1}`. -/
def IsTypeIIINode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  ∃ hs : 2 ≤ s,
    frozenNodeSet infoSet ν s =
      {⟨0, Nat.two_pow_pos s⟩,
       ⟨1, by have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs; omega⟩}

theorem isTypeIIINode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsTypeIIINode infoSet ν s ↔
      ∃ hs : 2 ≤ s,
        frozenNodeSet infoSet ν s =
          {⟨0, Nat.two_pow_pos s⟩,
           ⟨1, by have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs; omega⟩} := by
  unfold IsTypeIIINode
  exact Iff.rfl

/-- For any valid Type-III node `(ν, s)`, its leftmost level-`1` parity descendant
`(2^(s - 1) * ν, 1)` is a Rate-0 node (`IsRate0Node`). -/
theorem typeIII_parity_isRate0Node {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (ht3 : IsTypeIIINode infoSet ν s) :
    IsRate0Node infoSet (2 ^ (s - 1) * ν) 1 := by
  obtain ⟨hs, hfroz⟩ := isTypeIIINode_iff.mp ht3
  rw [isRate0Node_iff, Finset.eq_empty_iff_forall_notMem]
  have hs1 : 1 ≤ s := by omega
  have hs1_n : 1 ≤ n := le_trans hs1 hsn
  have hν1 := leftmost_descendant_lt hs1 hsn hν
  intro j hj
  have hnf := (mem_frozenNodeSet_iff_notMem_activeNodeSet hs1_n hν1 j).not.mpr (not_not.mpr hj)
  rw [mem_frozenNodeSet_leftmost_iff hs1 j, hfroz] at hnf
  fin_cases j <;> simp at hnf

/-- **Theorem 4 (even slice)**: At a Type-III node `(ν, s + 1)` over any field `F`
(`μ, δ ≠ 0`), `diag(g_0^{(s)^{-1}}) *ᵥ evenSlice c` belongs to
`TauCeti.singleParityCheckCode F (Fin (2 ^ s))`. -/
theorem typeIII_even_mem_spc [Field F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s + 1 ≤ n)
    (hν : ν < 2 ^ (n - (s + 1))) (ht3 : IsTypeIIINode infoSet ν (s + 1)) :
    (Matrix.diagonal (polarInvFirstCol μ γ δ s) *ᵥ
      evenSlice (nodeCodeword μ γ δ u ν (s + 1) hsn hν)) ∈
        TauCeti.singleParityCheckCode F (Fin (2 ^ s)) := by
  obtain ⟨hs2, _⟩ := isTypeIIINode_iff.mp ht3
  have hs1 : 1 ≤ s + 1 := by omega
  have hc0 := nodeCodeword_eq_zero_of_isRate0Node hu μ γ δ (le_trans hs1 hsn)
    (leftmost_descendant_lt hs1 hsn hν) (typeIII_parity_isRate0Node hsn hν ht3)
  have hproj := gmPc_projection_sum_eq (γ := γ) hμ hδ u hs1 hsn hν (0 : Fin (2 ^ 1))
  rw [hc0, Pi.zero_apply] at hproj
  rw [TauCeti.mem_singleParityCheckCode]
  have hw : ∀ x : Fin (2 ^ s),
      gmpcWeights μ γ δ (s + 1) 1 hs1
          ⟨2 ^ 1 * x.1 + (0 : Fin (2 ^ 1)).1, block_idx_lt hs1 x (0 : Fin (2 ^ 1))⟩ =
        polarInvFirstCol μ γ δ s x := fun x ↦ by
    rw [gmpcWeights_block_apply]
    exact polarInvFirstCol_cast μ γ δ (Nat.add_sub_cancel s 1) x
  simp_rw [hw] at hproj
  simpa [Matrix.mulVec_diagonal, evenSlice_apply] using hproj

/-- **Theorem 4 (odd slice)**: At a Type-III node `(ν, s + 1)` over any field `F`
(`μ, δ ≠ 0`), `diag(g_0^{(s)^{-1}}) *ᵥ oddSlice c` belongs to
`TauCeti.singleParityCheckCode F (Fin (2 ^ s))`. -/
theorem typeIII_odd_mem_spc [Field F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s + 1 ≤ n)
    (hν : ν < 2 ^ (n - (s + 1))) (ht3 : IsTypeIIINode infoSet ν (s + 1)) :
    (Matrix.diagonal (polarInvFirstCol μ γ δ s) *ᵥ
      oddSlice (nodeCodeword μ γ δ u ν (s + 1) hsn hν)) ∈
        TauCeti.singleParityCheckCode F (Fin (2 ^ s)) := by
  obtain ⟨hs2, _⟩ := isTypeIIINode_iff.mp ht3
  have hs1 : 1 ≤ s + 1 := by omega
  have hc0 := nodeCodeword_eq_zero_of_isRate0Node hu μ γ δ (le_trans hs1 hsn)
    (leftmost_descendant_lt hs1 hsn hν) (typeIII_parity_isRate0Node hsn hν ht3)
  have hproj := gmPc_projection_sum_eq (γ := γ) hμ hδ u hs1 hsn hν (1 : Fin (2 ^ 1))
  rw [hc0, Pi.zero_apply] at hproj
  rw [TauCeti.mem_singleParityCheckCode]
  have hw : ∀ x : Fin (2 ^ s),
      gmpcWeights μ γ δ (s + 1) 1 hs1
          ⟨2 ^ 1 * x.1 + (1 : Fin (2 ^ 1)).1, block_idx_lt hs1 x (1 : Fin (2 ^ 1))⟩ =
        polarInvFirstCol μ γ δ s x := fun x ↦ by
    rw [gmpcWeights_block_apply]
    exact polarInvFirstCol_cast μ γ δ (Nat.add_sub_cancel s 1) x
  simp_rw [hw] at hproj
  simpa [Matrix.mulVec_diagonal, oddSlice_apply] using hproj

/-- Fast Type-III node decoder (Section IV.G): runs two parallel length-`2^s` M-SPC decoders on
`evenSlice L` and `oddSlice L` and interleaves their outputs via `evenOddEquiv`. -/
noncomputable def typeIIIDecode [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 1 ≤ s) (L : Fin (2 ^ (s + 1)) → (F → ℝ))
    (i : Fin (2 ^ (s + 1))) : F :=
  Sum.elim (mSpcDecode μ γ δ s hs (evenSlice L)) (mSpcDecode μ γ δ s hs (oddSlice L))
    ((evenOddEquiv s).symm i)

@[simp]
theorem typeIIIDecode_even [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 1 ≤ s) (L : Fin (2 ^ (s + 1)) → (F → ℝ)) :
    evenSlice (typeIIIDecode μ γ δ s hs L) = mSpcDecode μ γ δ s hs (evenSlice L) := by
  ext j
  rw [evenSlice_apply]
  unfold typeIIIDecode
  rw [← evenOddEquiv_inl s j, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem typeIIIDecode_odd [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 1 ≤ s) (L : Fin (2 ^ (s + 1)) → (F → ℝ)) :
    oddSlice (typeIIIDecode μ γ δ s hs L) = mSpcDecode μ γ δ s hs (oddSlice L) := by
  ext j
  rw [oddSlice_apply]
  unfold typeIIIDecode
  rw [← evenOddEquiv_inr s j, Equiv.symm_apply_apply]
  rfl

/-- Over characteristic-`2` fields (`μ, γ, δ ≠ 0`), both normalized even and odd slices of
`typeIIIDecode` belong to `TauCeti.singleParityCheckCode F (Fin (2 ^ s))`. -/
theorem norm_typeIIIDecode_slices_mem_spc [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (s : ℕ) (hs : 1 ≤ s)
    (L : Fin (2 ^ (s + 1)) → (F → ℝ)) :
    (Matrix.diagonal (polarInvFirstCol μ γ δ s) *ᵥ evenSlice (typeIIIDecode μ γ δ s hs L)) ∈
        TauCeti.singleParityCheckCode F (Fin (2 ^ s)) ∧
      (Matrix.diagonal (polarInvFirstCol μ γ δ s) *ᵥ oddSlice (typeIIIDecode μ γ δ s hs L)) ∈
        TauCeti.singleParityCheckCode F (Fin (2 ^ s)) := by
  rw [typeIIIDecode_even, typeIIIDecode_odd]
  exact ⟨norm_mSpcDecode_mem_singleParityCheckCode hμ hγ hδ s hs (evenSlice L),
    norm_mSpcDecode_mem_singleParityCheckCode hμ hγ hδ s hs (oddSlice L)⟩

end TypeIIINode

section TypeIVNode

variable {F : Type*}

/-- **Section IV.H**: A node `(ν, s)` (`2 ≤ s`) is a Type-IV node if
`frozenNodeSet infoSet ν s = {0, 1, 2}`. -/
def IsTypeIVNode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  ∃ hs : 2 ≤ s,
    frozenNodeSet infoSet ν s =
      {⟨0, Nat.two_pow_pos s⟩,
       ⟨1, by have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs; omega⟩,
       ⟨2, by have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs; omega⟩}

theorem isTypeIVNode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsTypeIVNode infoSet ν s ↔
      ∃ hs : 2 ≤ s,
        frozenNodeSet infoSet ν s =
          {⟨0, Nat.two_pow_pos s⟩,
           ⟨1, by have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs; omega⟩,
           ⟨2, by have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs; omega⟩} := by
  unfold IsTypeIVNode
  exact Iff.rfl

/-- Repaired block-size-`4` weight vector $\overline{\mathbf{g}}$ for a Type-IV node:
`typeIVWeights μ γ δ s hs = gmpcWeights μ γ δ s 2 hs` (repairing $\mathbf{1}_{N_s/4 \times 1}$
at `NBPC_fastSCDec.tex` L576 to $\mathbf{1}_{4 \times 1}$). -/
def typeIVWeights [Field F] (μ γ δ : F) (s : ℕ) (hs : 2 ≤ s) : Fin (2 ^ s) → F :=
  gmpcWeights μ γ δ s 2 hs

@[simp]
theorem typeIVWeights_block_apply [Field F] (μ γ δ : F) (s : ℕ) (hs : 2 ≤ s)
    (i : Fin (2 ^ (s - 2))) (k : Fin (2 ^ 2)) :
    typeIVWeights μ γ δ s hs ⟨4 * i.1 + k.1, block_idx_lt hs i k⟩ =
      polarInvFirstCol μ γ δ (s - 2) i :=
  gmpcWeights_block_apply μ γ δ s 2 hs i k

/-- For any valid Type-IV node `(ν, s)`, its leftmost level-`2` parity descendant
`(2^(s - 2) * ν, 2)` is a length-`4` M-REP node (`IsMRepNode`). -/
theorem typeIV_parity_isMRepNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (ht4 : IsTypeIVNode infoSet ν s) :
    IsMRepNode infoSet (2 ^ (s - 2) * ν) 2 := by
  obtain ⟨hs, hfroz⟩ := isTypeIVNode_iff.mp ht4
  rw [isMRepNode_iff]
  have hs2_n : 2 ≤ n := le_trans hs hsn
  have hν2 := leftmost_descendant_lt hs hsn hν
  ext j
  have hact_iff : j ∈ activeNodeSet infoSet (2 ^ (s - 2) * ν) 2 ↔
      j ∉ frozenNodeSet infoSet (2 ^ (s - 2) * ν) 2 := by
    rw [mem_frozenNodeSet_iff_notMem_activeNodeSet hs2_n hν2 j, not_not]
  rw [hact_iff, mem_frozenNodeSet_leftmost_iff hs j, hfroz]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  fin_cases j <;> simp

/-- **Theorem 5**: At a Type-IV node `(ν, s)` over any field `F` (`μ, δ ≠ 0`),
each of the `4` stride-`4` weighted sums of `nodeCodeword μ γ δ u ν s` equals
`polarLastRow μ γ δ 2 k * ρ` where `ρ = u_{2^s * ν + 3}` is the active symbol of the leftmost
length-`4` M-REP descendant. -/
theorem typeIV_weighted_sum_eq [Field F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (ht4 : IsTypeIVNode infoSet ν s) (k : Fin (2 ^ 2)) :
    ∑ i : Fin (2 ^ (s - 2)),
      typeIVWeights μ γ δ s (isTypeIVNode_iff.mp ht4).1
          ⟨4 * i.1 + k.1, block_idx_lt (isTypeIVNode_iff.mp ht4).1 i k⟩ *
        nodeCodeword μ γ δ u ν s hsn hν
          ⟨4 * i.1 + k.1, block_idx_lt (isTypeIVNode_iff.mp ht4).1 i k⟩ =
      polarLastRow μ γ δ 2 k *
        nodeInputSlice u (2 ^ (s - 2) * ν) 2
          (le_trans (isTypeIVNode_iff.mp ht4).1 hsn)
          (leftmost_descendant_lt (isTypeIVNode_iff.mp ht4).1 hsn hν) ⟨3, by decide⟩ := by
  have hs : 2 ≤ s := (isTypeIVNode_iff.mp ht4).1
  have hproj := gmPc_projection_sum_eq (γ := γ) hμ hδ u hs hsn hν k
  have hmrep := nodeCodeword_eq_smul_polarLastRow hu μ γ δ
    (le_trans hs hsn) (leftmost_descendant_lt hs hsn hν)
    (typeIV_parity_isMRepNode hsn hν ht4)
  change ∑ i : Fin (2 ^ (s - 2)),
    gmpcWeights μ γ δ s 2 hs ⟨2 ^ 2 * i.1 + k.1, block_idx_lt hs i k⟩ *
      nodeCodeword μ γ δ u ν s hsn hν ⟨2 ^ 2 * i.1 + k.1, block_idx_lt hs i k⟩ = _
  rw [hproj, hmrep, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Fast Type-IV node decoder (Section IV.H) for `2 < s`: specializes `gmPcDecode` to `s' = 2`
with leftmost length-`4` M-REP parity decoder `mRepDecode μ γ δ 2`. -/
noncomputable def typeIVDecode [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s : ℕ) (hs : 2 < s) (L : Fin (2 ^ s) → (F → ℝ)) : Fin (2 ^ s) → F :=
  gmPcDecode cnRule μ γ δ s 2 hs (mRepDecode μ γ δ 2) L

theorem typeIVDecode_def [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) (s : ℕ) (hs : 2 < s) (L : Fin (2 ^ s) → (F → ℝ)) :
    typeIVDecode cnRule μ γ δ s hs L =
      gmPcDecode cnRule μ γ δ s 2 hs (mRepDecode μ γ δ 2) L := by
  unfold typeIVDecode
  rfl

/-- Over characteristic-`2` fields (`μ, γ, δ ≠ 0`), `typeIVDecode` satisfies all `4` weighted
Type-IV parity equations against the decoded length-`4` M-REP parity vector. -/
theorem typeIVDecode_weighted_sum_eq [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (s : ℕ) (hs : 2 < s) (L : Fin (2 ^ s) → (F → ℝ)) (k : Fin (2 ^ 2)) :
    ∑ i : Fin (2 ^ (s - 2)),
      typeIVWeights μ γ δ s hs.le ⟨4 * i.1 + k.1, block_idx_lt hs.le i k⟩ *
        typeIVDecode cnRule μ γ δ s hs L ⟨4 * i.1 + k.1, block_idx_lt hs.le i k⟩ =
      mRepDecode μ γ δ 2 (gmPcParityLLR cnRule μ γ δ s 2 hs.le L) k :=
  gmPcDecode_weighted_sum_eq cnRule hμ hγ hδ s 2 hs (mRepDecode μ γ δ 2) L k

end TypeIVNode

section GMPCSpecializations

/-- **Remark 6 (Type-III case)**: Every Type-III node `(ν, s)` (`2 ≤ s`, so `1 < s` automatically)
is a GM-PC node with Rate-0 parity level `s' = 1`. -/
theorem isTypeIIINode_imp_isGMPCNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (ht3 : IsTypeIIINode infoSet ν s) :
    IsGMPCNode infoSet ν s 1 := by
  obtain ⟨hs, hfroz⟩ := isTypeIIINode_iff.mp ht3
  refine isGMPCNode_iff.mpr ⟨by omega, fun i hi ↦ ?_⟩
  rw [hfroz] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
  rcases hi with h | h <;> omega

/-- **Remark 6 (Type-IV case)**: Every Type-IV node at level `2 < s` is a GM-PC node with M-REP
parity level `s' = 2` (at `s = 2`, the Type-IV node already coincides with the length-`4` M-REP
parity node itself). -/
theorem isTypeIVNode_imp_isGMPCNode {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (ht4 : IsTypeIVNode infoSet ν s) (hs : 2 < s) :
    IsGMPCNode infoSet ν s 2 := by
  obtain ⟨_, hfroz⟩ := isTypeIVNode_iff.mp ht4
  refine isGMPCNode_iff.mpr ⟨hs, fun i hi ↦ ?_⟩
  rw [hfroz] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
  rcases hi with h | h | h <;> omega

end GMPCSpecializations

end Papers.arxiv_2401_07433
