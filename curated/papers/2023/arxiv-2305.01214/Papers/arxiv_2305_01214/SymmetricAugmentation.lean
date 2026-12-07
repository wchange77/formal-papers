module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Jannis Clausius, Stephan
   ten Brink, "Rate-Compatible Polar Codes for Automorphism Ensemble Decoding", arXiv:2305.01214
   (v1), https://arxiv.org/abs/2305.01214v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01214.BltaTheorem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Symmetric Code Augmentation, Orbits $\mathcal{D}_i$, and Dimension Granularity

This module formalizes Section III-A and the dimension-granularity impossibility result
(Abstract, Section III-A, Section VI) of Geiselhart, Clausius, and ten Brink (`arXiv:2305.01214v1`):

* **Proposition 1** (`proposition_one_stab_union_iff`, `proposition_one_blta_union_iff`,
  `main.tex:292-296`): stabilizer criterion for augmenting an $\mathbf{s}$-symmetric information
  set $\mathcal{I}_1$ by a disjoint index set $\mathcal{D}$.
* **Symmetric orbits $\mathcal{D}_i$** (`symmOrbit`, `main.tex:300`) and the exact orbit
  cardinality formula (`symmOrbit_card`, `main.tex:303`):
  $$|\mathcal{D}_i| = \prod_{j=0}^{m-1}
  \binom{s_j}{w_{\mathrm{h},\mathbf{s},j}(\hat{\mathbf{i}})}.$$
* **Impossibility of 1-bit granularity** (`no_one_bit_granular_symm_sequence`,
  `main.tex:149, 299, 458`): whenever a block profile $\mathbf{s}$ has at least one block of size
  $s_j \ge 2$, no nested sequence of $\mathbf{s}$-symmetric polar codes can realize every code
  dimension $K \in \{0, 1, \dots, 2^n\}$.

## Main declarations

* `Papers.arxiv_2305_01214.proposition_one_stab_union_iff`,
  `Papers.arxiv_2305_01214.proposition_one_blta_union_iff`: **Proposition 1** (`main.tex:292`).
* `Papers.arxiv_2305_01214.symmOrbit`, `Papers.arxiv_2305_01214.blockPositions`,
  `Papers.arxiv_2305_01214.blockHammingWeight`,
  `Papers.arxiv_2305_01214.symmOrbit_card`: orbits $\mathcal{D}_i$ under $P_{\mathbf{s}}$ and
  their product-of-binomials cardinality (`main.tex:300-305`).
* `Papers.arxiv_2305_01214.no_one_bit_granular_symm_sequence`: non-existence of a 1-bit granular
  nested sequence of $\mathbf{s}$-symmetric polar codes (`main.tex:149, 299, 458`).

## Source correspondence

* Abstract & Section VI (`main.tex:149, 458`): `no_one_bit_granular_symm_sequence`.
* Section III-A (`main.tex:287-307`): `proposition_one_stab_union_iff` (Proposition 1),
  `symmOrbit`, `blockHammingWeight`, `symmOrbit_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01214

/-! ### Proposition 1 (`main.tex:292-296`) -/

/-- **Proposition 1** (`main.tex:292-296`, stabilizer form): If
$\mathrm{Stab}(\mathcal{I}_1) \supseteq P_{\mathbf{s}}$ and
$\mathcal{D} \cap \mathcal{I}_1 = \varnothing$, then
$\mathrm{Stab}(\mathcal{I}_1 \cup \mathcal{D}) \supseteq P_{\mathbf{s}}$ if and only if
$\mathrm{Stab}(\mathcal{D}) \supseteq P_{\mathbf{s}}$. -/
theorem proposition_one_stab_union_iff {n : ℕ} {s : List ℕ}
    {I₁ D : Finset (Fin (2 ^ n))}
    (hstab₁ : blockPermSubgroup n s ≤ indexStab n I₁)
    (hdisj : Disjoint D I₁) :
    blockPermSubgroup n s ≤ indexStab n (I₁ ∪ D) ↔
      blockPermSubgroup n s ≤ indexStab n D := by
  constructor
  · intro hstab₂ σ hσ
    rw [mem_indexStab_iff]
    intro i hiD
    have hi₂ : i ∈ I₁ ∪ D := Finset.mem_union_right _ hiD
    have hmem₂ : digitPerm n σ i ∈ I₁ ∪ D :=
      (mem_indexStab_iff.mp (hstab₂ hσ)) i hi₂
    rcases Finset.mem_union.mp hmem₂ with hmem₁ | hmemD
    · have hinv_mem : digitPerm n σ⁻¹ (digitPerm n σ i) ∈ I₁ :=
        (mem_indexStab_iff.mp (hstab₁ ((blockPermSubgroup n s).inv_mem hσ))) _ hmem₁
      rw [digitPerm_inv] at hinv_mem
      have hi₁ : i ∈ I₁ := by simpa using hinv_mem
      exact absurd hi₁ (Finset.disjoint_left.mp hdisj hiD)
    · exact hmemD
  · intro hstabD σ hσ
    rw [mem_indexStab_iff]
    intro i hi₂
    rcases Finset.mem_union.mp hi₂ with hi₁ | hiD
    · exact Finset.mem_union_left _ ((mem_indexStab_iff.mp (hstab₁ hσ)) i hi₁)
    · exact Finset.mem_union_right _ ((mem_indexStab_iff.mp (hstabD hσ)) i hiD)

/-- **Proposition 1** (`main.tex:292-296`, polar-code symmetry form): Let
$\mathcal{I}_2 = \mathcal{I}_1 \cup \mathcal{D}$ ($\mathcal{D} \cap \mathcal{I}_1 = \varnothing$)
follow $\preccurlyeq$, with
$\mathrm{BLTA}(\mathbf{s}) \le \mathrm{Aut}_{\mathrm{aff}}(\mathcal{C}(\mathcal{I}_1))$.
Then $\mathrm{BLTA}(\mathbf{s}) \le \mathrm{Aut}_{\mathrm{aff}}(\mathcal{C}(\mathcal{I}_2))$ if
and only if $\mathrm{Stab}(\mathcal{D}) \supseteq P_{\mathbf{s}}$. -/
theorem proposition_one_blta_union_iff {n : ℕ} {s : List ℕ}
    {I₁ D : Finset (Fin (2 ^ n))}
    (hI₂ : CompliesWithPartialOrder n (I₁ ∪ D))
    (hblta₁ : bltaSubgroup n s ≤ affineAutGroup n (polarCode n I₁))
    (hdisj : Disjoint D I₁) :
    bltaSubgroup n s ≤ affineAutGroup n (polarCode n (I₁ ∪ D)) ↔
      blockPermSubgroup n s ≤ indexStab n D := by
  have hstab₁ : blockPermSubgroup n s ≤ indexStab n I₁ := by
    intro σ hσ
    rw [← digitPerm_mem_affineAutGroup_iff]
    exact hblta₁ ((digitPerm_mem_bltaSubgroup_iff σ).mpr hσ)
  have hiff2 : bltaSubgroup n s ≤ affineAutGroup n (polarCode n (I₁ ∪ D)) ↔
      blockPermSubgroup n s ≤ indexStab n (I₁ ∪ D) := by
    constructor
    · intro hblta₂ σ hσ
      rw [← digitPerm_mem_affineAutGroup_iff]
      exact hblta₂ ((digitPerm_mem_bltaSubgroup_iff σ).mpr hσ)
    · intro hstab₂ π hπ
      rw [mem_bltaSubgroup_iff] at hπ
      rcases hπ with ⟨A, b, rfl, hA_blt⟩
      obtain ⟨L₁, L₂, σ, hL₁, hL₂, rfl⟩ := lup_decomposition_gl n A
      have hL₁_aut := lta_mem_affineAutGroup hI₂ L₁ hL₁ b
      have hL₂_aut := lta_mem_affineAutGroup hI₂ L₂ hL₂ 0
      have hdecomp : affinePerm n (L₁ * permGLMatrix σ * L₂) b =
          affinePerm n L₁ b * digitPerm n σ * affinePerm n L₂ 0 := by
        rw [digitPerm_eq_affinePerm, affinePerm_mul, affinePerm_mul]
        simp [Matrix.mulVec_zero]
      have hσ_blta : digitPerm n σ ∈ bltaSubgroup n s := by
        have hL₁_blt : affinePerm n L₁ 0 ∈ bltaSubgroup n s := by
          rw [mem_bltaSubgroup_iff]
          exact ⟨L₁, 0, rfl, isBlockLowerTriangular_of_isLowerTriangular n s hL₁⟩
        have hL₂_blt : affinePerm n L₂ 0 ∈ bltaSubgroup n s := by
          rw [mem_bltaSubgroup_iff]
          exact ⟨L₂, 0, rfl, isBlockLowerTriangular_of_isLowerTriangular n s hL₂⟩
        have hdecomp0 : affinePerm n (L₁ * permGLMatrix σ * L₂) 0 =
            affinePerm n L₁ 0 * digitPerm n σ * affinePerm n L₂ 0 := by
          rw [digitPerm_eq_affinePerm, affinePerm_mul, affinePerm_mul]
          simp [Matrix.mulVec_zero]
        have heq : digitPerm n σ =
            (affinePerm n L₁ 0)⁻¹ * affinePerm n (L₁ * permGLMatrix σ * L₂) 0 *
              (affinePerm n L₂ 0)⁻¹ := by
          rw [hdecomp0]
          group
        rw [heq]
        refine (bltaSubgroup n s).mul_mem
          ((bltaSubgroup n s).mul_mem ((bltaSubgroup n s).inv_mem hL₁_blt) ?_)
          ((bltaSubgroup n s).inv_mem hL₂_blt)
        rw [mem_bltaSubgroup_iff]
        exact ⟨L₁ * permGLMatrix σ * L₂, 0, rfl, hA_blt⟩
      have hσ_aut : digitPerm n σ ∈ affineAutGroup n (polarCode n (I₁ ∪ D)) :=
        (digitPerm_mem_affineAutGroup_iff σ).mpr
          (hstab₂ ((digitPerm_mem_bltaSubgroup_iff σ).mp hσ_blta))
      rw [hdecomp]
      exact (affineAutGroup n (polarCode n (I₁ ∪ D))).mul_mem
        ((affineAutGroup n (polarCode n (I₁ ∪ D))).mul_mem hL₁_aut hσ_aut) hL₂_aut
  exact hiff2.trans (proposition_one_stab_union_iff hstab₁ hdisj)

/-! ### Orbits $\mathcal{D}_i$ under $P_{\mathbf{s}}$ (`main.tex:300`) -/

/-- The orbit $\mathcal{D}_i = \{f_\sigma(i) \mid \sigma \in P_{\mathbf{s}}\}$ of a channel index
$i \in \mathbb{Z}_{2^n}$ under $P_{\mathbf{s}}$ (`main.tex:300`). -/
noncomputable def symmOrbit (n : ℕ) (s : List ℕ) (i : Fin (2 ^ n)) : Finset (Fin (2 ^ n)) := by
  classical
  exact Finset.univ.filter fun j : Fin (2 ^ n) ↦
    ∃ σ ∈ blockPermSubgroup n s, digitPerm n σ i = j

theorem mem_symmOrbit_iff {n : ℕ} {s : List ℕ} {i j : Fin (2 ^ n)} :
    j ∈ symmOrbit n s i ↔ ∃ σ ∈ blockPermSubgroup n s, digitPerm n σ i = j := by
  unfold symmOrbit
  simp

theorem self_mem_symmOrbit (n : ℕ) (s : List ℕ) (i : Fin (2 ^ n)) :
    i ∈ symmOrbit n s i :=
  mem_symmOrbit_iff.mpr ⟨1, (blockPermSubgroup n s).one_mem, by simp [digitPerm_one]⟩

theorem symmOrbit_eq_of_mem {n : ℕ} {s : List ℕ} {i j : Fin (2 ^ n)}
    (hij : j ∈ symmOrbit n s i) :
    symmOrbit n s j = symmOrbit n s i := by
  obtain ⟨σ₀, hσ₀, rfl⟩ := mem_symmOrbit_iff.mp hij
  ext k
  simp only [mem_symmOrbit_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ * σ₀, (blockPermSubgroup n s).mul_mem hσ hσ₀, by rw [digitPerm_mul]; rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨σ * σ₀⁻¹, (blockPermSubgroup n s).mul_mem hσ ((blockPermSubgroup n s).inv_mem hσ₀), ?_⟩
    rw [digitPerm_mul, digitPerm_inv]
    simp

theorem symmOrbit_stab (n : ℕ) (s : List ℕ) (i : Fin (2 ^ n)) :
    blockPermSubgroup n s ≤ indexStab n (symmOrbit n s i) := by
  intro σ hσ
  rw [mem_indexStab_iff]
  intro j hj
  obtain ⟨τ, hτ, rfl⟩ := mem_symmOrbit_iff.mp hj
  exact mem_symmOrbit_iff.mpr
    ⟨σ * τ, (blockPermSubgroup n s).mul_mem hσ hτ, by rw [digitPerm_mul]; rfl⟩

theorem blockPermSubgroup_le_indexStab_iff_symmOrbit_subset {n : ℕ} {s : List ℕ}
    {I : Finset (Fin (2 ^ n))} :
    blockPermSubgroup n s ≤ indexStab n I ↔ ∀ i ∈ I, symmOrbit n s i ⊆ I := by
  constructor
  · intro hstab i hi j hj
    obtain ⟨σ, hσ, rfl⟩ := mem_symmOrbit_iff.mp hj
    exact (mem_indexStab_iff.mp (hstab hσ)) i hi
  · intro hsub σ hσ
    rw [mem_indexStab_iff]
    intro i hi
    exact hsub i hi (mem_symmOrbit_iff.mpr ⟨σ, hσ, rfl⟩)

/-! ### Orbit Cardinality Formula (`main.tex:303`) -/

/-- The set of bit positions in `Fin n` belonging to the $j$-th block of $\mathbf{s}$. -/
def blockPositions (n : ℕ) (s : List ℕ) (j : Fin s.length) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n ↦ blockIndexOfList s l = j.val

@[simp]
theorem mem_blockPositions_iff (n : ℕ) (s : List ℕ) (j : Fin s.length) (l : Fin n) :
    l ∈ blockPositions n s j ↔ blockIndexOfList s l = j.val := by
  unfold blockPositions
  simp

/-- The Hamming weight $w_{\mathrm{h},\mathbf{s},j}(\hat{\mathbf{i}})$ of $\hat{\mathbf{i}}$ in
the $j$-th block of $\mathbf{s}$ (`main.tex:305`). -/
def blockHammingWeight (n : ℕ) (s : List ℕ) (i : Fin (2 ^ n)) (j : Fin s.length) : ℕ :=
  ((blockPositions n s j).filter fun l : Fin n ↦ binaryExpansion n i l = 1).card

theorem blockHammingWeight_def (n : ℕ) (s : List ℕ) (i : Fin (2 ^ n)) (j : Fin s.length) :
    blockHammingWeight n s i j =
      ((blockPositions n s j).filter fun l : Fin n ↦ binaryExpansion n i l = 1).card := by
  unfold blockHammingWeight; rfl

private theorem card_blockPositions {n : ℕ} {s : List ℕ} (hs : IsBlockProfile n s)
    (j : Fin s.length) :
    (blockPositions n s j).card = s[j.val] := by
  rw [isBlockProfile_iff] at hs
  induction s generalizing n with
  | nil => exact j.elim0
  | cons b bs ih =>
    obtain ⟨hpos, hsum⟩ := hs
    rcases j with ⟨_ | j', hj'⟩
    · simp only [blockPositions, blockIndexOfList_cons, List.getElem_cons_zero]
      have hiff : ∀ l : Fin n,
          (if l.val < b then 0 else blockIndexOfList bs (l.val - b) + 1) = 0 ↔ l.val < b :=
        fun l ↦ by split_ifs with hlt <;> simp [hlt]
      simp only [hiff]
      have hbij : Finset.univ.filter (fun l : Fin n ↦ l.val < b) =
          Finset.univ.image (fun x : Fin b ↦ (⟨x.val, by
            simp only [List.sum_cons] at hsum; omega⟩ : Fin n)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt; exact ⟨⟨l.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨x, rfl⟩; exact x.2
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_fin]
    · simp only [blockPositions, blockIndexOfList_cons, List.getElem_cons_succ]
      simp only [List.sum_cons] at hsum
      have hs' : (∀ x ∈ bs, 0 < x) ∧ bs.sum = bs.sum :=
        ⟨fun _ hm ↦ hpos _ (List.mem_cons_of_mem _ hm), rfl⟩
      have hih := ih hs' ⟨j', Nat.lt_of_succ_lt_succ hj'⟩
      have hbij : (Finset.univ.filter fun l : Fin n ↦
          (if l.val < b then 0 else blockIndexOfList bs (l.val - b) + 1) = j' + 1) =
          (Finset.univ.filter fun l' : Fin bs.sum ↦ blockIndexOfList bs l'.val = j').image
            (fun l' : Fin bs.sum ↦ (⟨l'.val + b, by omega⟩ : Fin n)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          split_ifs at h with hlt
          have hge : b ≤ l.val := Nat.le_of_not_lt hlt
          refine ⟨⟨l.val - b, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          exact Nat.succ.inj h
        · rintro ⟨l', hl', rfl⟩
          have hnotlt : ¬ (l'.val + b < b) := by omega
          simp [hnotlt, hl']
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by
        have := Fin.mk.inj h; omega))]
      exact hih

/-- **Orbit cardinality formula** (`main.tex:303`): for any valid block profile
$\mathbf{s} = [s_0, \dots, s_{m-1}]$ and channel index $i \in \mathbb{Z}_{2^n}$,
$$|\mathcal{D}_i| =
  \prod_{j=0}^{m-1} \binom{s_j}{w_{\mathrm{h},\mathbf{s},j}(\hat{\mathbf{i}})}.$$ -/
theorem symmOrbit_card {n : ℕ} {s : List ℕ} (hs : IsBlockProfile n s) (i : Fin (2 ^ n)) :
    (symmOrbit n s i).card =
      ∏ j : Fin s.length, Nat.choose s[j.val] (blockHammingWeight n s i j) := by
  classical
  let onesInBlock (k : Fin (2 ^ n)) (j : Fin s.length) : Finset (Fin n) :=
    (blockPositions n s j).filter fun l ↦ binaryExpansion n k l = 1
  let targetType := ∀ j : Fin s.length,
    (blockPositions n s j).powersetCard (blockHammingWeight n s i j)
  have hmem_pow : ∀ k ∈ symmOrbit n s i, ∀ j : Fin s.length,
      onesInBlock k j ∈ (blockPositions n s j).powersetCard (blockHammingWeight n s i j) := by
    intro k hk j
    obtain ⟨σ, hσ, rfl⟩ := mem_symmOrbit_iff.mp hk
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hσ_blk := (mem_blockPermSubgroup_iff_blockIndex_eq σ).mp hσ
    have hσ_inv_blk : ∀ l : Fin n, blockIndexOfList s (σ.symm l) = blockIndexOfList s l := by
      intro l
      simpa using (hσ_blk (σ.symm l)).symm
    have himg : onesInBlock (digitPerm n σ i) j =
        (onesInBlock i j).image σ := by
      ext l
      simp only [onesInBlock, mem_blockPositions_iff, Finset.mem_filter,
        binaryExpansion_digitPerm, Finset.mem_image]
      constructor
      · rintro ⟨hblk, hbit⟩
        refine ⟨σ.symm l, ⟨?_, hbit⟩, Equiv.apply_symm_apply σ l⟩
        rw [hσ_inv_blk, hblk]
      · rintro ⟨l', ⟨hblk', hbit'⟩, rfl⟩
        rw [hσ_blk, Equiv.symm_apply_apply]
        exact ⟨hblk', hbit'⟩
    rw [himg, Finset.card_image_of_injective _ σ.injective]
    rfl
  have hbij : (symmOrbit n s i).card = Fintype.card targetType := by
    refine Finset.card_bij
      (fun k hk ↦ fun j : Fin s.length ↦ ⟨onesInBlock k j, hmem_pow k hk j⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro k₁ _ k₂ _ heq
      apply (binaryExpansion n).injective
      funext l
      let j : Fin s.length := ⟨blockIndexOfList s l, blockIndexOfList_lt_length hs l.2⟩
      have hl_pos : l ∈ blockPositions n s j := by simp [j]
      have hj_eq : onesInBlock k₁ j = onesInBlock k₂ j :=
        congr_arg Subtype.val (congr_fun heq j)
      have hmem_iff : l ∈ onesInBlock k₁ j ↔ l ∈ onesInBlock k₂ j := by rw [hj_eq]
      simp only [onesInBlock, Finset.mem_filter, hl_pos, true_and] at hmem_iff
      rcases zmod2_eq_zero_or_one (binaryExpansion n k₁ l) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (binaryExpansion n k₂ l) with h2 | h2
      · rw [h1, h2]
      · exfalso; have := hmem_iff.mpr h2; rw [h1] at this; exact zero_ne_one this
      · exfalso; have := hmem_iff.mp h1; rw [h2] at this; exact zero_ne_one this
      · rw [h1, h2]
    · intro S _
      let jOf (l : Fin n) : Fin s.length :=
        ⟨blockIndexOfList s l, blockIndexOfList_lt_length hs l.2⟩
      let A₁ (j : Fin s.length) : Finset (Fin n) := onesInBlock i j
      let A₂ (j : Fin s.length) : Finset (Fin n) := (S j).1
      let B₁ (j : Fin s.length) : Finset (Fin n) := blockPositions n s j \ A₁ j
      let B₂ (j : Fin s.length) : Finset (Fin n) := blockPositions n s j \ A₂ j
      have hA_card : ∀ j : Fin s.length, Fintype.card (A₁ j) = Fintype.card (A₂ j) := by
        intro j
        simp only [Fintype.card_coe, A₁, A₂]
        exact ((Finset.mem_powersetCard.mp (S j).2).2).symm
      have hB_card : ∀ j : Fin s.length, Fintype.card (B₁ j) = Fintype.card (B₂ j) := by
        intro j
        have h1 : A₁ j ⊆ blockPositions n s j := Finset.filter_subset _ _
        have h2 : A₂ j ⊆ blockPositions n s j := (Finset.mem_powersetCard.mp (S j).2).1
        have hc : (A₁ j).card = (A₂ j).card := ((Finset.mem_powersetCard.mp (S j).2).2).symm
        simp only [Fintype.card_coe, B₁, B₂, Finset.card_sdiff_of_subset h1,
          Finset.card_sdiff_of_subset h2, hc]
      let eA : ∀ j : Fin s.length, A₁ j ≃ A₂ j := fun j ↦ Fintype.equivOfCardEq (hA_card j)
      let eB : ∀ j : Fin s.length, B₁ j ≃ B₂ j := fun j ↦ Fintype.equivOfCardEq (hB_card j)
      let f : Fin n → Fin n := fun l ↦
        if hx : l ∈ A₁ (jOf l) then
          (eA (jOf l) ⟨l, hx⟩).1
        else
          (eB (jOf l) ⟨l, Finset.mem_sdiff.mpr ⟨by simp [jOf], hx⟩⟩).1
      have hf_blk : ∀ l : Fin n, blockIndexOfList s (f l) = blockIndexOfList s l := by
        intro l
        by_cases hx : l ∈ A₁ (jOf l)
        · have hmem : f l ∈ A₂ (jOf l) := by
            simp only [f, hx, ↓reduceDIte]
            exact (eA (jOf l) ⟨l, hx⟩).2
          have hpos : f l ∈ blockPositions n s (jOf l) :=
            (Finset.mem_powersetCard.mp (S (jOf l)).2).1 hmem
          simpa [jOf] using (mem_blockPositions_iff n s (jOf l) (f l)).mp hpos
        · have hmem : f l ∈ B₂ (jOf l) := by
            simp only [f, hx, ↓reduceDIte]
            exact (eB (jOf l) ⟨l, Finset.mem_sdiff.mpr ⟨by simp [jOf], hx⟩⟩).2
          have hpos : f l ∈ blockPositions n s (jOf l) := (Finset.mem_sdiff.mp hmem).1
          simpa [jOf] using (mem_blockPositions_iff n s (jOf l) (f l)).mp hpos
      have hf_mem : ∀ l : Fin n, f l ∈ A₂ (jOf l) ↔ l ∈ A₁ (jOf l) := by
        intro l
        by_cases hx : l ∈ A₁ (jOf l)
        · simp only [hx, iff_true, f, ↓reduceDIte]
          exact (eA (jOf l) ⟨l, hx⟩).2
        · simp only [hx, iff_false, f, ↓reduceDIte]
          have hB := (eB (jOf l) ⟨l, Finset.mem_sdiff.mpr ⟨by simp [jOf], hx⟩⟩).2
          exact (Finset.mem_sdiff.mp hB).2
      have hf_inj : Function.Injective f := by
        intro l₁ l₂ heq
        have hj_eq : jOf l₁ = jOf l₂ := by
          ext
          calc blockIndexOfList s l₁ = blockIndexOfList s (f l₁) := (hf_blk l₁).symm
            _ = blockIndexOfList s (f l₂) := by rw [heq]
            _ = blockIndexOfList s l₂ := hf_blk l₂
        have hmem_iff : l₁ ∈ A₁ (jOf l₁) ↔ l₂ ∈ A₁ (jOf l₂) := by
          rw [← hf_mem l₁, ← hf_mem l₂, heq, hj_eq]
        have hf_at : ∀ (j : Fin s.length) (u : Fin n) (hju : jOf u = j),
            f u = if hx : u ∈ A₁ j then (eA j ⟨u, hx⟩).1
              else (eB j ⟨u, Finset.mem_sdiff.mpr
                ⟨by rw [← hju]; simp [jOf], hx⟩⟩).1 := by
          intro j u hju
          subst hju
          rfl
        rw [hf_at (jOf l₁) l₁ rfl, hf_at (jOf l₁) l₂ hj_eq.symm] at heq
        by_cases hx₁ : l₁ ∈ A₁ (jOf l₁)
        · have hx₂ : l₂ ∈ A₁ (jOf l₁) := by
            have : l₂ ∈ A₁ (jOf l₂) := hmem_iff.mp hx₁
            rwa [← hj_eq] at this
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          exact congr_arg Subtype.val ((eA (jOf l₁)).injective (Subtype.ext heq))
        · have hx₂ : l₂ ∉ A₁ (jOf l₁) := by
            intro h
            apply hx₁
            apply hmem_iff.mpr
            rwa [hj_eq] at h
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          exact congr_arg Subtype.val ((eB (jOf l₁)).injective (Subtype.ext heq))
      let σ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      have hσ_apply : ∀ l : Fin n, σ l = f l := fun _ ↦ rfl
      have hσ_blk : σ ∈ blockPermSubgroup n s :=
        (mem_blockPermSubgroup_iff_blockIndex_eq σ).mpr hf_blk
      refine ⟨digitPerm n σ i, mem_symmOrbit_iff.mpr ⟨σ, hσ_blk, rfl⟩, ?_⟩
      funext j
      ext l
      simp only [onesInBlock, Finset.mem_filter, binaryExpansion_digitPerm]
      have hj_symm : l ∈ blockPositions n s j → jOf (σ.symm l) = j := by
        intro hl_pos
        ext
        have h1 := hf_blk (σ.symm l)
        rw [← hσ_apply, Equiv.apply_symm_apply] at h1
        simpa [jOf, h1] using (mem_blockPositions_iff n s j l).mp hl_pos
      constructor
      · rintro ⟨hl_pos, hbit⟩
        have hj_eq := hj_symm hl_pos
        have hpos_symm : σ.symm l ∈ blockPositions n s (jOf (σ.symm l)) := by simp [jOf]
        have hA₁_mem : σ.symm l ∈ A₁ (jOf (σ.symm l)) :=
          Finset.mem_filter.mpr ⟨hpos_symm, hbit⟩
        have hA₂_mem : f (σ.symm l) ∈ A₂ (jOf (σ.symm l)) := (hf_mem (σ.symm l)).mpr hA₁_mem
        rw [← hσ_apply, Equiv.apply_symm_apply, hj_eq] at hA₂_mem
        exact hA₂_mem
      · intro hlS
        have hl_pos : l ∈ blockPositions n s j := (Finset.mem_powersetCard.mp (S j).2).1 hlS
        refine ⟨hl_pos, ?_⟩
        have hj_eq := hj_symm hl_pos
        have hA₂_mem : f (σ.symm l) ∈ A₂ (jOf (σ.symm l)) := by
          rw [← hσ_apply, Equiv.apply_symm_apply, hj_eq]
          exact hlS
        have hA₁_mem : σ.symm l ∈ A₁ (jOf (σ.symm l)) := (hf_mem (σ.symm l)).mp hA₂_mem
        exact (Finset.mem_filter.mp hA₁_mem).2
  rw [hbij, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_coe, Finset.card_powersetCard, card_blockPositions hs j]

/-! ### Impossibility of 1-Bit Granularity (`main.tex:149, 299, 458`) -/

/-- Any newly added channel index $i \in \mathcal{I}_2 \setminus \mathcal{I}_1$ between two
$P_{\mathbf{s}}$-stable sets $\mathcal{I}_1 \subseteq \mathcal{I}_2$ brings its entire orbit
$\mathcal{D}_i \subseteq \mathcal{I}_2 \setminus \mathcal{I}_1$, so the dimension jump is at
least $|\mathcal{D}_i|$. -/
theorem card_symmOrbit_le_card_sdiff {n : ℕ} {s : List ℕ}
    {I₁ I₂ : Finset (Fin (2 ^ n))}
    (hstab₁ : blockPermSubgroup n s ≤ indexStab n I₁)
    (hstab₂ : blockPermSubgroup n s ≤ indexStab n I₂)
    {i : Fin (2 ^ n)} (hi : i ∈ I₂ \ I₁) :
    (symmOrbit n s i).card ≤ (I₂ \ I₁).card := by
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [Finset.mem_sdiff] at hi ⊢
  obtain ⟨σ, hσ, rfl⟩ := mem_symmOrbit_iff.mp hx
  refine ⟨(mem_indexStab_iff.mp (hstab₂ hσ)) i hi.1, fun hmem₁ ↦ hi.2 ?_⟩
  have hinv := (mem_indexStab_iff.mp (hstab₁ ((blockPermSubgroup n s).inv_mem hσ))) _ hmem₁
  rw [digitPerm_inv] at hinv
  simpa using hinv

/-- **Impossibility of 1-bit granularity** (`main.tex:149, 299, 458`): If a block profile
$\mathbf{s}$ contains at least one block of size $s_j \ge 2$, then there is no nested sequence
$\mathcal{I}_0 \subseteq \mathcal{I}_1 \subseteq \dots \subseteq \mathcal{I}_{2^n}$ of
$P_{\mathbf{s}}$-stable information sets with $|\mathcal{I}_K| = K$ for every
$K \in \{0, \dots, 2^n\}$. -/
theorem no_one_bit_granular_symm_sequence {n : ℕ} {s : List ℕ}
    (hs : IsBlockProfile n s) (hj : ∃ j : Fin s.length, 2 ≤ s[j.val]) :
    ¬ ∃ I : Fin (2 ^ n + 1) → Finset (Fin (2 ^ n)),
      (∀ k : Fin (2 ^ n + 1), (I k).card = k.val) ∧
      (∀ k : Fin (2 ^ n), I k.castSucc ⊆ I k.succ) ∧
      (∀ k : Fin (2 ^ n + 1), blockPermSubgroup n s ≤ indexStab n (I k)) := by
  rintro ⟨I, hcard, hmono, hstab⟩
  obtain ⟨j₀, hj₀⟩ := hj
  have hpos_card : 0 < (blockPositions n s j₀).card := by
    rw [card_blockPositions hs j₀]
    omega
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hpos_card
  have hl₀_blk : blockIndexOfList s l₀ = j₀.val := (mem_blockPositions_iff n s j₀ l₀).mp hl₀
  let i₀ : Fin (2 ^ n) := (binaryExpansion n).symm fun l ↦ if l = l₀ then 1 else 0
  have hwt_j₀ : blockHammingWeight n s i₀ j₀ = 1 := by
    unfold blockHammingWeight
    have heq : (blockPositions n s j₀).filter (fun l ↦ binaryExpansion n i₀ l = 1) = {l₀} := by
      ext l
      simp only [i₀, Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_singleton]
      by_cases hll₀ : l = l₀
      · subst hll₀; simp [hl₀]
      · simp [hll₀]
    rw [heq, Finset.card_singleton]
  have hwt_other : ∀ j : Fin s.length, j ≠ j₀ → blockHammingWeight n s i₀ j = 0 := by
    intro j hj_ne
    unfold blockHammingWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl
    have hl_blk : blockIndexOfList s l = j.val := (mem_blockPositions_iff n s j l).mp hl
    have hll₀ : l ≠ l₀ := fun h ↦ hj_ne (Fin.ext (hl_blk.symm.trans (h ▸ hl₀_blk)))
    simp [i₀, hll₀]
  have horb_ge : 2 ≤ (symmOrbit n s i₀).card := by
    rw [symmOrbit_card hs i₀, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      hwt_j₀, Nat.choose_one_right]
    have hrest : ∏ j ∈ Finset.univ.erase j₀,
        Nat.choose s[j.val] (blockHammingWeight n s i₀ j) = 1 := by
      refine Finset.prod_eq_one fun j hj_mem ↦ ?_
      rw [hwt_other j (Finset.mem_erase.mp hj_mem).1, Nat.choose_zero_right]
    rw [hrest, mul_one]
    exact hj₀
  have hI_top : I ⟨2 ^ n, Nat.lt_succ_self _⟩ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hcard ⟨2 ^ n, Nat.lt_succ_self _⟩, Fintype.card_fin]
  have hI_bot : I 0 = ∅ := by
    rw [← Finset.card_eq_zero, hcard 0, Fin.val_zero]
  let S_idx := Finset.univ.filter fun k : Fin (2 ^ n) ↦ i₀ ∈ I k.succ
  have hS_ne : S_idx.Nonempty := by
    refine ⟨⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩, ?_⟩
    simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsucc_eq : (⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ : Fin (2 ^ n)).succ =
        ⟨2 ^ n, Nat.lt_succ_self _⟩ := by
      ext
      simp only [Fin.val_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    rw [hsucc_eq, hI_top]
    exact Finset.mem_univ i₀
  let k₀ : Fin (2 ^ n) := S_idx.min' hS_ne
  have hk₀_in : i₀ ∈ I k₀.succ := (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
  have hk₀_out : i₀ ∉ I k₀.castSucc := by
    by_cases hk0 : k₀.val = 0
    · have hzero : k₀.castSucc = 0 := Fin.ext (by simp [hk0])
      rw [hzero, hI_bot]
      exact Finset.notMem_empty i₀
    · intro hmem
      let k' : Fin (2 ^ n) := ⟨k₀.val - 1, by omega⟩
      have hk'_succ : k'.succ = k₀.castSucc := Fin.ext (by simp [k']; omega)
      have hk'_in : k' ∈ S_idx := by
        simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, hk'_succ]
        exact hmem
      have hle : k₀ ≤ k' := Finset.min'_le S_idx k' hk'_in
      rw [Fin.le_iff_val_le_val] at hle
      simp only [k'] at hle
      omega
  have hdiff_le : (symmOrbit n s i₀).card ≤ (I k₀.succ \ I k₀.castSucc).card :=
    card_symmOrbit_le_card_sdiff (hstab k₀.castSucc) (hstab k₀.succ)
      (Finset.mem_sdiff.mpr ⟨hk₀_in, hk₀_out⟩)
  rw [Finset.card_sdiff_of_subset (hmono k₀), hcard k₀.succ, hcard k₀.castSucc,
    Fin.val_succ, Fin.val_castSucc] at hdiff_le
  omega

end Papers.arxiv_2305_01214
