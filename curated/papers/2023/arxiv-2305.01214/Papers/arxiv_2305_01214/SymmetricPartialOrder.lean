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

public import Papers.arxiv_2305_01214.SymmetricAugmentation

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Symmetric Partial Order $\preccurlyeq_{\mathbf{s}}$ and Theorem 2

This module formalizes Section III-B of Geiselhart, Clausius, and ten Brink (`arXiv:2305.01214v1`):

* **Symmetric partial order $\preccurlyeq_{\mathbf{s}}$** (`symmOrbitLE`, `main.tex:313-314`):
  $\mathcal{D}_i \preccurlyeq_{\mathbf{s}} \mathcal{D}_j \iff
  \exists i' \in \mathcal{D}_i,\, j' \in \mathcal{D}_j,\, i' \preccurlyeq j'$.
* **Lifting / orbit-merging property** (`symmOrbitLE_forall_exists`, `main.tex:319`):
  $\mathcal{D}_i \preccurlyeq_{\mathbf{s}} \mathcal{D}_j \implies
  \forall j' \in \mathcal{D}_j,\, \exists i' \in \mathcal{D}_i,\, i' \preccurlyeq j'$.
* **Partial-order axioms on orbits** (`symmOrbitLE_refl`, `symmOrbitLE_trans`,
  `symmOrbitLE_antisymm`) and information-set compliance (`CompliesWithSymmPartialOrder`).
* **Theorem 2** (`theorem_two_blta_le_permAut_iff`, `main.tex:323-327`):
  $\mathrm{Aut}(\mathcal{C}) \supseteq \mathrm{BLTA}(\mathbf{s})$ if and only if the information
  set of $\mathcal{C}$ complies with $\preccurlyeq_{\mathbf{s}}$.

## Main declarations

* `Papers.arxiv_2305_01214.symmOrbitLE`: the $\mathbf{s}$-symmetric partial order
  $\preccurlyeq_{\mathbf{s}}$ on orbits (`main.tex:313-314`).
* `Papers.arxiv_2305_01214.symmOrbitLE_forall_exists`: orbit lifting property
  (`main.tex:319`).
* `Papers.arxiv_2305_01214.symmOrbitLE_refl`, `Papers.arxiv_2305_01214.symmOrbitLE_trans`,
  `Papers.arxiv_2305_01214.symmOrbitLE_antisymm`: reflexivity, transitivity, and antisymmetry on
  orbits $\mathcal{D}_i$.
* `Papers.arxiv_2305_01214.CompliesWithSymmPartialOrder`,
  `Papers.arxiv_2305_01214.compliesWithSymmPartialOrder_iff`: compliance with
  $\preccurlyeq_{\mathbf{s}}$ and equivalence with compliance under $\preccurlyeq$ plus
  $P_{\mathbf{s}}$-stability.
* `Papers.arxiv_2305_01214.theorem_two_blta_le_permAut_iff`: **Theorem 2** (`main.tex:323`).

## Source correspondence

* Section III-B (`main.tex:309-328`): `symmOrbitLE`, `symmOrbitLE_forall_exists`,
  `CompliesWithSymmPartialOrder`, `theorem_two_blta_le_permAut_iff` (Theorem 2).

## Formalization Notes

* Section III-B (`main.tex:317`): the prose remarks that *"all elements of each group are
  comparable under the partial order and directly neighbor each other (left swap rule)"*. While
  adjacent elements within a block are connected by left swaps, elements in different blocks or with
  multiple swapped bits need not be comparable under $\preccurlyeq$ (e.g., for $n = 4$,
  $\mathbf{s} = [2, 2]$, $6 = 0110_2$ and $9 = 1001_2$ both lie in $\mathcal{D}_5$ yet are
  incomparable under $\preccurlyeq$; formalized in `ExamplesAndErrata.lean`). Nevertheless, the
  lifting property `symmOrbitLE_forall_exists` (`main.tex:319`) and Theorem 2 hold unconditionally.
-/

public section

namespace Papers.arxiv_2305_01214

open scoped Matrix

/-! ### Symmetric Partial Order $\preccurlyeq_{\mathbf{s}}$ (`main.tex:313-320`) -/

/-- The $\mathbf{s}$-symmetric partial order $\mathcal{D}_i \preccurlyeq_{\mathbf{s}} \mathcal{D}_j$
(`main.tex:313-314`): there exist representatives $i' \in \mathcal{D}_i$ and
$j' \in \mathcal{D}_j$ with $i' \preccurlyeq j'$. -/
def symmOrbitLE (n : ℕ) (s : List ℕ) (i j : Fin (2 ^ n)) : Prop :=
  ∃ i' ∈ symmOrbit n s i, ∃ j' ∈ symmOrbit n s j, polarLE n i' j'

theorem symmOrbitLE_iff (n : ℕ) (s : List ℕ) (i j : Fin (2 ^ n)) :
    symmOrbitLE n s i j ↔
      ∃ i' ∈ symmOrbit n s i, ∃ j' ∈ symmOrbit n s j, polarLE n i' j' := by
  unfold symmOrbitLE
  rfl

/-- **Orbit-merging / lifting property** (`main.tex:319`):
$$\mathcal{D}_i \preccurlyeq_{\mathbf{s}} \mathcal{D}_j \implies
  \forall j' \in \mathcal{D}_j \quad \exists i' \in \mathcal{D}_i
  \text{ with } i' \preccurlyeq j'.$$ -/
theorem symmOrbitLE_forall_exists {n : ℕ} {s : List ℕ} {i j : Fin (2 ^ n)}
    (hij : symmOrbitLE n s i j) {j' : Fin (2 ^ n)} (hj' : j' ∈ symmOrbit n s j) :
    ∃ i' ∈ symmOrbit n s i, polarLE n i' j' := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hle₀⟩ := hij
  have hj'_orb : j' ∈ symmOrbit n s j₀ := by
    rwa [symmOrbit_eq_of_mem hj₀]
  obtain ⟨σ, hσ, rfl⟩ := mem_symmOrbit_iff.mp hj'_orb
  have hlift : ∀ {a b : Fin (2 ^ n)}, polarLE n a b →
      ∀ τ ∈ blockPermSubgroup n s, ∃ a' ∈ symmOrbit n s a, polarLE n a' (digitPerm n τ b) := by
    intro a b hab
    rw [polarLE_iff] at hab
    induction hab with
    | refl =>
      intro τ hτ
      exact ⟨digitPerm n τ a, mem_symmOrbit_iff.mpr ⟨τ, hτ, rfl⟩, polarLE_refl n _⟩
    | @tail x y _ hxy ih =>
      intro τ hτ
      rw [polarStep_iff, isLeftSwap_iff, isBinaryDomination_iff] at hxy
      have hstep_lift : ∃ x₁ ∈ symmOrbit n s x, polarLE n x₁ (digitPerm n τ y) := by
        rcases hxy with ⟨l, hl, hx0, hx1, hy0, hy1, hrest⟩ | hdom
        · let l₀ : Fin n := ⟨l, by omega⟩
          let l₁ : Fin n := ⟨l + 1, hl⟩
          by_cases hsame : blockIndexOfList s l₀ = blockIndexOfList s l₁
          · let sw : Equiv.Perm (Fin n) := Equiv.swap l₀ l₁
            have hsw_blk : sw ∈ blockPermSubgroup n s := by
              rw [mem_blockPermSubgroup_iff_blockIndex_eq]
              intro u
              by_cases hu0 : u = l₀
              · subst hu0; simp [sw, hsame]
              · by_cases hu1 : u = l₁
                · subst hu1; simp [sw, hsame]
                · simp [sw, Equiv.swap_apply_of_ne_of_ne hu0 hu1]
            have hsw_xy : digitPerm n sw x = y := by
              apply (binaryExpansion n).injective
              funext u
              simp only [binaryExpansion_digitPerm, sw]
              by_cases hu0 : u = l₀
              · subst hu0; simp [l₀, l₁, hx1, hy0]
              · by_cases hu1 : u = l₁
                · subst hu1; simp [l₀, l₁, hx0, hy1]
                · have hne0 : u.val ≠ l := fun h ↦ hu0 (Fin.ext h)
                  have hne1 : u.val ≠ l + 1 := fun h ↦ hu1 (Fin.ext h)
                  simp [Equiv.swap_apply_of_ne_of_ne hu0 hu1, hrest u hne0 hne1]
            refine ⟨digitPerm n τ y, ?_, polarLE_refl n _⟩
            rw [← hsw_xy]
            change (digitPerm n τ * digitPerm n sw) x ∈ symmOrbit n s x
            rw [← digitPerm_mul]
            exact mem_symmOrbit_iff.mpr
              ⟨τ * sw, (blockPermSubgroup n s).mul_mem hτ hsw_blk, rfl⟩
          · have hlt_blk : blockIndexOfList s l₀ < blockIndexOfList s l₁ := by
              have hle_blk := blockIndexOfList_mono s (show l₀.val ≤ l₁.val by simp [l₀, l₁])
              omega
            have hτ_eq := (mem_blockPermSubgroup_iff_blockIndex_eq τ).mp hτ
            have hlt_τ : τ l₀ < τ l₁ := by
              by_contra hnotlt
              have hmono := blockIndexOfList_mono s (Nat.le_of_not_lt hnotlt)
              rw [hτ_eq l₁, hτ_eq l₀] at hmono
              omega
            refine ⟨digitPerm n τ x, mem_symmOrbit_iff.mpr ⟨τ, hτ, rfl⟩, ?_⟩
            let S := zeroBitSet n (digitPerm n τ x)
            have hτl₁_mem : τ l₁ ∈ S := by
              simp [S, mem_zeroBitSet_iff, binaryExpansion_digitPerm, l₁, hx1]
            have hτl₀_nmem : τ l₀ ∉ S := by
              simp [S, mem_zeroBitSet_iff, binaryExpansion_digitPerm, l₀, hx0]
            have hrep := polarLE_ofZeroBitSet_replace_of_lt S hlt_τ hτl₁_mem hτl₀_nmem
            have hS_eq : ofZeroBitSet n S = digitPerm n τ x := ofZeroBitSet_zeroBitSet n _
            have hS'_eq : ofZeroBitSet n ((S.erase (τ l₁)) ∪ {τ l₀}) = digitPerm n τ y := by
              apply (binaryExpansion n).injective
              funext u
              simp only [binaryExpansion_ofZeroBitSet, Finset.mem_union, Finset.mem_erase,
                Finset.mem_singleton, S, mem_zeroBitSet_iff, binaryExpansion_digitPerm]
              by_cases hu0 : u = τ l₀
              · subst hu0; simp [l₀, hy0]
              · by_cases hu1 : u = τ l₁
                · subst hu1; simp [l₁, hy1, show τ l₁ ≠ τ l₀ from τ.injective.ne (by
                    simp [l₀, l₁, Fin.ext_iff])]
                · have hne0 : (τ.symm u).val ≠ l := fun h ↦
                    hu0 (Equiv.symm_apply_eq τ |>.mp (Fin.ext h))
                  have hne1 : (τ.symm u).val ≠ l + 1 := fun h ↦
                    hu1 (Equiv.symm_apply_eq τ |>.mp (Fin.ext h))
                  simp only [hu0, hu1, ne_eq, not_false_eq_true, true_and, or_false]
                  split_ifs with h
                  · exact h.symm.trans (hrest (τ.symm u) hne0 hne1).symm
                  · rcases zmod2_eq_zero_or_one (binaryExpansion n x (τ.symm u)) with h0 | h1
                    · exact absurd h0 h
                    · exact h1.symm.trans (hrest (τ.symm u) hne0 hne1).symm
            rwa [hS_eq, hS'_eq] at hrep
        · refine ⟨digitPerm n τ x, mem_symmOrbit_iff.mpr ⟨τ, hτ, rfl⟩, ?_⟩
          apply polarLE_of_isBinaryDomination
          rw [isBinaryDomination_iff]
          intro u
          simp only [binaryExpansion_digitPerm]
          exact hdom (τ.symm u)
      obtain ⟨x₁, hx₁, hx₁_le⟩ := hstep_lift
      obtain ⟨ρ, hρ, rfl⟩ := mem_symmOrbit_iff.mp hx₁
      obtain ⟨a', ha', ha'_le⟩ := ih ρ hρ
      exact ⟨a', ha', polarLE_trans n ha'_le hx₁_le⟩
  obtain ⟨i', hi', hi'_le⟩ := hlift hle₀ σ hσ
  rw [symmOrbit_eq_of_mem hi₀] at hi'
  exact ⟨i', hi', hi'_le⟩

theorem symmOrbitLE_refl (n : ℕ) (s : List ℕ) (i : Fin (2 ^ n)) :
    symmOrbitLE n s i i :=
  ⟨i, self_mem_symmOrbit n s i, i, self_mem_symmOrbit n s i, polarLE_refl n i⟩

theorem symmOrbitLE_trans {n : ℕ} {s : List ℕ} {i j k : Fin (2 ^ n)}
    (hij : symmOrbitLE n s i j) (hjk : symmOrbitLE n s j k) :
    symmOrbitLE n s i k := by
  obtain ⟨j', hj', k', hk', hjk'⟩ := hjk
  obtain ⟨i', hi', hij'⟩ := symmOrbitLE_forall_exists hij hj'
  exact ⟨i', hi', k', hk', polarLE_trans n hij' hjk'⟩

private theorem val_le_of_polarLE {n : ℕ} {a b : Fin (2 ^ n)} (h : polarLE n a b) :
    a.val ≤ b.val := by
  rw [polarLE_iff] at h
  induction h with
  | refl => exact le_rfl
  | @tail x y _ hxy ih =>
    refine ih.trans ?_
    rw [polarStep_iff, isLeftSwap_iff, isBinaryDomination_iff] at hxy
    have hx_val : x.val = ∑ u : Fin n, (binaryExpansion n x u).val * 2 ^ (u : ℕ) := by
      have hx_eq := (binaryExpansion n).symm_apply_apply x
      simpa [hx_eq] using val_binaryExpansion_symm n (binaryExpansion n x)
    have hy_val : y.val = ∑ u : Fin n, (binaryExpansion n y u).val * 2 ^ (u : ℕ) := by
      have hy_eq := (binaryExpansion n).symm_apply_apply y
      simpa [hy_eq] using val_binaryExpansion_symm n (binaryExpansion n y)
    rw [hx_val, hy_val]
    rcases hxy with ⟨l, hl, hx0, hx1, hy0, hy1, hrest⟩ | hdom
    · let l₀ : Fin n := ⟨l, by omega⟩
      let l₁ : Fin n := ⟨l + 1, hl⟩
      have hne : l₀ ≠ l₁ := fun h ↦ by have := congrArg Fin.val h; simp [l₀, l₁] at this
      have hsub : ({l₀, l₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
      have hother : ∑ u ∈ Finset.univ \ {l₀, l₁},
          (binaryExpansion n x u).val * 2 ^ u.val =
          ∑ u ∈ Finset.univ \ {l₀, l₁},
          (binaryExpansion n y u).val * 2 ^ u.val := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hu
        have hu0 : u.val ≠ l := fun h ↦ hu.1 (Fin.ext h)
        have hu1 : u.val ≠ l + 1 := fun h ↦ hu.2 (Fin.ext h)
        rw [hrest u hu0 hu1]
      rw [hother]
      have hpair_x : ∑ u ∈ ({l₀, l₁} : Finset (Fin n)),
          (binaryExpansion n x u).val * 2 ^ u.val = 2 ^ l := by
        rw [Finset.sum_pair hne]
        simp [l₀, l₁, hx0, hx1, ZMod.val_one]
      have hpair_y : ∑ u ∈ ({l₀, l₁} : Finset (Fin n)),
          (binaryExpansion n y u).val * 2 ^ u.val = 2 ^ (l + 1) := by
        rw [Finset.sum_pair hne]
        simp [l₀, l₁, hy0, hy1, ZMod.val_one]
      rw [hpair_x, hpair_y]
      have hpow : 2 ^ l ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · refine Finset.sum_le_sum fun u _ ↦ ?_
      exact Nat.mul_le_mul_right _ (hdom u)

theorem symmOrbitLE_antisymm {n : ℕ} {s : List ℕ} {i j : Fin (2 ^ n)}
    (hij : symmOrbitLE n s i j) (hji : symmOrbitLE n s j i) :
    symmOrbit n s i = symmOrbit n s j := by
  have hi_ne : (symmOrbit n s i).Nonempty := ⟨i, self_mem_symmOrbit n s i⟩
  have hj_ne : (symmOrbit n s j).Nonempty := ⟨j, self_mem_symmOrbit n s j⟩
  let imin := (symmOrbit n s i).min' hi_ne
  let jmin := (symmOrbit n s j).min' hj_ne
  obtain ⟨j', hj', hj'_le⟩ := symmOrbitLE_forall_exists hji (Finset.min'_mem _ hi_ne)
  obtain ⟨i', hi', hi'_le⟩ := symmOrbitLE_forall_exists hij (Finset.min'_mem _ hj_ne)
  have h1 : jmin.val ≤ imin.val :=
    (Finset.min'_le _ j' hj').trans (val_le_of_polarLE hj'_le)
  have h2 : imin.val ≤ jmin.val :=
    (Finset.min'_le _ i' hi').trans (val_le_of_polarLE hi'_le)
  have heq : imin = jmin := Fin.ext (le_antisymm h2 h1)
  have himin_mem_j : imin ∈ symmOrbit n s j := heq ▸ Finset.min'_mem _ hj_ne
  exact (symmOrbit_eq_of_mem (Finset.min'_mem _ hi_ne)).symm.trans
    (symmOrbit_eq_of_mem himin_mem_j)

/-! ### Compliance with $\preccurlyeq_{\mathbf{s}}$ and Theorem 2 (`main.tex:323-327`) -/

/-- An information set $\mathcal{I} \subseteq \mathbb{Z}_{2^n}$ complies with the symmetric
partial order $\preccurlyeq_{\mathbf{s}}$ if whenever $i \in \mathcal{I}$ and
$\mathcal{D}_i \preccurlyeq_{\mathbf{s}} \mathcal{D}_j$, we also have $j \in \mathcal{I}$. -/
def CompliesWithSymmPartialOrder (n : ℕ) (s : List ℕ) (I : Finset (Fin (2 ^ n))) : Prop :=
  ∀ ⦃i j : Fin (2 ^ n)⦄, i ∈ I → symmOrbitLE n s i j → j ∈ I

theorem compliesWithSymmPartialOrder_iff {n : ℕ} {s : List ℕ} {I : Finset (Fin (2 ^ n))} :
    CompliesWithSymmPartialOrder n s I ↔
      CompliesWithPartialOrder n I ∧ blockPermSubgroup n s ≤ indexStab n I := by
  constructor
  · intro hsymm
    refine ⟨(compliesWithPartialOrder_iff n I).mpr fun i j hi hle ↦
      hsymm hi ⟨i, self_mem_symmOrbit n s i, j, self_mem_symmOrbit n s j, hle⟩, ?_⟩
    intro σ hσ
    rw [mem_indexStab_iff]
    intro i hi
    exact hsymm hi ⟨i, self_mem_symmOrbit n s i, i,
      mem_symmOrbit_iff.mpr ⟨σ⁻¹, (blockPermSubgroup n s).inv_mem hσ,
        by rw [digitPerm_inv]; simp⟩,
      polarLE_refl n i⟩
  · rintro ⟨hpo, hstab⟩ i j hi ⟨i', hi', j', hj', hle⟩
    have hi'_mem : i' ∈ I :=
      blockPermSubgroup_le_indexStab_iff_symmOrbit_subset.mp hstab i hi hi'
    have hj'_mem : j' ∈ I := hpo.mem hi'_mem hle
    have hj_in_j' : j ∈ symmOrbit n s j' := by
      rw [symmOrbit_eq_of_mem hj']
      exact self_mem_symmOrbit n s j
    exact blockPermSubgroup_le_indexStab_iff_symmOrbit_subset.mp hstab j' hj'_mem hj_in_j'

private def transvectionGL {n : ℕ} (r₀ c₀ : Fin n) (hne : r₀ ≠ c₀) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  val := 1 + Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0
  inv := 1 + Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0
  val_inv := by
    have hsq : (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) *
        (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) = 0 := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : r = r₀ ∧ k = c₀
      · simp [h1.2, hne.symm]
      · simp [h1]
    have htwo : (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) +
        (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) = 0 := by
      ext r c
      exact CharTwo.add_self_eq_zero _
    simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, hsq, add_zero, add_assoc, htwo]
  inv_val := by
    have hsq : (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) *
        (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) = 0 := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : r = r₀ ∧ k = c₀
      · simp [h1.2, hne.symm]
      · simp [h1]
    have htwo : (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) +
        (Matrix.of fun r c : Fin n ↦ if r = r₀ ∧ c = c₀ then (1 : ZMod 2) else 0) = 0 := by
      ext r c
      exact CharTwo.add_self_eq_zero _
    simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, hsq, add_zero, add_assoc, htwo]

private theorem compliesWithPartialOrder_of_blta_le_permAut {n : ℕ} {s : List ℕ}
    {I : Finset (Fin (2 ^ n))}
    (hblta : bltaSubgroup n s ≤ permAutGroup (polarCode n I)) :
    CompliesWithPartialOrder n I := by
  have hcode_mem : ∀ k : Fin (2 ^ n),
      polarRowMonomial n k ∘ binaryExpansion n ∈ polarCode n I ↔ k ∈ I := by
    intro k
    rw [comp_binaryExpansion_mem_polarCode_iff]
    constructor
    · intro h
      apply h k
      rw [← polarRowMonomialBasis_apply, Module.Basis.repr_self]
      simp
    · intro hk k' hk'
      rw [← polarRowMonomialBasis_apply, Module.Basis.repr_self] at hk'
      simp only [Finsupp.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Decidable.not_not] at hk'
      subst hk'
      exact hk
  have herase : ∀ (S : Finset (Fin n)) (r : Fin n),
      ofZeroBitSet n S ∈ I → ofZeroBitSet n (S.erase r) ∈ I := by
    intro S r hS
    by_cases hrS : r ∈ S
    · let b : Fin n → ZMod 2 := Pi.single r 1
      have hb_blta : affinePerm n 1 b ∈ bltaSubgroup n s := by
        rw [mem_bltaSubgroup_iff]
        exact ⟨1, b, rfl, isBlockLowerTriangular_of_isLowerTriangular n s
          fun a c hac ↦ by simp [ne_of_lt hac]⟩
      have hperm := (mem_permAutGroup_iff.mp (hblta hb_blta))
        (polarRowMonomial n (ofZeroBitSet n S) ∘ binaryExpansion n) ((hcode_mem _).mpr hS)
      have hsum_mem : (polarRowMonomial n (ofZeroBitSet n S) ∘ binaryExpansion n) +
          ((polarRowMonomial n (ofZeroBitSet n S) ∘ binaryExpansion n) ∘
            (affinePerm n 1 b).symm) ∈ polarCode n I :=
        (polarCode n I).add_mem ((hcode_mem _).mpr hS) hperm
      have heq_fn : (polarRowMonomial n (ofZeroBitSet n S) ∘ binaryExpansion n) +
          ((polarRowMonomial n (ofZeroBitSet n S) ∘ binaryExpansion n) ∘
            (affinePerm n 1 b).symm) =
          polarRowMonomial n (ofZeroBitSet n (S.erase r)) ∘ binaryExpansion n := by
        funext j
        have hsymm : (affinePerm n 1 b).symm j = affinePerm n 1 b j := by
          change (affinePerm n 1 b)⁻¹ j = _
          rw [affinePerm_inv]
          simp [Matrix.one_mulVec]
        simp only [Pi.add_apply, Function.comp_apply, hsymm, binaryExpansion_affinePerm,
          Units.val_one, Matrix.one_mulVec, polarRowMonomial_eq_prod_zeroBitSet,
          zeroBitSet_ofZeroBitSet]
        rw [← Finset.mul_prod_erase S
          (fun x ↦ 1 + binaryExpansion n j x) hrS,
          ← Finset.mul_prod_erase S
          (fun x ↦ 1 + (binaryExpansion n j x + b x)) hrS]
        have hprod_erase : ∏ l ∈ S.erase r, (1 + (binaryExpansion n j l + b l)) =
            ∏ l ∈ S.erase r, (1 + binaryExpansion n j l) := by
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hlr : l ≠ r := (Finset.mem_erase.mp hl).1
          simp [b, hlr]
        rw [hprod_erase, ← add_mul]
        have hfac : (1 + binaryExpansion n j r) + (1 + (binaryExpansion n j r + b r)) = 1 := by
          simp only [b, Pi.single_eq_same]
          rcases zmod2_eq_zero_or_one (binaryExpansion n j r) with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
        rw [hfac, one_mul]
      rw [heq_fn] at hsum_mem
      exact (hcode_mem _).mp hsum_mem
    · rwa [Finset.erase_eq_of_notMem hrS]
  rw [compliesWithPartialOrder_iff_step]
  intro i j hi hstep
  rw [polarStep_iff, isLeftSwap_iff, isBinaryDomination_iff] at hstep
  rcases hstep with ⟨l, hl, hi0, hi1, hj0, hj1, hrest⟩ | hdom
  · let l₀ : Fin n := ⟨l, by omega⟩
    let l₁ : Fin n := ⟨l + 1, hl⟩
    have hl_ne : l₁ ≠ l₀ := fun h ↦ by have := congrArg Fin.val h; simp [l₀, l₁] at this
    let S := zeroBitSet n i
    have hl₁S : l₁ ∈ S := by simp [S, mem_zeroBitSet_iff, l₁, hi1]
    have hl₀S : l₀ ∉ S := by simp [S, mem_zeroBitSet_iff, l₀, hi0]
    let S' := S.erase l₁
    have hi_eq : ofZeroBitSet n S = i := ofZeroBitSet_zeroBitSet n i
    have hS'_mem : ofZeroBitSet n S' ∈ I := herase S l₁ (by rwa [hi_eq])
    let A := transvectionGL l₁ l₀ hl_ne
    have hA_inv : A⁻¹ = A := by
      rw [inv_eq_iff_mul_eq_one]
      exact Units.ext A.val_inv
    have hA_lower : ∀ r c : Fin n, r < c → A.1 r c = 0 := by
      intro r c hrc
      simp only [A, transvectionGL, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hrc),
        Matrix.of_apply, zero_add, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      rintro rfl rfl
      rw [Fin.lt_def] at hrc
      simp [l₀, l₁] at hrc
    have hA_blta : affinePerm n A 0 ∈ bltaSubgroup n s := by
      rw [mem_bltaSubgroup_iff]
      exact ⟨A, 0, rfl, isBlockLowerTriangular_of_isLowerTriangular n s hA_lower⟩
    have hperm := (mem_permAutGroup_iff.mp (hblta hA_blta))
      (polarRowMonomial n i ∘ binaryExpansion n) ((hcode_mem i).mpr hi)
    have hsum_mem : (polarRowMonomial n i ∘ binaryExpansion n) +
        ((polarRowMonomial n i ∘ binaryExpansion n) ∘ (affinePerm n A 0).symm) +
        (polarRowMonomial n (ofZeroBitSet n S') ∘ binaryExpansion n) ∈ polarCode n I :=
      (polarCode n I).add_mem
        ((polarCode n I).add_mem ((hcode_mem i).mpr hi) hperm)
        ((hcode_mem _).mpr hS'_mem)
    have hA_mulVec : ∀ v : Fin n → ZMod 2, ∀ k : Fin n,
        (A.1 *ᵥ v) k = v k + if k = l₁ then v l₀ else 0 := by
      intro v k
      have hexp : A.1 *ᵥ v = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v +
          (Matrix.of fun r c : Fin n ↦ if r = l₁ ∧ c = l₀ then (1 : ZMod 2) else 0) *ᵥ v :=
        Matrix.add_mulVec _ _ v
      rw [Matrix.one_mulVec] at hexp
      have hk := congr_fun hexp k
      rw [hk, Pi.add_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      by_cases hkl₁ : k = l₁
      · subst hkl₁
        simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      · simp [hkl₁]
    have heq_j : (polarRowMonomial n i ∘ binaryExpansion n) +
        ((polarRowMonomial n i ∘ binaryExpansion n) ∘ (affinePerm n A 0).symm) +
        (polarRowMonomial n (ofZeroBitSet n S') ∘ binaryExpansion n) =
        polarRowMonomial n j ∘ binaryExpansion n := by
      funext u
      have hsymm : (affinePerm n A 0).symm u = affinePerm n A 0 u := by
        change (affinePerm n A 0)⁻¹ u = _
        rw [affinePerm_inv, hA_inv, Matrix.mulVec_zero]
      simp only [Pi.add_apply, Function.comp_apply, hsymm, binaryExpansion_affinePerm, add_zero,
        polarRowMonomial_eq_prod_zeroBitSet, zeroBitSet_ofZeroBitSet]
      have hS_split : ∏ k ∈ S, (1 + binaryExpansion n u k) =
          (1 + binaryExpansion n u l₁) * ∏ k ∈ S', (1 + binaryExpansion n u k) :=
        (Finset.mul_prod_erase S _ hl₁S).symm
      have hSA_split : ∏ k ∈ S, (1 + (A.1 *ᵥ binaryExpansion n u) k) =
          (1 + (A.1 *ᵥ binaryExpansion n u) l₁) * ∏ k ∈ S', (1 + binaryExpansion n u k) := by
        rw [← Finset.mul_prod_erase S _ hl₁S]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkl₁ : k ≠ l₁ := (Finset.mem_erase.mp hk).1
        rw [hA_mulVec]
        simp [hkl₁]
      have hAl₁ : (A.1 *ᵥ binaryExpansion n u) l₁ =
          binaryExpansion n u l₁ + binaryExpansion n u l₀ := by
        rw [hA_mulVec]
        simp
      have hj_set : zeroBitSet n j = insert l₀ S' := by
        ext k
        simp only [mem_zeroBitSet_iff, Finset.mem_insert, S', Finset.mem_erase, S]
        by_cases hk0 : k = l₀
        · subst hk0; simp [l₀, hj0]
        · by_cases hk1 : k = l₁
          · subst hk1; simp [l₁, hj1, hl_ne]
          · have hne0 : k.val ≠ l := fun h ↦ hk0 (Fin.ext h)
            have hne1 : k.val ≠ l + 1 := fun h ↦ hk1 (Fin.ext h)
            simp [hk0, hk1, hrest k hne0 hne1]
      rw [hS_split, hSA_split, hAl₁, hj_set, Finset.prod_insert (by simp [S', hl₀S])]
      have hcoeff : (1 + binaryExpansion n u l₁) +
          (1 + (binaryExpansion n u l₁ + binaryExpansion n u l₀)) + 1 =
          1 + binaryExpansion n u l₀ := by
        rcases zmod2_eq_zero_or_one (binaryExpansion n u l₀) with h0 | h1 <;>
          rcases zmod2_eq_zero_or_one (binaryExpansion n u l₁) with g0 | g1
        · rw [h0, g0]; decide
        · rw [h0, g1]; decide
        · rw [h1, g0]; decide
        · rw [h1, g1]; decide
      calc (1 + binaryExpansion n u l₁) * (∏ k ∈ S', (1 + binaryExpansion n u k)) +
            (1 + (binaryExpansion n u l₁ + binaryExpansion n u l₀)) *
              (∏ k ∈ S', (1 + binaryExpansion n u k)) +
            (∏ k ∈ S', (1 + binaryExpansion n u k))
          = ((1 + binaryExpansion n u l₁) +
              (1 + (binaryExpansion n u l₁ + binaryExpansion n u l₀)) + 1) *
              (∏ k ∈ S', (1 + binaryExpansion n u k)) := by ring
        _ = (1 + binaryExpansion n u l₀) * (∏ k ∈ S', (1 + binaryExpansion n u k)) := by
            rw [hcoeff]
    rw [heq_j] at hsum_mem
    exact (hcode_mem j).mp hsum_mem
  · have hsub : zeroBitSet n j ⊆ zeroBitSet n i := by
      intro l hl
      simp only [mem_zeroBitSet_iff] at hl ⊢
      have hle := hdom l
      rw [hl, ZMod.val_zero] at hle
      rcases zmod2_eq_zero_or_one (binaryExpansion n i l) with h0 | h1
      · exact h0
      · rw [h1, ZMod.val_one] at hle; omega
    have hgen : ∀ (D : Finset (Fin n)) (T : Finset (Fin n)),
        D ⊆ T → ofZeroBitSet n T ∈ I → ofZeroBitSet n (T \ D) ∈ I := by
      intro D
      induction D using Finset.induction_on with
      | empty => intro T _ hT; simpa using hT
      | @insert r D' hrD' ih =>
        intro T hsubT hT
        have hT' := herase T r hT
        have hsub' : D' ⊆ T.erase r := by
          intro x hx
          exact Finset.mem_erase.mpr
            ⟨fun hxr ↦ hrD' (hxr ▸ hx), hsubT (Finset.mem_insert_of_mem hx)⟩
        have hdiff : T \ insert r D' = (T.erase r) \ D' := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [hdiff]
        exact ih (T.erase r) hsub' hT'
    have hres := hgen (zeroBitSet n i \ zeroBitSet n j) (zeroBitSet n i)
      Finset.sdiff_subset (by rwa [ofZeroBitSet_zeroBitSet])
    have hsdiff_eq : zeroBitSet n i \ (zeroBitSet n i \ zeroBitSet n j) = zeroBitSet n j :=
      Finset.sdiff_sdiff_eq_self hsub
    rw [hsdiff_eq, ofZeroBitSet_zeroBitSet] at hres
    exact hres

/-- **Theorem 2** (`main.tex:323-327`): Let $\mathbf{s}$ be a block profile (in fact, any list
of block sizes). A polar code $\mathcal{C} = \mathcal{C}(\mathcal{I})$ satisfies
$\mathrm{Aut}(\mathcal{C}) \supseteq \mathrm{BLTA}(\mathbf{s})$ if and only if its information
set $\mathcal{I}$ complies with $\preccurlyeq_{\mathbf{s}}$. -/
theorem theorem_two_blta_le_permAut_iff {n : ℕ} {s : List ℕ}
    {I : Finset (Fin (2 ^ n))} :
    bltaSubgroup n s ≤ permAutGroup (polarCode n I) ↔
      CompliesWithSymmPartialOrder n s I := by
  rw [compliesWithSymmPartialOrder_iff]
  constructor
  · intro hblta
    refine ⟨compliesWithPartialOrder_of_blta_le_permAut hblta, ?_⟩
    intro σ hσ
    rw [← digitPerm_mem_affineAutGroup_iff, mem_affineAutGroup_iff, mem_affinePermSubgroup_iff]
    exact ⟨hblta ((digitPerm_mem_bltaSubgroup_iff σ).mpr hσ),
      permGLMatrix σ, 0, (digitPerm_eq_affinePerm n σ).symm⟩
  · rintro ⟨hpo, hstab⟩ π hπ
    rw [mem_bltaSubgroup_iff] at hπ
    rcases hπ with ⟨A, b, rfl, hA_blt⟩
    obtain ⟨L₁, L₂, σ, hL₁, hL₂, rfl⟩ := lup_decomposition_gl n A
    have hL₁_aut : affinePerm n L₁ b ∈ affineAutGroup n (polarCode n I) :=
      lta_mem_affineAutGroup hpo L₁ hL₁ b
    have hL₂_aut : affinePerm n L₂ 0 ∈ affineAutGroup n (polarCode n I) :=
      lta_mem_affineAutGroup hpo L₂ hL₂ 0
    have hdecomp : affinePerm n (L₁ * permGLMatrix σ * L₂) b =
        affinePerm n L₁ b * digitPerm n σ * affinePerm n L₂ 0 := by
      rw [digitPerm_eq_affinePerm, affinePerm_mul, affinePerm_mul]
      simp [Matrix.mulVec_zero]
    have hσ_blk : σ ∈ blockPermSubgroup n s := by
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
      have hσ_blta : digitPerm n σ ∈ bltaSubgroup n s := by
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
      exact (digitPerm_mem_bltaSubgroup_iff σ).mp hσ_blta
    have hσ_aut : affinePerm n (permGLMatrix σ) 0 ∈ affineAutGroup n (polarCode n I) := by
      rw [← digitPerm_eq_affinePerm]
      exact (digitPerm_mem_affineAutGroup_iff σ).mpr (hstab hσ_blk)
    rw [hdecomp, digitPerm_eq_affinePerm]
    exact (mem_affineAutGroup_iff.mp ((affineAutGroup n (polarCode n I)).mul_mem
      ((affineAutGroup n (polarCode n I)).mul_mem hL₁_aut hσ_aut) hL₂_aut)).1

end Papers.arxiv_2305_01214
