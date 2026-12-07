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

public import Papers.arxiv_2305_01214.AffineAutomorphisms

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Characterization of Affine Automorphisms of Polar Codes (Theorem 1)

This module proves Theorem 1 of Geiselhart, Clausius, and ten Brink (`arXiv:2305.01214v1`),
characterizing the affine automorphism group $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C})$ of a
polar code $\mathcal{C} = \mathcal{C}(\mathcal{I})$ whose information set follows the polar
partial order $\preccurlyeq$ as $\mathrm{BLTA}(\mathbf{s})$, where $\mathbf{s}$ is the
block profile of $\mathrm{Stab}(\mathcal{I})$.

## Main declarations

* `Papers.arxiv_2305_01214.zeroBitSet`, `Papers.arxiv_2305_01214.ofZeroBitSet`:
  equivalence between channel indices in $\mathbb{Z}_{2^n}$ and zero-bit coordinate sets in
  $\mathcal{P}(\mathbb{Z}_n)$.
* `Papers.arxiv_2305_01214.suffixWeight`,
  `Papers.arxiv_2305_01214.polarLE_iff_suffixWeight_le`: suffix-weight characterization of the
  synthetic channel partial order $\preccurlyeq$.
* `Papers.arxiv_2305_01214.lta_mem_affineAutGroup`: lower-triangular affine permutations
  preserve any polar code whose information set complies with $\preccurlyeq$.
* `Papers.arxiv_2305_01214.digitPerm_mem_affineAutGroup_iff`: $f_\sigma$ belongs to
  $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C}(\mathcal{I}))$ iff
  $\sigma \in \mathrm{Stab}(\mathcal{I})$.
* `Papers.arxiv_2305_01214.theorem_one_affineAutGroup_eq_blta`: **Theorem 1**
  (`main.tex:259-260`), $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C}) = \mathrm{BLTA}(\mathbf{s})$.

## Source correspondence

* Section II-E (`main.tex:259-260`): Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01214

open scoped Matrix

/-! ### Zero-Bit Support Sets and Suffix-Weight Characterization of `polarLE` -/

/-- Set of bit positions where the LSB-first expansion of `i` equals `0`. -/
def zeroBitSet (n : ℕ) (i : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter fun l ↦ binaryExpansion n i l = 0

@[simp]
theorem mem_zeroBitSet_iff (n : ℕ) (i : Fin (2 ^ n)) (l : Fin n) :
    l ∈ zeroBitSet n i ↔ binaryExpansion n i l = 0 := by
  unfold zeroBitSet
  simp

/-- Channel index in $\mathbb{Z}_{2^n}$ whose zero-bit positions are precisely `S`. -/
def ofZeroBitSet (n : ℕ) (S : Finset (Fin n)) : Fin (2 ^ n) :=
  (binaryExpansion n).symm fun l ↦ if l ∈ S then 0 else 1

@[simp]
theorem binaryExpansion_ofZeroBitSet (n : ℕ) (S : Finset (Fin n)) (l : Fin n) :
    binaryExpansion n (ofZeroBitSet n S) l = if l ∈ S then 0 else 1 := by
  unfold ofZeroBitSet
  simp

@[simp]
theorem zeroBitSet_ofZeroBitSet (n : ℕ) (S : Finset (Fin n)) :
    zeroBitSet n (ofZeroBitSet n S) = S := by
  ext l
  simp [ite_eq_left_iff]

@[simp]
theorem ofZeroBitSet_zeroBitSet (n : ℕ) (i : Fin (2 ^ n)) :
    ofZeroBitSet n (zeroBitSet n i) = i := by
  apply (binaryExpansion n).injective
  funext l
  simp only [binaryExpansion_ofZeroBitSet, mem_zeroBitSet_iff]
  split_ifs with h
  · exact h.symm
  · rcases zmod2_eq_zero_or_one (binaryExpansion n i l) with h0 | h1
    · exact absurd h0 h
    · exact h1.symm

/-- Express `polarRowMonomial n i x` as the product $\prod_{l \in \mathrm{zero}(i)} (1 + x_l)$. -/
theorem polarRowMonomial_eq_prod_zeroBitSet (n : ℕ) (i : Fin (2 ^ n))
    (x : Fin n → ZMod 2) :
    polarRowMonomial n i x = ∏ l ∈ zeroBitSet n i, (1 + x l) := by
  rw [polarRowMonomial_def, ← Finset.prod_subset (Finset.subset_univ (zeroBitSet n i))]
  · refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [mem_zeroBitSet_iff] at hl
    rw [hl]
    ring
  · intro l _ hl
    rw [mem_zeroBitSet_iff] at hl
    rcases zmod2_eq_zero_or_one (binaryExpansion n i l) with h0 | h1
    · exact absurd h0 hl
    · rw [h1]
      have htwo : (1 + 1 : ZMod 2) = 0 := rfl
      rw [htwo, zero_mul, add_zero]

/-- Suffix Hamming weight $\sum_{l \ge k} \hat{i}_l$ of `i` from bit position `k` upward. -/
def suffixWeight (n : ℕ) (i : Fin (2 ^ n)) (k : ℕ) : ℕ :=
  ∑ l : Fin n, if k ≤ l.val then (binaryExpansion n i l).val else 0

theorem suffixWeight_def (n : ℕ) (i : Fin (2 ^ n)) (k : ℕ) :
    suffixWeight n i k = ∑ l : Fin n, if k ≤ l.val then (binaryExpansion n i l).val else 0 := by
  unfold suffixWeight
  rfl

private def bitRank (n : ℕ) (i : Fin (2 ^ n)) : ℕ :=
  ∑ l : Fin n, (l.val + 1) * (binaryExpansion n i l).val

private theorem sum_suffixWeight_eq_bitRank (n : ℕ) (i : Fin (2 ^ n)) :
    ∑ k : Fin n, suffixWeight n i k.val = bitRank n i := by
  simp only [suffixWeight_def, bitRank]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfilter : ∑ k : Fin n, (if k.val ≤ l.val then (binaryExpansion n i l).val else 0) =
      ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val ≤ l.val),
        (binaryExpansion n i l).val := by
    rw [← Finset.sum_filter]
  rw [hfilter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hbij : Finset.univ.filter (fun k : Fin n ↦ k.val ≤ l.val) =
      Finset.image (fun m : Fin (l.val + 1) ↦ (⟨m.val, by omega⟩ : Fin n)) Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hle
      exact ⟨⟨k.val, by omega⟩, Fin.ext rfl⟩
    · rintro ⟨m, rfl⟩
      exact Nat.le_of_lt_succ m.2
  rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (Fin.mk.inj h)),
    Finset.card_fin]

private theorem suffixWeight_le_of_polarLE {n : ℕ} {a b : Fin (2 ^ n)} (hab : polarLE n a b) :
    ∀ k : ℕ, suffixWeight n a k ≤ suffixWeight n b k := by
  rw [polarLE_iff] at hab
  induction hab with
  | refl => intro _; exact le_rfl
  | @tail x y _ hxy ih =>
    intro k
    refine (ih k).trans ?_
    rw [polarStep_iff, isLeftSwap_iff, isBinaryDomination_iff] at hxy
    simp only [suffixWeight_def]
    rcases hxy with ⟨l, hl, hx0, hx1, hy0, hy1, hrest⟩ | hdom
    · let l₀ : Fin n := ⟨l, by omega⟩
      let l₁ : Fin n := ⟨l + 1, hl⟩
      have hl01 : l₀ ≠ l₁ := fun h ↦ by have := congrArg Fin.val h; simp [l₀, l₁] at this
      have hsplit : ∀ z : Fin (2 ^ n),
          (∑ u : Fin n, if k ≤ u.val then (binaryExpansion n z u).val else 0) =
            (if k ≤ l then (binaryExpansion n z l₀).val else 0) +
            (if k ≤ l + 1 then (binaryExpansion n z l₁).val else 0) +
            ∑ u ∈ (Finset.univ.erase l₀).erase l₁,
              if k ≤ u.val then (binaryExpansion n z u).val else 0 := by
        intro z
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hl01.symm, Finset.mem_univ l₁⟩)]
        simp only [l₀, l₁]
        ring
      rw [hsplit x, hsplit y, hx0, hx1, hy0, hy1]
      have hrest_sum : (∑ u ∈ (Finset.univ.erase l₀).erase l₁,
            if k ≤ u.val then (binaryExpansion n x u).val else 0) =
          ∑ u ∈ (Finset.univ.erase l₀).erase l₁,
            if k ≤ u.val then (binaryExpansion n y u).val else 0 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hu
        have hu0 : u.val ≠ l := fun h ↦ hu.2.1 (Fin.ext h)
        have hu1 : u.val ≠ l + 1 := fun h ↦ hu.1 (Fin.ext h)
        rw [hrest u hu0 hu1]
      rw [hrest_sum]
      simp only [ZMod.val_one, ZMod.val_zero]
      split_ifs <;> omega
    · refine Finset.sum_le_sum fun u _ ↦ ?_
      split_ifs
      · exact hdom u
      · exact le_rfl

private theorem polarLE_ofZeroBitSet_swap_adj {n : ℕ} (U : Finset (Fin n))
    {m r : Fin n} (hmr : m.val + 1 = r.val) (hrU : r ∈ U) (hmU : m ∉ U) :
    polarLE n (ofZeroBitSet n U) (ofZeroBitSet n ((U.erase r) ∪ {m})) := by
  apply polarLE_of_isLeftSwap
  rw [isLeftSwap_iff]
  have hr_eq : (⟨m.val + 1, by omega⟩ : Fin n) = r := Fin.ext hmr
  refine ⟨m.val, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hmU]
  · rw [hr_eq]; simp [hrU]
  · simp
  · rw [hr_eq]; simp [show r ≠ m by intro h; rw [h] at hmr; omega]
  · intro l' hl0 hl1
    have hne_m : l' ≠ m := fun h ↦ hl0 (congrArg Fin.val h)
    have hne_r : l' ≠ r := fun h ↦ hl1 ((congrArg Fin.val h).trans hmr.symm)
    simp [hne_m, hne_r]

/-- Dropping a zero bit (flipping `0` to `1`) moves up in the polar partial order. -/
theorem polarLE_ofZeroBitSet_erase {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    polarLE n (ofZeroBitSet n S) (ofZeroBitSet n (S.erase r)) := by
  apply polarLE_of_isBinaryDomination
  rw [isBinaryDomination_iff]
  intro l
  simp only [binaryExpansion_ofZeroBitSet, Finset.mem_erase]
  by_cases hlr : l = r
  · subst hlr
    by_cases hlS : l ∈ S <;> simp [hlS]
  · simp [hlr]

/-- Replacing a zero bit at `r` with a strictly smaller position `c < r` gives `polarLE`. -/
theorem polarLE_ofZeroBitSet_replace_of_lt {n : ℕ} (S : Finset (Fin n))
    {c r : Fin n} (hcr : c < r) (hr : r ∈ S) (hc : c ∉ S) :
    polarLE n (ofZeroBitSet n S) (ofZeroBitSet n ((S.erase r) ∪ {c})) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hcr
  induction d generalizing S r with
  | zero =>
    exact polarLE_ofZeroBitSet_swap_adj S (by omega) hr hc
  | succ d ih =>
    have hr_lt : r.val < n := r.2
    let m : Fin n := ⟨c.val + d + 1, by omega⟩
    have hcm : c < m := by rw [Fin.lt_def]; simp [m]
    have hmr : m.val + 1 = r.val := by simp [m]; omega
    have hne_rm : r ≠ m := fun h ↦ by rw [h] at hmr; omega
    have hne_cm : c ≠ m := ne_of_lt hcm
    have hne_rc : r ≠ c := ne_of_gt hcr
    by_cases hmS : m ∈ S
    · have h1 := ih S hcm hmS hc (by simp [m])
      have hrS' : r ∈ (S.erase m) ∪ {c} := by simp [hr, hne_rm]
      have hmS' : m ∉ (S.erase m) ∪ {c} := by simp [hne_cm.symm]
      have h2 := polarLE_ofZeroBitSet_swap_adj ((S.erase m) ∪ {c}) hmr hrS' hmS'
      have heq : (((S.erase m) ∪ {c}).erase r) ∪ {m} = (S.erase r) ∪ {c} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        by_cases hxr : x = r
        · subst hxr; simp [hne_rm, hne_rc]
        · by_cases hxm : x = m
          · subst hxm; simp [hne_rm.symm, hmS]
          · by_cases hxc : x = c <;> simp [hxr, hxm, hxc, hne_rc.symm]
      rw [heq] at h2
      exact polarLE_trans n h1 h2
    · have h1 := polarLE_ofZeroBitSet_swap_adj S hmr hr hmS
      have hmS' : m ∈ (S.erase r) ∪ {m} := by simp
      have hcS' : c ∉ (S.erase r) ∪ {m} := by simp [hc, hne_cm]
      have h2 := ih ((S.erase r) ∪ {m}) hcm hmS' hcS' (by simp [m])
      have heq : (((S.erase r) ∪ {m}).erase m) ∪ {c} = (S.erase r) ∪ {c} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        by_cases hxr : x = r <;> by_cases hxm : x = m <;> by_cases hxc : x = c <;>
          simp [hxr, hxm, hxc, hmS, hne_rc]
      rw [heq] at h2
      exact polarLE_trans n h1 h2

private theorem polarLE_of_suffixWeight_le {n : ℕ} {a b : Fin (2 ^ n)}
    (hsuf : ∀ k : ℕ, suffixWeight n a k ≤ suffixWeight n b k) :
    polarLE n a b := by
  have hrank : ∀ m : ℕ, ∀ x : Fin (2 ^ n),
      bitRank n b - bitRank n x = m →
      (∀ k : ℕ, suffixWeight n x k ≤ suffixWeight n b k) →
      polarLE n x b := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hm hxsuf
      by_cases hxb : x = b
      · subst hxb; exact polarLE_refl n x
      · let diffs := Finset.univ.filter fun l : Fin n ↦
          binaryExpansion n x l ≠ binaryExpansion n b l
        have hdiffs : diffs.Nonempty := by
          by_contra hno
          rw [Finset.not_nonempty_iff_eq_empty] at hno
          apply hxb
          apply (binaryExpansion n).injective
          funext l
          by_contra hne
          have hmem : l ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
          rw [hno] at hmem
          exact Finset.notMem_empty l hmem
        let k₀ : Fin n := diffs.max' hdiffs
        have hk₀_diff : binaryExpansion n x k₀ ≠ binaryExpansion n b k₀ :=
          (Finset.mem_filter.mp (Finset.max'_mem diffs hdiffs)).2
        have habove : ∀ l : Fin n, k₀ < l → binaryExpansion n x l = binaryExpansion n b l := by
          intro l hkl
          by_contra hne
          have hle := Finset.le_max' diffs l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
          exact absurd hkl (not_lt_of_ge hle)
        have habove_suf : suffixWeight n x (k₀.val + 1) = suffixWeight n b (k₀.val + 1) := by
          simp only [suffixWeight_def]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with hl
          · rw [habove l (by rw [Fin.lt_def]; omega)]
          · rfl
        have hk₀_split : ∀ z : Fin (2 ^ n),
            suffixWeight n z k₀.val =
              (binaryExpansion n z k₀).val + suffixWeight n z (k₀.val + 1) := by
          intro z
          simp only [suffixWeight_def]
          rw [← Finset.add_sum_erase Finset.univ
            (fun l : Fin n ↦ if k₀.val ≤ l.val then (binaryExpansion n z l).val else 0)
            (Finset.mem_univ k₀)]
          conv_rhs =>
            arg 2
            rw [← Finset.add_sum_erase Finset.univ
              (fun l : Fin n ↦ if k₀.val + 1 ≤ l.val then (binaryExpansion n z l).val else 0)
              (Finset.mem_univ k₀)]
          have h_not : ¬ k₀.val + 1 ≤ k₀.val := by omega
          simp only [le_refl, ↓reduceIte, h_not, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hne : l ≠ k₀ := (Finset.mem_erase.mp hl).1
          have hiff : k₀.val ≤ l.val ↔ k₀.val + 1 ≤ l.val := by
            have : l.val ≠ k₀.val := fun h ↦ hne (Fin.ext h)
            omega
          simp [hiff]
        have hx0 : binaryExpansion n x k₀ = 0 := by
          rcases zmod2_eq_zero_or_one (binaryExpansion n x k₀) with hx0 | hx1
          · exact hx0
          · rcases zmod2_eq_zero_or_one (binaryExpansion n b k₀) with hb0 | hb1
            · exfalso
              have hle := hxsuf k₀.val
              rw [hk₀_split x, hk₀_split b, habove_suf, hx1, hb0] at hle
              simp at hle
            · exact absurd (hx1.trans hb1.symm) hk₀_diff
        have hb1 : binaryExpansion n b k₀ = 1 := by
          rcases zmod2_eq_zero_or_one (binaryExpansion n b k₀) with hb0 | hb1
          · exact absurd (hx0.trans hb0.symm) hk₀_diff
          · exact hb1
        have hk₀_lt_suf : suffixWeight n x k₀.val < suffixWeight n b k₀.val := by
          rw [hk₀_split x, hk₀_split b, habove_suf, hx0, hb1]
          simp
        have hrank_le : ∀ z : Fin (2 ^ n),
            (∀ k : ℕ, suffixWeight n z k ≤ suffixWeight n b k) →
            bitRank n z ≤ bitRank n b := by
          intro z hz
          rw [← sum_suffixWeight_eq_bitRank n z, ← sum_suffixWeight_eq_bitRank n b]
          exact Finset.sum_le_sum fun k _ ↦ hz k.val
        by_cases hstrict : ∀ k ≤ k₀.val, suffixWeight n x k < suffixWeight n b k
        · let x' : Fin (2 ^ n) := ofZeroBitSet n ((zeroBitSet n x).erase k₀)
          have hxx' : polarLE n x x' := by
            simpa [x', ofZeroBitSet_zeroBitSet] using
              polarLE_ofZeroBitSet_erase (zeroBitSet n x) k₀
          have hx'_bit : ∀ l : Fin n,
              binaryExpansion n x' l = if l = k₀ then 1 else binaryExpansion n x l := by
            intro l
            simp only [x', binaryExpansion_ofZeroBitSet, Finset.mem_erase, mem_zeroBitSet_iff]
            by_cases hlk : l = k₀
            · subst hlk; simp
            · rcases zmod2_eq_zero_or_one (binaryExpansion n x l) with h0 | h1 <;>
                simp [*]
          have hx'suf : ∀ k : ℕ, suffixWeight n x' k ≤ suffixWeight n b k := by
            intro k
            simp only [suffixWeight_def]
            have heq_x' : (∑ l : Fin n, if k ≤ l.val then (binaryExpansion n x' l).val else 0) =
                (if k ≤ k₀.val then 1 else 0) +
                ∑ l : Fin n, if k ≤ l.val then (binaryExpansion n x l).val else 0 := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun l : Fin n ↦ if k ≤ l.val then (binaryExpansion n x' l).val else 0)
                (Finset.mem_univ k₀)]
              conv_rhs =>
                arg 2
                rw [← Finset.add_sum_erase Finset.univ
                  (fun l : Fin n ↦ if k ≤ l.val then (binaryExpansion n x l).val else 0)
                  (Finset.mem_univ k₀)]
              have hrest : (∑ l ∈ Finset.univ.erase k₀,
                    if k ≤ l.val then (binaryExpansion n x' l).val else 0) =
                  ∑ l ∈ Finset.univ.erase k₀,
                    if k ≤ l.val then (binaryExpansion n x l).val else 0 := by
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hne := (Finset.mem_erase.mp hl).1
                rw [hx'_bit l]
                simp only [hne, ↓reduceIte]
              rw [hrest, hx'_bit k₀]
              simp only [↓reduceIte, hx0, ZMod.val_one, ZMod.val_zero]
              split_ifs <;> omega
            rw [heq_x']
            by_cases hkk₀ : k ≤ k₀.val
            · have hlt := hstrict k hkk₀
              simp only [suffixWeight_def] at hlt
              simp only [hkk₀, ↓reduceIte]
              omega
            · simp only [hkk₀, ↓reduceIte, zero_add]
              exact hxsuf k
          have hrank_lt : bitRank n x < bitRank n x' := by
            rw [← sum_suffixWeight_eq_bitRank n x, ← sum_suffixWeight_eq_bitRank n x']
            refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
            · intro k _
              simp only [suffixWeight_def]
              refine Finset.sum_le_sum fun l _ ↦ ?_
              split_ifs
              · rw [hx'_bit l]
                split_ifs with hlk
                · subst hlk; rw [hx0]; simp
                · exact le_rfl
              · exact le_rfl
            · simp only [suffixWeight_def]
              rw [← Finset.add_sum_erase Finset.univ
                (fun l : Fin n ↦ if k₀.val ≤ l.val then (binaryExpansion n x l).val else 0)
                (Finset.mem_univ k₀)]
              conv_rhs =>
                rw [← Finset.add_sum_erase Finset.univ
                  (fun l : Fin n ↦ if k₀.val ≤ l.val then (binaryExpansion n x' l).val else 0)
                  (Finset.mem_univ k₀)]
              have hrest : (∑ l ∈ Finset.univ.erase k₀,
                    if k₀.val ≤ l.val then (binaryExpansion n x l).val else 0) =
                  ∑ l ∈ Finset.univ.erase k₀,
                    if k₀.val ≤ l.val then (binaryExpansion n x' l).val else 0 := by
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hne := (Finset.mem_erase.mp hl).1
                rw [hx'_bit l]
                simp only [hne, ↓reduceIte]
              rw [hrest, hx'_bit k₀]
              simp only [↓reduceIte, hx0, le_refl, ZMod.val_zero, ZMod.val_one]
              omega
          have hrank_b := hrank_le x' hx'suf
          have hsub : bitRank n b - bitRank n x' < m := by omega
          exact polarLE_trans n hxx' (ih _ hsub x' rfl hx'suf)
        · push Not at hstrict
          obtain ⟨k, hkk₀, hkge⟩ := hstrict
          have hkeq : suffixWeight n x k = suffixWeight n b k := le_antisymm (hxsuf k) hkge
          have hk_lt : k < k₀.val := by
            by_contra hge
            have : k = k₀.val := by omega
            subst this; omega
          let onesBelow := Finset.univ.filter fun l : Fin n ↦
            l < k₀ ∧ binaryExpansion n x l = 1
          have hones_ne : onesBelow.Nonempty := by
            by_contra hno
            rw [Finset.not_nonempty_iff_eq_empty] at hno
            have hxsuf_eq : suffixWeight n x k = suffixWeight n x k₀.val := by
              simp only [suffixWeight_def]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              by_cases hlk : k ≤ l.val
              · by_cases hlk₀ : k₀.val ≤ l.val
                · simp [hlk, hlk₀]
                · have hlt : l < k₀ := by rw [Fin.lt_def]; omega
                  have hl0 : binaryExpansion n x l = 0 := by
                    by_contra hne
                    rcases zmod2_eq_zero_or_one (binaryExpansion n x l) with h0 | h1
                    · exact hne h0
                    · have hmem : l ∈ onesBelow :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt, h1⟩
                      rw [hno] at hmem
                      exact Finset.notMem_empty l hmem
                  simp [hlk, hlk₀, hl0]
              · have hnotk₀ : ¬ k₀.val ≤ l.val := by omega
                simp [hlk, hnotk₀]
            have hbsuf_ge : suffixWeight n b k₀.val ≤ suffixWeight n b k := by
              simp only [suffixWeight_def]
              refine Finset.sum_le_sum fun l _ ↦ ?_
              split_ifs with h1 h2 <;> omega
            omega
          let j : Fin n := onesBelow.max' hones_ne
          have hj_lt : j < k₀ := (Finset.mem_filter.mp (Finset.max'_mem onesBelow hones_ne)).2.1
          have hj1 : binaryExpansion n x j = 1 :=
            (Finset.mem_filter.mp (Finset.max'_mem onesBelow hones_ne)).2.2
          have hmid_zero : ∀ l : Fin n, j < l → l < k₀ → binaryExpansion n x l = 0 := by
            intro l hjl hlk₀
            rcases zmod2_eq_zero_or_one (binaryExpansion n x l) with h0 | h1
            · exact h0
            · have hle := Finset.le_max' onesBelow l
                (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlk₀, h1⟩)
              exact absurd hjl (not_lt_of_ge hle)
          let x' : Fin (2 ^ n) := ofZeroBitSet n (((zeroBitSet n x).erase k₀) ∪ {j})
          have hk₀_mem : k₀ ∈ zeroBitSet n x := (mem_zeroBitSet_iff n x k₀).mpr hx0
          have hj_nmem : j ∉ zeroBitSet n x := by
            rw [mem_zeroBitSet_iff, hj1]; exact one_ne_zero
          have hxx' : polarLE n x x' := by
            simpa [x', ofZeroBitSet_zeroBitSet] using
              polarLE_ofZeroBitSet_replace_of_lt (zeroBitSet n x) hj_lt hk₀_mem hj_nmem
          have hx'_bit : ∀ l : Fin n, binaryExpansion n x' l =
              if l = j then 0 else if l = k₀ then 1 else binaryExpansion n x l := by
            intro l
            simp only [x', binaryExpansion_ofZeroBitSet, Finset.mem_union, Finset.mem_erase,
              Finset.mem_singleton, mem_zeroBitSet_iff]
            by_cases hlj : l = j
            · subst hlj; simp [ne_of_lt hj_lt]
            · by_cases hlk : l = k₀
              · subst hlk; simp [hlj]
              · rcases zmod2_eq_zero_or_one (binaryExpansion n x l) with h0 | h1 <;>
                  simp [*]
          have hj_suf_eq : ∀ m : ℕ, j.val < m → m ≤ k₀.val →
              suffixWeight n x m = suffixWeight n x k₀.val := by
            intro m hjm hmk₀
            simp only [suffixWeight_def]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            by_cases hlm : m ≤ l.val
            · by_cases hlk₀ : k₀.val ≤ l.val
              · simp [hlm, hlk₀]
              · have hjl : j < l := by rw [Fin.lt_def]; omega
                have hlk : l < k₀ := by rw [Fin.lt_def]; omega
                simp [hlm, hlk₀, hmid_zero l hjl hlk]
            · have hnotk₀ : ¬ k₀.val ≤ l.val := by omega
              simp [hlm, hnotk₀]
          have hxsuf_add : ∀ m : ℕ, suffixWeight n x' m + (if m ≤ j.val then 1 else 0) =
              suffixWeight n x m + (if m ≤ k₀.val then 1 else 0) := by
            intro m
            simp only [suffixWeight_def]
            have hj_ne_k₀ : j ≠ k₀ := ne_of_lt hj_lt
            rw [← Finset.add_sum_erase Finset.univ
              (fun l : Fin n ↦ if m ≤ l.val then (binaryExpansion n x' l).val else 0)
              (Finset.mem_univ k₀),
              ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase k₀)
              (fun l : Fin n ↦ if m ≤ l.val then (binaryExpansion n x' l).val else 0)
              (Finset.mem_erase.mpr ⟨hj_ne_k₀, Finset.mem_univ j⟩)]
            conv_rhs =>
              arg 1
              rw [← Finset.add_sum_erase Finset.univ
                (fun l : Fin n ↦ if m ≤ l.val then (binaryExpansion n x l).val else 0)
                (Finset.mem_univ k₀),
                ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase k₀)
                (fun l : Fin n ↦ if m ≤ l.val then (binaryExpansion n x l).val else 0)
                (Finset.mem_erase.mpr ⟨hj_ne_k₀, Finset.mem_univ j⟩)]
            have hrest : (∑ l ∈ (Finset.univ.erase k₀).erase j,
                  if m ≤ l.val then (binaryExpansion n x' l).val else 0) =
                ∑ l ∈ (Finset.univ.erase k₀).erase j,
                  if m ≤ l.val then (binaryExpansion n x l).val else 0 := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hl
              rw [hx'_bit l]
              simp only [hl.1, hl.2.1, ↓reduceIte]
            rw [hrest, hx'_bit j, hx'_bit k₀]
            simp only [hj_ne_k₀.symm, ↓reduceIte, hx0, hj1, ZMod.val_zero, ZMod.val_one]
            split_ifs <;> omega
          have hx'suf : ∀ m : ℕ, suffixWeight n x' m ≤ suffixWeight n b m := by
            intro m
            have hadd := hxsuf_add m
            by_cases hmj : m ≤ j.val
            · have hmk₀ : m ≤ k₀.val := hmj.trans (le_of_lt hj_lt)
              simp only [hmj, hmk₀, ↓reduceIte] at hadd
              have heq_m : suffixWeight n x' m = suffixWeight n x m := by omega
              rw [heq_m]; exact hxsuf m
            · by_cases hmk₀ : m ≤ k₀.val
              · simp only [hmj, hmk₀, ↓reduceIte, add_zero] at hadd
                have hjm : j.val < m := Nat.lt_of_not_ge hmj
                have heq_m := hj_suf_eq m hjm hmk₀
                have hb_mono : suffixWeight n b k₀.val ≤ suffixWeight n b m := by
                  simp only [suffixWeight_def]
                  refine Finset.sum_le_sum fun l _ ↦ ?_
                  split_ifs <;> omega
                omega
              · simp only [hmj, hmk₀, ↓reduceIte, add_zero] at hadd
                have heq_m : suffixWeight n x' m = suffixWeight n x m := by omega
                rw [heq_m]; exact hxsuf m
          have hrank_lt : bitRank n x < bitRank n x' := by
            rw [← sum_suffixWeight_eq_bitRank n x, ← sum_suffixWeight_eq_bitRank n x']
            refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
            · intro m _
              have hadd := hxsuf_add m.val
              split_ifs at hadd with h1 h2
              · omega
              · have : j.val < k₀.val := hj_lt; omega
              · omega
              · omega
            · have hadd := hxsuf_add k₀.val
              have hnot_kj : ¬ k₀.val ≤ j.val := not_le_of_gt hj_lt
              simp only [hnot_kj, le_refl, ↓reduceIte, add_zero] at hadd
              omega
          have hrank_b := hrank_le x' hx'suf
          have hsub : bitRank n b - bitRank n x' < m := by omega
          exact polarLE_trans n hxx' (ih _ hsub x' rfl hx'suf)
  exact hrank (bitRank n b - bitRank n a) a rfl hsuf

/-- Characterization of the synthetic channel partial order $i \preccurlyeq j$ via suffix
Hamming weights: $i \preccurlyeq j$ if and only if
$\sum_{l \ge k} \hat{i}_l \le \sum_{l \ge k} \hat{j}_l$ for every $k \in \mathbb{N}$. -/
theorem polarLE_iff_suffixWeight_le (n : ℕ) (a b : Fin (2 ^ n)) :
    polarLE n a b ↔ ∀ k : ℕ, suffixWeight n a k ≤ suffixWeight n b k :=
  ⟨suffixWeight_le_of_polarLE, polarLE_of_suffixWeight_le⟩

/-! ### Lower-Triangular Affine Automorphisms -/

private theorem prod_linear_lowerTriangular_expand {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hL : ∀ r c : Fin n, r < c → A.1 r c = 0) (b : Fin n → ZMod 2) :
    ∀ S : Finset (Fin n), ∃ coeff : Finset (Fin n) → ZMod 2,
      (∀ T, coeff T ≠ 0 → polarLE n (ofZeroBitSet n S) (ofZeroBitSet n T)) ∧
      ∀ x : Fin n → ZMod 2,
        (∏ r ∈ S, (1 + (A.1 *ᵥ x + b) r)) =
          ∑ T : Finset (Fin n), coeff T * ∏ l ∈ T, (1 + x l) := by
  have hdiag := (lowerTriangular_inv A hL).1
  have hrow_decomp : ∀ (r : Fin n) (x : Fin n → ZMod 2),
      1 + (A.1 *ᵥ x + b) r =
        (1 + x r) +
        (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * (1 + x c)) +
        (b r + ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c) := by
    intro r x
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hdiag r, one_mul]
    have herase : Finset.univ.erase r = Finset.univ.filter (fun c : Fin n ↦ c < r) ∪
        Finset.univ.filter (fun c : Fin n ↦ r < c) := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun c : Fin n ↦ c < r))
        (Finset.univ.filter (fun c : Fin n ↦ r < c)) := by
      rw [Finset.disjoint_filter]
      intro c _ h1 h2
      omega
    rw [herase, Finset.sum_union hdisj]
    have hupper : ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ r < c), A.1 r c * x c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [hL r c (Finset.mem_filter.mp hc).2, zero_mul]
    rw [hupper, add_zero]
    have hsum_comb :
        (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * (1 + x c)) +
        (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * x c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have htwo : (1 + 1 : ZMod 2) = 0 := rfl
      calc A.1 r c * (1 + x c) + A.1 r c
          = A.1 r c * ((1 + 1) + x c) := by ring
        _ = A.1 r c * x c := by rw [htwo, zero_add]
    calc 1 + (x r + (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * x c) + b r)
        = (1 + x r) + (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * x c) +
            b r := by ring
      _ = (1 + x r) +
          ((∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * (1 + x c)) +
           (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c)) + b r := by
          rw [hsum_comb]
      _ = (1 + x r) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * (1 + x c)) +
          (b r + ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c) := by ring
  have hsq : ∀ (u : Fin n) (x : Fin n → ZMod 2), (1 + x u) * (1 + x u) = 1 + x u := by
    intro u x
    rcases zmod2_eq_zero_or_one (x u) with h | h <;> rw [h] <;> decide
  have hmul_mon : ∀ (u : Fin n) (T : Finset (Fin n)) (x : Fin n → ZMod 2),
      (1 + x u) * (∏ l ∈ T, (1 + x l)) = ∏ l ∈ insert u T, (1 + x l) := by
    intro u T x
    by_cases huT : u ∈ T
    · rw [Finset.insert_eq_of_mem huT, ← Finset.mul_prod_erase T _ huT, ← mul_assoc, hsq u x]
    · rw [Finset.prod_insert huT]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun T ↦ if T = ∅ then 1 else 0, ?_, ?_⟩
    · intro T hne
      have hT : T = ∅ := by by_contra h; simp [h] at hne
      subst hT
      exact polarLE_refl n _
    · intro x
      simp
  | @insert r S' hrS' ih =>
    obtain ⟨coeff', hsupp', heq'⟩ := ih
    let γ : ZMod 2 := b r + ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c
    let newCoeff : Finset (Fin n) → ZMod 2 := fun U ↦
      γ * coeff' U +
      (∑ T : Finset (Fin n), if insert r T = U then coeff' T else 0) +
      (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r),
        ∑ T : Finset (Fin n), if insert c T = U then A.1 r c * coeff' T else 0)
    refine ⟨newCoeff, ?_, ?_⟩
    · intro U hne
      have hdrop_r : polarLE n (ofZeroBitSet n (insert r S')) (ofZeroBitSet n S') := by
        simpa [Finset.erase_insert hrS'] using polarLE_ofZeroBitSet_erase (insert r S') r
      by_cases h1 : γ * coeff' U ≠ 0
      · have hcU : coeff' U ≠ 0 := right_ne_zero_of_mul h1
        exact polarLE_trans n hdrop_r (hsupp' U hcU)
      · push Not at h1
        have hstep_ins : ∀ (c : Fin n) (T : Finset (Fin n)), c ≤ r → coeff' T ≠ 0 →
            polarLE n (ofZeroBitSet n (insert r S')) (ofZeroBitSet n (insert c T)) := by
          intro c T hcr hcT
          by_cases hcT_mem : c ∈ T
          · have hdrop := polarLE_trans n hdrop_r (hsupp' T hcT)
            rwa [Finset.insert_eq_of_mem hcT_mem]
          · have hsuf := (polarLE_iff_suffixWeight_le n _ _).mp (hsupp' T hcT)
            rw [polarLE_iff_suffixWeight_le]
            intro k
            have hsuf_k := hsuf k
            simp only [suffixWeight_def, binaryExpansion_ofZeroBitSet, Finset.mem_insert]
              at hsuf_k ⊢
            have hdiff : ∀ (u : Fin n) (W : Finset (Fin n)), u ∉ W →
                (∑ l : Fin n, if k ≤ l.val then (if l = u ∨ l ∈ W then 0 else 1) else 0) +
                  (if k ≤ u.val then 1 else 0) =
                ∑ l : Fin n, if k ≤ l.val then (if l ∈ W then 0 else 1) else 0 := by
              intro u W huW
              rw [← Finset.add_sum_erase Finset.univ
                (fun l : Fin n ↦ if k ≤ l.val then (if l = u ∨ l ∈ W then 0 else 1) else 0)
                (Finset.mem_univ u)]
              conv_rhs =>
                rw [← Finset.add_sum_erase Finset.univ
                  (fun l : Fin n ↦ if k ≤ l.val then (if l ∈ W then 0 else 1) else 0)
                  (Finset.mem_univ u)]
              have hrest : (∑ l ∈ Finset.univ.erase u,
                    if k ≤ l.val then (if l = u ∨ l ∈ W then 0 else 1) else 0) =
                  ∑ l ∈ Finset.univ.erase u,
                    if k ≤ l.val then (if l ∈ W then 0 else 1) else 0 := by
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                simp [(Finset.mem_erase.mp hl).1]
              rw [hrest]
              simp only [true_or, ↓reduceIte, huW]
              split_ifs <;> omega
            have hlhs := hdiff r S' hrS'
            have hrhs := hdiff c T hcT_mem
            have hkr : (if k ≤ r.val then 1 else 0) ≥ if k ≤ c.val then 1 else 0 := by
              split_ifs with h1' h2'
              · exact le_rfl
              · exact Nat.zero_le 1
              · have : r.val < c.val := by omega
                exact absurd hcr (not_le_of_gt this)
              · exact le_rfl
            have hval_S' : ∀ W : Finset (Fin n),
                (∑ l : Fin n, if k ≤ l.val then
                  ((if l ∈ W then (0 : ZMod 2) else 1)).val else 0) =
                ∑ l : Fin n, if k ≤ l.val then (if l ∈ W then 0 else 1) else 0 := by
              intro W
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              split_ifs <;> decide
            have hval_ins : ∀ (u : Fin n) (W : Finset (Fin n)),
                (∑ l : Fin n, if k ≤ l.val then
                  ((if l = u ∨ l ∈ W then (0 : ZMod 2) else 1)).val else 0) =
                ∑ l : Fin n, if k ≤ l.val then (if l = u ∨ l ∈ W then 0 else 1) else 0 := by
              intro u W
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              split_ifs <;> decide
            rw [hval_ins, hval_ins]
            rw [hval_S', hval_S'] at hsuf_k
            omega
        by_cases h2 : (∑ T : Finset (Fin n), if insert r T = U then coeff' T else 0) ≠ 0
        · obtain ⟨T, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
          by_cases hTU : insert r T = U
          · simp only [hTU, ↓reduceIte] at hterm
            subst hTU
            exact hstep_ins r T le_rfl hterm
          · simp only [hTU, ↓reduceIte] at hterm
            exact absurd rfl hterm
        · push Not at h2
          have h3 : (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r),
              ∑ T : Finset (Fin n), if insert c T = U then A.1 r c * coeff' T else 0) ≠ 0 := by
            intro h3
            apply hne
            simp [newCoeff, h1, h2, h3]
          obtain ⟨c, hc_lt, hc_sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
          obtain ⟨T, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_sum
          by_cases hTU : insert c T = U
          · simp only [hTU, ↓reduceIte] at hterm
            subst hTU
            exact hstep_ins c T (le_of_lt (Finset.mem_filter.mp hc_lt).2)
              (right_ne_zero_of_mul hterm)
          · simp only [hTU, ↓reduceIte] at hterm
            exact absurd rfl hterm
    · intro x
      rw [Finset.prod_insert hrS', hrow_decomp r x, heq']
      let P : Finset (Fin n) → ZMod 2 := fun U ↦ ∏ l ∈ U, (1 + x l)
      have hpart1 : ∑ T : Finset (Fin n), γ * (coeff' T * P T) =
          ∑ U : Finset (Fin n), γ * coeff' U * P U := by
        refine Finset.sum_congr rfl fun T _ ↦ by ring
      have hpart2 : ∑ T : Finset (Fin n), (1 + x r) * (coeff' T * P T) =
          ∑ U : Finset (Fin n),
            (∑ T : Finset (Fin n), if insert r T = U then coeff' T * P U else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp only [eq_comm (a := insert r T)]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, ← mul_left_comm, P, hmul_mon r T x]
      have hpart3 : ∑ T : Finset (Fin n),
          (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * (1 + x c)) *
            (coeff' T * P T) =
          ∑ U : Finset (Fin n),
            ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r),
              ∑ T : Finset (Fin n),
                if insert c T = U then A.1 r c * coeff' T * P U else 0 := by
        conv_rhs =>
          arg 2; ext U; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [eq_comm (a := insert c T)]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, P]
        calc A.1 r c * (1 + x c) * (coeff' T * ∏ l ∈ T, (1 + x l))
            = A.1 r c * coeff' T * ((1 + x c) * ∏ l ∈ T, (1 + x l)) := by ring
          _ = A.1 r c * coeff' T * ∏ l ∈ insert c T, (1 + x l) := by rw [hmul_mon c T x]
      have hlhs : ((1 + x r) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * (1 + x c)) + γ) *
          (∑ T : Finset (Fin n), coeff' T * P T) =
          (∑ T : Finset (Fin n), (1 + x r) * (coeff' T * P T)) +
          (∑ T : Finset (Fin n),
            (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r), A.1 r c * (1 + x c)) *
              (coeff' T * P T)) +
          (∑ T : Finset (Fin n), γ * (coeff' T * P T)) := by
        rw [add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hrhs : ∑ U : Finset (Fin n), newCoeff U * P U =
          (∑ U : Finset (Fin n),
            ∑ T : Finset (Fin n), if insert r T = U then coeff' T * P U else 0) +
          (∑ U : Finset (Fin n),
            ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r),
              ∑ T : Finset (Fin n),
                if insert c T = U then A.1 r c * coeff' T * P U else 0) +
          (∑ U : Finset (Fin n), γ * coeff' U * P U) := by
        simp only [newCoeff, add_mul, Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
      rw [hlhs, hpart1, hpart2, hpart3, hrhs]

/-- Every lower-triangular affine permutation belongs to $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C})$
whenever $\mathcal{I}$ follows the partial order $\preccurlyeq$. -/
theorem lta_mem_affineAutGroup {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (hI : CompliesWithPartialOrder n I)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hL : ∀ r c : Fin n, r < c → A.1 r c = 0) (b : Fin n → ZMod 2) :
    affinePerm n A b ∈ affineAutGroup n (polarCode n I) := by
  rw [mem_affineAutGroup_iff, mem_affinePermSubgroup_iff, mem_permAutGroup_iff]
  refine ⟨?_, ⟨A, b, rfl⟩⟩
  have hAinvL : ∀ r c : Fin n, r < c → (A⁻¹).1 r c = 0 :=
    (lowerTriangular_inv A hL).2
  let zeroBitSetEquiv : Finset (Fin n) ≃ Fin (2 ^ n) :=
    { toFun := ofZeroBitSet n
      invFun := zeroBitSet n
      left_inv := zeroBitSet_ofZeroBitSet n
      right_inv := ofZeroBitSet_zeroBitSet n }
  have hrow_mem : ∀ i ∈ I, (polarTransformMatrix n).row i ∘ (affinePerm n A b).symm ∈
      polarCode n I := by
    intro i hi
    have hcomp : (polarTransformMatrix n).row i ∘ (affinePerm n A b).symm =
        (polarRowMonomial n i ∘ affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b)) ∘ binaryExpansion n := by
      funext j
      simp only [Function.comp_apply, Matrix.row_apply, affinePerm_symm_apply,
        polarTransformMatrix_apply_symm]
    rw [hcomp, comp_binaryExpansion_mem_polarCode_iff]
    obtain ⟨coeff, hsupp, hexpand⟩ :=
      prod_linear_lowerTriangular_expand A⁻¹ hAinvL ((A⁻¹).1 *ᵥ b) (zeroBitSet n i)
    have hfn : polarRowMonomial n i ∘ affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b) =
        ∑ k : Fin (2 ^ n), coeff (zeroBitSet n k) • polarRowMonomial n k := by
      funext x
      simp only [Function.comp_apply, affineVecPerm_apply, polarRowMonomial_eq_prod_zeroBitSet,
        hexpand x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Equiv.sum_comp zeroBitSetEquiv.symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [zeroBitSetEquiv]
    intro k hk
    have hk_coeff : (polarRowMonomialBasis n).repr
        (polarRowMonomial n i ∘ affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b)) k = coeff (zeroBitSet n k) := by
      have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_polarRowMonomial n)
        (fun m ↦ (polarRowMonomialBasis n).repr
          (polarRowMonomial n i ∘ affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b)) m -
          coeff (zeroBitSet n m)) ?_ k
      · exact sub_eq_zero.mp hlin
      · simp only [sub_smul, Finset.sum_sub_distrib, ← hfn]
        have hbasis : ∑ m : Fin (2 ^ n),
            (polarRowMonomialBasis n).repr
              (polarRowMonomial n i ∘ affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b)) m •
              polarRowMonomial n m =
            polarRowMonomial n i ∘ affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b) := by
          conv_rhs =>
            rw [← (polarRowMonomialBasis n).sum_repr
              (polarRowMonomial n i ∘ affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b))]
          simp
        rw [hbasis, sub_self]
    rw [hk_coeff] at hk
    have hle := hsupp (zeroBitSet n k) hk
    rw [ofZeroBitSet_zeroBitSet, ofZeroBitSet_zeroBitSet] at hle
    exact hI.mem hi hle
  intro c hc
  rw [mem_polarCode_iff_exists_coeff] at hc
  rcases hc with ⟨u, huI, rfl⟩
  have hsum_comp : (∑ i : Fin (2 ^ n), u i • (polarTransformMatrix n).row i) ∘
      (affinePerm n A b).symm =
      ∑ i : Fin (2 ^ n), u i • ((polarTransformMatrix n).row i ∘ (affinePerm n A b).symm) := by
    funext j
    simp
  rw [hsum_comp]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · exact Submodule.smul_mem _ _ (hrow_mem i hi)
  · simp [huI i hi]

/-- A bit-coordinate permutation `digitPerm n σ` preserves `polarCode n I` if and only if
`σ ∈ indexStab n I`. -/
theorem digitPerm_mem_affineAutGroup_iff {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (σ : Equiv.Perm (Fin n)) :
    digitPerm n σ ∈ affineAutGroup n (polarCode n I) ↔ σ ∈ indexStab n I := by
  rw [mem_affineAutGroup_iff, mem_affinePermSubgroup_iff,
    and_iff_left ⟨permGLMatrix σ, 0, (digitPerm_eq_affinePerm n σ).symm⟩,
    mem_permAutGroup_iff, mem_indexStab_iff]
  have hrow_eq : ∀ i : Fin (2 ^ n),
      (polarTransformMatrix n).row i ∘ (digitPerm n σ).symm =
        (polarTransformMatrix n).row (digitPerm n σ i) := by
    intro i
    funext j
    simp only [Function.comp_apply, Matrix.row_apply, polarTransformMatrix_apply]
    have hsymm : (digitPerm n σ).symm j = digitPerm n σ⁻¹ j := by
      change (digitPerm n σ)⁻¹ j = _
      rw [digitPerm_inv]
    rw [hsymm]
    refine (Equiv.prod_comp σ.symm (fun l : Fin n ↦
      1 + (1 + binaryExpansion n i l) * binaryExpansion n (digitPerm n σ⁻¹ j) l)).symm.trans ?_
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hinv_symm : σ⁻¹.symm (σ.symm l) = l := by
      change σ (σ.symm l) = l
      exact Equiv.apply_symm_apply σ l
    rw [binaryExpansion_digitPerm, hinv_symm, binaryExpansion_digitPerm]
  constructor
  · intro hperm i hi
    have hmem : (polarTransformMatrix n).row i ∈ polarCode n I := by
      rw [polarCode_def]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have hmem' := hperm _ hmem
    rw [hrow_eq i] at hmem'
    have hcomp : (polarTransformMatrix n).row (digitPerm n σ i) =
        polarRowMonomial n (digitPerm n σ i) ∘ binaryExpansion n := by
      funext j
      simp only [Function.comp_apply, Matrix.row_apply, polarTransformMatrix_apply,
        polarRowMonomial_def]
    rw [hcomp, comp_binaryExpansion_mem_polarCode_iff] at hmem'
    apply hmem' (digitPerm n σ i)
    rw [← polarRowMonomialBasis_apply, Module.Basis.repr_self]
    simp
  · intro hstab c hc
    rw [mem_polarCode_iff_exists_coeff] at hc
    rcases hc with ⟨u, huI, rfl⟩
    have hsum_comp : (∑ i : Fin (2 ^ n), u i • (polarTransformMatrix n).row i) ∘
        (digitPerm n σ).symm =
        ∑ i : Fin (2 ^ n), u i • (polarTransformMatrix n).row (digitPerm n σ i) := by
      funext j
      simp [← hrow_eq]
    rw [hsum_comp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · refine Submodule.smul_mem _ _ ?_
      rw [polarCode_def]
      exact Submodule.subset_span ⟨digitPerm n σ i, hstab i hi, rfl⟩
    · simp [huI i hi]

/-- **Theorem 1** (`main.tex:259-260`): Let $\mathcal{C} = \mathcal{C}(\mathcal{I})$ be a polar
code whose information set $\mathcal{I}$ complies with the partial order $\preccurlyeq$ and whose
stabilizer $\mathrm{Stab}(\mathcal{I}) = P_{\mathbf{s}}$ has block profile $\mathbf{s}$.
Then $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C}) = \mathrm{BLTA}(\mathbf{s})$. -/
theorem theorem_one_affineAutGroup_eq_blta {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {s : List ℕ} (hI : CompliesWithPartialOrder n I)
    (hStab : indexStab n I = blockPermSubgroup n s) :
    affineAutGroup n (polarCode n I) = bltaSubgroup n s := by
  ext π
  rw [mem_affineAutGroup_iff, mem_affinePermSubgroup_iff, mem_bltaSubgroup_iff]
  constructor
  · rintro ⟨hperm, A, b, rfl⟩
    obtain ⟨L₁, L₂, σ, hL₁, hL₂, rfl⟩ := lup_decomposition_gl n A
    have hL₁_aut : affinePerm n L₁ b ∈ affineAutGroup n (polarCode n I) :=
      lta_mem_affineAutGroup hI L₁ hL₁ b
    have hL₂_aut : affinePerm n L₂ 0 ∈ affineAutGroup n (polarCode n I) :=
      lta_mem_affineAutGroup hI L₂ hL₂ 0
    have hdecomp : affinePerm n (L₁ * permGLMatrix σ * L₂) b =
        affinePerm n L₁ b * digitPerm n σ * affinePerm n L₂ 0 := by
      rw [digitPerm_eq_affinePerm, affinePerm_mul, affinePerm_mul]
      simp [Matrix.mulVec_zero]
    have hσ_aut : digitPerm n σ ∈ affineAutGroup n (polarCode n I) := by
      have heq : digitPerm n σ =
          (affinePerm n L₁ b)⁻¹ * affinePerm n (L₁ * permGLMatrix σ * L₂) b *
            (affinePerm n L₂ 0)⁻¹ := by
        rw [hdecomp]
        group
      rw [heq]
      refine (affineAutGroup n (polarCode n I)).mul_mem
        ((affineAutGroup n (polarCode n I)).mul_mem
          ((affineAutGroup n (polarCode n I)).inv_mem hL₁_aut) ?_)
        ((affineAutGroup n (polarCode n I)).inv_mem hL₂_aut)
      rw [mem_affineAutGroup_iff, mem_affinePermSubgroup_iff]
      exact ⟨hperm, L₁ * permGLMatrix σ * L₂, b, rfl⟩
    have hσ_blk : σ ∈ blockPermSubgroup n s := by
      rw [← hStab]
      exact (digitPerm_mem_affineAutGroup_iff σ).mp hσ_aut
    have hL₁_blt : affinePerm n L₁ b ∈ bltaSubgroup n s := by
      rw [mem_bltaSubgroup_iff]
      exact ⟨L₁, b, rfl, isBlockLowerTriangular_of_isLowerTriangular n s hL₁⟩
    have hσ_blt : digitPerm n σ ∈ bltaSubgroup n s :=
      (digitPerm_mem_bltaSubgroup_iff σ).mpr hσ_blk
    have hL₂_blt : affinePerm n L₂ 0 ∈ bltaSubgroup n s := by
      rw [mem_bltaSubgroup_iff]
      exact ⟨L₂, 0, rfl, isBlockLowerTriangular_of_isLowerTriangular n s hL₂⟩
    rw [← mem_bltaSubgroup_iff, hdecomp]
    exact (bltaSubgroup n s).mul_mem ((bltaSubgroup n s).mul_mem hL₁_blt hσ_blt) hL₂_blt
  · rintro ⟨A, b, rfl, hA_blt⟩
    obtain ⟨L₁, L₂, σ, hL₁, hL₂, rfl⟩ := lup_decomposition_gl n A
    have hL₁_blta : affinePerm n L₁ 0 ∈ bltaSubgroup n s := by
      rw [mem_bltaSubgroup_iff]
      exact ⟨L₁, 0, rfl, isBlockLowerTriangular_of_isLowerTriangular n s hL₁⟩
    have hL₂_blta : affinePerm n L₂ 0 ∈ bltaSubgroup n s := by
      rw [mem_bltaSubgroup_iff]
      exact ⟨L₂, 0, rfl, isBlockLowerTriangular_of_isLowerTriangular n s hL₂⟩
    have hσ_blta : digitPerm n σ ∈ bltaSubgroup n s := by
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
        ((bltaSubgroup n s).mul_mem ((bltaSubgroup n s).inv_mem hL₁_blta) ?_)
        ((bltaSubgroup n s).inv_mem hL₂_blta)
      rw [mem_bltaSubgroup_iff]
      exact ⟨L₁ * permGLMatrix σ * L₂, 0, rfl, hA_blt⟩
    have hσ_stab : σ ∈ indexStab n I := by
      rw [hStab]
      exact (digitPerm_mem_bltaSubgroup_iff σ).mp hσ_blta
    have hdecomp : affinePerm n (L₁ * permGLMatrix σ * L₂) b =
        affinePerm n L₁ b * digitPerm n σ * affinePerm n L₂ 0 := by
      rw [digitPerm_eq_affinePerm, affinePerm_mul, affinePerm_mul]
      simp [Matrix.mulVec_zero]
    rw [← mem_affinePermSubgroup_iff, ← mem_affineAutGroup_iff, hdecomp]
    exact (affineAutGroup n (polarCode n I)).mul_mem
      ((affineAutGroup n (polarCode n I)).mul_mem
        (lta_mem_affineAutGroup hI L₁ hL₁ b)
        ((digitPerm_mem_affineAutGroup_iff σ).mpr hσ_stab))
      (lta_mem_affineAutGroup hI L₂ hL₂ 0)

end Papers.arxiv_2305_01214
