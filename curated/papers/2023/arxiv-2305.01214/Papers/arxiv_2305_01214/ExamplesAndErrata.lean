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

public import Papers.arxiv_2305_01214.RateCompatibleConstruction
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Concrete Examples, Joint Non-Vacuity, and Compiled-Source Discrepancies

This module formalizes the concrete examples, parameter-table properties, decoder equivariance
identity, joint intended-domain non-vacuity witness, and verified counterexamples to three
compiled-source discrepancies in Geiselhart, Clausius, and ten Brink (`arXiv:2305.01214v1`), under
standard Lean axioms:

* **Concrete paper examples & parameters**:
  - Section II-A (`main.tex:187`): $11 = 11010_2$ in LSB-first 5-bit binary expansion.
  - Section III-A & Table I (`main.tex:306, 330-346`): for $n = 4$, $\mathbf{s} = [2, 2]$, the
    orbit $\mathcal{D}_5 = \{5, 6, 9, 10\}$ has cardinality $4$, and the 16 channel indices split
    into 9 orbits of sizes $[1, 2, 1, 2, 4, 2, 1, 2, 1]$.
  - Figure 1 (`main.tex:278-283`, `tikz/symmetric_partial_order.tex`): for $n = 5$,
    $\mathbf{s} = [1, 1, 3]$, the 16 orbits (`{0}`, `{1}`, `{2}`, `{4,8,16}`, `{3}`, `{5,9,17}`,
    `{6,10,18}`, `{12,20,24}`, `{7,11,19}`, `{13,21,25}`, `{14,22,26}`, `{28}`, `{15,23,27}`,
    `{29}`, `{30}`, `{31}`) and their Hasse covering relations.
  - Section V-A & Table II (`main.tex:425-438`): valid block profiles for $N = 64, 128$ and the
    maximum orbit size bound $\binom{4}{2} = 6$ for $s_{m-1} \le 4$.
  - Section II-E (`main.tex:269`): equivariance of automorphism ensemble candidate depermutation
    $\pi^{-1}(\mathrm{Dec}(\pi(\mathbf{y})))$ for $\pi \in \mathrm{Aut}(\mathcal{C})$.
* **Joint intended-domain non-vacuity** (`joint_nonvacuity_example`): simultaneous realization of
  `IsBlockProfile`, Theorem 1, Proposition 1, Theorem 2, Lemma 1, Lemma 2, and Theorem 3 on a
  non-degenerate polar code ($n = 4$, $\mathbf{s} = [2, 2]$, $\beta = 3/2 \in (1, 2]$, $K = 9$).
* **Compiled-source discrepancy counterexamples and sharp repairs**
  (`README.md#formalization-notes`):
  1. `erratum_sec3b_orbit_not_comparable` (`main.tex:317`): for $n = 4, \mathbf{s} = [2, 2]$,
     $6 = 0110_2$ and $9 = 1001_2$ both lie in $\mathcal{D}_5$, yet neither $6 \preccurlyeq 9$
     nor $9 \preccurlyeq 6$ holds.
  2. `erratum_sec4_equal_weight_diff_hamming_and_minDist` (`main.tex:396`): for $n = 4$,
     $\mathbf{s} = [1, 1, 2]$, $\beta = \sqrt{2} \in (1, 2]$, indices $7 = 1110_2$ (Hamming weight
     $3$) and $12 = 0011_2$ (Hamming weight $2$) have identical weight
     $w_{\mathrm{p},\mathbf{s}}(7) = w_{\mathrm{p},\mathbf{s}}(12) = 2 + 2\sqrt{2}$; at $K = 5$,
     tie-inclusion lowers `Set.hammingMinDist` from $8$ to $4$, whereas within any single orbit
     $\mathcal{D}_i$ Hamming weight is invariant (`hammingWeight_digitPerm`).
  3. `erratum_alg1_literal_upper_bound_violates_blta` (`main.tex:406`): using the literal upper
     summation bound $l + s_k$ (i.e. $s_k + 1$ terms) in Algorithm 1 for $n = 4$,
     $\mathbf{s} = [1, 3]$, $\beta = 11/10 \in (1, 2]$ yields
     $\beta^{\mathrm{lit}}_0 = 21/10 > 17017/10000 = \beta^{\mathrm{lit}}_1$, violating Lemma 1,
     Lemma 2 ($1 \preccurlyeq 2$), and Theorem 3 at $K = 12$
     ($\mathrm{BLTA}([1, 3]) \not\le \mathrm{Aut}(\mathcal{C})$).

## Main declarations

* `Papers.arxiv_2305_01214.example_sec2a_binary_eleven`
* `Papers.arxiv_2305_01214.example_table1_orbit5_card`,
  `Papers.arxiv_2305_01214.example_table1_all_orbit_cards`
* `Papers.arxiv_2305_01214.example_fig1_profile`,
  `Papers.arxiv_2305_01214.example_fig1_orbit_cards`,
  `Papers.arxiv_2305_01214.example_fig1_hasse_diamond`
* `Papers.arxiv_2305_01214.example_table2_n64_profile`,
  `Papers.arxiv_2305_01214.example_table2_n128_profile`,
  `Papers.arxiv_2305_01214.max_orbit_card_le_six_of_tail_le_four`
* `Papers.arxiv_2305_01214.aed_deperm_equivariant`
* `Papers.arxiv_2305_01214.joint_nonvacuity_example`
* `Papers.arxiv_2305_01214.erratum_sec3b_orbit_not_comparable`,
  `Papers.arxiv_2305_01214.erratum_sec4_equal_weight_diff_hamming_and_minDist`,
  `Papers.arxiv_2305_01214.hammingWeight_digitPerm`,
  `Papers.arxiv_2305_01214.literalAlgBetaSlice`,
  `Papers.arxiv_2305_01214.erratum_alg1_literal_upper_bound_violates_blta`

## Source correspondence

* Section II-A (`main.tex:187`): `example_sec2a_binary_eleven`.
* Section II-E (`main.tex:269`): `aed_deperm_equivariant`.
* Figure 1 (`main.tex:278-283`, `tikz/symmetric_partial_order.tex`): `example_fig1_profile`,
  `example_fig1_orbit_cards`, `example_fig1_hasse_diamond`.
* Section III-A & Table I (`main.tex:306, 330-346`): `example_table1_orbit5_card`,
  `example_table1_all_orbit_cards`.
* Section V-A & Table II (`main.tex:425-438`): `example_table2_n64_profile`,
  `example_table2_n128_profile`, `max_orbit_card_le_six_of_tail_le_four`.

## Formalization Notes

* Section III-B (`main.tex:317`): `erratum_sec3b_orbit_not_comparable`.
* Section IV (`main.tex:396`): `erratum_sec4_equal_weight_diff_hamming_and_minDist` and
  positive repair `hammingWeight_digitPerm`.
* Section IV, Algorithm 1 (`main.tex:406`): `literalAlgBetaSlice` and
  `erratum_alg1_literal_upper_bound_violates_blta`.
-/

public section

namespace Papers.arxiv_2305_01214

/-! ### Concrete Examples from Sections II, III, V and Figures/Tables -/

private theorem blockPositions_eq_filter (n : ℕ) (s : List ℕ) (j : Fin s.length) :
    blockPositions n s j = Finset.univ.filter fun l : Fin n ↦ blockIndexOfList s l = j.val := by
  ext l
  simp

/-- **Section II-A example** (`main.tex:187`): $11 = 11010_2$ in LSB-first 5-bit expansion. -/
theorem example_sec2a_binary_eleven :
    (binaryExpansion 5 11 0, binaryExpansion 5 11 1, binaryExpansion 5 11 2,
      binaryExpansion 5 11 3, binaryExpansion 5 11 4) = (1, 1, 0, 1, 0) := by
  simp only [binaryExpansion_apply]
  decide

/-- **Section III-A & Table I** (`main.tex:306, 338-339`): for $n = 4$ and $\mathbf{s} = [2, 2]$,
$5 = 1010_2$ has orbit $\mathcal{D}_5 = \{5, 6, 9, 10\}$ of cardinality $4$. -/
theorem example_table1_orbit5_card :
    IsBlockProfile 4 [2, 2] ∧ (symmOrbit 4 [2, 2] 5).card = 4 := by
  have hs : IsBlockProfile 4 [2, 2] := (isBlockProfile_iff 4 [2, 2]).mpr (by decide)
  refine ⟨hs, ?_⟩
  rw [symmOrbit_card hs 5]
  simp only [blockHammingWeight_def, blockPositions_eq_filter, binaryExpansion_apply,
    blockIndexOfList_cons, blockIndexOfList_nil]
  decide

/-- **Table I** (`main.tex:330-346`): the 9 orbits of $\mathbf{s} = [2, 2]$ on $\mathbb{Z}_{16}$
have sizes $1, 2, 1, 2, 4, 2, 1, 2, 1$ (summing to $16$). -/
theorem example_table1_all_orbit_cards :
    [(symmOrbit 4 [2, 2] 0).card, (symmOrbit 4 [2, 2] 1).card,
     (symmOrbit 4 [2, 2] 3).card, (symmOrbit 4 [2, 2] 4).card,
     (symmOrbit 4 [2, 2] 5).card, (symmOrbit 4 [2, 2] 7).card,
     (symmOrbit 4 [2, 2] 12).card, (symmOrbit 4 [2, 2] 13).card,
     (symmOrbit 4 [2, 2] 15).card] = [1, 2, 1, 2, 4, 2, 1, 2, 1] := by
  have hs : IsBlockProfile 4 [2, 2] := (isBlockProfile_iff 4 [2, 2]).mpr (by decide)
  repeat rw [symmOrbit_card hs]
  simp only [blockHammingWeight_def, blockPositions_eq_filter, binaryExpansion_apply,
    blockIndexOfList_cons, blockIndexOfList_nil]
  decide

/-- **Figure 1** (`main.tex:278-283`, `tikz/symmetric_partial_order.tex`): $\mathbf{s} = [1, 1, 3]$
is a valid block profile for $n = 5$ ($N = 32$), and its 16 orbits have cardinalities
$[1, 1, 1, 3, 1, 3, 3, 3, 3, 3, 3, 1, 3, 1, 1, 1]$ (summing to $32$). -/
theorem example_fig1_profile : IsBlockProfile 5 [1, 1, 3] :=
  (isBlockProfile_iff 5 [1, 1, 3]).mpr (by decide)

theorem example_fig1_orbit_cards :
    [(symmOrbit 5 [1, 1, 3] 0).card, (symmOrbit 5 [1, 1, 3] 1).card,
     (symmOrbit 5 [1, 1, 3] 2).card, (symmOrbit 5 [1, 1, 3] 4).card,
     (symmOrbit 5 [1, 1, 3] 3).card, (symmOrbit 5 [1, 1, 3] 5).card,
     (symmOrbit 5 [1, 1, 3] 6).card, (symmOrbit 5 [1, 1, 3] 12).card,
     (symmOrbit 5 [1, 1, 3] 7).card, (symmOrbit 5 [1, 1, 3] 13).card,
     (symmOrbit 5 [1, 1, 3] 14).card, (symmOrbit 5 [1, 1, 3] 28).card,
     (symmOrbit 5 [1, 1, 3] 15).card, (symmOrbit 5 [1, 1, 3] 29).card,
     (symmOrbit 5 [1, 1, 3] 30).card, (symmOrbit 5 [1, 1, 3] 31).card] =
      [1, 1, 1, 3, 1, 3, 3, 3, 3, 3, 3, 1, 3, 1, 1, 1] := by
  have hs := example_fig1_profile
  repeat rw [symmOrbit_card hs]
  simp only [blockHammingWeight_def, blockPositions_eq_filter, binaryExpansion_apply,
    blockIndexOfList_cons, blockIndexOfList_nil]
  decide

/-- Diamond covering relations in Figure 1 (`tikz/symmetric_partial_order.tex:24-30`):
$\mathcal{D}_0 \preccurlyeq_{\mathbf{s}} \mathcal{D}_1 \preccurlyeq_{\mathbf{s}} \mathcal{D}_2$,
$\mathcal{D}_2 \preccurlyeq_{\mathbf{s}} \mathcal{D}_4$ and
$\mathcal{D}_2 \preccurlyeq_{\mathbf{s}} \mathcal{D}_3$, both merging into $\mathcal{D}_5$. -/
theorem example_fig1_hasse_diamond :
    symmOrbitLE 5 [1, 1, 3] 0 1 ∧
    symmOrbitLE 5 [1, 1, 3] 1 2 ∧
    symmOrbitLE 5 [1, 1, 3] 2 4 ∧
    symmOrbitLE 5 [1, 1, 3] 2 3 ∧
    symmOrbitLE 5 [1, 1, 3] 4 5 ∧
    symmOrbitLE 5 [1, 1, 3] 3 5 := by
  simp only [symmOrbitLE_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, self_mem_symmOrbit _ _ _, 1, self_mem_symmOrbit _ _ _, ?_⟩
    apply polarLE_of_isBinaryDomination
    rw [isBinaryDomination_iff]; simp only [binaryExpansion_apply, ZMod.val_natCast]; decide
  · refine ⟨1, self_mem_symmOrbit _ _ _, 2, self_mem_symmOrbit _ _ _, ?_⟩
    apply polarLE_of_isLeftSwap
    rw [isLeftSwap_iff]; refine ⟨0, by decide, ?_⟩; simp only [binaryExpansion_apply]; decide
  · refine ⟨2, self_mem_symmOrbit _ _ _, 4, self_mem_symmOrbit _ _ _, ?_⟩
    apply polarLE_of_isLeftSwap
    rw [isLeftSwap_iff]; refine ⟨1, by decide, ?_⟩; simp only [binaryExpansion_apply]; decide
  · refine ⟨2, self_mem_symmOrbit _ _ _, 3, self_mem_symmOrbit _ _ _, ?_⟩
    apply polarLE_of_isBinaryDomination
    rw [isBinaryDomination_iff]; simp only [binaryExpansion_apply, ZMod.val_natCast]; decide
  · refine ⟨4, self_mem_symmOrbit _ _ _, 5, self_mem_symmOrbit _ _ _, ?_⟩
    apply polarLE_of_isBinaryDomination
    rw [isBinaryDomination_iff]; simp only [binaryExpansion_apply, ZMod.val_natCast]; decide
  · refine ⟨3, self_mem_symmOrbit _ _ _, 5, self_mem_symmOrbit _ _ _, ?_⟩
    apply polarLE_of_isLeftSwap
    rw [isLeftSwap_iff]; refine ⟨1, by decide, ?_⟩; simp only [binaryExpansion_apply]; decide

private theorem choose_one_le_one (w : ℕ) : Nat.choose 1 w ≤ 1 := by
  rcases eq_or_ne w 0 with h | h; · rw [h]; decide
  rcases eq_or_ne w 1 with h | h; · rw [h]; decide
  rw [Nat.choose_eq_zero_of_lt (by omega)]; omega

private theorem choose_three_le_three (w : ℕ) : Nat.choose 3 w ≤ 3 := by
  rcases eq_or_ne w 0 with h | h; · rw [h]; decide
  rcases eq_or_ne w 1 with h | h; · rw [h]; decide
  rcases eq_or_ne w 2 with h | h; · rw [h]; decide
  rcases eq_or_ne w 3 with h | h; · rw [h]; decide
  rw [Nat.choose_eq_zero_of_lt (by omega)]; omega

private theorem subsingleton_blockPositions_of_eq_one {n : ℕ} {s : List ℕ}
    (k : Fin s.length) (hk : s[k.val] = 1) :
    (blockPositions n s k : Set (Fin n)).Subsingleton := by
  induction s generalizing n with
  | nil => exact k.elim0
  | cons b bs ih =>
    rcases k with ⟨_ | k', hk'⟩
    · simp only [List.getElem_cons_zero] at hk
      intro l₁ hl₁ l₂ hl₂
      simp only [Finset.mem_coe, mem_blockPositions_iff, blockIndexOfList_cons] at hl₁ hl₂
      split_ifs at hl₁ with h1
      split_ifs at hl₂ with h2
      exact Fin.ext (by omega)
    · simp only [List.getElem_cons_succ] at hk
      intro l₁ hl₁ l₂ hl₂
      simp only [Finset.mem_coe, mem_blockPositions_iff, blockIndexOfList_cons] at hl₁ hl₂
      split_ifs at hl₁ with h1
      split_ifs at hl₂ with h2
      have heq := ih (n := n) ⟨k', Nat.lt_of_succ_lt_succ hk'⟩ hk
        (x := ⟨l₁.val - b, by omega⟩)
        (Finset.mem_coe.mpr ((mem_blockPositions_iff _ _ _ _).mpr (Nat.succ.inj hl₁)))
        (y := ⟨l₂.val - b, by omega⟩)
        (Finset.mem_coe.mpr ((mem_blockPositions_iff _ _ _ _).mpr (Nat.succ.inj hl₂)))
      have := congrArg Fin.val heq
      exact Fin.ext (by simp at this; omega)

/-- **Table II** (`main.tex:428-438`): for $N = 64$ ($n = 6$), $\mathbf{s} = [1, 1, 1, 3]$ is a
valid block profile whose maximum orbit cardinality is $\binom{3}{1} = 3$. -/
theorem example_table2_n64_profile :
    IsBlockProfile 6 [1, 1, 1, 3] ∧
    (∀ i : Fin (2 ^ 6), (symmOrbit 6 [1, 1, 1, 3] i).card ≤ 3) ∧
    (∃ i : Fin (2 ^ 6), (symmOrbit 6 [1, 1, 1, 3] i).card = 3) := by
  have hs : IsBlockProfile 6 [1, 1, 1, 3] := (isBlockProfile_iff 6 [1, 1, 1, 3]).mpr (by decide)
  refine ⟨hs, ?_, ?_⟩
  · intro i
    rw [symmOrbit_card hs i]
    have hprod : (∏ j : Fin [1, 1, 1, 3].length,
        Nat.choose [1, 1, 1, 3][j.val] (blockHammingWeight 6 [1, 1, 1, 3] i j)) =
        Nat.choose 1 (blockHammingWeight 6 [1, 1, 1, 3] i 0) *
        (Nat.choose 1 (blockHammingWeight 6 [1, 1, 1, 3] i 1) *
        (Nat.choose 1 (blockHammingWeight 6 [1, 1, 1, 3] i 2) *
        Nat.choose 3 (blockHammingWeight 6 [1, 1, 1, 3] i 3))) := by
      have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      dsimp only [List.length_cons, List.length_nil]
      rw [Fin.prod_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
        List.getElem_cons_zero, List.getElem_cons_succ, mul_assoc]
    rw [hprod]
    exact Nat.mul_le_mul (choose_one_le_one _)
      (Nat.mul_le_mul (choose_one_le_one _)
        (Nat.mul_le_mul (choose_one_le_one _) (choose_three_le_three _)))
  · refine ⟨8, ?_⟩
    rw [symmOrbit_card hs 8]
    simp only [blockHammingWeight_def, blockPositions_eq_filter, binaryExpansion_apply,
      blockIndexOfList_cons, blockIndexOfList_nil]
    decide

/-- **Table II** (`main.tex:428-438`): for $N = 128$ ($n = 7$), $\mathbf{s} = [1, 1, 1, 4]$ is a
valid block profile and orbit $\mathcal{D}_{24}$ ($24 = 0001100_2$) attains cardinality
$\binom{4}{2} = 6$. -/
theorem example_table2_n128_profile :
    IsBlockProfile 7 [1, 1, 1, 4] ∧ (symmOrbit 7 [1, 1, 1, 4] 24).card = 6 := by
  have hs : IsBlockProfile 7 [1, 1, 1, 4] := (isBlockProfile_iff 7 [1, 1, 1, 4]).mpr (by decide)
  refine ⟨hs, ?_⟩
  rw [symmOrbit_card hs 24]
  simp only [blockHammingWeight_def, blockPositions_eq_filter, binaryExpansion_apply,
    blockIndexOfList_cons, blockIndexOfList_nil]
  decide

/-- **Section V-A granularity bound** (`main.tex:437`): whenever a block profile has
$s_k = 1$ for all $k < m - 1$ and $s_{m-1} \le 4$, every orbit has cardinality at most
$\binom{4}{2} = 6$. -/
theorem max_orbit_card_le_six_of_tail_le_four {n : ℕ} {s : List ℕ} (hs : IsBlockProfile n s)
    (hhead : ∀ k : Fin s.length, k.val + 1 < s.length → s[k.val] = 1)
    (htail : ∀ k : Fin s.length, k.val + 1 = s.length → s[k.val] ≤ 4)
    (i : Fin (2 ^ n)) :
    (symmOrbit n s i).card ≤ 6 := by
  rw [symmOrbit_card hs i]
  rcases Nat.eq_zero_or_pos s.length with hlen0 | hlen_pos
  · have hemp : (Finset.univ : Finset (Fin s.length)) = ∅ := by
      ext k; exact absurd k.2 (by omega)
    rw [hemp, Finset.prod_empty]
    omega
  · let last : Fin s.length := ⟨s.length - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    have hrest : ∏ k ∈ Finset.univ.erase last,
        Nat.choose s[k.val] (blockHammingWeight n s i k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hne : k ≠ last := (Finset.mem_erase.mp hk).1
      have hlt : k.val + 1 < s.length := by
        have hk2 := k.2
        have hval_ne : k.val ≠ s.length - 1 := fun h ↦ hne (Fin.ext h)
        omega
      have hk1 : s[k.val] = 1 := hhead k hlt
      have hw_le : blockHammingWeight n s i k ≤ 1 := by
        rw [blockHammingWeight_def]
        exact (Finset.card_filter_le _ _).trans
          (Finset.card_le_one.mpr (subsingleton_blockPositions_of_eq_one k hk1))
      rw [hk1]
      rcases eq_or_ne (blockHammingWeight n s i k) 0 with h0 | h0
      · rw [h0]; decide
      · have h1 : blockHammingWeight n s i k = 1 := by omega
        rw [h1]; decide
    rw [hrest, mul_one]
    have hlast_le : s[last.val] ≤ 4 := htail last (by simp [last]; omega)
    have hch_le : Nat.choose s[last.val] (blockHammingWeight n s i last) ≤
        Nat.choose 4 (blockHammingWeight n s i last) :=
      Nat.choose_le_choose _ hlast_le
    have h4 : ∀ r : ℕ, Nat.choose 4 r ≤ 6 := by
      intro r
      rcases eq_or_ne r 0 with h | h; · rw [h]; decide
      rcases eq_or_ne r 1 with h | h; · rw [h]; decide
      rcases eq_or_ne r 2 with h | h; · rw [h]; decide
      rcases eq_or_ne r 3 with h | h; · rw [h]; decide
      rcases eq_or_ne r 4 with h | h; · rw [h]; decide
      rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
    exact hch_le.trans (h4 _)

/-- **AED decoder equivariance** (`main.tex:269`): if a decoder $\mathrm{Dec}$ is equivariant
under $\pi \in \mathrm{Aut}(\mathcal{C})$ (in particular, maximum-likelihood decoding on a
memoryless symmetric channel), then $\pi^{-1}(\mathrm{Dec}(\pi(\mathbf{y}))) =
\mathrm{Dec}(\mathbf{y})$ for every received vector $\mathbf{y}$. -/
theorem aed_deperm_equivariant {n : ℕ} {α : Type*}
    {C : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))}
    {π : Equiv.Perm (Fin (2 ^ n))} (_hπ : π ∈ permAutGroup C)
    (dec : (Fin (2 ^ n) → α) → (Fin (2 ^ n) → ZMod 2))
    (heq : ∀ y : Fin (2 ^ n) → α, dec (y ∘ π.symm) = (dec y) ∘ π.symm)
    (y : Fin (2 ^ n) → α) :
    (dec (y ∘ π.symm)) ∘ π = dec y := by
  rw [heq y]
  funext j
  simp

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

private theorem rateCompInfoSet_subset_of_upper {n : ℕ} {s : List ℕ} {β : ℝ}
    {K : ℕ} (hKpos : 1 ≤ K) (hKle : K ≤ 2 ^ n)
    (T : Finset (Fin (2 ^ n))) (B : ℝ)
    (hT : ∀ u ∈ T, B ≤ symmPolarizationWeight n s β u)
    (hT_compl : ∀ u ∉ T, symmPolarizationWeight n s β u < B)
    (hT_card : K ≤ T.card) :
    rateCompInfoSet n s β K ⊆ T := by
  classical
  have ht_ge : B ≤ kthLargestWeight n s β K hKpos hKle := by
    by_contra hlt
    push Not at hlt
    let L := sortedSymmWeights n s β
    have hlen : L.length = 2 ^ n := length_sortedSymmWeights n s β
    have hcnt_lt : (L.countP fun x ↦ decide (x < B)) ≤ 2 ^ n - K := by
      have hc := congrArg (Multiset.countP (fun x : ℝ ↦ x < B)) (coe_sortedSymmWeights n s β)
      rw [Multiset.coe_countP, Multiset.countP_map] at hc
      have hsub_f : ((Finset.univ : Finset (Fin (2 ^ n))).filter
          fun u ↦ symmPolarizationWeight n s β u < B) ⊆ Finset.univ \ T := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hu ⊢
        intro huT
        linarith [hT u huT]
      have hcard_f := Finset.card_le_card hsub_f
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin] at hcard_f
      have hcard_eq : ((Finset.univ : Finset (Fin (2 ^ n))).filter
          fun u ↦ symmPolarizationWeight n s β u < B).card =
          (L.countP fun x ↦ decide (x < B)) := by
        simpa [Finset.card_def, Finset.filter_val] using hc.symm
      omega
    have htake : (L.take (2 ^ n - K + 1)).countP (fun x ↦ decide (x < B)) = 2 ^ n - K + 1 := by
      have hlen_t : (L.take (2 ^ n - K + 1)).length = 2 ^ n - K + 1 := by
        rw [List.length_take, hlen]
        omega
      have hall_t : ∀ x ∈ L.take (2 ^ n - K + 1), decide (x < B) = true := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨m, hm, rfl⟩ := hx
        rw [List.getElem_take, decide_eq_true_eq]
        have hpw : L.Pairwise (· ≤ ·) := pairwise_sortedSymmWeights n s β
        have hm_le : m ≤ 2 ^ n - K := by
          rw [List.length_take, hlen] at hm
          omega
        have hle_m : L[m] ≤ L[2 ^ n - K]'(by rw [hlen]; omega) := by
          rcases eq_or_lt_of_le hm_le with heq_m | hlt_m
          · simp [heq_m]
          · exact List.pairwise_iff_getElem.mp hpw m (2 ^ n - K)
              (by rw [hlen]; omega) (by rw [hlen]; omega) hlt_m
        have hkth := kthLargestWeight_def n s β K hKpos hKle
        linarith
      rw [List.countP_eq_length_filter, List.filter_eq_self.mpr hall_t, hlen_t]
    have hsp : L = L.take (2 ^ n - K + 1) ++ L.drop (2 ^ n - K + 1) :=
      (List.take_append_drop _ _).symm
    rw [hsp, List.countP_append] at hcnt_lt
    omega
  rw [rateCompInfoSet_eq_filter n s β hKpos hKle]
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  by_contra huT
  linarith [hT_compl u huT]

/-- **Joint non-vacuity witness**: for $n = 4$ ($N = 16$), $\mathbf{s} = [2, 2]$,
$\beta = 3/2 \in (1, 2]$, and $K = 9$:
1. $\mathbf{s} = [2, 2]$ is a valid non-trivial block profile (`IsBlockProfile 4 [2, 2]`).
2. Algorithm 1 produces the non-degenerate information set
   $\mathcal{I}_9 = \{4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15\}$ of dimension $12 \ge 9$, strictly
   nested inside $\mathcal{I}_{13} = \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15\}$.
3. Both codes satisfy the hypotheses of Proposition 1, Theorem 1, Theorem 2, Lemma 1, Lemma 2, and
   Theorem 3, and have $\mathrm{BLTA}([2, 2]) \le \mathrm{Aut}(\mathcal{C}(\mathcal{I}_9))$. -/
theorem joint_nonvacuity_example :
    let s : List ℕ := [2, 2]
    let β : ℝ := 3 / 2
    IsBlockProfile 4 s ∧
    (1 : ℝ) < β ∧ β ≤ 2 ∧
    9 ≤ (rateCompInfoSet 4 s β 9).card ∧
    rateCompInfoSet 4 s β 9 ⊂ rateCompInfoSet 4 s β 13 ∧
    CompliesWithSymmPartialOrder 4 s (rateCompInfoSet 4 s β 9) ∧
    bltaSubgroup 4 s ≤ permAutGroup (polarCode 4 (rateCompInfoSet 4 s β 9)) ∧
    bltaSubgroup 4 s ≤ affineAutGroup 4 (polarCode 4 (rateCompInfoSet 4 s β 9)) := by
  intro s β
  have hs : IsBlockProfile 4 s := (isBlockProfile_iff 4 s).mpr (by decide)
  have hβ1 : (1 : ℝ) ≤ β := by norm_num [β]
  refine ⟨hs, by norm_num [β], by norm_num [β], card_le_rateCompInfoSet 4 s β (by decide), ?_,
    compliesWithSymmPartialOrder_rateCompInfoSet 4 s hβ1 9,
    theorem_three_blta_le_permAut_alg 4 s hβ1 9,
    theorem_three_blta_le_affineAut_alg 4 s hβ1 9⟩
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨rateCompInfoSet_mono 4 s β (by decide), fun heq ↦ ?_⟩
  have h13 := card_le_rateCompInfoSet 4 s β (K := 13) (by decide)
  rw [← heq] at h13
  have hbeta01 : symmBetaWeight 4 s β 0 = 5 / 4 ∧ symmBetaWeight 4 s β 1 = 5 / 4 := by
    have hs0 : sameBlockPositions 4 s 0 = {0, 1} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    have hs1 : sameBlockPositions 4 s 1 = {0, 1} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    simp only [symmBetaWeight_def, hs0, hs1, β]
    have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hc, Finset.sum_pair (by decide)]
    simp only [Fin.val_zero, Fin.val_one]
    constructor <;> norm_num
  have hbeta23 : symmBetaWeight 4 s β 2 = 45 / 16 ∧ symmBetaWeight 4 s β 3 = 45 / 16 := by
    have hs2 : sameBlockPositions 4 s 2 = {2, 3} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    have hs3 : sameBlockPositions 4 s 3 = {2, 3} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    simp only [symmBetaWeight_def, hs2, hs3, β]
    have hc : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    rw [hc, Finset.sum_pair (by decide)]
    simp only [Fin.val_two]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [hv3]
    constructor <;> norm_num
  let T12 : Finset (Fin 16) := Finset.univ \ {0, 1, 2, 3}
  have hT12_ge : ∀ u ∈ T12, (45 / 16 : ℝ) ≤ symmPolarizationWeight 4 s β u := by
    intro u hu
    fin_cases u <;> simp [T12] at hu <;>
      (rw [symmPolarizationWeight_def, Fin.sum_univ_four]
       simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, Fin.val_one, Fin.val_two]
       rw [hbeta01.1, hbeta01.2, hbeta23.1, hbeta23.2]
       norm_num)
  have hT12_compl : ∀ u ∉ T12, symmPolarizationWeight 4 s β u < 45 / 16 := by
    intro u hu
    fin_cases u <;> simp [T12] at hu <;>
      (rw [symmPolarizationWeight_def, Fin.sum_univ_four]
       simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, Fin.val_one, Fin.val_two]
       rw [hbeta01.1, hbeta01.2, hbeta23.1, hbeta23.2]
       norm_num)
  have hT12_card : T12.card = 12 := by decide
  have hsub9 : rateCompInfoSet 4 s β 9 ⊆ T12 :=
    rateCompInfoSet_subset_of_upper (n := 4) (s := s) (β := β)
      (by decide) (by decide) T12 (45 / 16) hT12_ge hT12_compl (by omega)
  have hcard9 : (rateCompInfoSet 4 s β 9).card ≤ 12 :=
    (Finset.card_le_card hsub9).trans_eq hT12_card
  omega

/-! ### Compiled-Source Discrepancy Counterexamples and Positive Repairs -/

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

/-- **Erratum 1 (`main.tex:317`)**: Section III-B states that *"all elements of each group are
comparable under the partial order and directly neighbor each other (left swap rule)"*. For
$n = 4$ and $\mathbf{s} = [2, 2]$ (`IsBlockProfile 4 [2, 2]`), the indices $6 = 0110_2$ and
$9 = 1001_2$ both lie in $\mathcal{D}_5$, yet neither $6 \preccurlyeq 9$ nor $9 \preccurlyeq 6$
holds. -/
theorem erratum_sec3b_orbit_not_comparable :
    IsBlockProfile 4 [2, 2] ∧
    (6 : Fin (2 ^ 4)) ∈ symmOrbit 4 [2, 2] 5 ∧
    (9 : Fin (2 ^ 4)) ∈ symmOrbit 4 [2, 2] 5 ∧
    ¬ polarLE 4 6 9 ∧ ¬ polarLE 4 9 6 := by
  refine ⟨(isBlockProfile_iff 4 [2, 2]).mpr (by decide), ?_, ?_, ?_, ?_⟩
  · refine mem_symmOrbit_iff.mpr ⟨Equiv.swap 0 1, ?_, ?_⟩
    · rw [mem_blockPermSubgroup_iff_blockIndex_eq]
      intro l
      simp only [blockIndexOfList_cons, blockIndexOfList_nil]
      fin_cases l <;> decide
    · apply (binaryExpansion 4).injective
      funext u
      rw [binaryExpansion_digitPerm]
      simp only [binaryExpansion_apply]
      fin_cases u <;> decide
  · refine mem_symmOrbit_iff.mpr ⟨Equiv.swap 2 3, ?_, ?_⟩
    · rw [mem_blockPermSubgroup_iff_blockIndex_eq]
      intro l
      simp only [blockIndexOfList_cons, blockIndexOfList_nil]
      fin_cases l <;> decide
    · apply (binaryExpansion 4).injective
      funext u
      rw [binaryExpansion_digitPerm]
      simp only [binaryExpansion_apply]
      fin_cases u <;> decide
  · intro h69
    have hsuf := suffixWeight_le_of_polarLE h69 1
    simp only [suffixWeight_def, binaryExpansion_apply] at hsuf
    revert hsuf; decide
  · intro h96
    have hmono := polarizationWeight_mono_of_polarLE (β := (2 : ℝ)) (by norm_num) h96
    rw [polarizationWeight_def, polarizationWeight_def, Fin.sum_univ_four, Fin.sum_univ_four]
      at hmono
    simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, Fin.val_one,
      Fin.val_two] at hmono
    norm_num at hmono

/-- **Positive repair to Erratum 2 (`main.tex:396`)**: any two channel indices in the same
$P_{\mathbf{s}}$-orbit $\mathcal{D}_i$ have identical binary Hamming weight. -/
theorem hammingWeight_digitPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (2 ^ n)) :
    hammingNorm (binaryExpansion n (digitPerm n σ i)) = hammingNorm (binaryExpansion n i) := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun l _ ↦ σ.symm l) ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, binaryExpansion_digitPerm] at hl ⊢
    exact hl
  · intro l₁ _ l₂ _ h
    exact σ.symm.injective h
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    refine ⟨σ l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_apply_apply σ l⟩
    rw [binaryExpansion_digitPerm, Equiv.symm_apply_apply]
    exact hl

private theorem digitPerm_err2_mem {σ : Equiv.Perm (Fin 4)}
    (hσs0 : σ.symm 0 = 0) (hσs1 : σ.symm 1 = 1)
    (h23 : (σ.symm 2 = 2 ∧ σ.symm 3 = 3) ∨ (σ.symm 2 = 3 ∧ σ.symm 3 = 2))
    {k : Fin (2 ^ 4)} (hk : k ∈ ({7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4)))) :
    digitPerm 4 σ k ∈ ({7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4))) := by
  have heq_of_bits : ∀ x y : Fin (2 ^ 4),
      (∀ u : Fin 4, binaryExpansion 4 x u = binaryExpansion 4 y u) → x = y :=
    fun x y h ↦ (binaryExpansion 4).injective (funext h)
  have hbit_case : ∀ x y : Fin (2 ^ 4),
      (∀ u : Fin 4, binaryExpansion 4 x (σ.symm u) = binaryExpansion 4 y u) →
      digitPerm 4 σ x = y := by
    intro x y h
    apply heq_of_bits
    intro u
    rw [binaryExpansion_digitPerm]
    exact h u
  have h0' : σ.symm ⟨0, by decide⟩ = ⟨0, by decide⟩ := hσs0
  have h1' : σ.symm ⟨1, by decide⟩ = ⟨1, by decide⟩ := hσs1
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have h2' : σ.symm ⟨2, by decide⟩ = ⟨2, by decide⟩ := h2
    have h3' : σ.symm ⟨3, by decide⟩ = ⟨3, by decide⟩ := h3
    fin_cases k <;>
      (try (exfalso; revert hk; decide)) <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;>
      first
      | (left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; right; left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; right; right; left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; right; right; right; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
  · have h2' : σ.symm ⟨2, by decide⟩ = ⟨3, by decide⟩ := h2
    have h3' : σ.symm ⟨3, by decide⟩ = ⟨2, by decide⟩ := h3
    fin_cases k <;>
      (try (exfalso; revert hk; decide)) <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;>
      first
      | (left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; right; left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; right; right; left; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)
      | (right; right; right; right; apply hbit_case; intro u
         fin_cases u <;> simp only [h0', h1', h2', h3', binaryExpansion_apply] <;> decide)

/-- **Erratum 2 (`main.tex:396`)**: Section IV states that *"indices with the same
$w_{\mathrm{p},\mathbf{s}}$ have also the same Hamming weight"* and hence tie-inclusion never
reduces minimum distance. For $n = 4$, $\mathbf{s} = [1, 1, 2]$, and
$\beta = \sqrt{2} \in (1, 2]$:
1. $7 = 1110_2$ (binary Hamming weight $3$) and $12 = 0011_2$ (binary Hamming weight $2$) have
   equal weight $w_{\mathrm{p},\mathbf{s}}(7) = w_{\mathrm{p},\mathbf{s}}(12) = 2 + 2\sqrt{2}$.
2. At $K = 5$, $\mathcal{I}_{\mathrm{clean}} = \{7, 11, 13, 14, 15\}$ complies with
   $\preccurlyeq_{\mathbf{s}}$, has cardinality $5$, and yields `Set.hammingMinDist = 8`, whereas
   Algorithm 1's tie-inclusive set $\mathcal{I}_5 = \{7, 11, 12, 13, 14, 15\}$ includes row $12$
   (Hamming weight $4$) and has `Set.hammingMinDist = 4 < 8`. -/
theorem erratum_sec4_equal_weight_diff_hamming_and_minDist :
    let s : List ℕ := [1, 1, 2]
    let β : ℝ := Real.sqrt 2
    let I_clean : Finset (Fin (2 ^ 4)) := {7, 11, 13, 14, 15}
    IsBlockProfile 4 s ∧
    (1 : ℝ) < β ∧ β ≤ 2 ∧
    symmPolarizationWeight 4 s β 7 = symmPolarizationWeight 4 s β 12 ∧
    hammingNorm (binaryExpansion 4 7) ≠ hammingNorm (binaryExpansion 4 12) ∧
    CompliesWithSymmPartialOrder 4 s I_clean ∧
    I_clean.card = 5 ∧
    Set.hammingMinDist (polarCode 4 I_clean : Set (Fin (2 ^ 4) → ZMod 2)) = 8 ∧
    (12 : Fin (2 ^ 4)) ∈ rateCompInfoSet 4 s β 5 ∧
    Set.hammingMinDist
      (polarCode 4 (rateCompInfoSet 4 s β 5) : Set (Fin (2 ^ 4) → ZMod 2)) = 4 := by
  intro s β I_clean
  have hs : IsBlockProfile 4 s := (isBlockProfile_iff 4 s).mpr (by decide)
  have hsq : β ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hβ1 : 1 < β := by nlinarith [Real.sqrt_nonneg 2]
  have hβ2 : β ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hbeta0 : symmBetaWeight 4 s β 0 = 1 := by
    have hs0 : sameBlockPositions 4 s 0 = {0} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    simp [symmBetaWeight_def, hs0]
  have hbeta1 : symmBetaWeight 4 s β 1 = β := by
    have hs1 : sameBlockPositions 4 s 1 = {1} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    simp [symmBetaWeight_def, hs1]
  have hbeta23 : symmBetaWeight 4 s β 2 = (2 + 2 * β) / 2 ∧
      symmBetaWeight 4 s β 3 = (2 + 2 * β) / 2 := by
    have hs2 : sameBlockPositions 4 s 2 = {2, 3} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    have hs3 : sameBlockPositions 4 s 3 = {2, 3} := by
      ext u; rw [mem_sameBlockPositions_iff]
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; fin_cases u <;> decide
    have hpow3 : β ^ 3 = 2 * β := by
      calc β ^ 3 = β ^ 2 * β := by ring
        _ = 2 * β := by rw [hsq]
    simp only [symmBetaWeight_def, hs2, hs3]
    have hcard : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    rw [hcard, Finset.sum_pair (by decide)]
    simp only [Fin.val_two]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [hv3, hsq, hpow3]
    constructor <;> ring
  have hw7 : symmPolarizationWeight 4 s β 7 = 1 + β + (2 + 2 * β) / 2 := by
    rw [symmPolarizationWeight_def, Fin.sum_univ_four]
    simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hbeta0, hbeta1, hbeta23.1]
    norm_num
  have hw12 : symmPolarizationWeight 4 s β 12 = 2 + 2 * β := by
    rw [symmPolarizationWeight_def, Fin.sum_univ_four]
    simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hbeta23.1, hbeta23.2]
    norm_num
  have hw_eq : symmPolarizationWeight 4 s β 7 = symmPolarizationWeight 4 s β 12 := by
    linarith
  have hham_ne : hammingNorm (binaryExpansion 4 7) ≠ hammingNorm (binaryExpansion 4 12) := by
    simp only [hammingNorm, binaryExpansion_apply]
    decide
  have hcomp_clean : CompliesWithSymmPartialOrder 4 s I_clean := by
    rw [compliesWithSymmPartialOrder_iff]
    constructor
    · rw [compliesWithPartialOrder_iff]
      intro i j hi hle
      fin_cases i <;>
        (try (exfalso; revert hi; decide)) <;>
        fin_cases j <;>
        (try (simp only [I_clean, Finset.mem_insert, Finset.mem_singleton]; decide)) <;>
        (exfalso
         have hsuf0 := suffixWeight_le_of_polarLE hle 0
         simp only [suffixWeight_def, Fin.sum_univ_four, binaryExpansion_apply] at hsuf0
         revert hsuf0; decide)
    · rw [blockPermSubgroup_le_indexStab_iff_symmOrbit_subset]
      intro i hi j hj
      obtain ⟨σ, hσ, rfl⟩ := mem_symmOrbit_iff.mp hj
      have hblk := (mem_blockPermSubgroup_iff_blockIndex_eq σ).mp hσ
      have hσ0 : σ 0 = 0 := by
        have := hblk 0
        simp only [s, blockIndexOfList_cons, blockIndexOfList_nil] at this
        have hv : (σ 0).val < 4 := (σ 0).2
        interval_cases h0 : (σ 0).val
        · exact Fin.ext h0
        · simp at this
        · simp at this
        · simp at this
      have hσ1 : σ 1 = 1 := by
        have := hblk 1
        simp only [s, blockIndexOfList_cons, blockIndexOfList_nil] at this
        have hv : (σ 1).val < 4 := (σ 1).2
        interval_cases h1 : (σ 1).val
        · simp at this
        · exact Fin.ext h1
        · simp at this
        · simp at this
      have hσs0 : σ.symm 0 = 0 := (Equiv.symm_apply_eq σ).mpr hσ0.symm
      have hσs1 : σ.symm 1 = 1 := (Equiv.symm_apply_eq σ).mpr hσ1.symm
      have h23 : (σ.symm 2 = 2 ∧ σ.symm 3 = 3) ∨ (σ.symm 2 = 3 ∧ σ.symm 3 = 2) := by
        have hne20 : σ.symm 2 ≠ 0 := fun h ↦ by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, hσ0] at this
          exact absurd this (by decide)
        have hne21 : σ.symm 2 ≠ 1 := fun h ↦ by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, hσ1] at this
          exact absurd this (by decide)
        have hne30 : σ.symm 3 ≠ 0 := fun h ↦ by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, hσ0] at this
          exact absurd this (by decide)
        have hne31 : σ.symm 3 ≠ 1 := fun h ↦ by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, hσ1] at this
          exact absurd this (by decide)
        have hne23 : σ.symm 2 ≠ σ.symm 3 := σ.symm.injective.ne (by decide)
        have hv2 : (σ.symm 2).val < 4 := (σ.symm 2).2
        have hv3 : (σ.symm 3).val < 4 := (σ.symm 3).2
        interval_cases h2 : (σ.symm 2).val
        · exact absurd (Fin.ext h2) hne20
        · exact absurd (Fin.ext h2) hne21
        · interval_cases h3 : (σ.symm 3).val
          · exact absurd (Fin.ext h3) hne30
          · exact absurd (Fin.ext h3) hne31
          · exact absurd (Fin.ext (h2.trans h3.symm)) hne23
          · exact Or.inl ⟨Fin.ext h2, Fin.ext h3⟩
        · interval_cases h3 : (σ.symm 3).val
          · exact absurd (Fin.ext h3) hne30
          · exact absurd (Fin.ext h3) hne31
          · exact Or.inr ⟨Fin.ext h2, Fin.ext h3⟩
          · exact absurd (Fin.ext (h2.trans h3.symm)) hne23
      exact digitPerm_err2_mem hσs0 hσs1 h23 hi
  have hmin_clean : Set.hammingMinDist (polarCode 4 I_clean : Set (Fin (2 ^ 4) → ZMod 2)) = 8 := by
    apply le_antisymm
    · have hrow7 : (polarTransformMatrix 4).row 7 ∈ polarCode 4 I_clean := by
        rw [polarCode_def]
        exact Submodule.subset_span (Set.mem_image_of_mem _ (by simp [I_clean]))
      have hne0 : (polarTransformMatrix 4).row 7 ≠ 0 := by
        intro h; have h7 := congr_fun h 7
        simp only [Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply,
          Pi.zero_apply] at h7
        revert h7; decide
      have hle := Set.hammingMinDist_le_hammingNorm (polarCode 4 I_clean).zero_mem hrow7 hne0
      have hwt7 : hammingNorm ((polarTransformMatrix 4).row 7) = 8 := by
        simp only [hammingNorm, Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply]
        decide
      omega
    · have hne_bot : (polarCode 4 I_clean).toAddSubgroup ≠ ⊥ := by
        intro hbot
        have hrow15 : (polarTransformMatrix 4).row 15 ∈ (polarCode 4 I_clean).toAddSubgroup := by
          change (polarTransformMatrix 4).row 15 ∈ polarCode 4 I_clean
          rw [polarCode_def]
          exact Submodule.subset_span (Set.mem_image_of_mem _ (by simp [I_clean]))
        rw [hbot, AddSubgroup.mem_bot] at hrow15
        have h15 := congr_fun hrow15 15
        simp only [Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply,
          Pi.zero_apply] at h15
        revert h15; decide
      refine (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun c hc hc0 ↦ ?_
      change c ∈ polarCode 4 I_clean at hc
      rw [mem_polarCode_iff_exists_coeff] at hc
      obtain ⟨u, huI, rfl⟩ := hc
      have hsum5 : (∑ i : Fin (2 ^ 4), u i • (polarTransformMatrix 4).row i) =
          u 7 • (polarTransformMatrix 4).row 7 + u 11 • (polarTransformMatrix 4).row 11 +
          u 13 • (polarTransformMatrix 4).row 13 + u 14 • (polarTransformMatrix 4).row 14 +
          u 15 • (polarTransformMatrix 4).row 15 := by
        rw [← Finset.sum_subset (Finset.subset_univ I_clean) (fun i _ hi ↦ by simp [huI i hi])]
        simp only [I_clean]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        abel
      rw [hsum5] at hc0 ⊢
      simp only [hammingNorm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply] at hc0 ⊢
      generalize u 7 = a7, u 11 = a11, u 13 = a13, u 14 = a14, u 15 = a15 at hc0 ⊢
      by_cases ha : a7 = 0 ∧ a11 = 0 ∧ a13 = 0 ∧ a14 = 0 ∧ a15 = 0
      · rcases ha with ⟨rfl, rfl, rfl, rfl, rfl⟩
        simp at hc0
      · fin_cases a7 <;> fin_cases a11 <;> fin_cases a13 <;> fin_cases a14 <;> fin_cases a15 <;>
          first | (exfalso; apply ha; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) | decide
  let I6 : Finset (Fin (2 ^ 4)) := {7, 11, 12, 13, 14, 15}
  have hv3' : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hI6_ge : ∀ u ∈ I6, (2 + 2 * β : ℝ) ≤ symmPolarizationWeight 4 s β u := by
    intro u hu
    fin_cases u <;>
      (try (exfalso; revert hu; decide)) <;>
      (rw [symmPolarizationWeight_def, Fin.sum_univ_four]
       simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, Fin.val_one, Fin.val_two,
         hv3']
       rw [hbeta0, hbeta1, hbeta23.1, hbeta23.2]
       linarith)
  have hI6_compl : ∀ u ∉ I6, symmPolarizationWeight 4 s β u < 2 + 2 * β := by
    intro u hu
    fin_cases u <;>
      (try (exfalso; apply hu; decide)) <;>
      (rw [symmPolarizationWeight_def, Fin.sum_univ_four]
       simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, Fin.val_one, Fin.val_two,
         hv3']
       rw [hbeta0, hbeta1, hbeta23.1, hbeta23.2]
       norm_num
       linarith)
  have hI6_card : I6.card = 6 := by decide
  have hsub5 : rateCompInfoSet 4 s β 5 ⊆ I6 :=
    rateCompInfoSet_subset_of_upper (n := 4) (s := s) (β := β) (K := 5)
      (by decide) (by decide) I6 (2 + 2 * β) hI6_ge hI6_compl (by omega)
  have h12_mem5 : (12 : Fin (2 ^ 4)) ∈ rateCompInfoSet 4 s β 5 := by
    by_contra h12_out
    have hsub_clean : rateCompInfoSet 4 s β 5 ⊆ I_clean := by
      intro u hu
      have hu6 := hsub5 hu
      simp only [I6, I_clean, Finset.mem_insert, Finset.mem_singleton] at hu6 ⊢
      rcases hu6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hu h12_out
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have h7_mem5 : (7 : Fin (2 ^ 4)) ∈ rateCompInfoSet 4 s β 5 := by
      have hcard5 := card_le_rateCompInfoSet 4 s β (K := 5) (by decide)
      have hclean_card : I_clean.card = 5 := by decide
      have heq_clean : rateCompInfoSet 4 s β 5 = I_clean :=
        Finset.eq_of_subset_of_card_le hsub_clean (by omega)
      rw [heq_clean]
      simp [I_clean]
    rw [rateCompInfoSet_eq_filter 4 s β (by decide) (by decide)] at h7_mem5 h12_out
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h7_mem5 h12_out
    linarith
  have hmin_5 : Set.hammingMinDist
      (polarCode 4 (rateCompInfoSet 4 s β 5) : Set (Fin (2 ^ 4) → ZMod 2)) = 4 := by
    apply le_antisymm
    · have hrow12 : (polarTransformMatrix 4).row 12 ∈ polarCode 4 (rateCompInfoSet 4 s β 5) := by
        rw [polarCode_def]
        exact Submodule.subset_span (Set.mem_image_of_mem _ h12_mem5)
      have hne0 : (polarTransformMatrix 4).row 12 ≠ 0 := by
        intro h; have h12 := congr_fun h 12
        simp only [Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply,
          Pi.zero_apply] at h12
        revert h12; decide
      have hle := Set.hammingMinDist_le_hammingNorm
        (polarCode 4 (rateCompInfoSet 4 s β 5)).zero_mem hrow12 hne0
      have hwt12 : hammingNorm ((polarTransformMatrix 4).row 12) = 4 := by
        simp only [hammingNorm, Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply]
        decide
      omega
    · have hne_bot : (polarCode 4 (rateCompInfoSet 4 s β 5)).toAddSubgroup ≠ ⊥ := by
        intro hbot
        have hrow12 : (polarTransformMatrix 4).row 12 ∈
            (polarCode 4 (rateCompInfoSet 4 s β 5)).toAddSubgroup := by
          change (polarTransformMatrix 4).row 12 ∈ polarCode 4 (rateCompInfoSet 4 s β 5)
          rw [polarCode_def]
          exact Submodule.subset_span (Set.mem_image_of_mem _ h12_mem5)
        rw [hbot, AddSubgroup.mem_bot] at hrow12
        have h12 := congr_fun hrow12 12
        simp only [Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply,
          Pi.zero_apply] at h12
        revert h12; decide
      refine (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun c hc hc0 ↦ ?_
      change c ∈ polarCode 4 (rateCompInfoSet 4 s β 5) at hc
      rw [mem_polarCode_iff_exists_coeff] at hc
      obtain ⟨u, huI, rfl⟩ := hc
      have hsum6 : (∑ i : Fin (2 ^ 4), u i • (polarTransformMatrix 4).row i) =
          u 7 • (polarTransformMatrix 4).row 7 + u 11 • (polarTransformMatrix 4).row 11 +
          u 12 • (polarTransformMatrix 4).row 12 + u 13 • (polarTransformMatrix 4).row 13 +
          u 14 • (polarTransformMatrix 4).row 14 + u 15 • (polarTransformMatrix 4).row 15 := by
        rw [← Finset.sum_subset (Finset.subset_univ I6)
          (fun i _ hi ↦ by simp [huI i fun hm ↦ hi (hsub5 hm)])]
        simp only [I6]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        abel
      rw [hsum6] at hc0 ⊢
      simp only [hammingNorm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply, polarTransformMatrix_apply, binaryExpansion_apply] at hc0 ⊢
      generalize u 7 = a7, u 11 = a11, u 12 = a12, u 13 = a13, u 14 = a14, u 15 = a15 at hc0 ⊢
      by_cases ha : a7 = 0 ∧ a11 = 0 ∧ a12 = 0 ∧ a13 = 0 ∧ a14 = 0 ∧ a15 = 0
      · rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp at hc0
      · fin_cases a7 <;> fin_cases a11 <;> fin_cases a12 <;> fin_cases a13 <;>
          fin_cases a14 <;> fin_cases a15 <;>
          first | (exfalso; apply ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) | decide
  exact ⟨hs, hβ1, hβ2, hw_eq, hham_ne, hcomp_clean, by decide, hmin_clean, h12_mem5, hmin_5⟩

/-- Literal block-slice formula written in Algorithm 1, line 3 (`main.tex:406`):
$\beta^{\mathrm{lit}}_{\mathbf{s},k} = \frac{1}{s_k} \sum_{i=l}^{l+s_k} \beta^i$, which includes
the upper endpoint $l + s_k$ ($s_k + 1$ summands). -/
noncomputable def literalAlgBetaSlice (s : List ℕ) (β : ℝ) (k : Fin s.length) : ℝ :=
  let offset := (s.take k.val).sum
  (s[k.val] : ℝ)⁻¹ * ∑ i ∈ Finset.Icc offset (offset + s[k.val]), β ^ i

/-- **Erratum 3 (`main.tex:406`)**: With the literal inclusive upper summation limit $l + s_k$ in
Algorithm 1, line 3, for $n = 4$, $\mathbf{s} = [1, 3]$ (`IsBlockProfile 4 [1, 3]`), and
$\beta = 11/10 \in (1, 2]$:
1. Block 0 gives $\beta^{\mathrm{lit}}_0 = 1 + 11/10 = 21/10$, while block 1 gives
   $\beta^{\mathrm{lit}}_1 = \frac{1}{3}((11/10)^1 + (11/10)^2 + (11/10)^3 + (11/10)^4) =
   17017/10000 < 21/10$, violating Lemma 1.
2. Channel $1 = 1000_2 \preccurlyeq 2 = 0100_2$ has literal weight $21/10 > 17017/10000$, violating
   Lemma 2.
3. Selecting the top $K = 12$ channels by literal weight yields an information set $\mathcal{I}$
   containing $1$ but not $2$, so
   $\mathrm{BLTA}([1, 3]) \not\le \mathrm{Aut}(\mathcal{C}(\mathcal{I}))$, violating Theorem 3. -/
theorem erratum_alg1_literal_upper_bound_violates_blta :
    let s : List ℕ := [1, 3]
    let β : ℝ := 11 / 10
    let wLit : Fin (2 ^ 4) → ℝ := fun i ↦
      ∑ l : Fin 4, ((binaryExpansion 4 i l).val : ℝ) *
        literalAlgBetaSlice s β ⟨blockIndexOfList s l,
          blockIndexOfList_lt_length ((isBlockProfile_iff 4 s).mpr (by decide)) l.2⟩
    let I_lit : Finset (Fin (2 ^ 4)) := Finset.univ.filter fun i ↦ (21 / 10 : ℝ) ≤ wLit i
    IsBlockProfile 4 s ∧
    (1 : ℝ) < β ∧ β ≤ 2 ∧
    literalAlgBetaSlice s β ⟨1, by decide⟩ < literalAlgBetaSlice s β ⟨0, by decide⟩ ∧
    polarLE 4 1 2 ∧ wLit 2 < wLit 1 ∧
    I_lit.card = 12 ∧
    ¬ (bltaSubgroup 4 s ≤ permAutGroup (polarCode 4 I_lit)) := by
  intro s β wLit I_lit
  have hs : IsBlockProfile 4 s := (isBlockProfile_iff 4 s).mpr (by decide)
  have hslice0 : literalAlgBetaSlice s β ⟨0, by decide⟩ = 21 / 10 := by
    unfold literalAlgBetaSlice
    have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
    simp only [s, β, List.take_zero, List.sum_nil, List.getElem_cons_zero, zero_add]
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num
  have hslice1 : literalAlgBetaSlice s β ⟨1, by decide⟩ = 17017 / 10000 := by
    unfold literalAlgBetaSlice
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    simp only [s, β, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
      List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero]
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have hw_eval : ∀ i : Fin (2 ^ 4),
      wLit i = ((binaryExpansion 4 i 0).val : ℝ) * (21 / 10) +
        (((binaryExpansion 4 i 1).val : ℝ) + ((binaryExpansion 4 i 2).val : ℝ) +
          ((binaryExpansion 4 i 3).val : ℝ)) * (17017 / 10000) := by
    intro i
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hb0 : blockIndexOfList s 0 = 0 := by
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; decide
    have hb1 : blockIndexOfList s 1 = 1 := by
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; decide
    have hb2 : blockIndexOfList s 2 = 1 := by
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; decide
    have hb3 : blockIndexOfList s 3 = 1 := by
      simp only [s, blockIndexOfList_cons, blockIndexOfList_nil]; decide
    simp only [wLit, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
      hb0, hb1, hb2, hb3]
    rw [hslice0, hslice1]
    ring
  have hwLit_of_bits : ∀ (k : Fin (2 ^ 4)) (b0 b1 b2 b3 : ℕ),
      (k.val % 2, (k.val / 2) % 2, (k.val / 4) % 2, (k.val / 8) % 2) = (b0, b1, b2, b3) →
      wLit k = (b0 : ℝ) * (21 / 10) + ((b1 : ℝ) + (b2 : ℝ) + (b3 : ℝ)) * (17017 / 10000) := by
    intro k b0 b1 b2 b3 hbits
    have h0 : ((binaryExpansion 4 k 0).val : ℝ) = (b0 : ℝ) := by
      simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_zero, pow_zero, Nat.div_one]
      exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ ↦ (t.1 : ℝ)) hbits
    have h1 : ((binaryExpansion 4 k 1).val : ℝ) = (b1 : ℝ) := by
      simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_one, pow_one]
      exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ ↦ (t.2.1 : ℝ)) hbits
    have h2 : ((binaryExpansion 4 k 2).val : ℝ) = (b2 : ℝ) := by
      simp only [binaryExpansion_apply, ZMod.val_natCast, Fin.val_two]
      exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ ↦ (t.2.2.1 : ℝ)) hbits
    have h3 : ((binaryExpansion 4 k 3).val : ℝ) = (b3 : ℝ) := by
      have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [binaryExpansion_apply, ZMod.val_natCast, hv3]
      exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ ↦ (t.2.2.2 : ℝ)) hbits
    rw [hw_eval k, h0, h1, h2, h3]
  have h1_mem : (1 : Fin (2 ^ 4)) ∈ I_lit := by
    simp only [I_lit, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hwLit_of_bits _ 1 0 0 0 (by decide)]
    norm_num
  have h2_nmem : (2 : Fin (2 ^ 4)) ∉ I_lit := by
    simp only [I_lit, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hwLit_of_bits _ 0 1 0 0 (by decide)]
    norm_num
  have hI_eq : I_lit = {1, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15} := by
    ext u
    simp only [I_lit, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases u <;>
      first
      | (refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
         first
         | (rw [hwLit_of_bits _ 1 0 0 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 1 1 0 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 1 0 1 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 0 1 1 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 1 1 1 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 1 0 0 1 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 0 1 0 1 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 1 1 0 1 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 0 0 1 1 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 1 0 1 1 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 0 1 1 1 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 1 1 1 1 (by decide)]; norm_num))
      | (refine ⟨fun h ↦ absurd h ?_, fun h ↦ absurd h (by decide)⟩
         push Not
         first
         | (rw [hwLit_of_bits _ 0 0 0 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 0 1 0 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 0 0 1 0 (by decide)]; norm_num)
         | (rw [hwLit_of_bits _ 0 0 0 1 (by decide)]; norm_num))
  refine ⟨hs, by norm_num [β], by norm_num [β], by linarith,
    polarLE_of_isLeftSwap (n := 4) (by
      rw [isLeftSwap_iff]; refine ⟨0, by decide, ?_⟩; simp only [binaryExpansion_apply]; decide),
    ?_, ?_, ?_⟩
  · rw [hwLit_of_bits _ 0 1 0 0 (by decide), hwLit_of_bits _ 1 0 0 0 (by decide)]
    norm_num
  · rw [hI_eq]; decide
  · intro hblta
    have hcomp := (compliesWithSymmPartialOrder_iff.mp
      (theorem_two_blta_le_permAut_iff.mp hblta)).1
    exact h2_nmem (hcomp.mem h1_mem (polarLE_of_isLeftSwap (n := 4) (by
      rw [isLeftSwap_iff]; refine ⟨0, by decide, ?_⟩; simp only [binaryExpansion_apply]; decide)))

end Papers.arxiv_2305_01214
