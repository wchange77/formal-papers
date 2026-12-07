module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Fang Li, Mary Wootters, "Improved
   Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2508.00183
   (v1), https://arxiv.org/abs/2508.00183. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2508_00183.LowerBound

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lower Bound for Block Constructions and the $5 \times 6$ Block Protocol

This module formalizes Section III.B (`v2/lower_bound.tex`, lines 67–140) of Ching-Fang Li and
Mary Wootters, *Improved Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations*
(`arXiv:2508.00183v1`), building on `BlockProtocol` from `Papers.arxiv_2508_00183.Defs` and
reusing `Finset.exists_covering_subset_card_le` from
`PaperLib.Combinatorics.SetFamily.CoveringDesign`:

1. **Block slices and $\mathscr{A}(n_0, \ell_0, m)$**: `blockSlice`, `ofBlockSlices`,
   `blockSubsetFamily`, `card_blockSubsetFamily`, `card_filter_blockSubsetFamily_subset`,
   `BlockProtocol.exists_mem_blockSubsetFamily_mem_colSubspace`, and
   `PmOneProtocol.toBlockProtocol`.
2. **Claim 1**: `choose_two_mul_pow_mul_choose_pow_eq` and
   `exists_blockCoveringFamily` via `Finset.exists_covering_subset_card_le`.
3. **Theorem 3**: `two_pow_le_card_mul_two_pow_of_blockProtocol`,
   `two_pow_le_block_covering_bound`, `block_lower_bound` (for arbitrary families with unbounded
   block counts $m$), and `le_two_mul_add_logb_choose_sub_logb_choose`.
4. **Optimality of non-systematic full-cube protocols and Eq. (4)**:
   `two_mul_add_logb_choose_sub_logb_choose_nonSystematicFull`,
   `two_pow_sub_one_le_of_blockProtocol_access_one`,
   `two_pow_sub_one_le_of_pmOneProtocol_access_one`, `fiveBySixEncodingMatrix`,
   `fiveBySixDecodingMatrix`, `fiveBySixBlockProtocol`, `not_nonempty_pmOneProtocol_five_five_two`,
   `isPmOneFeasiblePair_six_fifths_two_fifths`, `isPmOneFeasiblePair_four_thirds_one_third`, and
   `fiveBySix_pair_eq_convex_comb`.

## Main declarations

- `Papers.arxiv_2508_00183.blockSlice`, `Papers.arxiv_2508_00183.ofBlockSlices`,
  `Papers.arxiv_2508_00183.blockSubsetFamily`,
  `Papers.arxiv_2508_00183.card_blockSubsetFamily`,
  `Papers.arxiv_2508_00183.PmOneProtocol.toBlockProtocol`
- `Papers.arxiv_2508_00183.exists_blockCoveringFamily`
- `Papers.arxiv_2508_00183.two_pow_le_block_covering_bound`,
  `Papers.arxiv_2508_00183.block_lower_bound`,
  `Papers.arxiv_2508_00183.le_two_mul_add_logb_choose_sub_logb_choose`
- `Papers.arxiv_2508_00183.two_mul_add_logb_choose_sub_logb_choose_nonSystematicFull`,
  `Papers.arxiv_2508_00183.two_pow_sub_one_le_of_blockProtocol_access_one`,
  `Papers.arxiv_2508_00183.fiveBySixBlockProtocol`,
  `Papers.arxiv_2508_00183.not_nonempty_pmOneProtocol_five_five_two`,
  `Papers.arxiv_2508_00183.isPmOneFeasiblePair_six_fifths_two_fifths`,
  `Papers.arxiv_2508_00183.fiveBySix_pair_eq_convex_comb`

## Source correspondence

- `v2/lower_bound.tex`:
  - Lines 91–96, 107–119 (Claim 1): `blockSubsetFamily`,
    `card_blockSubsetFamily`, `exists_blockCoveringFamily`.
  - Lines 78–106, 120–126 (Theorem 3): `block_lower_bound`,
    `le_two_mul_add_logb_choose_sub_logb_choose`,
    `two_mul_add_logb_choose_sub_logb_choose_nonSystematicFull`,
    `two_pow_sub_one_le_of_blockProtocol_access_one`.
  - Lines 127–140 (Eq. (4)): `fiveBySixBlockProtocol`,
    `not_nonempty_pmOneProtocol_five_five_two`, `isPmOneFeasiblePair_six_fifths_two_fifths`,
    `fiveBySix_pair_eq_convex_comb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00183

open Filter Finset Function Matrix Set
open scoped Kronecker Matrix Topology

/-! ### 1. Block slices, $\mathscr{A}(n_0, \ell_0, m)$, and $m$-block protocols -/

/-- The $b$-th block slice $\{j_0 \in [n_0] \mid (b, j_0) \in \mathcal{S}\}$ of a subset
$\mathcal{S} \subseteq [m n_0]$ under `finProdFinEquiv`. -/
def blockSlice {m n₀ : ℕ} (S : Finset (Fin (m * n₀))) (b : Fin m) : Finset (Fin n₀) :=
  Finset.univ.filter fun j₀ ↦ finProdFinEquiv (b, j₀) ∈ S

theorem blockSlice_def {m n₀ : ℕ} (S : Finset (Fin (m * n₀))) (b : Fin m) :
    blockSlice S b = Finset.univ.filter fun j₀ ↦ finProdFinEquiv (b, j₀) ∈ S := by rfl

@[simp, grind =]
theorem mem_blockSlice_iff {m n₀ : ℕ} (S : Finset (Fin (m * n₀))) (b : Fin m) (j₀ : Fin n₀) :
    j₀ ∈ blockSlice S b ↔ finProdFinEquiv (b, j₀) ∈ S := by simp [blockSlice]

/-- Reassembles a family of $m$ block slices `f : Fin m → Finset (Fin n₀)` into a subset of
`Fin (m * n₀)` under `finProdFinEquiv`. -/
def ofBlockSlices {m n₀ : ℕ} (f : Fin m → Finset (Fin n₀)) : Finset (Fin (m * n₀)) :=
  Finset.univ.filter fun j ↦ (finProdFinEquiv.symm j).2 ∈ f (finProdFinEquiv.symm j).1

theorem ofBlockSlices_def {m n₀ : ℕ} (f : Fin m → Finset (Fin n₀)) :
    ofBlockSlices f =
      Finset.univ.filter fun j ↦
        (finProdFinEquiv.symm j).2 ∈ f (finProdFinEquiv.symm j).1 := by rfl

@[simp, grind =]
theorem mem_ofBlockSlices_iff {m n₀ : ℕ} (f : Fin m → Finset (Fin n₀)) (j : Fin (m * n₀)) :
    j ∈ ofBlockSlices f ↔ (finProdFinEquiv.symm j).2 ∈ f (finProdFinEquiv.symm j).1 := by
  simp [ofBlockSlices]

private lemma finProdFinEquiv_symm_fst_snd {m n₀ : ℕ} (j : Fin (m * n₀)) :
    finProdFinEquiv ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2) = j := by
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

@[simp]
theorem blockSlice_ofBlockSlices {m n₀ : ℕ} (f : Fin m → Finset (Fin n₀)) (b : Fin m) :
    blockSlice (ofBlockSlices f) b = f b := by ext j₀; simp

@[simp]
theorem ofBlockSlices_blockSlice {m n₀ : ℕ} (S : Finset (Fin (m * n₀))) :
    ofBlockSlices (blockSlice S) = S := by
  ext j; rw [mem_ofBlockSlices_iff, mem_blockSlice_iff, finProdFinEquiv_symm_fst_snd]

/-- Subset inclusion on `Fin (m * n₀)` is equivalent to blockwise slice inclusion. -/
theorem subset_iff_forall_blockSlice_subset {m n₀ : ℕ} (S T : Finset (Fin (m * n₀))) :
    S ⊆ T ↔ ∀ b : Fin m, blockSlice S b ⊆ blockSlice T b := by
  refine ⟨fun hST b j₀ hj₀ ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [mem_blockSlice_iff] at hj₀ ⊢; exact hST hj₀
  · have hj' : (finProdFinEquiv.symm j).2 ∈ blockSlice S (finProdFinEquiv.symm j).1 := by
      rwa [mem_blockSlice_iff, finProdFinEquiv_symm_fst_snd]
    have hjT := h (finProdFinEquiv.symm j).1 hj'
    rwa [mem_blockSlice_iff, finProdFinEquiv_symm_fst_snd] at hjT

/-- The cardinality of any $\mathcal{S} \subseteq [m n_0]$ is the sum of the cardinalities of its
$m$ block slices. -/
theorem card_eq_sum_card_blockSlice {m n₀ : ℕ} (S : Finset (Fin (m * n₀))) :
    S.card = ∑ b : Fin m, (blockSlice S b).card := by
  have hS : S.card = ∑ j : Fin (m * n₀), if j ∈ S then 1 else 0 := by simp
  rw [hS, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [blockSlice]

/-- The structured subset family $\mathscr{A}(n_0, \ell_0, m)$ (`v2/lower_bound.tex` line 89) of
subsets $\mathcal{S} \subseteq [m n_0]$ with $\ell_0$ elements in each of the $m$ blocks. -/
def blockSubsetFamily (n₀ ℓ₀ m : ℕ) : Finset (Finset (Fin (m * n₀))) :=
  Finset.univ.filter fun S ↦ ∀ b : Fin m, (blockSlice S b).card = ℓ₀

theorem blockSubsetFamily_def (n₀ ℓ₀ m : ℕ) :
    blockSubsetFamily n₀ ℓ₀ m =
      Finset.univ.filter fun S ↦ ∀ b : Fin m, (blockSlice S b).card = ℓ₀ := by rfl

@[simp, grind =]
theorem mem_blockSubsetFamily_iff {n₀ ℓ₀ m : ℕ} (S : Finset (Fin (m * n₀))) :
    S ∈ blockSubsetFamily n₀ ℓ₀ m ↔ ∀ b : Fin m, (blockSlice S b).card = ℓ₀ := by
  simp [blockSubsetFamily]

/-- Every $\mathcal{S} \in \mathscr{A}(n_0, \ell_0, m)$ has total cardinality $m \ell_0$. -/
theorem card_of_mem_blockSubsetFamily {n₀ ℓ₀ m : ℕ} {S : Finset (Fin (m * n₀))}
    (hS : S ∈ blockSubsetFamily n₀ ℓ₀ m) : S.card = m * ℓ₀ := by
  rw [card_eq_sum_card_blockSlice]; simp [(mem_blockSubsetFamily_iff S).mp hS]

/-- The family $\mathscr{A}(n_0, \ell_0, m)$ is contained in $\binom{[m n_0]}{m \ell_0}$. -/
theorem blockSubsetFamily_subset_powersetCard (n₀ ℓ₀ m : ℕ) :
    blockSubsetFamily n₀ ℓ₀ m ⊆
      (Finset.univ : Finset (Fin (m * n₀))).powersetCard (m * ℓ₀) := fun S hS ↦
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, card_of_mem_blockSubsetFamily hS⟩

/-- Equivalence between $\mathscr{A}(n_0, \ell_0, m)$ and $m$-tuples of $\ell_0$-subsets of
$[n_0]$. -/
def blockSubsetFamilyEquiv (n₀ ℓ₀ m : ℕ) :
    blockSubsetFamily n₀ ℓ₀ m ≃
      (Fin m → (Finset.univ : Finset (Fin n₀)).powersetCard ℓ₀) where
  toFun S b :=
    ⟨blockSlice S.1 b,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_blockSubsetFamily_iff S.1).mp S.2 b⟩⟩
  invFun f :=
    ⟨ofBlockSlices (fun b ↦ (f b).1), by
      rw [mem_blockSubsetFamily_iff]; intro b; rw [blockSlice_ofBlockSlices]
      exact (Finset.mem_powersetCard.mp (f b).2).2⟩
  left_inv S := by ext j; simp [ofBlockSlices_blockSlice]
  right_inv f := by ext b j₀; simp

/-- The cardinality of $\mathscr{A}(n_0, \ell_0, m)$ is $\binom{n_0}{\ell_0}^m$
(`v2/lower_bound.tex` line 89). -/
@[simp]
theorem card_blockSubsetFamily (n₀ ℓ₀ m : ℕ) :
    (blockSubsetFamily n₀ ℓ₀ m).card = (n₀.choose ℓ₀) ^ m := by
  have h := Fintype.card_congr (blockSubsetFamilyEquiv n₀ ℓ₀ m)
  rw [Fintype.card_coe] at h; simpa using h

private lemma card_powersetCard_filter_subset {n₀ ℓ₀ t₀ : ℕ} (hℓt : ℓ₀ ≤ t₀)
    {S₀ : Finset (Fin n₀)} (hS₀ : S₀.card = ℓ₀) :
    (((Finset.univ : Finset (Fin n₀)).powersetCard t₀).filter (S₀ ⊆ ·)).card =
      (n₀ - ℓ₀).choose (t₀ - ℓ₀) := by
  classical
  have hbij :
      (((Finset.univ : Finset (Fin n₀)).powersetCard t₀).filter (S₀ ⊆ ·)).card =
        (S₀ᶜ.powersetCard (t₀ - ℓ₀)).card := by
    refine Finset.card_bij (fun T₀ _ ↦ T₀ \ S₀) ?_ ?_ ?_
    · intro T₀ hT₀
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT₀ ⊢
      refine ⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT₀.2, hT₀.1, hS₀]
    · intro T₁ hT₁ T₂ hT₂ hEq
      simp only [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.union_sdiff_of_subset hT₁.2, ← Finset.union_sdiff_of_subset hT₂.2, hEq]
    · intro U₀ hU₀
      rw [Finset.mem_powersetCard] at hU₀
      have hdisj : Disjoint S₀ U₀ :=
        Finset.disjoint_left.mpr fun x hxS hxU ↦ Finset.mem_compl.mp (hU₀.1 hxU) hxS
      refine ⟨S₀ ∪ U₀, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_union_of_disjoint hdisj, hS₀, hU₀.2, Nat.add_sub_of_le hℓt]
      exact ⟨rfl, Finset.subset_union_left⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hS₀]

/-- For any $\mathcal{S} \in \mathscr{A}(n_0, \ell_0, m)$ and $\ell_0 \le t_0$, the number of
$\mathcal{T} \in \mathscr{A}(n_0, t_0, m)$ containing $\mathcal{S}$ is
$\binom{n_0 - \ell_0}{t_0 - \ell_0}^m$ (`v2/lower_bound.tex` line 113). -/
theorem card_filter_blockSubsetFamily_subset {n₀ ℓ₀ t₀ m : ℕ} (hℓt : ℓ₀ ≤ t₀)
    {S : Finset (Fin (m * n₀))} (hS : S ∈ blockSubsetFamily n₀ ℓ₀ m) :
    ((blockSubsetFamily n₀ t₀ m).filter (S ⊆ ·)).card =
      ((n₀ - ℓ₀).choose (t₀ - ℓ₀)) ^ m := by
  classical
  let fiber (b : Fin m) : Finset (Finset (Fin n₀)) :=
    ((Finset.univ : Finset (Fin n₀)).powersetCard t₀).filter (blockSlice S b ⊆ ·)
  have hequiv : ((blockSubsetFamily n₀ t₀ m).filter (S ⊆ ·)) ≃ ∀ b : Fin m, fiber b :=
    { toFun := fun T b ↦
        ⟨blockSlice T.1 b, by
          have hT := Finset.mem_filter.mp T.2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (mem_blockSubsetFamily_iff T.1).mp hT.1 b⟩,
              (subset_iff_forall_blockSlice_subset S T.1).mp hT.2 b⟩⟩
      invFun := fun f ↦
        ⟨ofBlockSlices (fun b ↦ (f b).1), by
          rw [Finset.mem_filter, mem_blockSubsetFamily_iff, subset_iff_forall_blockSlice_subset]
          refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩ <;> rw [blockSlice_ofBlockSlices]
          · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (f b).2).1).2
          · exact (Finset.mem_filter.mp (f b).2).2⟩
      left_inv := fun T ↦ by ext j; simp [ofBlockSlices_blockSlice]
      right_inv := fun f ↦ by ext b j₀; simp }
  have hcard := Fintype.card_congr hequiv
  rw [Fintype.card_coe, Fintype.card_pi] at hcard
  have hfiber : ∀ b : Fin m, Fintype.card (fiber b) = (n₀ - ℓ₀).choose (t₀ - ℓ₀) := fun b ↦ by
    rw [Fintype.card_coe]
    exact card_powersetCard_filter_subset hℓt ((mem_blockSubsetFamily_iff S).mp hS b)
  rw [hcard]; simp [hfiber]

/-- For any `BlockProtocol k₀ n₀ ℓ₀ m` with $\ell_0 \le n_0$, every sign vector
$\mathbf{w} \in \{\pm 1\}^{m k_0}$ lies in $\mathrm{span}(\mathbf{D}|_{\mathcal{S}})$ for some
$\mathcal{S} \in \mathscr{A}(n_0, \ell_0, m)$ (`v2/lower_bound.tex` line 89). -/
theorem BlockProtocol.exists_mem_blockSubsetFamily_mem_colSubspace {k₀ n₀ ℓ₀ m : ℕ}
    (P : BlockProtocol k₀ n₀ ℓ₀ m) (hℓ : ℓ₀ ≤ n₀) (w : Fin (m * k₀) → pmOneAlphabet) :
    ∃ S ∈ blockSubsetFamily n₀ ℓ₀ m, coeSignVec w ∈ colSubspace P.encodingMatrix S := by
  classical
  let Q := P.toPmOneProtocol.querySupport w
  have hslice_le : ∀ b : Fin m, (blockSlice Q b).card ≤ ℓ₀ := fun b ↦ by
    have hEq : (blockSlice Q b).card =
        hammingNorm (fun j₀ : Fin n₀ ↦ P.decodingMatrix (finProdFinEquiv (b, j₀)) w) := by
      rw [hammingNorm]; congr 1; ext j₀
      rw [mem_blockSlice_iff, Finset.mem_filter]; dsimp [Q]
      rw [Protocol.querySupport_def, Finset.mem_filter]
      simp [BlockProtocol.toPmOneProtocol_decodingMatrix]
    rw [hEq]; exact P.block_hammingNorm_le w b
  choose f hf_sub hf_card using fun b : Fin m ↦
    Finset.exists_superset_card_eq (hslice_le b) (by simpa using hℓ)
  refine ⟨ofBlockSlices f, ?_, ?_⟩
  · rw [mem_blockSubsetFamily_iff]; intro b; rw [blockSlice_ofBlockSlices]; exact hf_card b
  · have hQsub : Q ⊆ ofBlockSlices f := by
      rw [subset_iff_forall_blockSlice_subset]; intro b; rw [blockSlice_ofBlockSlices]
      exact hf_sub b
    have hmem := P.toPmOneProtocol.mem_colSubspace_querySupport w
    rw [BlockProtocol.toPmOneProtocol_encodingMatrix, ← coeSignVec_def] at hmem
    exact colSubspace_mono P.encodingMatrix hQsub hmem

/-- Any single-block protocol `P₀ : PmOneProtocol k₀ n₀ ℓ₀` induces an $m$-block protocol
`P₀.toBlockProtocol m : BlockProtocol k₀ n₀ ℓ₀ m` via `P₀.blockReplicate m`. -/
noncomputable def PmOneProtocol.toBlockProtocol {k₀ n₀ ℓ₀ : ℕ}
    (P₀ : PmOneProtocol k₀ n₀ ℓ₀) (m : ℕ) :
    BlockProtocol k₀ n₀ ℓ₀ m where
  blockMatrix := P₀.encodingMatrix
  decodingMatrix := (P₀.blockReplicate m).decodingMatrix
  mul_eq_targetMatrix := by
    have h := (P₀.blockReplicate m).mul_eq_targetMatrix
    rw [Protocol.blockReplicate_encodingMatrix, Protocol.blockEncodingMatrix_def] at h
    exact h
  block_hammingNorm_le := P₀.hammingNorm_blockReplicate_block_le m

/-! ### 2. Claim 1: Probabilistic covering design -/

/-- Double-counting identity for $\mathscr{A}(n_0, \ell_0, m)$ and $\mathscr{A}(n_0, 2\ell_0, m)$:
$\binom{n_0}{2\ell_0}^m \binom{2\ell_0}{\ell_0}^m =
\binom{n_0}{\ell_0}^m \binom{n_0 - \ell_0}{\ell_0}^m$. -/
theorem choose_two_mul_pow_mul_choose_pow_eq (n₀ ℓ₀ m : ℕ) :
    (n₀.choose (2 * ℓ₀)) ^ m * ((2 * ℓ₀).choose ℓ₀) ^ m =
      (n₀.choose ℓ₀) ^ m * ((n₀ - ℓ₀).choose ℓ₀) ^ m := by
  have h1 := Nat.choose_mul (n := n₀) (k := 2 * ℓ₀) (s := ℓ₀) (by omega)
  have hsub : 2 * ℓ₀ - ℓ₀ = ℓ₀ := by omega
  rw [hsub] at h1; rw [← mul_pow, ← mul_pow, h1]

/-- **Claim 1** (`\label{cl:covdesign}`, `v2/lower_bound.tex` lines 91–96 and 107–119):
For any $n_0, \ell_0, m \in \mathbb{N}$ with $2\ell_0 \le n_0$, there exists
$\mathscr{F} \subseteq \mathscr{A}(n_0, 2\ell_0, m)$ covering $\mathscr{A}(n_0, \ell_0, m)$ with
$\lvert\mathscr{F}\rvert \le \bigl(1 + m \ln \binom{2\ell_0}{\ell_0}\bigr)
\binom{n_0}{\ell_0}^m / \binom{2\ell_0}{\ell_0}^m$. -/
theorem exists_blockCoveringFamily {n₀ ℓ₀ : ℕ} (hℓ : 2 * ℓ₀ ≤ n₀) (m : ℕ) :
    ∃ F ⊆ blockSubsetFamily n₀ (2 * ℓ₀) m,
      (∀ S ∈ blockSubsetFamily n₀ ℓ₀ m, ∃ T ∈ F, S ⊆ T) ∧
      (F.card : ℝ) ≤
        (1 + (m : ℝ) * Real.log ((2 * ℓ₀).choose ℓ₀ : ℝ)) *
          (((n₀.choose ℓ₀ : ℝ) ^ m) / (((2 * ℓ₀).choose ℓ₀ : ℝ) ^ m)) := by
  classical
  let U := blockSubsetFamily n₀ ℓ₀ m
  let B := blockSubsetFamily n₀ (2 * ℓ₀) m
  let d : ℕ := ((n₀ - ℓ₀).choose ℓ₀) ^ m
  have hd : 1 ≤ d := pow_pos (Nat.choose_pos (by omega)) m
  have hreg : ∀ S ∈ U, (B.filter (S ⊆ ·)).card = d := fun S hS ↦ by
    have h := card_filter_blockSubsetFamily_subset (t₀ := 2 * ℓ₀) (by omega) hS
    have hsub : 2 * ℓ₀ - ℓ₀ = ℓ₀ := by omega
    rwa [hsub] at h
  let K : ℝ := ((2 * ℓ₀).choose ℓ₀ : ℝ) ^ m
  have hK : 1 ≤ K :=
    one_le_pow₀ (by exact_mod_cast Nat.choose_pos (by omega : ℓ₀ ≤ 2 * ℓ₀))
  have hBK : (B.card : ℝ) * K = (U.card : ℝ) * (d : ℝ) := by
    dsimp [U, B, K, d]
    rw [card_blockSubsetFamily, card_blockSubsetFamily]
    exact_mod_cast choose_two_mul_pow_mul_choose_pow_eq n₀ ℓ₀ m
  obtain ⟨F, hFB, hFcov, hFcard⟩ :=
    Finset.exists_covering_subset_card_le U B (· ⊆ ·) hd hreg hK hBK
  have hUcard : (U.card : ℝ) = (n₀.choose ℓ₀ : ℝ) ^ m := by
    dsimp [U]; rw [card_blockSubsetFamily]; push_cast; rfl
  have hlogK : Real.log K = (m : ℝ) * Real.log ((2 * ℓ₀).choose ℓ₀ : ℝ) := by
    dsimp [K]; rw [Real.log_pow]
  rw [hUcard, hlogK] at hFcard
  exact ⟨F, hFB, hFcov, hFcard⟩

/-! ### 3. Theorem 3: Lower bound for block constructions -/

/-- Finite-$m$ covering inequality (`v2/lower_bound.tex` lines 99–103): for any $m$-block protocol
`P : BlockProtocol k₀ n₀ ℓ₀ m` with $2\ell_0 \le n_0$ and any
$\mathscr{F} \subseteq \mathscr{A}(n_0, 2\ell_0, m)$ covering $\mathscr{A}(n_0, \ell_0, m)$,
$2^{m k_0} \le \lvert\mathscr{F}\rvert \cdot 2^{2 m \ell_0}$. -/
theorem two_pow_le_card_mul_two_pow_of_blockProtocol {k₀ n₀ ℓ₀ m : ℕ}
    (P : BlockProtocol k₀ n₀ ℓ₀ m) (hℓ : 2 * ℓ₀ ≤ n₀)
    {F : Finset (Finset (Fin (m * n₀)))} (hFB : F ⊆ blockSubsetFamily n₀ (2 * ℓ₀) m)
    (hFcov : ∀ S ∈ blockSubsetFamily n₀ ℓ₀ m, ∃ T ∈ F, S ⊆ T) :
    2 ^ (m * k₀) ≤ F.card * 2 ^ (2 * (m * ℓ₀)) := by
  classical
  let spanSignVecs (T : Finset (Fin (m * n₀))) : Finset (Fin (m * k₀) → pmOneAlphabet) :=
    Finset.univ.filter fun w ↦ coeSignVec w ∈ colSubspace P.encodingMatrix T
  have hcover : (Finset.univ : Finset (Fin (m * k₀) → pmOneAlphabet)) ⊆
      F.biUnion spanSignVecs := fun w _ ↦ by
    obtain ⟨S, hS, hwS⟩ := P.exists_mem_blockSubsetFamily_mem_colSubspace (by omega) w
    obtain ⟨T, hTF, hST⟩ := hFcov S hS
    exact Finset.mem_biUnion.mpr
      ⟨T, hTF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, colSubspace_mono P.encodingMatrix hST hwS⟩⟩
  calc 2 ^ (m * k₀)
      = (Finset.univ : Finset (Fin (m * k₀) → pmOneAlphabet)).card := by
        rw [Finset.card_univ, card_signVec]
    _ ≤ (F.biUnion spanSignVecs).card := Finset.card_le_card hcover
    _ ≤ ∑ T ∈ F, (spanSignVecs T).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ F, 2 ^ (2 * (m * ℓ₀)) := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hTcard : T.card = 2 * (m * ℓ₀) :=
          (card_of_mem_blockSubsetFamily (hFB hT)).trans (by ring)
        have hEq : (spanSignVecs T : Set (Fin (m * k₀) → pmOneAlphabet)) =
            {w : Fin (m * k₀) → pmOneAlphabet |
              coeSignVec w ∈ colSubspace P.encodingMatrix T} := by ext w; simp [spanSignVecs]
        rw [← Set.ncard_coe_finset, hEq]
        exact (ncard_signVec_mem_colSubspace_le P.encodingMatrix T).trans_eq (by rw [hTcard])
    _ = F.card * 2 ^ (2 * (m * ℓ₀)) := by rw [Finset.sum_const, smul_eq_mul]

/-- Finite-$m$ quantitative bound for an $m$-block protocol (`v2/lower_bound.tex` lines 99–105). -/
theorem two_pow_le_block_covering_bound {k₀ n₀ ℓ₀ m : ℕ}
    (P : BlockProtocol k₀ n₀ ℓ₀ m) (hℓ : 2 * ℓ₀ ≤ n₀) :
    (2 : ℝ) ^ (m * k₀) ≤
      (1 + (m : ℝ) * Real.log ((2 * ℓ₀).choose ℓ₀ : ℝ)) *
        (((n₀.choose ℓ₀ : ℝ) ^ m) / (((2 * ℓ₀).choose ℓ₀ : ℝ) ^ m)) *
        (2 : ℝ) ^ (2 * (m * ℓ₀)) := by
  obtain ⟨F, hFB, hFcov, hFcard⟩ := exists_blockCoveringFamily hℓ m
  have hnat := two_pow_le_card_mul_two_pow_of_blockProtocol P hℓ hFB hFcov
  have hcast : ((2 : ℝ) ^ (m * k₀)) ≤ (F.card : ℝ) * (2 : ℝ) ^ (2 * (m * ℓ₀)) := by
    exact_mod_cast hnat
  exact hcast.trans (mul_le_mul_of_nonneg_right hFcard (by positivity))

private lemma log_one_add_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h1 : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
    calc 1 + x = 1 + (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hx]
      _ ≤ 1 + 2 * Real.sqrt x + (Real.sqrt x) ^ 2 := by linarith
      _ = (1 + Real.sqrt x) ^ 2 := by ring
  have h2 : (1 + Real.sqrt x) ^ 2 ≤ Real.exp (2 * Real.sqrt x) := by
    have hexp := Real.add_one_le_exp (Real.sqrt x); rw [add_comm] at hexp
    calc (1 + Real.sqrt x) ^ 2
        ≤ (Real.exp (Real.sqrt x)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp 2
      _ = Real.exp ((2 : ℕ) * Real.sqrt x) := (Real.exp_nat_mul (Real.sqrt x) 2).symm
      _ = Real.exp (2 * Real.sqrt x) := by norm_num
  have h3 := Real.log_le_log (by linarith) (h1.trans h2)
  rwa [Real.log_exp] at h3

/-- **Theorem 3** (`\label{thm:block}`, `v2/lower_bound.tex` lines 82–85 and 98–106):
Any family of $m$-block $\{\pm 1\}$-protocols with block parameters $(k_0, n_0, \ell_0)$ and
$2\ell_0 \le n_0$ occurring for arbitrarily large $m$ must satisfy
$k_0 \le 2\ell_0 + \log_2 \binom{n_0}{\ell_0} - \log_2 \binom{2\ell_0}{\ell_0}$. -/
theorem block_lower_bound {k₀ n₀ ℓ₀ : ℕ}
    (hP : ∀ M : ℕ, ∃ m ≥ M, Nonempty (BlockProtocol k₀ n₀ ℓ₀ m)) (hℓ : 2 * ℓ₀ ≤ n₀) :
    (k₀ : ℝ) ≤
      2 * (ℓ₀ : ℝ) + Real.logb 2 (n₀.choose ℓ₀ : ℝ) -
        Real.logb 2 ((2 * ℓ₀).choose ℓ₀ : ℝ) := by
  let C : ℝ := Real.log ((2 * ℓ₀).choose ℓ₀ : ℝ)
  let R : ℝ :=
    2 * (ℓ₀ : ℝ) + Real.logb 2 (n₀.choose ℓ₀ : ℝ) - Real.logb 2 ((2 * ℓ₀).choose ℓ₀ : ℝ)
  have hch1_pos : (0 : ℝ) < (n₀.choose ℓ₀ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : ℓ₀ ≤ n₀)
  have hch2_pos : (0 : ℝ) < ((2 * ℓ₀).choose ℓ₀ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : ℓ₀ ≤ 2 * ℓ₀)
  have hch2_ge_one : (1 : ℝ) ≤ ((2 * ℓ₀).choose ℓ₀ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (by omega : ℓ₀ ≤ 2 * ℓ₀))
  have hC_nonneg : 0 ≤ C := Real.log_nonneg hch2_ge_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_ineq : ∀ m : ℕ, BlockProtocol k₀ n₀ ℓ₀ m →
      (m : ℝ) * (((k₀ : ℝ) - R) * Real.log 2) ≤ 2 * Real.sqrt ((m : ℝ) * C) := fun m Pm ↦ by
    have hbound := two_pow_le_block_covering_bound Pm hℓ
    have hmC_pos : 0 < 1 + (m : ℝ) * C := by positivity
    have hrat_pos : 0 < ((n₀.choose ℓ₀ : ℝ) ^ m) / (((2 * ℓ₀).choose ℓ₀ : ℝ) ^ m) :=
      div_pos (pow_pos hch1_pos m) (pow_pos hch2_pos m)
    have hlog := Real.log_le_log (by positivity) hbound
    rw [Real.log_pow, Real.log_mul (mul_pos hmC_pos hrat_pos).ne' (by positivity),
      Real.log_mul hmC_pos.ne' hrat_pos.ne',
      Real.log_div (pow_pos hch1_pos m).ne' (pow_pos hch2_pos m).ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hrew : (m : ℝ) * (((k₀ : ℝ) - R) * Real.log 2) ≤ Real.log (1 + (m : ℝ) * C) := by
      dsimp [R, Real.logb]; push_cast at hlog
      have h2ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      have hEq :
          (m : ℝ) * (((k₀ : ℝ) - (2 * (ℓ₀ : ℝ) +
            Real.log (n₀.choose ℓ₀ : ℝ) / Real.log 2 -
            Real.log ((2 * ℓ₀).choose ℓ₀ : ℝ) / Real.log 2)) * Real.log 2) =
          ((m : ℝ) * (k₀ : ℝ)) * Real.log 2 -
            ((m : ℝ) * Real.log (n₀.choose ℓ₀ : ℝ) -
              (m : ℝ) * Real.log ((2 * ℓ₀).choose ℓ₀ : ℝ) +
              (2 * ((m : ℝ) * (ℓ₀ : ℝ))) * Real.log 2) := by field_simp [h2ne]; ring
      linarith
    exact hrew.trans (log_one_add_le_two_mul_sqrt (mul_nonneg (Nat.cast_nonneg m) hC_nonneg))
  by_contra hgt; push Not at hgt
  let δ : ℝ := ((k₀ : ℝ) - R) * Real.log 2
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hgt) hlog2_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (4 * C / δ ^ 2))
  obtain ⟨m, hmM, ⟨Pm⟩⟩ := hP M
  have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (1 : ℝ) < (m : ℝ) := (le_max_left 1 _).trans_lt (hM.trans_le hMm)
    linarith
  have hsq : ((m : ℝ) * δ) ^ 2 ≤ (2 * Real.sqrt ((m : ℝ) * C)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hm_ineq m Pm) 2
  have hsq_rhs : (2 * Real.sqrt ((m : ℝ) * C)) ^ 2 = 4 * ((m : ℝ) * C) := by
    calc (2 * Real.sqrt ((m : ℝ) * C)) ^ 2
        = 4 * (Real.sqrt ((m : ℝ) * C)) ^ 2 := by ring
      _ = 4 * ((m : ℝ) * C) := by rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) hC_nonneg)]
  rw [hsq_rhs] at hsq
  have hm_le : (m : ℝ) ≤ 4 * C / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
    exact le_of_mul_le_mul_left (by linarith) hm_pos
  have hm_gt : 4 * C / δ ^ 2 < (m : ℝ) := ((le_max_right 1 _).trans_lt hM).trans_le hMm
  linarith

/-- **Theorem 3 for single-block protocols** (`\label{thm:block}`, `v2/lower_bound.tex` lines
82–85): any single-block $\{\pm 1\}$-protocol `P₀ : PmOneProtocol k₀ n₀ ℓ₀` with $2\ell_0 \le n_0$
satisfies $k_0 \le 2\ell_0 + \log_2 \binom{n_0}{\ell_0} - \log_2 \binom{2\ell_0}{\ell_0}$. -/
theorem le_two_mul_add_logb_choose_sub_logb_choose {k₀ n₀ ℓ₀ : ℕ}
    (P₀ : PmOneProtocol k₀ n₀ ℓ₀) (hℓ : 2 * ℓ₀ ≤ n₀) :
    (k₀ : ℝ) ≤
      2 * (ℓ₀ : ℝ) + Real.logb 2 (n₀.choose ℓ₀ : ℝ) -
        Real.logb 2 ((2 * ℓ₀).choose ℓ₀ : ℝ) :=
  block_lower_bound (fun M ↦ ⟨M, le_rfl, ⟨P₀.toBlockProtocol M⟩⟩) hℓ

/-! ### 4. Optimality of non-systematic full-cube protocols and Eq. (4) -/

/-- The non-systematic full-cube construction (`nonSystematicFullProtocol k₀ hk₀`, parameters
$(k_0, 2^{k_0 - 1}, 1)$) achieves Theorem 3 with exact equality for every $k_0 \ge 2$
(`v2/lower_bound.tex` lines 78 and 127). -/
theorem two_mul_add_logb_choose_sub_logb_choose_nonSystematicFull {k₀ : ℕ} (hk₀ : 2 ≤ k₀) :
    2 * (1 : ℝ) + Real.logb 2 ((2 ^ (k₀ - 1)).choose 1 : ℝ) -
      Real.logb 2 ((2 * 1).choose 1 : ℝ) = (k₀ : ℝ) := by
  have hlogb2 : Real.logb 2 2 = 1 :=
    div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, hlogb2, Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one]
  ring

/-- For $\ell_0 = 1$, Theorem 3 implies that any family of $m$-block $\{\pm 1\}$-protocols with
block parameters $(k_0, n_0, 1)$ and $k_0 \ge 1$ occurring for arbitrarily large $m$ must satisfy
$2^{k_0 - 1} \le n_0$, proving that `nonSystematicFullProtocol` is optimal among $\ell_0 = 1$ block
constructions (`v2/lower_bound.tex` lines 78 and 127). -/
theorem two_pow_sub_one_le_of_blockProtocol_access_one {k₀ n₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hP : ∀ M : ℕ, ∃ m ≥ M, Nonempty (BlockProtocol k₀ n₀ 1 m)) :
    2 ^ (k₀ - 1) ≤ n₀ := by
  obtain ⟨m, hm, ⟨Pm⟩⟩ := hP 1
  have hlen : m * k₀ ≤ m * n₀ := PmOneProtocol.le_len Pm.toPmOneProtocol
  have hk₀n₀ : k₀ ≤ n₀ := Nat.le_of_mul_le_mul_left hlen hm
  rcases eq_or_lt_of_le hk₀ with rfl | hk2
  · simpa using hk₀n₀
  · have hn2 : 2 * 1 ≤ n₀ := by omega
    have hthm := block_lower_bound hP hn2
    have hlogb2 : Real.logb 2 2 = 1 :=
      div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [Nat.choose_one_right, Nat.choose_one_right, mul_one, Nat.cast_two, hlogb2] at hthm
    have hn_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
    have hle_log : ((k₀ - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n₀ : ℝ) := by
      rw [Nat.cast_one] at hthm
      rw [Nat.cast_sub hk₀, Nat.cast_one]
      linarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle_log
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hn_pos] at hrpow
    exact_mod_cast hrpow

/-- Single-block specialization of `two_pow_sub_one_le_of_blockProtocol_access_one`: any
`PmOneProtocol k₀ n₀ 1` with $k_0 \ge 1$ must satisfy $2^{k_0 - 1} \le n_0$. -/
theorem two_pow_sub_one_le_of_pmOneProtocol_access_one {k₀ n₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (P₀ : PmOneProtocol k₀ n₀ 1) : 2 ^ (k₀ - 1) ≤ n₀ :=
  two_pow_sub_one_le_of_blockProtocol_access_one hk₀
    (fun M ↦ ⟨M, le_rfl, ⟨P₀.toBlockProtocol M⟩⟩)

/-- The $5 \times 6$ block encoding matrix $\mathbf{M} \in \mathbb{R}^{5 \times 6}$ of Eq. (4)
(`\label{eq:new_construction}`, `v2/lower_bound.tex` lines 130–137). -/
def fiveBySixEncodingMatrix : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 + 1 then -3 else 1

theorem fiveBySixEncodingMatrix_def :
    fiveBySixEncodingMatrix = Matrix.of fun i j ↦ if j.1 = i.1 + 1 then -3 else 1 := by rfl

@[simp, grind =]
theorem fiveBySixEncodingMatrix_apply (i : Fin 5) (j : Fin 6) :
    fiveBySixEncodingMatrix i j = if j.1 = i.1 + 1 then -3 else 1 := by rfl

/-- Auxiliary decoding column for `fiveBySixEncodingMatrix` associated to a subset
$S \subseteq [5]$ of negative coordinates. -/
noncomputable def fiveBySixSubsetDecodeCol (S : Finset (Fin 5)) (j : Fin 6) : ℝ :=
  if j.1 = 0 then
    1 - (S.card : ℝ) / 2
  else
    if (⟨j.1 - 1, by omega⟩ : Fin 5) ∈ S then (1 / 2 : ℝ) else 0

private lemma fiveBySixEncodingMatrix_mulVec_subsetDecodeCol (S : Finset (Fin 5)) (i : Fin 5) :
    (fiveBySixEncodingMatrix *ᵥ fiveBySixSubsetDecodeCol S) i = if i ∈ S then -1 else 1 := by
  rw [mulVec, dotProduct, Fin.sum_univ_succ]
  have h0 : fiveBySixEncodingMatrix i 0 * fiveBySixSubsetDecodeCol S 0 =
      1 - (S.card : ℝ) / 2 := by simp [fiveBySixEncodingMatrix, fiveBySixSubsetDecodeCol]
  have hsucc : ∀ r : Fin 5,
      fiveBySixEncodingMatrix i r.succ * fiveBySixSubsetDecodeCol S r.succ =
        (if r ∈ S then (1 / 2 : ℝ) else 0) -
          if r = i ∧ r ∈ S then 2 else 0 := fun r ↦ by
    have hr_idx : (⟨r.1 + 1 - 1, by omega⟩ : Fin 5) = r := by ext; simp
    simp only [fiveBySixEncodingMatrix, fiveBySixSubsetDecodeCol, Matrix.of_apply, Fin.val_succ,
      Nat.add_right_cancel_iff, Nat.succ_ne_zero, ↓reduceIte, hr_idx]
    by_cases hri : r = i <;> by_cases hrS : r ∈ S
    · subst hri; simp [hrS]; ring
    · subst hri; simp [hrS]
    · have hne : r.1 ≠ i.1 := fun hval ↦ hri (Fin.ext hval); simp [hri, hne, hrS]
    · have hne : r.1 ≠ i.1 := fun hval ↦ hri (Fin.ext hval); simp [hri, hne, hrS]
  rw [h0, Finset.sum_congr rfl fun r _ ↦ hsucc r, Finset.sum_sub_distrib]
  have hsum1 : (∑ r : Fin 5, if r ∈ S then (1 / 2 : ℝ) else 0) = (S.card : ℝ) / 2 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]; ring
  have hsum2 : (∑ r : Fin 5, if r = i ∧ r ∈ S then (2 : ℝ) else 0) =
      if i ∈ S then 2 else 0 := by
    simp_rw [ite_and]; rw [Finset.sum_ite_eq' Finset.univ i]; simp
  rw [hsum1, hsum2]
  by_cases hi : i ∈ S <;> simp [hi]; ring

private lemma hammingNorm_fiveBySixSubsetDecodeCol_le {S : Finset (Fin 5)} (hS : S.card ≤ 2) :
    hammingNorm (fiveBySixSubsetDecodeCol S) ≤ 2 := by
  classical
  let mappedS : Finset (Fin 6) := S.map ⟨Fin.succ, Fin.succ_injective 5⟩
  by_cases hS2 : S.card = 2
  · have hsub :
        (Finset.univ.filter fun j : Fin 6 ↦ fiveBySixSubsetDecodeCol S j ≠ 0) ⊆ mappedS := by
      intro j hj
      have hj' : fiveBySixSubsetDecodeCol S j ≠ 0 := (Finset.mem_filter.mp hj).2
      dsimp [fiveBySixSubsetDecodeCol] at hj'
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, hS2, Nat.cast_ofNat] at hj'; norm_num at hj'
      · simp only [hj0, ↓reduceIte] at hj'
        have hmem : (⟨j.1 - 1, by omega⟩ : Fin 5) ∈ S := by by_contra hnot; simp [hnot] at hj'
        refine Finset.mem_map.mpr ⟨⟨j.1 - 1, by omega⟩, hmem, ?_⟩
        ext; simp; omega
    calc hammingNorm (fiveBySixSubsetDecodeCol S) ≤ mappedS.card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_map, hS2]
  · have hsub :
        (Finset.univ.filter fun j : Fin 6 ↦ fiveBySixSubsetDecodeCol S j ≠ 0) ⊆
          insert 0 mappedS := by
      intro j hj
      have hj' : fiveBySixSubsetDecodeCol S j ≠ 0 := (Finset.mem_filter.mp hj).2
      dsimp [fiveBySixSubsetDecodeCol] at hj'
      by_cases hj0 : j.1 = 0
      · have hjEq : j = 0 := Fin.ext hj0
        exact hjEq ▸ Finset.mem_insert_self 0 mappedS
      · simp only [hj0, ↓reduceIte] at hj'
        have hmem : (⟨j.1 - 1, by omega⟩ : Fin 5) ∈ S := by by_contra hnot; simp [hnot] at hj'
        refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.1 - 1, by omega⟩, hmem, ?_⟩)
        ext; simp; omega
    calc hammingNorm (fiveBySixSubsetDecodeCol S)
        ≤ (insert 0 mappedS).card := Finset.card_le_card hsub
      _ ≤ mappedS.card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 := by rw [Finset.card_map]; omega

/-- Decoding matrix $\mathbf{A} \in \mathbb{R}^{6 \times 2^5}$ for the $5 \times 6$ block
construction of Eq. (4) (`\label{eq:new_construction}`, `v2/lower_bound.tex` lines 130–139). -/
noncomputable def fiveBySixDecodingMatrix :
    Matrix (Fin 6) (Fin 5 → pmOneAlphabet) ℝ :=
  Matrix.of fun j w ↦
    let Sneg : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ (w i : ℝ) = -1
    let Spos : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ (w i : ℝ) = 1
    if Sneg.card ≤ 2 then
      fiveBySixSubsetDecodeCol Sneg j
    else
      -fiveBySixSubsetDecodeCol Spos j

/-- The $5 \times 6$ block construction of Eq. (4) (`\label{eq:new_construction}`,
`v2/lower_bound.tex` lines 129–139) is a $\{\pm 1\}$-protocol with parameters $(5, 6, 2)$. -/
noncomputable def fiveBySixBlockProtocol : PmOneProtocol 5 6 2 where
  encodingMatrix := fiveBySixEncodingMatrix
  decodingMatrix := fiveBySixDecodingMatrix
  mul_eq_targetMatrix := by
    ext i w
    let Sneg : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ (w r : ℝ) = -1
    let Spos : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ (w r : ℝ) = 1
    by_cases hneg : Sneg.card ≤ 2
    · have hcol :
          (fun j : Fin 6 ↦ fiveBySixDecodingMatrix j w) = fiveBySixSubsetDecodeCol Sneg := by
        ext j; dsimp [fiveBySixDecodingMatrix]; exact ite_eq_left_iff.mpr fun h ↦ (h hneg).elim
      have hmul := fiveBySixEncodingMatrix_mulVec_subsetDecodeCol Sneg i
      rw [← hcol, mulVec, dotProduct] at hmul
      rw [Matrix.mul_apply, hmul, targetMatrix_apply]
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with hw | hw <;> norm_num [hw]
    · have hcol :
          (fun j : Fin 6 ↦ fiveBySixDecodingMatrix j w) = -fiveBySixSubsetDecodeCol Spos := by
        ext j; dsimp [fiveBySixDecodingMatrix]; exact ite_eq_right_iff.mpr fun h ↦ (hneg h).elim
      have hmul :
          (fiveBySixEncodingMatrix *ᵥ (-fiveBySixSubsetDecodeCol Spos)) i =
            -(if i ∈ Spos then -1 else 1) := by
        rw [mulVec_neg, Pi.neg_apply, fiveBySixEncodingMatrix_mulVec_subsetDecodeCol]
      rw [← hcol, mulVec, dotProduct] at hmul
      rw [Matrix.mul_apply, hmul, targetMatrix_apply]
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with hw | hw <;> norm_num [hw]
  col_hammingNorm_le w := by
    classical
    let Sneg : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ (w r : ℝ) = -1
    let Spos : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ (w r : ℝ) = 1
    have hpart : Sneg.card + Spos.card = 5 := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 5))) (p := fun r : Fin 5 ↦ (w r : ℝ) = -1)
      have hEq : (Finset.univ.filter fun r : Fin 5 ↦ ¬((w r : ℝ) = -1)) = Spos := by
        ext r; simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases mem_pmOneAlphabet_iff (w r : ℝ) |>.mp (w r).2 with hw | hw <;> norm_num [hw]
      rw [hEq, Finset.card_univ, Fintype.card_fin] at h; exact h
    by_cases hneg : Sneg.card ≤ 2
    · have hcol :
          (fun j : Fin 6 ↦ fiveBySixDecodingMatrix j w) = fiveBySixSubsetDecodeCol Sneg := by
        ext j; dsimp [fiveBySixDecodingMatrix]; exact ite_eq_left_iff.mpr fun h ↦ (h hneg).elim
      rw [hcol]; exact hammingNorm_fiveBySixSubsetDecodeCol_le hneg
    · have hcol :
          (fun j : Fin 6 ↦ fiveBySixDecodingMatrix j w) = -fiveBySixSubsetDecodeCol Spos := by
        ext j; dsimp [fiveBySixDecodingMatrix]; exact ite_eq_right_iff.mpr fun h ↦ (hneg h).elim
      have hnorm_neg :
          hammingNorm (-fiveBySixSubsetDecodeCol Spos) =
            hammingNorm (fiveBySixSubsetDecodeCol Spos) := by
        simp only [hammingNorm, Pi.neg_apply, neg_ne_zero]
      rw [hcol, hnorm_neg]; exact hammingNorm_fiveBySixSubsetDecodeCol_le (by omega)

/-- By Theorem 3, for block size $k_0 = 5$ and query budget $\ell_0 = 2$, no single-block protocol
exists with $n_0 = 5$, showing that $n_0 = 6$ in `fiveBySixBlockProtocol` is the minimum block
length allowed by Theorem 3 for $(k_0, \ell_0) = (5, 2)$ (`v2/lower_bound.tex` lines 128–139). -/
theorem not_nonempty_pmOneProtocol_five_five_two :
    ¬Nonempty (PmOneProtocol 5 5 2) := by
  rintro ⟨P₀⟩
  have h := le_two_mul_add_logb_choose_sub_logb_choose P₀ (by decide)
  have h10 : (5 : ℕ).choose 2 = 10 := by decide
  have h6 : (2 * 2 : ℕ).choose 2 = 6 := by decide
  rw [h10, h6] at h; push_cast at h
  have hlt : Real.logb 2 10 - Real.logb 2 6 < 1 := by
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    calc Real.logb 2 (10 / 6)
        < Real.logb 2 2 := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  linarith

/-- The $5 \times 6$ block construction of Eq. (4) (`\label{eq:new_construction}`,
`v2/lower_bound.tex` line 139) achieves the $\{\pm 1\}$-feasible pair $(6 / 5, 2 / 5)$. -/
theorem isPmOneFeasiblePair_six_fifths_two_fifths :
    IsPmOneFeasiblePair (6 / 5, 2 / 5) := by
  rw [isPmOneFeasiblePair_def]
  have h := fiveBySixBlockProtocol.isFeasiblePair_of_protocol (by decide : 1 ≤ 5)
  simpa using h

/-- The $k_0 = 3$ non-systematic full-cube construction achieves the $\{\pm 1\}$-feasible pair
$(4 / 3, 1 / 3)$ (`v2/lower_bound.tex` line 139). -/
theorem isPmOneFeasiblePair_four_thirds_one_third :
    IsPmOneFeasiblePair (4 / 3, 1 / 3) := by
  have h := isPmOneFeasiblePair_nonSystematicFull (k₀ := 3) (by decide)
  have hEq :
      ((((2 ^ (3 - 1) : ℕ) : ℝ) / (3 : ℕ), 1 / ((3 : ℕ) : ℝ)) : ℝ × ℝ) = (4 / 3, 1 / 3) := by
    ext <;> norm_num
  rwa [hEq] at h

/-- As noted in `v2/lower_bound.tex` line 139, the feasible pair $(6 / 5, 2 / 5)$ of
`fiveBySixBlockProtocol` is the convex combination $\frac{2}{5}(1, 1/2) + \frac{3}{5}(4/3, 1/3)$
of `isPmOneFeasiblePair_one_half` and `isPmOneFeasiblePair_four_thirds_one_third`. -/
theorem fiveBySix_pair_eq_convex_comb :
    ((6 / 5 : ℝ), (2 / 5 : ℝ)) =
      (2 / 5 : ℝ) • ((1 : ℝ), (1 / 2 : ℝ)) + (3 / 5 : ℝ) • ((4 / 3 : ℝ), (1 / 3 : ℝ)) := by
  ext <;>
  · change (_ : ℝ) = _ * _ + _ * _
    norm_num

end Papers.arxiv_2508_00183
