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

public import Papers.arxiv_2305_01214.SymmetricPartialOrder

import Mathlib.Data.Multiset.Sort

/-!
# Rate-Compatible Sequences of Symmetric Polar Codes (Section IV & Theorem 3)

This module formalizes Section IV of Geiselhart, Clausius, and ten Brink (`arXiv:2305.01214v1`),
under standard Lean axioms:

* **Same-block bit-position sets $\mathcal{L}_{\mathbf{s},l}$ and $\mathbf{s}$-symmetric
  $\beta$-weights $\beta_{\mathbf{s},l}$** (`sameBlockPositions`, `symmBetaWeight`,
  `symmPolarizationWeight`).
* **Design requirements and uniqueness**:
  - Equation (3) (`eq:similarity`): orbit invariance
    $w_{\mathrm{p},\mathbf{s}}(f_\sigma(i)) = w_{\mathrm{p},\mathbf{s}}(i)$ for all
    $\sigma \in P_{\mathbf{s}}$.
  - Equation (4) (`eq:compatibility`): for any block profile $\mathbf{s}$, the orbit average of
    $w_{\mathrm{p}}$ over $P_{\mathbf{s}}$ equals $w_{\mathrm{p},\mathbf{s}}(i)$, so
    $\min_{i' \in \mathcal{D}_i} w_{\mathrm{p}}(i') \le w_{\mathrm{p},\mathbf{s}}(i) \le
    \max_{i' \in \mathcal{D}_i} w_{\mathrm{p}}(i')$.
  - Uniqueness (`unique_symmBetaWeight_of_eq_and_compat`): $\beta_{\mathbf{s},l}$ is the unique
    bit-position weight vector satisfying (3) and (4).
* **Lemma 1** (`lemma_one_symmBetaWeight_mono`, `lemma_one_symmBetaWeight_succ`): monotonicity
  $\beta_{\mathbf{s},l_1} \le \beta_{\mathbf{s},l_2}$ for $\beta \ge 1$ and $l_1 \le l_2$.
* **Lemma 2** (`lemma_two_symmPolarizationWeight_mono`): monotonicity of
  $w_{\mathrm{p},\mathbf{s}}$ along $\preccurlyeq$ (and $\preccurlyeq_{\mathbf{s}}$) for
  $\beta \ge 1$.
* **Algorithm 1** (`algSymmBetaSlice`, `kthLargestWeight`, `rateCompInfoSet`): explicit block-slice
  weight computation, $K$-th largest threshold selection, dimension lower bound
  $K \le |\mathcal{I}_K|$, and rate-compatible nesting
  $K_1 \le K_2 \implies \mathcal{I}_{K_1} \subseteq \mathcal{I}_{K_2} \implies
  \mathcal{C}(\mathcal{I}_{K_1}) \le \mathcal{C}(\mathcal{I}_{K_2})$.
* **Theorem 3** (`theorem_three_blta_le_permAut_alg`, `theorem_three_blta_le_affineAut_alg`):
  all codes constructed by Algorithm 1 for $\beta \ge 1$ satisfy
  $\mathrm{Aut}(\mathcal{C}) \supseteq \mathrm{BLTA}(\mathbf{s})$.

## Main declarations

* `Papers.arxiv_2305_01214.sameBlockPositions`, `Papers.arxiv_2305_01214.symmBetaWeight`,
  `Papers.arxiv_2305_01214.symmPolarizationWeight`
* `Papers.arxiv_2305_01214.symmPolarizationWeight_digitPerm`,
  `Papers.arxiv_2305_01214.symmPolarizationWeight_bounds`,
  `Papers.arxiv_2305_01214.unique_symmBetaWeight_of_eq_and_compat`
* `Papers.arxiv_2305_01214.lemma_one_symmBetaWeight_mono`,
  `Papers.arxiv_2305_01214.lemma_one_symmBetaWeight_succ` (**Lemma 1**)
* `Papers.arxiv_2305_01214.lemma_two_symmPolarizationWeight_mono` (**Lemma 2**)
* `Papers.arxiv_2305_01214.algSymmBetaSlice`,
  `Papers.arxiv_2305_01214.algSymmBetaSlice_eq_symmBetaWeight`,
  `Papers.arxiv_2305_01214.kthLargestWeight`, `Papers.arxiv_2305_01214.rateCompInfoSet`,
  `Papers.arxiv_2305_01214.card_le_rateCompInfoSet`,
  `Papers.arxiv_2305_01214.rateCompInfoSet_mono`,
  `Papers.arxiv_2305_01214.polarCode_rateCompInfoSet_mono` (**Algorithm 1**)
* `Papers.arxiv_2305_01214.theorem_three_blta_le_permAut_alg`,
  `Papers.arxiv_2305_01214.theorem_three_blta_le_affineAut_alg` (**Theorem 3**)

## Source correspondence

* Section IV (`main.tex:349-370`, `eq:similarity`, `eq:compatibility`): `sameBlockPositions`,
  `symmBetaWeight`, `symmPolarizationWeight`, `symmPolarizationWeight_digitPerm`,
  `symmPolarizationWeight_bounds`, `unique_symmBetaWeight_of_eq_and_compat`.
* Section IV, Lemma 1 (`main.tex:372-382`): `lemma_one_symmBetaWeight_mono`,
  `lemma_one_symmBetaWeight_succ`.
* Section IV, Lemma 2 (`main.tex:384-394`): `lemma_two_symmPolarizationWeight_mono`,
  `symmPolarizationWeight_mono_of_symmOrbitLE`.
* Section IV, Algorithm 1 (`main.tex:398-413`, `alg:rate_comp_construction`): `algSymmBetaSlice`,
  `algSymmBetaSlice_eq_symmBetaWeight`, `kthLargestWeight`, `rateCompInfoSet`,
  `card_le_rateCompInfoSet`, `rateCompInfoSet_mono`, `polarCode_rateCompInfoSet_mono`.
* Section IV, Theorem 3 (`main.tex:415-420`): `theorem_three_blta_le_permAut_alg`,
  `theorem_three_blta_le_affineAut_alg`.

## Formalization Notes

* Section IV, Algorithm 1 (`main.tex:406`): line 3 writes
  $\beta_{\mathbf{s},l:l+s_k} \gets \frac{1}{s_k} \sum_{i=l}^{l+s_k} \beta^i$, where the upper
  summation limit $l + s_k$ has $s_k + 1$ terms instead of the $s_k$ indices
  $\{l, \dots, l + s_k - 1\}$ in block $k$ (`main.tex:368`). `algSymmBetaSlice` uses the exclusive
  upper limit `Finset.Ico offset (offset + s[k])`, matching `symmBetaWeight`; the off-by-one
  counterexample to Lemma 1, Lemma 2, and Theorem 3 for the literal upper bound is proved in
  `ExamplesAndErrata.lean`.
* Section IV (`main.tex:396`): the prose remarks that indices with equal $w_{\mathrm{p},\mathbf{s}}$
  have equal Hamming weight so tie-inclusion never reduces minimum distance; while indices in the
  same orbit $\mathcal{D}_i$ have equal Hamming weight, distinct orbits can tie in
  $w_{\mathrm{p},\mathbf{s}}$ at irrational $\beta \in (1, 2]$ (e.g. $\beta = \sqrt{2}$), proved in
  `ExamplesAndErrata.lean`.
-/

public section

namespace Papers.arxiv_2305_01214

/-! ### Same-Block Positions $\mathcal{L}_{\mathbf{s},l}$ and Weights $\beta_{\mathbf{s},l}$ -/

/-- The set $\mathcal{L}_{\mathbf{s},l}$ of bit positions in `Fin n` belonging to the same block of
$\mathbf{s}$ as $l$. -/
def sameBlockPositions (n : ℕ) (s : List ℕ) (l : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun l' : Fin n ↦ blockIndexOfList s l' = blockIndexOfList s l

@[simp]
theorem mem_sameBlockPositions_iff (n : ℕ) (s : List ℕ) (l l' : Fin n) :
    l' ∈ sameBlockPositions n s l ↔ blockIndexOfList s l' = blockIndexOfList s l := by
  unfold sameBlockPositions
  simp

theorem self_mem_sameBlockPositions (n : ℕ) (s : List ℕ) (l : Fin n) :
    l ∈ sameBlockPositions n s l := by
  simp

theorem sameBlockPositions_nonempty (n : ℕ) (s : List ℕ) (l : Fin n) :
    (sameBlockPositions n s l).Nonempty :=
  ⟨l, self_mem_sameBlockPositions n s l⟩

theorem sameBlockPositions_eq_of_blockIndex_eq {n : ℕ} {s : List ℕ} {l₁ l₂ : Fin n}
    (h : blockIndexOfList s l₁ = blockIndexOfList s l₂) :
    sameBlockPositions n s l₁ = sameBlockPositions n s l₂ := by
  ext l'
  simp [h]

/-- The $\mathbf{s}$-symmetric bit-position weight
$\beta_{\mathbf{s},l} = |\mathcal{L}_{\mathbf{s},l}|^{-1} \sum_{l' \in \mathcal{L}_{\mathbf{s},l}}
\beta^{l'}$. -/
noncomputable def symmBetaWeight (n : ℕ) (s : List ℕ) (β : ℝ) (l : Fin n) : ℝ :=
  ((sameBlockPositions n s l).card : ℝ)⁻¹ *
    ∑ l' ∈ sameBlockPositions n s l, β ^ (l' : ℕ)

theorem symmBetaWeight_def (n : ℕ) (s : List ℕ) (β : ℝ) (l : Fin n) :
    symmBetaWeight n s β l =
      ((sameBlockPositions n s l).card : ℝ)⁻¹ *
        ∑ l' ∈ sameBlockPositions n s l, β ^ (l' : ℕ) := by
  unfold symmBetaWeight
  rfl

theorem symmBetaWeight_eq_of_blockIndex_eq {n : ℕ} {s : List ℕ} {β : ℝ} {l₁ l₂ : Fin n}
    (h : blockIndexOfList s l₁ = blockIndexOfList s l₂) :
    symmBetaWeight n s β l₁ = symmBetaWeight n s β l₂ := by
  unfold symmBetaWeight
  rw [sameBlockPositions_eq_of_blockIndex_eq h]

theorem symmBetaWeight_nonneg {n : ℕ} {s : List ℕ} {β : ℝ} (hβ : 0 ≤ β) (l : Fin n) :
    0 ≤ symmBetaWeight n s β l := by
  unfold symmBetaWeight
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun l' _ ↦ pow_nonneg hβ _

/-- The $\mathbf{s}$-symmetric polarization weight
$w_{\mathrm{p},\mathbf{s}}(i) = \sum_{l=0}^{n-1} \hat{i}_l \beta_{\mathbf{s},l}$. -/
noncomputable def symmPolarizationWeight (n : ℕ) (s : List ℕ) (β : ℝ) (i : Fin (2 ^ n)) : ℝ :=
  ∑ l : Fin n, ((binaryExpansion n i l).val : ℝ) * symmBetaWeight n s β l

theorem symmPolarizationWeight_def (n : ℕ) (s : List ℕ) (β : ℝ) (i : Fin (2 ^ n)) :
    symmPolarizationWeight n s β i =
      ∑ l : Fin n, ((binaryExpansion n i l).val : ℝ) * symmBetaWeight n s β l := by
  unfold symmPolarizationWeight
  rfl

/-! ### Equality (Eq. 3), Compatibility (Eq. 4), and Uniqueness -/

/-- **Equality requirement** (Eq. 3): channel indices in the same $P_{\mathbf{s}}$-orbit have the
same $\mathbf{s}$-symmetric polarization weight. -/
theorem symmPolarizationWeight_digitPerm {n : ℕ} {s : List ℕ} {β : ℝ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ blockPermSubgroup n s) (i : Fin (2 ^ n)) :
    symmPolarizationWeight n s β (digitPerm n σ i) = symmPolarizationWeight n s β i := by
  unfold symmPolarizationWeight
  have hblk := (mem_blockPermSubgroup_iff_blockIndex_eq σ).mp hσ
  calc (∑ l : Fin n, ((binaryExpansion n (digitPerm n σ i) l).val : ℝ) * symmBetaWeight n s β l)
      = ∑ l : Fin n,
          ((binaryExpansion n i (σ.symm l)).val : ℝ) * symmBetaWeight n s β (σ.symm l) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [binaryExpansion_digitPerm]
        congr 1
        exact symmBetaWeight_eq_of_blockIndex_eq (by simpa using hblk (σ.symm l))
    _ = ∑ l : Fin n, ((binaryExpansion n i l).val : ℝ) * symmBetaWeight n s β l :=
        Equiv.sum_comp σ.symm
          (fun l : Fin n ↦ ((binaryExpansion n i l).val : ℝ) * symmBetaWeight n s β l)

theorem symmPolarizationWeight_eq_of_mem_symmOrbit {n : ℕ} {s : List ℕ} {β : ℝ}
    {i j : Fin (2 ^ n)} (hj : j ∈ symmOrbit n s i) :
    symmPolarizationWeight n s β j = symmPolarizationWeight n s β i := by
  obtain ⟨σ, hσ, rfl⟩ := mem_symmOrbit_iff.mp hj
  exact symmPolarizationWeight_digitPerm hσ i

private theorem exists_perm_in_blockPermSubgroup_apply {n : ℕ} {s : List ℕ} {l l' : Fin n}
    (hl' : l' ∈ sameBlockPositions n s l) :
    ∃ τ : Equiv.Perm (Fin n), τ ∈ blockPermSubgroup n s ∧ τ.symm l = l' := by
  have hblk : blockIndexOfList s l' = blockIndexOfList s l :=
    (mem_sameBlockPositions_iff n s l l').mp hl'
  refine ⟨Equiv.swap l l', ?_, Equiv.swap_apply_left l l'⟩
  rw [mem_blockPermSubgroup_iff_blockIndex_eq]
  intro u
  by_cases hu1 : u = l
  · subst hu1; simp [hblk]
  · by_cases hu2 : u = l'
    · subst hu2; simp [hblk]
    · simp [Equiv.swap_apply_of_ne_of_ne hu1 hu2]

/-- The finite set of block permutations $P_{\mathbf{s}} \subseteq S_n$. -/
noncomputable def blockPermFinset (n : ℕ) (s : List ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ ∈ blockPermSubgroup n s

@[simp]
theorem mem_blockPermFinset_iff (n : ℕ) (s : List ℕ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ blockPermFinset n s ↔ σ ∈ blockPermSubgroup n s := by
  unfold blockPermFinset
  simp

/-- Averaging $\beta^{\sigma^{-1}(l)}$ over all $\sigma \in P_{\mathbf{s}}$ yields
$|P_{\mathbf{s}}| \cdot \beta_{\mathbf{s},l}$ because the evaluation fiber over each
$l' \in \mathcal{L}_{\mathbf{s},l}$ is a coset of the stabilizer of $l$ in $P_{\mathbf{s}}$. -/
private theorem sum_blockPermSubgroup_pow_eq {n : ℕ} {s : List ℕ} (β : ℝ) (l : Fin n) :
    (∑ σ ∈ blockPermFinset n s, β ^ ((σ.symm l : Fin n) : ℕ)) =
      ((blockPermFinset n s).card : ℝ) * symmBetaWeight n s β l := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) := blockPermFinset n s
  let L : Finset (Fin n) := sameBlockPositions n s l
  let fiber (l' : Fin n) : Finset (Equiv.Perm (Fin n)) := P.filter fun σ ↦ σ.symm l = l'
  have hmaps : ∀ σ ∈ P, σ.symm l ∈ L := by
    intro σ hσ
    have hblk := (mem_blockPermSubgroup_iff_blockIndex_eq σ).mp
      ((mem_blockPermFinset_iff n s σ).mp hσ)
    rw [mem_sameBlockPositions_iff]
    simpa using (hblk (σ.symm l)).symm
  have hpart_card : P.card = ∑ l' ∈ L, (fiber l').card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hpart_sum : (∑ σ ∈ P, β ^ ((σ.symm l : Fin n) : ℕ)) =
      ∑ l' ∈ L, ∑ σ ∈ fiber l', β ^ ((σ.symm l : Fin n) : ℕ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hfiber_card : ∀ l' ∈ L, (fiber l').card = (fiber l).card := by
    intro l' hl'
    obtain ⟨τ, hτ, hτl⟩ := exists_perm_in_blockPermSubgroup_apply hl'
    refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσP, hσl⟩
      have hσ_mem : σ ∈ blockPermSubgroup n s := (mem_blockPermFinset_iff n s σ).mp hσP
      refine Finset.mem_filter.mpr ⟨(mem_blockPermFinset_iff n s _).mpr
        ((blockPermSubgroup n s).mul_mem hσ_mem ((blockPermSubgroup n s).inv_mem hτ)), ?_⟩
      change (σ * τ⁻¹)⁻¹ l = l
      rw [mul_inv_rev, inv_inv]
      change τ (σ.symm l) = l
      rw [hσl, ← hτl, Equiv.apply_symm_apply]
    · intro σ₁ _ σ₂ _ heq
      exact mul_right_cancel heq
    · intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hρP, hρl⟩
      have hρ_mem : ρ ∈ blockPermSubgroup n s := (mem_blockPermFinset_iff n s ρ).mp hρP
      refine ⟨ρ * τ, Finset.mem_filter.mpr ⟨(mem_blockPermFinset_iff n s _).mpr
        ((blockPermSubgroup n s).mul_mem hρ_mem hτ), ?_⟩, by simp⟩
      change (ρ * τ)⁻¹ l = l'
      rw [mul_inv_rev]
      change τ.symm (ρ.symm l) = l'
      rw [hρl, hτl]
  have hcard_mul : P.card = L.card * (fiber l).card := by
    rw [hpart_card, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  have hL_ne : (L.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (sameBlockPositions_nonempty n s l))
  rw [hpart_sum]
  have hsum_simp : (∑ l' ∈ L, ∑ σ ∈ fiber l', β ^ ((σ.symm l : Fin n) : ℕ)) =
      ((fiber l).card : ℝ) * ∑ l' ∈ L, β ^ (l' : ℕ) := by
    calc (∑ l' ∈ L, ∑ σ ∈ fiber l', β ^ ((σ.symm l : Fin n) : ℕ))
        = ∑ l' ∈ L, ((fiber l).card : ℝ) * β ^ (l' : ℕ) := by
          refine Finset.sum_congr rfl fun l' hl' ↦ ?_
          have hconst : ∀ σ ∈ fiber l', β ^ ((σ.symm l : Fin n) : ℕ) = β ^ (l' : ℕ) := by
            intro σ hσ
            rw [(Finset.mem_filter.mp hσ).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card l' hl']
      _ = ((fiber l).card : ℝ) * ∑ l' ∈ L, β ^ (l' : ℕ) := (Finset.mul_sum _ _ _).symm
  rw [hsum_simp, symmBetaWeight_def]
  change ((fiber l).card : ℝ) * ∑ l' ∈ L, β ^ (l' : ℕ) =
    (P.card : ℝ) * ((L.card : ℝ)⁻¹ * ∑ l' ∈ L, β ^ (l' : ℕ))
  rw [hcard_mul, Nat.cast_mul]
  calc ((fiber l).card : ℝ) * ∑ l' ∈ L, β ^ (l' : ℕ)
      = ((L.card : ℝ) * (L.card : ℝ)⁻¹) *
          (((fiber l).card : ℝ) * ∑ l' ∈ L, β ^ (l' : ℕ)) := by
        rw [mul_inv_cancel₀ hL_ne, one_mul]
    _ = ((L.card : ℝ) * ((fiber l).card : ℝ)) *
          ((L.card : ℝ)⁻¹ * ∑ l' ∈ L, β ^ (l' : ℕ)) := by ring

/-- Group-averaging identity: the average of $w_{\mathrm{p}}(f_\sigma(i))$ over
$\sigma \in P_{\mathbf{s}}$ equals $w_{\mathrm{p},\mathbf{s}}(i)$. -/
theorem sum_blockPermSubgroup_polarizationWeight (n : ℕ) (s : List ℕ) (β : ℝ)
    (i : Fin (2 ^ n)) :
    (∑ σ ∈ blockPermFinset n s, polarizationWeight n β (digitPerm n σ i)) =
      ((blockPermFinset n s).card : ℝ) * symmPolarizationWeight n s β i := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) := blockPermFinset n s
  have hrew : ∀ σ ∈ P, polarizationWeight n β (digitPerm n σ i) =
      ∑ u : Fin n, ((binaryExpansion n i u).val : ℝ) * β ^ ((σ u : Fin n) : ℕ) := by
    intro σ _
    rw [polarizationWeight_def]
    refine (Equiv.sum_comp σ
      (fun l : Fin n ↦ ((binaryExpansion n (digitPerm n σ i) l).val : ℝ) * β ^ (l : ℕ))).symm.trans
      ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [binaryExpansion_digitPerm]
  calc (∑ σ ∈ P, polarizationWeight n β (digitPerm n σ i))
      = ∑ σ ∈ P, ∑ u : Fin n, ((binaryExpansion n i u).val : ℝ) * β ^ ((σ u : Fin n) : ℕ) :=
        Finset.sum_congr rfl hrew
    _ = ∑ u : Fin n, ((binaryExpansion n i u).val : ℝ) *
          ∑ σ ∈ P, β ^ ((σ u : Fin n) : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ u : Fin n, ((binaryExpansion n i u).val : ℝ) *
          ((P.card : ℝ) * symmBetaWeight n s β u) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        have hinv : (∑ σ ∈ P, β ^ ((σ u : Fin n) : ℕ)) =
            ∑ σ ∈ P, β ^ ((σ.symm u : Fin n) : ℕ) := by
          refine Finset.sum_bij (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_ ?_
          · intro σ hσ
            exact (mem_blockPermFinset_iff n s _).mpr
              ((blockPermSubgroup n s).inv_mem ((mem_blockPermFinset_iff n s σ).mp hσ))
          · intro σ₁ _ σ₂ _ h; exact inv_injective h
          · intro σ hσ
            exact ⟨σ⁻¹, (mem_blockPermFinset_iff n s _).mpr
              ((blockPermSubgroup n s).inv_mem ((mem_blockPermFinset_iff n s σ).mp hσ)), inv_inv σ⟩
          · intro σ _
            rfl
        rw [hinv, sum_blockPermSubgroup_pow_eq β u]
    _ = (P.card : ℝ) * symmPolarizationWeight n s β i := by
        rw [symmPolarizationWeight_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring

/-- **Compatibility requirement** (Eq. 4): $w_{\mathrm{p},\mathbf{s}}(i)$ lies between the minimum
and maximum original polarization weights $w_{\mathrm{p}}(i')$ over $i' \in \mathcal{D}_i$. -/
theorem symmPolarizationWeight_bounds (n : ℕ) (s : List ℕ) (β : ℝ) (i : Fin (2 ^ n)) :
    (∃ iMin ∈ symmOrbit n s i,
      polarizationWeight n β iMin ≤ symmPolarizationWeight n s β i) ∧
    (∃ iMax ∈ symmOrbit n s i,
      symmPolarizationWeight n s β i ≤ polarizationWeight n β iMax) := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) := blockPermFinset n s
  have hP_ne : P.Nonempty :=
    ⟨1, (mem_blockPermFinset_iff n s 1).mpr (blockPermSubgroup n s).one_mem⟩
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hP_ne)
  let W : Finset ℝ := (symmOrbit n s i).image (polarizationWeight n β)
  have hW_ne : W.Nonempty :=
    ⟨polarizationWeight n β i, Finset.mem_image_of_mem _ (self_mem_symmOrbit n s i)⟩
  obtain ⟨iMin, hiMin_orb, hiMin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem W hW_ne)
  obtain ⟨iMax, hiMax_orb, hiMax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem W hW_ne)
  have havg := sum_blockPermSubgroup_polarizationWeight n s β i
  constructor
  · refine ⟨iMin, hiMin_orb, ?_⟩
    have hlow : (P.card : ℝ) * polarizationWeight n β iMin ≤
        ∑ σ ∈ P, polarizationWeight n β (digitPerm n σ i) := by
      have hle_each : ∀ σ ∈ P,
          polarizationWeight n β iMin ≤ polarizationWeight n β (digitPerm n σ i) := by
        intro σ hσ
        rw [hiMin_eq]
        refine Finset.min'_le W _ (Finset.mem_image_of_mem _ ?_)
        exact mem_symmOrbit_iff.mpr ⟨σ, (mem_blockPermFinset_iff n s σ).mp hσ, rfl⟩
      simpa [nsmul_eq_mul] using Finset.sum_le_sum hle_each
    rw [havg] at hlow
    exact le_of_mul_le_mul_left hlow hP_pos
  · refine ⟨iMax, hiMax_orb, ?_⟩
    have hhigh : (∑ σ ∈ P, polarizationWeight n β (digitPerm n σ i)) ≤
        (P.card : ℝ) * polarizationWeight n β iMax := by
      have hle_each : ∀ σ ∈ P,
          polarizationWeight n β (digitPerm n σ i) ≤ polarizationWeight n β iMax := by
        intro σ hσ
        rw [hiMax_eq]
        refine Finset.le_max' W _ (Finset.mem_image_of_mem _ ?_)
        exact mem_symmOrbit_iff.mpr ⟨σ, (mem_blockPermFinset_iff n s σ).mp hσ, rfl⟩
      simpa [nsmul_eq_mul] using Finset.sum_le_sum hle_each
    rw [havg] at hhigh
    exact le_of_mul_le_mul_left hhigh hP_pos

/-- **Uniqueness of $\beta_{\mathbf{s},l}$** (`main.tex:366-370`): any coordinate weight vector
$w : \mathrm{Fin}\, n \to \mathbb{R}$ whose additive channel weight
$W(i) = \sum_{l=0}^{n-1} \hat{i}_l w_l$ satisfies $P_{\mathbf{s}}$-invariance (Eq. 3) and orbit
compatibility (Eq. 4) is uniquely $w = \beta_{\mathbf{s},\cdot}$. -/
theorem unique_symmBetaWeight_of_eq_and_compat {n : ℕ} {s : List ℕ} {β : ℝ}
    (w : Fin n → ℝ)
    (heq : ∀ σ ∈ blockPermSubgroup n s, ∀ i : Fin (2 ^ n),
      (∑ l : Fin n, ((binaryExpansion n (digitPerm n σ i) l).val : ℝ) * w l) =
        ∑ l : Fin n, ((binaryExpansion n i l).val : ℝ) * w l)
    (hcompat : ∀ i : Fin (2 ^ n),
      (∀ i' ∈ symmOrbit n s i, polarizationWeight n β i' = polarizationWeight n β i) →
        (∑ l : Fin n, ((binaryExpansion n i l).val : ℝ) * w l) = polarizationWeight n β i) :
    ∀ l : Fin n, w l = symmBetaWeight n s β l := by
  classical
  intro l
  have hw_const : ∀ l' ∈ sameBlockPositions n s l, w l' = w l := by
    intro l' hl'
    by_cases hll' : l' = l
    · subst hll'; rfl
    · obtain ⟨τ, hτ, hτl⟩ := exists_perm_in_blockPermSubgroup_apply hl'
      let i₁ : Fin (2 ^ n) := (binaryExpansion n).symm fun u ↦ if u = l then 1 else 0
      have hτ_inv : τ⁻¹ ∈ blockPermSubgroup n s := (blockPermSubgroup n s).inv_mem hτ
      have hinv := heq τ⁻¹ hτ_inv i₁
      have hi₁_bit : ∀ u : Fin n, binaryExpansion n i₁ u = if u = l then 1 else 0 :=
        fun u ↦ congr_fun ((binaryExpansion n).apply_symm_apply _) u
      have hrhs : (∑ u : Fin n, ((binaryExpansion n i₁ u).val : ℝ) * w u) = w l := by
        have hterm : ∀ u ∈ (Finset.univ : Finset (Fin n)),
            ((binaryExpansion n i₁ u).val : ℝ) * w u = if u = l then w l else 0 := by
          intro u _
          by_cases hul : u = l
          · subst hul; simp [hi₁_bit, ZMod.val_one]
          · simp [hi₁_bit, hul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hlhs : (∑ u : Fin n,
          ((binaryExpansion n (digitPerm n τ⁻¹ i₁) u).val : ℝ) * w u) = w l' := by
        have hterm : ∀ u ∈ (Finset.univ : Finset (Fin n)),
            ((binaryExpansion n (digitPerm n τ⁻¹ i₁) u).val : ℝ) * w u =
              if u = l' then w l' else 0 := by
          intro u _
          have hsymm_inv : (τ⁻¹).symm u = τ u := rfl
          by_cases hul' : u = l'
          · subst hul'
            have hτu : τ u = l := by
              rw [← hτl, Equiv.apply_symm_apply]
            simp [binaryExpansion_digitPerm, hsymm_inv, hτu, hi₁_bit, ZMod.val_one]
          · have hτu : τ u ≠ l := fun h ↦ hul' (by rw [← hτl, ← h, Equiv.symm_apply_apply])
            simp [binaryExpansion_digitPerm, hsymm_inv, hτu, hul', hi₁_bit]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      linarith
  let iL : Fin (2 ^ n) := (binaryExpansion n).symm fun u ↦
    if u ∈ sameBlockPositions n s l then 1 else 0
  have hiL_bit : ∀ u : Fin n,
      binaryExpansion n iL u = if u ∈ sameBlockPositions n s l then 1 else 0 :=
    fun u ↦ congr_fun ((binaryExpansion n).apply_symm_apply _) u
  have horb_single : ∀ i' ∈ symmOrbit n s iL, i' = iL := by
    intro i' hi'
    obtain ⟨σ, hσ, rfl⟩ := mem_symmOrbit_iff.mp hi'
    have hblk := (mem_blockPermSubgroup_iff_blockIndex_eq σ).mp hσ
    apply (binaryExpansion n).injective
    funext u
    simp only [binaryExpansion_digitPerm, hiL_bit, mem_sameBlockPositions_iff]
    have hσ_u : blockIndexOfList s (σ.symm u) = blockIndexOfList s u := by
      simpa using (hblk (σ.symm u)).symm
    simp [hσ_u]
  have hcomp_iL := hcompat iL fun i' hi' ↦ by rw [horb_single i' hi']
  have hlhs : (∑ u : Fin n, ((binaryExpansion n iL u).val : ℝ) * w u) =
      ((sameBlockPositions n s l).card : ℝ) * w l := by
    calc (∑ u : Fin n, ((binaryExpansion n iL u).val : ℝ) * w u)
        = ∑ u ∈ sameBlockPositions n s l, w u := by
          rw [← Finset.sum_subset (Finset.subset_univ (sameBlockPositions n s l))]
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [hiL_bit, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
            simp [ZMod.val_one]
          · intro u _ hu
            rw [hiL_bit, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
            simp
      _ = ∑ _u ∈ sameBlockPositions n s l, w l := Finset.sum_congr rfl hw_const
      _ = ((sameBlockPositions n s l).card : ℝ) * w l := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hrhs : polarizationWeight n β iL = ∑ u ∈ sameBlockPositions n s l, β ^ (u : ℕ) := by
    rw [polarizationWeight_def,
      ← Finset.sum_subset (Finset.subset_univ (sameBlockPositions n s l))]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hiL_bit, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      simp [ZMod.val_one]
    · intro u _ hu
      rw [hiL_bit, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
      simp
  rw [hlhs, hrhs] at hcomp_iL
  have hcard_ne : ((sameBlockPositions n s l).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (sameBlockPositions_nonempty n s l))
  rw [symmBetaWeight_def, ← hcomp_iL, inv_mul_cancel_left₀ hcard_ne]

/-! ### Lemma 1 and Lemma 2 (`main.tex:372-394`) -/

/-- **Lemma 1** (`main.tex:372-382`, general monotone form): for all $\beta \ge 1$ and any list of
block sizes $\mathbf{s}$, $l_1 \le l_2$ implies $\beta_{\mathbf{s},l_1} \le \beta_{\mathbf{s},l_2}$.
-/
theorem lemma_one_symmBetaWeight_mono {n : ℕ} (s : List ℕ) {β : ℝ} (hβ : 1 ≤ β)
    {l₁ l₂ : Fin n} (hle : l₁ ≤ l₂) :
    symmBetaWeight n s β l₁ ≤ symmBetaWeight n s β l₂ := by
  by_cases hsame : blockIndexOfList s l₁ = blockIndexOfList s l₂
  · exact le_of_eq (symmBetaWeight_eq_of_blockIndex_eq hsame)
  · have hlt_blk : blockIndexOfList s l₁ < blockIndexOfList s l₂ := by
      have hmono := blockIndexOfList_mono s (Fin.le_iff_val_le_val.mp hle)
      omega
    let L₁ := sameBlockPositions n s l₁
    let L₂ := sameBlockPositions n s l₂
    have hL₁_ne : L₁.Nonempty := sameBlockPositions_nonempty n s l₁
    have hL₂_ne : L₂.Nonempty := sameBlockPositions_nonempty n s l₂
    let m₁ := L₁.max' hL₁_ne
    let m₂ := L₂.min' hL₂_ne
    have hm₁_lt_m₂ : m₁.val ≤ m₂.val := by
      by_contra hnotle
      have hmono := blockIndexOfList_mono s (Nat.le_of_lt (Nat.lt_of_not_ge hnotle))
      have hb₁ : blockIndexOfList s m₁ = blockIndexOfList s l₁ :=
        (mem_sameBlockPositions_iff n s l₁ m₁).mp (Finset.max'_mem L₁ hL₁_ne)
      have hb₂ : blockIndexOfList s m₂ = blockIndexOfList s l₂ :=
        (mem_sameBlockPositions_iff n s l₂ m₂).mp (Finset.min'_mem L₂ hL₂_ne)
      omega
    have hupper : symmBetaWeight n s β l₁ ≤ β ^ (m₁ : ℕ) := by
      rw [symmBetaWeight_def]
      have hcard_pos : (0 : ℝ) < (L₁.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hL₁_ne)
      have hsum_le : (∑ l' ∈ L₁, β ^ (l' : ℕ)) ≤ (L₁.card : ℝ) * β ^ (m₁ : ℕ) := by
        have hterm : ∀ l' ∈ L₁, β ^ (l' : ℕ) ≤ β ^ (m₁ : ℕ) := fun l' hl' ↦
          pow_le_pow_right₀ hβ (Fin.le_iff_val_le_val.mp (Finset.le_max' L₁ l' hl'))
        simpa [nsmul_eq_mul] using Finset.sum_le_sum hterm
      calc (L₁.card : ℝ)⁻¹ * ∑ l' ∈ L₁, β ^ (l' : ℕ)
          ≤ (L₁.card : ℝ)⁻¹ * ((L₁.card : ℝ) * β ^ (m₁ : ℕ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
        _ = β ^ (m₁ : ℕ) := inv_mul_cancel_left₀ hcard_pos.ne' _
    have hlower : β ^ (m₂ : ℕ) ≤ symmBetaWeight n s β l₂ := by
      rw [symmBetaWeight_def]
      have hcard_pos : (0 : ℝ) < (L₂.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hL₂_ne)
      have hsum_ge : (L₂.card : ℝ) * β ^ (m₂ : ℕ) ≤ ∑ l' ∈ L₂, β ^ (l' : ℕ) := by
        have hterm : ∀ l' ∈ L₂, β ^ (m₂ : ℕ) ≤ β ^ (l' : ℕ) := fun l' hl' ↦
          pow_le_pow_right₀ hβ (Fin.le_iff_val_le_val.mp (Finset.min'_le L₂ l' hl'))
        simpa [nsmul_eq_mul] using Finset.sum_le_sum hterm
      calc β ^ (m₂ : ℕ)
          = (L₂.card : ℝ)⁻¹ * ((L₂.card : ℝ) * β ^ (m₂ : ℕ)) :=
            (inv_mul_cancel_left₀ hcard_pos.ne' _).symm
        _ ≤ (L₂.card : ℝ)⁻¹ * ∑ l' ∈ L₂, β ^ (l' : ℕ) :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
    exact hupper.trans ((pow_le_pow_right₀ hβ hm₁_lt_m₂).trans hlower)

/-- **Lemma 1** (`main.tex:372`, adjacent-index statement): for all $\beta \ge 1$, $\mathbf{s}$,
and $l + 1 < n$, $\beta_{\mathbf{s},l} \le \beta_{\mathbf{s},l+1}$. -/
theorem lemma_one_symmBetaWeight_succ {n : ℕ} (s : List ℕ) {β : ℝ} (hβ : 1 ≤ β)
    (l : ℕ) (hl : l + 1 < n) :
    symmBetaWeight n s β ⟨l, by omega⟩ ≤ symmBetaWeight n s β ⟨l + 1, hl⟩ :=
  lemma_one_symmBetaWeight_mono s hβ (Fin.le_iff_val_le_val.mpr (Nat.le_succ l))

/-- **Lemma 2** (`main.tex:384-394`): for $\beta \ge 1$ and $i \preccurlyeq j$,
$w_{\mathrm{p},\mathbf{s}}(i) \le w_{\mathrm{p},\mathbf{s}}(j)$. -/
theorem lemma_two_symmPolarizationWeight_mono {n : ℕ} (s : List ℕ) {β : ℝ} (hβ : 1 ≤ β)
    {i j : Fin (2 ^ n)} (hle : polarLE n i j) :
    symmPolarizationWeight n s β i ≤ symmPolarizationWeight n s β j := by
  have hβ0 : 0 ≤ β := by linarith
  rw [polarLE_iff] at hle
  induction hle with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rw [polarStep_iff, isLeftSwap_iff, isBinaryDomination_iff] at hbc
    rcases hbc with ⟨l, hl, hb0, hb1, hc0, hc1, hrest⟩ | hdom
    · let l₀ : Fin n := ⟨l, by omega⟩
      let l₁ : Fin n := ⟨l + 1, hl⟩
      have hl01 : l₀ ≠ l₁ := fun h ↦ by have := congrArg Fin.val h; simp [l₀, l₁] at this
      have hsplit : ∀ k : Fin (2 ^ n), symmPolarizationWeight n s β k =
          ((binaryExpansion n k l₀).val : ℝ) * symmBetaWeight n s β l₀ +
          ((binaryExpansion n k l₁).val : ℝ) * symmBetaWeight n s β l₁ +
          ∑ x ∈ (Finset.univ.erase l₀).erase l₁,
            ((binaryExpansion n k x).val : ℝ) * symmBetaWeight n s β x := by
        intro k
        rw [symmPolarizationWeight_def,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hl01.symm, Finset.mem_univ l₁⟩)]
        ring
      rw [hsplit b, hsplit c, hb0, hb1, hc0, hc1]
      have hsum_eq : ∑ x ∈ (Finset.univ.erase l₀).erase l₁,
          ((binaryExpansion n b x).val : ℝ) * symmBetaWeight n s β x =
        ∑ x ∈ (Finset.univ.erase l₀).erase l₁,
          ((binaryExpansion n c x).val : ℝ) * symmBetaWeight n s β x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hx0 : x.val ≠ l := fun h ↦ hx.2.1 (Fin.ext h)
        have hx1 : x.val ≠ l + 1 := fun h ↦ hx.1 (Fin.ext h)
        rw [hrest x hx0 hx1]
      rw [hsum_eq]
      simp only [ZMod.val_one, Nat.cast_one, one_mul, ZMod.val_zero, Nat.cast_zero, zero_mul,
        add_zero, zero_add, add_le_add_iff_right]
      exact lemma_one_symmBetaWeight_succ s hβ l hl
    · rw [symmPolarizationWeight_def, symmPolarizationWeight_def]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdom l)) (symmBetaWeight_nonneg hβ0 l)

/-- Monotonicity of $w_{\mathrm{p},\mathbf{s}}$ along the symmetric partial order
$\preccurlyeq_{\mathbf{s}}$ for $\beta \ge 1$. -/
theorem symmPolarizationWeight_mono_of_symmOrbitLE {n : ℕ} (s : List ℕ) {β : ℝ} (hβ : 1 ≤ β)
    {i j : Fin (2 ^ n)} (hle : symmOrbitLE n s i j) :
    symmPolarizationWeight n s β i ≤ symmPolarizationWeight n s β j := by
  rw [symmOrbitLE_iff] at hle
  obtain ⟨i', hi', j', hj', hij'⟩ := hle
  rw [← symmPolarizationWeight_eq_of_mem_symmOrbit hi',
    ← symmPolarizationWeight_eq_of_mem_symmOrbit hj']
  exact lemma_two_symmPolarizationWeight_mono s hβ hij'

/-! ### Algorithm 1 and Theorem 3 (`main.tex:398-420`) -/

/-- Block-slice formula from Algorithm 1 (lines 1–5, repaired upper bound `offset + s[k]`
exclusive): for block $k$ starting at `offset = (s.take k).sum`, the average over the $s_k$ bit
indices in `[offset, offset + s[k])` is $\frac{1}{s_k} \sum_{i=l}^{l+s_k-1} \beta^i$. -/
noncomputable def algSymmBetaSlice (s : List ℕ) (β : ℝ) (k : Fin s.length) : ℝ :=
  let offset := (s.take k.val).sum
  (s[k.val] : ℝ)⁻¹ * ∑ i ∈ Finset.Ico offset (offset + s[k.val]), β ^ i

private theorem blockIndexOfList_eq_iff_mem_Ico {n : ℕ} {s : List ℕ} (hs : IsBlockProfile n s)
    (k : Fin s.length) (l : Fin n) :
    blockIndexOfList s l = k.val ↔
      l.val ∈ Finset.Ico (s.take k.val).sum ((s.take k.val).sum + s[k.val]) := by
  rw [isBlockProfile_iff] at hs
  induction s generalizing n with
  | nil => exact k.elim0
  | cons b bs ih =>
    obtain ⟨hpos, hsum⟩ := hs
    have hb_pos : 0 < b := hpos b List.mem_cons_self
    rcases k with ⟨_ | k', hk'⟩
    · simp only [blockIndexOfList_cons, List.take_zero, List.sum_nil, zero_add,
        List.getElem_cons_zero, Finset.mem_Ico, Nat.zero_le, true_and]
      split_ifs with hlt <;> simp [hlt]
    · simp only [blockIndexOfList_cons, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ, Finset.mem_Ico]
      simp only [List.sum_cons] at hsum
      have hs' : (∀ x ∈ bs, 0 < x) ∧ bs.sum = bs.sum :=
        ⟨fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx), rfl⟩
      split_ifs with hlt
      · constructor
        · intro h; exact False.elim h
        · rintro ⟨hge, _⟩; omega
      · have hge : b ≤ l.val := Nat.le_of_not_lt hlt
        let l' : Fin bs.sum := ⟨l.val - b, by omega⟩
        have hih := ih hs' ⟨k', Nat.lt_of_succ_lt_succ hk'⟩ l'
        simp only [Finset.mem_Ico, l'] at hih
        constructor
        · intro h
          have hk_eq : blockIndexOfList bs (l.val - b) = k' := Nat.succ.inj h
          have hmem := hih.mp hk_eq
          omega
        · rintro ⟨hlo, hhi⟩
          have hk_eq : blockIndexOfList bs (l.val - b) = k' := hih.mpr ⟨by omega, by omega⟩
          omega

/-- Under a valid block profile $\mathbf{s}$, Algorithm 1's block-slice loop computes the exact
weights $\beta_{\mathbf{s},l}$. -/
theorem algSymmBetaSlice_eq_symmBetaWeight {n : ℕ} {s : List ℕ} (hs : IsBlockProfile n s)
    (β : ℝ) (l : Fin n) :
    algSymmBetaSlice s β ⟨blockIndexOfList s l, blockIndexOfList_lt_length hs l.2⟩ =
      symmBetaWeight n s β l := by
  let k : Fin s.length := ⟨blockIndexOfList s l, blockIndexOfList_lt_length hs l.2⟩
  let offset := (s.take k.val).sum
  have hsum_s : s.sum = n := ((isBlockProfile_iff n s).mp hs).2
  have hbound : offset + s[k.val] ≤ n := by
    have htake : (s.take (k.val + 1)).sum ≤ s.sum := by
      have hsplit := congrArg List.sum (List.take_append_drop (k.val + 1) s)
      rw [List.sum_append] at hsplit
      omega
    rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some, List.sum_append,
      List.sum_singleton] at htake
    exact htake.trans_eq hsum_s
  have hbij_set : (sameBlockPositions n s l).image Fin.val =
      Finset.Ico offset (offset + s[k.val]) := by
    ext m
    simp only [Finset.mem_image, mem_sameBlockPositions_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (blockIndexOfList_eq_iff_mem_Ico hs k u).mp hu
    · intro hm
      have hm_lt : m < n := (Finset.mem_Ico.mp hm).2.trans_le hbound
      refine ⟨⟨m, hm_lt⟩, ?_, rfl⟩
      exact (blockIndexOfList_eq_iff_mem_Ico hs k ⟨m, hm_lt⟩).mpr hm
  have hcard : (sameBlockPositions n s l).card = s[k.val] := by
    have h1 := congrArg Finset.card hbij_set
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1
    omega
  have hsum : (∑ u ∈ sameBlockPositions n s l, β ^ (u : ℕ)) =
      ∑ m ∈ Finset.Ico offset (offset + s[k.val]), β ^ m := by
    rw [← hbij_set, Finset.sum_image fun x _ y _ hxy ↦ Fin.ext hxy]
  unfold algSymmBetaSlice symmBetaWeight
  simp only [offset, k, hcard, hsum]

/-- The ascending sorted list of all $2^n$ channel weights $w_{\mathrm{p},\mathbf{s}}(i)$. -/
noncomputable def sortedSymmWeights (n : ℕ) (s : List ℕ) (β : ℝ) : List ℝ := by
  classical
  exact ((Finset.univ : Finset (Fin (2 ^ n))).val.map (symmPolarizationWeight n s β)).sort (· ≤ ·)

theorem length_sortedSymmWeights (n : ℕ) (s : List ℕ) (β : ℝ) :
    (sortedSymmWeights n s β).length = 2 ^ n := by
  unfold sortedSymmWeights
  simp

theorem coe_sortedSymmWeights (n : ℕ) (s : List ℕ) (β : ℝ) :
    ((sortedSymmWeights n s β : List ℝ) : Multiset ℝ) =
      (Finset.univ : Finset (Fin (2 ^ n))).val.map (symmPolarizationWeight n s β) := by
  unfold sortedSymmWeights
  exact Multiset.sort_eq _ _

theorem pairwise_sortedSymmWeights (n : ℕ) (s : List ℕ) (β : ℝ) :
    (sortedSymmWeights n s β).Pairwise (· ≤ ·) := by
  unfold sortedSymmWeights
  exact Multiset.pairwise_sort _ _

/-- The $K$-th largest value $t$ of
$\mathbf{w} = [w_{\mathrm{p},\mathbf{s}}(i)]_{i \in \mathbb{Z}_N}$ for $1 \le K \le 2^n$
(Algorithm 1, line 7), namely element `2 ^ n - K` of the ascending sorted weight multiset. -/
noncomputable def kthLargestWeight (n : ℕ) (s : List ℕ) (β : ℝ) (K : ℕ)
    (hKpos : 1 ≤ K) (_hKle : K ≤ 2 ^ n) : ℝ :=
  (sortedSymmWeights n s β)[2 ^ n - K]'(by
    rw [length_sortedSymmWeights]
    exact Nat.sub_lt (Nat.two_pow_pos n) (by omega))

theorem kthLargestWeight_def (n : ℕ) (s : List ℕ) (β : ℝ) (K : ℕ)
    (hKpos : 1 ≤ K) (hKle : K ≤ 2 ^ n) :
    kthLargestWeight n s β K hKpos hKle =
      (sortedSymmWeights n s β)[2 ^ n - K]'(by
        rw [length_sortedSymmWeights]
        exact Nat.sub_lt (Nat.two_pow_pos n) (by omega)) := by
  unfold kthLargestWeight
  rfl

/-- **Algorithm 1** (`main.tex:398-413`, `alg:rate_comp_construction`): the constructed information
set $\mathcal{I}_K$ for target dimension $K$. For $K = 0$ it is $\varnothing$; for $K > 2^n$ it is
$\mathbb{Z}_{2^n}$; and for $1 \le K \le 2^n$ it is
$\{i \in \mathbb{Z}_{2^n} \mid w_{\mathrm{p},\mathbf{s}}(i) \ge t\}$ where $t$ is the $K$-th
largest value of $w_{\mathrm{p},\mathbf{s}}$. -/
noncomputable def rateCompInfoSet (n : ℕ) (s : List ℕ) (β : ℝ) (K : ℕ) : Finset (Fin (2 ^ n)) := by
  classical
  exact if h0 : K = 0 then ∅
    else if hle : K ≤ 2 ^ n then
      let t := kthLargestWeight n s β K (Nat.pos_of_ne_zero h0) hle
      Finset.univ.filter fun i : Fin (2 ^ n) ↦ t ≤ symmPolarizationWeight n s β i
    else Finset.univ

theorem rateCompInfoSet_zero (n : ℕ) (s : List ℕ) (β : ℝ) :
    rateCompInfoSet n s β 0 = ∅ := by
  unfold rateCompInfoSet
  simp

theorem rateCompInfoSet_eq_filter (n : ℕ) (s : List ℕ) (β : ℝ) {K : ℕ}
    (hKpos : 1 ≤ K) (hKle : K ≤ 2 ^ n) :
    rateCompInfoSet n s β K =
      Finset.univ.filter fun i : Fin (2 ^ n) ↦
        kthLargestWeight n s β K hKpos hKle ≤ symmPolarizationWeight n s β i := by
  unfold rateCompInfoSet
  have h0 : K ≠ 0 := by omega
  simp [h0, hKle]

private theorem sortedSymmWeights_mono (n : ℕ) (s : List ℕ) (β : ℝ) :
    ∀ ⦃a b : ℕ⦄ (ha : a < (sortedSymmWeights n s β).length)
      (hb : b < (sortedSymmWeights n s β).length),
      a ≤ b → (sortedSymmWeights n s β)[a] ≤ (sortedSymmWeights n s β)[b] := by
  have hpw : (sortedSymmWeights n s β).Pairwise (· ≤ ·) := by
    unfold sortedSymmWeights
    exact Multiset.pairwise_sort _ _
  intro a b ha hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw a b ha hb hlt

/-- Including all indices tied at the $K$-th largest weight guarantees
$|\mathcal{I}_K| \ge K$ (`main.tex:396`: *"potentially increasing the code dimension"*). -/
theorem card_le_rateCompInfoSet (n : ℕ) (s : List ℕ) (β : ℝ) {K : ℕ} (hKle : K ≤ 2 ^ n) :
    K ≤ (rateCompInfoSet n s β K).card := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp [rateCompInfoSet_zero]
  · rw [rateCompInfoSet_eq_filter n s β hKpos hKle]
    set t := kthLargestWeight n s β K hKpos hKle
    let L := sortedSymmWeights n s β
    have hlen : L.length = 2 ^ n := length_sortedSymmWeights n s β
    have hm_card : (((Finset.univ : Finset (Fin (2 ^ n))).filter
        fun i ↦ t ≤ symmPolarizationWeight n s β i).card) =
        (L.countP fun x ↦ decide (t ≤ x)) := by
      have hms : (L : Multiset ℝ) =
          (Finset.univ : Finset (Fin (2 ^ n))).val.map (symmPolarizationWeight n s β) := by
        unfold L sortedSymmWeights
        exact Multiset.sort_eq _ _
      have hcnt := congrArg (Multiset.countP (fun x : ℝ ↦ t ≤ x)) hms
      rw [Multiset.coe_countP, Multiset.countP_map] at hcnt
      simpa [Finset.card_def, Finset.filter_val] using hcnt.symm
    rw [hm_card]
    have hdrop : K ≤ (L.drop (2 ^ n - K)).countP (fun x ↦ decide (t ≤ x)) := by
      have hlen_drop : (L.drop (2 ^ n - K)).length = K := by
        rw [List.length_drop, hlen]
        omega
      have hall : ∀ x ∈ L.drop (2 ^ n - K), decide (t ≤ x) = true := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [List.getElem_drop]
        simp only [decide_eq_true_eq]
        refine sortedSymmWeights_mono n s β
          (by rw [hlen]; exact Nat.sub_lt (Nat.two_pow_pos n) (by omega))
          (by rw [List.length_drop, hlen] at hj; rw [hlen]; omega)
          (Nat.le_add_right _ _)
      rw [List.countP_eq_length_filter, List.filter_eq_self.mpr hall, hlen_drop]
    have hsplit : L = L.take (2 ^ n - K) ++ L.drop (2 ^ n - K) :=
      (List.take_append_drop _ _).symm
    rw [hsplit, List.countP_append]
    omega

/-- **Rate-compatibility (information-set nesting)**: increasing the target dimension $K_1 \le K_2$
yields nested information sets $\mathcal{I}_{K_1} \subseteq \mathcal{I}_{K_2}$, so the resulting
polar codes form a nested subcode chain. -/
theorem rateCompInfoSet_mono (n : ℕ) (s : List ℕ) (β : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    rateCompInfoSet n s β K₁ ⊆ rateCompInfoSet n s β K₂ := by
  classical
  rcases Nat.eq_zero_or_pos K₁ with rfl | hK₁pos
  · simp [rateCompInfoSet_zero]
  · have hK₂pos : 1 ≤ K₂ := le_trans hK₁pos hK
    by_cases hK₂le : K₂ ≤ 2 ^ n
    · have hK₁le : K₁ ≤ 2 ^ n := le_trans hK hK₂le
      rw [rateCompInfoSet_eq_filter n s β hK₁pos hK₁le,
        rateCompInfoSet_eq_filter n s β hK₂pos hK₂le]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have ht : kthLargestWeight n s β K₂ hK₂pos hK₂le ≤
          kthLargestWeight n s β K₁ hK₁pos hK₁le := by
        unfold kthLargestWeight
        exact sortedSymmWeights_mono n s β _ _ (by omega)
      exact ht.trans hi
    · have htop : rateCompInfoSet n s β K₂ = Finset.univ := by
        unfold rateCompInfoSet
        have h0 : K₂ ≠ 0 := by omega
        simp [h0, hK₂le]
      rw [htop]
      exact Finset.subset_univ _

/-- **Rate-compatibility (subcode nesting)**: for $K_1 \le K_2$, the polar code constructed by
Algorithm 1 at parameter $K_1$ is a linear subcode of the polar code at parameter $K_2$. -/
theorem polarCode_rateCompInfoSet_mono (n : ℕ) (s : List ℕ) (β : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    polarCode n (rateCompInfoSet n s β K₁) ≤ polarCode n (rateCompInfoSet n s β K₂) := by
  rw [polarCode_def, polarCode_def]
  exact Submodule.span_mono (Set.image_mono (rateCompInfoSet_mono n s β hK))

/-- Every information set produced by Algorithm 1 for $\beta \ge 1$ complies with $\preccurlyeq$
and is stabilized by $P_{\mathbf{s}}$ (hence complies with $\preccurlyeq_{\mathbf{s}}$). -/
theorem compliesWithSymmPartialOrder_rateCompInfoSet (n : ℕ) (s : List ℕ) {β : ℝ} (hβ : 1 ≤ β)
    (K : ℕ) :
    CompliesWithSymmPartialOrder n s (rateCompInfoSet n s β K) := by
  classical
  rw [compliesWithSymmPartialOrder_iff]
  unfold rateCompInfoSet
  split_ifs with h0 hle
  · refine ⟨(compliesWithPartialOrder_iff n ∅).mpr fun _ _ hi _ ↦ absurd hi (by simp), ?_⟩
    intro σ _
    rw [mem_indexStab_iff]
    intro _ hi
    exact absurd hi (by simp)
  · constructor
    · rw [compliesWithPartialOrder_iff]
      intro i j hi hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans (lemma_two_symmPolarizationWeight_mono s hβ hij)
    · intro σ hσ
      rw [mem_indexStab_iff]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [symmPolarizationWeight_digitPerm hσ i]
  · refine ⟨(compliesWithPartialOrder_iff n Finset.univ).mpr fun _ _ _ _ ↦ Finset.mem_univ _, ?_⟩
    intro σ _
    rw [mem_indexStab_iff]
    intro _ _
    exact Finset.mem_univ _

/-- **Theorem 3** (`main.tex:415-420`): for $\beta \ge 1$, every polar code $\mathcal{C}$
constructed using Algorithm 1 satisfies
$\mathrm{Aut}(\mathcal{C}) \supseteq \mathrm{BLTA}(\mathbf{s})$. -/
theorem theorem_three_blta_le_permAut_alg (n : ℕ) (s : List ℕ) {β : ℝ} (hβ : 1 ≤ β) (K : ℕ) :
    bltaSubgroup n s ≤ permAutGroup (polarCode n (rateCompInfoSet n s β K)) :=
  theorem_two_blta_le_permAut_iff.mpr (compliesWithSymmPartialOrder_rateCompInfoSet n s hβ K)

/-- **Theorem 3** (affine automorphism subgroup form): for $\beta \ge 1$, every polar code
$\mathcal{C}$ constructed using Algorithm 1 satisfies
$\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C}) \supseteq \mathrm{BLTA}(\mathbf{s})$. -/
theorem theorem_three_blta_le_affineAut_alg (n : ℕ) (s : List ℕ) {β : ℝ} (hβ : 1 ≤ β) (K : ℕ) :
    bltaSubgroup n s ≤ affineAutGroup n (polarCode n (rateCompInfoSet n s β K)) := by
  intro π hπ
  rw [mem_affineAutGroup_iff]
  refine ⟨theorem_three_blta_le_permAut_alg n s hβ K hπ, ?_⟩
  rcases mem_bltaSubgroup_iff.mp hπ with ⟨A, b, rfl, _⟩
  exact mem_affinePermSubgroup_iff.mpr ⟨A, b, rfl⟩

end Papers.arxiv_2305_01214
