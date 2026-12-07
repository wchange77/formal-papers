module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Roux, Max Zimmer, Alexandre
   d'Aspremont, Sebastian Pokutta, "Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe",
   arXiv:2510.13713 (v1), https://arxiv.org/abs/2510.13713v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2510_13713.TopK

/-!
# Mask Polytopes and Sparse Matrix Linear Minimization Oracles

Formalizes the binary mask constraint set, the unstructured mask relaxation polytope
`C_k = {M ∈ [0, 1]^{m × n} | ∑ i j, M i j ≤ k}` and its three-dimensional vertices, the exact
matrix Linear Minimization Oracle (LMO), and the semi-structured `n:m` block-sparsity polytope
and block-wise LMO under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13713.binaryMaskSet` and
  `Papers.arxiv_2510_13713.unstructuredMaskPolytope`: binary mask set and its convex relaxation
  polytope, with convexity, convex-hull identity, extreme-point characterization
  `extremePoints_unstructuredMaskPolytope`, diameter bound `frobeniusNormSq_sub_le_two_mul_k`, and
  concrete 3D vertex verification `polytope_3d_k1_and_k2_vertices`.
- `Papers.arxiv_2510_13713.matrixLMO`: exact matrix LMO minimizing `⟨V, G⟩` over
  `unstructuredMaskPolytope m n k` (`matrixLMO_inner_le`).
- `Papers.arxiv_2510_13713.semiStructuredMaskPolytope` and
  `Papers.arxiv_2510_13713.semiStructuredLMO`: `n:m` block-wise sparsity polytope, its convexity
  (`convex_semiStructuredMaskPolytope`), and exact block-separable LMO
  (`semiStructuredLMO_inner_le`).

## Source correspondence

- `main.tex` (`eq:P-compression`, `eq:P-pruning-relaxed`,
  `eq:constraint_set`, `fig:mk_polytope`, `eq:LMO`, `eq:lmo-mask`,
  Appendix D `sec:structured_lmos`, `arXiv:2510.13713v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13713

open scoped BigOperators

section UnstructuredMaskPolytope

variable (m n : Type*) [Fintype m] [Fintype n]

/-- Binary pruning mask set `{M ∈ {0, 1}^{m × n} | ∑ i, ∑ j, M i j ≤ k}`. -/
@[expose] def binaryMaskSet (k : ℕ) : Set (Matrix m n ℝ) :=
  {M | (∀ i j, M i j = 0 ∨ M i j = 1) ∧ ∑ i, ∑ j, M i j ≤ (k : ℝ)}

/-- Unstructured mask relaxation polytope
`C_k = {M ∈ [0, 1]^{m × n} | ∑ i, ∑ j, M i j ≤ k}`. -/
@[expose] def unstructuredMaskPolytope (k : ℕ) : Set (Matrix m n ℝ) :=
  {M | (∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, ∑ j, M i j ≤ (k : ℝ)}

variable {m n}

/-- Membership characterization for `binaryMaskSet`. -/
@[simp, grind =]
theorem mem_binaryMaskSet {k : ℕ} {M : Matrix m n ℝ} :
    M ∈ binaryMaskSet m n k ↔
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧ ∑ i, ∑ j, M i j ≤ (k : ℝ) :=
  Iff.rfl

/-- Membership characterization for `unstructuredMaskPolytope`. -/
@[simp, grind =]
theorem mem_unstructuredMaskPolytope {k : ℕ} {M : Matrix m n ℝ} :
    M ∈ unstructuredMaskPolytope m n k ↔
      (∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, ∑ j, M i j ≤ (k : ℝ) :=
  Iff.rfl

/-- The zero matrix belongs to `unstructuredMaskPolytope m n k`. -/
theorem zero_mem_unstructuredMaskPolytope (k : ℕ) :
    (0 : Matrix m n ℝ) ∈ unstructuredMaskPolytope m n k := by
  simp [unstructuredMaskPolytope]

/-- `unstructuredMaskPolytope m n k` is convex over `ℝ`. -/
theorem convex_unstructuredMaskPolytope (k : ℕ) :
    Convex ℝ (unstructuredMaskPolytope m n k) := by
  intro M₁ h₁ M₂ h₂ a b ha hb hab
  refine ⟨fun i j ↦ ?_, ?_⟩
  · constructor
    · exact add_nonneg (mul_nonneg ha (h₁.1 i j).1) (mul_nonneg hb (h₂.1 i j).1)
    · calc
        a * M₁ i j + b * M₂ i j ≤ a * 1 + b * 1 := by
          gcongr
          · exact (h₁.1 i j).2
          · exact (h₂.1 i j).2
        _ = 1 := by linarith
  · calc
      ∑ i : m, ∑ j : n, (a * M₁ i j + b * M₂ i j) =
          a * ∑ i : m, ∑ j : n, M₁ i j + b * ∑ i : m, ∑ j : n, M₂ i j := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * (k : ℝ) + b * (k : ℝ) := by
        gcongr
        · exact h₁.2
        · exact h₂.2
      _ = (k : ℝ) := by linear_combination (k : ℝ) * hab

/-- Every binary mask in `binaryMaskSet m n k` belongs to `unstructuredMaskPolytope m n k`. -/
theorem binaryMaskSet_subset_unstructuredMaskPolytope (k : ℕ) :
    binaryMaskSet m n k ⊆ unstructuredMaskPolytope m n k := by
  intro M hM
  refine ⟨fun i j ↦ ?_, hM.2⟩
  rcases hM.1 i j with h0 | h1
  · simp [h0]
  · simp [h1]

private def fracCoords (M : Matrix m n ℝ)
    [DecidablePred fun p : m × n ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1] : Finset (m × n) :=
  Finset.univ.filter fun p : m × n ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1

private lemma mem_fracCoords_iff {M : Matrix m n ℝ}
    [DecidablePred fun p : m × n ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1] {p : m × n} :
    p ∈ fracCoords M ↔ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1 := by
  simp [fracCoords]

private lemma not_mem_fracCoords_zero_or_one {M : Matrix m n ℝ}
    [DecidablePred fun p : m × n ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1]
    (hIcc : ∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1) {p : m × n} (hp : p ∉ fracCoords M) :
    M p.1 p.2 = 0 ∨ M p.1 p.2 = 1 := by
  rw [mem_fracCoords_iff, not_and_or] at hp
  have h01 := hIcc p.1 p.2
  rcases hp with hle | hge
  · exact Or.inl (le_antisymm (not_lt.mp hle) h01.1)
  · exact Or.inr (le_antisymm h01.2 (not_lt.mp hge))

private lemma mem_convexHull_binaryMaskSet_of_card_eq_one {k : ℕ} {M : Matrix m n ℝ}
    [DecidablePred fun p : m × n ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1]
    (hM : M ∈ unstructuredMaskPolytope m n k) (hs : (fracCoords M).card = 1) :
    M ∈ convexHull ℝ (binaryMaskSet m n k) := by
  classical
  obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hs
  have hp_mem : p ∈ fracCoords M := by simp [hpS]
  have hp_bounds : 0 < M p.1 p.2 ∧ M p.1 p.2 < 1 := mem_fracCoords_iff.mp hp_mem
  have h_other : ∀ q : m × n, q ≠ p → M q.1 q.2 = 0 ∨ M q.1 q.2 = 1 := by
    intro q hq
    apply not_mem_fracCoords_zero_or_one hM.1
    simp [hpS, hq]
  set T : Finset (m × n) := Finset.univ.erase p
  set T₁ : Finset (m × n) := T.filter fun q ↦ M q.1 q.2 = 1
  have hT_val : ∀ q ∈ T, M q.1 q.2 = if q ∈ T₁ then (1 : ℝ) else 0 := by
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    rcases h_other q hqp with h0 | h1
    · have hnot : q ∉ T₁ := by simp [T₁, h0]
      simp [h0, hnot]
    · have hmem : q ∈ T₁ := by simp [T₁, hq, h1]
      simp [h1, hmem]
  have hT_sum : ∑ q ∈ T, M q.1 q.2 = (T₁.card : ℝ) := by
    calc
      ∑ q ∈ T, M q.1 q.2 = ∑ q ∈ T, (if q ∈ T₁ then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl hT_val
      _ = ∑ q ∈ T₁, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        congr 1
        ext q
        simp [T₁]
      _ = (T₁.card : ℝ) := by simp
  have h_total : (T₁.card : ℝ) + M p.1 p.2 = ∑ i : m, ∑ j : n, M i j := by
    rw [← Fintype.sum_prod_type (f := fun q : m × n ↦ M q.1 q.2),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), add_comm, hT_sum]
  have h_lt_k : T₁.card < k := by
    have : (T₁.card : ℝ) < (k : ℝ) := by linarith [hM.2, h_total, hp_bounds.1]
    exact Nat.cast_lt.mp this
  let M₀ : Matrix m n ℝ := Matrix.of fun i j ↦ if (i, j) = p then 0 else M i j
  let M₁ : Matrix m n ℝ := Matrix.of fun i j ↦ if (i, j) = p then 1 else M i j
  have hM₀_sum : ∑ i : m, ∑ j : n, M₀ i j = (T₁.card : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun q : m × n ↦ M₀ q.1 q.2),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    have hp0 : M₀ p.1 p.2 = 0 := by simp [M₀]
    have hTeq : ∑ q ∈ T, M₀ q.1 q.2 = ∑ q ∈ T, M q.1 q.2 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      simp [M₀, hqp]
    rw [hp0, zero_add, hTeq, hT_sum]
  have hM₁_sum : ∑ i : m, ∑ j : n, M₁ i j = (T₁.card : ℝ) + 1 := by
    rw [← Fintype.sum_prod_type (f := fun q : m × n ↦ M₁ q.1 q.2),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    have hp1 : M₁ p.1 p.2 = 1 := by simp [M₁]
    have hTeq : ∑ q ∈ T, M₁ q.1 q.2 = ∑ q ∈ T, M q.1 q.2 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      simp [M₁, hqp]
    rw [hp1, hTeq, hT_sum, add_comm]
  have hM₀ : M₀ ∈ binaryMaskSet m n k := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp only [M₀, Matrix.of_apply]
      split_ifs with h
      · exact Or.inl rfl
      · exact h_other (i, j) h
    · rw [hM₀_sum]
      exact Nat.cast_le.mpr (Nat.le_of_lt h_lt_k)
  have hM₁ : M₁ ∈ binaryMaskSet m n k := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp only [M₁, Matrix.of_apply]
      split_ifs with h
      · exact Or.inr rfl
      · exact h_other (i, j) h
    · rw [hM₁_sum]
      exact_mod_cast Nat.succ_le_of_lt h_lt_k
  have hM_comb : (1 - M p.1 p.2) • M₀ + M p.1 p.2 • M₁ = M := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, M₁, Matrix.of_apply]
    split_ifs with h
    · obtain ⟨hi, hj⟩ := Prod.mk.inj h
      rw [hi, hj]
      ring
    · ring
  rw [← hM_comb]
  exact (convex_convexHull ℝ (binaryMaskSet m n k))
    (subset_convexHull ℝ _ hM₀) (subset_convexHull ℝ _ hM₁)
    (sub_nonneg.mpr hp_bounds.2.le) hp_bounds.1.le (sub_add_cancel 1 _)

private lemma exists_split_of_two_le_card_fracCoords {k : ℕ} {M : Matrix m n ℝ}
    [DecidablePred fun p : m × n ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1]
    (hM : M ∈ unstructuredMaskPolytope m n k) (hs : 2 ≤ (fracCoords M).card) :
    ∃ M₁ ∈ unstructuredMaskPolytope m n k, ∃ M₂ ∈ unstructuredMaskPolytope m n k,
      (∀ [DecidablePred fun p : m × n ↦ 0 < M₁ p.1 p.2 ∧ M₁ p.1 p.2 < 1],
        (fracCoords M₁).card < (fracCoords M).card) ∧
      (∀ [DecidablePred fun p : m × n ↦ 0 < M₂ p.1 p.2 ∧ M₂ p.1 p.2 < 1],
        (fracCoords M₂).card < (fracCoords M).card) ∧
      ∃ w₁ w₂ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ = 1 ∧ w₁ • M₁ + w₂ • M₂ = M := by
  classical
  have h1 : 1 < (fracCoords M).card := Nat.lt_of_lt_of_le (by decide) hs
  obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp h1
  obtain ⟨ha0, ha1⟩ := mem_fracCoords_iff.mp hpS
  obtain ⟨hb0, hb1⟩ := mem_fracCoords_iff.mp hqS
  set δ₁ : ℝ := min (1 - M p.1 p.2) (M q.1 q.2)
  set δ₂ : ℝ := min (M p.1 p.2) (1 - M q.1 q.2)
  have hδ₁ : 0 < δ₁ := lt_min (sub_pos.mpr ha1) hb0
  have hδ₂ : 0 < δ₂ := lt_min ha0 (sub_pos.mpr hb1)
  have hδ_sum : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
  let M₁ : Matrix m n ℝ := Matrix.of fun i j ↦
    if (i, j) = p then M i j + δ₁ else if (i, j) = q then M i j - δ₁ else M i j
  let M₂ : Matrix m n ℝ := Matrix.of fun i j ↦
    if (i, j) = p then M i j - δ₂ else if (i, j) = q then M i j + δ₂ else M i j
  have hM₁_mem : M₁ ∈ unstructuredMaskPolytope m n k := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp only [M₁, Matrix.of_apply]
      split_ifs with h1' h2'
      · obtain ⟨hi, hj⟩ := Prod.mk.inj h1'
        rw [hi, hj]
        refine ⟨by linarith, ?_⟩
        have : δ₁ ≤ 1 - M p.1 p.2 := min_le_left _ _
        linarith
      · obtain ⟨hi, hj⟩ := Prod.mk.inj h2'
        rw [hi, hj]
        refine ⟨?_, by linarith⟩
        have : δ₁ ≤ M q.1 q.2 := min_le_right _ _
        linarith
      · exact hM.1 i j
    · have h_entry : ∀ r : m × n, M₁ r.1 r.2 =
          M r.1 r.2 + (if r = p then δ₁ else 0) - (if r = q then δ₁ else 0) := by
        intro r
        simp only [M₁, Matrix.of_apply]
        split_ifs with hrp hrq
        · exact False.elim (hpq (hrp.symm.trans hrq))
        · ring
        · ring
        · ring
      have h_sum_eq : ∑ i : m, ∑ j : n, M₁ i j = ∑ i : m, ∑ j : n, M i j := by
        rw [← Fintype.sum_prod_type (f := fun r : m × n ↦ M₁ r.1 r.2),
          ← Fintype.sum_prod_type (f := fun r : m × n ↦ M r.1 r.2)]
        simp_rw [h_entry, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      rw [h_sum_eq]
      exact hM.2
  have hM₂_mem : M₂ ∈ unstructuredMaskPolytope m n k := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp only [M₂, Matrix.of_apply]
      split_ifs with h1' h2'
      · obtain ⟨hi, hj⟩ := Prod.mk.inj h1'
        rw [hi, hj]
        refine ⟨?_, by linarith⟩
        have : δ₂ ≤ M p.1 p.2 := min_le_left _ _
        linarith
      · obtain ⟨hi, hj⟩ := Prod.mk.inj h2'
        rw [hi, hj]
        refine ⟨by linarith, ?_⟩
        have : δ₂ ≤ 1 - M q.1 q.2 := min_le_right _ _
        linarith
      · exact hM.1 i j
    · have h_entry : ∀ r : m × n, M₂ r.1 r.2 =
          M r.1 r.2 - (if r = p then δ₂ else 0) + (if r = q then δ₂ else 0) := by
        intro r
        simp only [M₂, Matrix.of_apply]
        split_ifs with hrp hrq
        · exact False.elim (hpq (hrp.symm.trans hrq))
        · ring
        · ring
        · ring
      have h_sum_eq : ∑ i : m, ∑ j : n, M₂ i j = ∑ i : m, ∑ j : n, M i j := by
        rw [← Fintype.sum_prod_type (f := fun r : m × n ↦ M₂ r.1 r.2),
          ← Fintype.sum_prod_type (f := fun r : m × n ↦ M r.1 r.2)]
        simp_rw [h_entry, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      rw [h_sum_eq]
      exact hM.2
  refine ⟨M₁, hM₁_mem, M₂, hM₂_mem, ?_, ?_,
    δ₂ / (δ₁ + δ₂), δ₁ / (δ₁ + δ₂),
    div_nonneg hδ₂.le hδ_sum.le, div_nonneg hδ₁.le hδ_sum.le, ?_, ?_⟩
  · intro _
    have hsub₁ : fracCoords M₁ ⊆ fracCoords M := by
      intro r hr
      by_cases hrp : r = p
      · exact hrp ▸ hpS
      · by_cases hrq : r = q
        · exact hrq ▸ hqS
        · rw [mem_fracCoords_iff] at hr ⊢
          simpa [M₁, hrp, hrq] using hr
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub₁, ?_⟩)
    intro heq
    rcases le_total (1 - M p.1 p.2) (M q.1 q.2) with hle | hle
    · have hδ : δ₁ = 1 - M p.1 p.2 := min_eq_left hle
      have hp1 : p ∈ fracCoords M₁ := heq.symm ▸ hpS
      rw [mem_fracCoords_iff] at hp1
      have : M₁ p.1 p.2 = 1 := by simp [M₁, hδ]
      linarith [hp1.2]
    · have hδ : δ₁ = M q.1 q.2 := min_eq_right hle
      have hq1 : q ∈ fracCoords M₁ := heq.symm ▸ hqS
      rw [mem_fracCoords_iff] at hq1
      have : M₁ q.1 q.2 = 0 := by simp [M₁, hpq.symm, hδ]
      linarith [hq1.1]
  · intro _
    have hsub₂ : fracCoords M₂ ⊆ fracCoords M := by
      intro r hr
      by_cases hrp : r = p
      · exact hrp ▸ hpS
      · by_cases hrq : r = q
        · exact hrq ▸ hqS
        · rw [mem_fracCoords_iff] at hr ⊢
          simpa [M₂, hrp, hrq] using hr
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub₂, ?_⟩)
    intro heq
    rcases le_total (M p.1 p.2) (1 - M q.1 q.2) with hle | hle
    · have hδ : δ₂ = M p.1 p.2 := min_eq_left hle
      have hp2 : p ∈ fracCoords M₂ := heq.symm ▸ hpS
      rw [mem_fracCoords_iff] at hp2
      have : M₂ p.1 p.2 = 0 := by simp [M₂, hδ]
      linarith [hp2.1]
    · have hδ : δ₂ = 1 - M q.1 q.2 := min_eq_right hle
      have hq2 : q ∈ fracCoords M₂ := heq.symm ▸ hqS
      rw [mem_fracCoords_iff] at hq2
      have : M₂ q.1 q.2 = 1 := by simp [M₂, hpq.symm, hδ]
      linarith [hq2.2]
  · have hne : δ₁ + δ₂ ≠ 0 := ne_of_gt hδ_sum
    field_simp
    ring
  · ext i j
    have hne : δ₁ + δ₂ ≠ 0 := ne_of_gt hδ_sum
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₁, M₂, Matrix.of_apply]
    split_ifs with h1' h2'
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      ring

/-- `unstructuredMaskPolytope m n k` is the convex hull of `binaryMaskSet m n k`. -/
theorem convexHull_binaryMaskSet_eq_unstructuredMaskPolytope (k : ℕ) :
    convexHull ℝ (binaryMaskSet m n k) = unstructuredMaskPolytope m n k := by
  classical
  apply Set.Subset.antisymm
  · exact convexHull_min (binaryMaskSet_subset_unstructuredMaskPolytope k)
      (convex_unstructuredMaskPolytope k)
  · intro M hM
    suffices h_ind : ∀ s : ℕ, ∀ M' ∈ unstructuredMaskPolytope m n k,
        (fracCoords M').card = s → M' ∈ convexHull ℝ (binaryMaskSet m n k) from
      h_ind (fracCoords M).card M hM rfl
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro M' hM' hs
      rcases Nat.lt_trichotomy s 1 with hs0 | rfl | hs2
      · have hs_zero : (fracCoords M').card = 0 := by omega
        have hempty : fracCoords M' = ∅ := Finset.card_eq_zero.mp hs_zero
        have hbin : M' ∈ binaryMaskSet m n k := by
          refine ⟨fun i j ↦ not_mem_fracCoords_zero_or_one (p := (i, j)) hM'.1 ?_, hM'.2⟩
          simp [hempty]
        exact subset_convexHull ℝ _ hbin
      · exact mem_convexHull_binaryMaskSet_of_card_eq_one hM' hs
      · have hs_ge2 : 2 ≤ (fracCoords M').card := by omega
        obtain ⟨M₁, hM₁, M₂, hM₂, hc₁, hc₂, w₁, w₂, hw₁, hw₂, hw_sum, hw_eq⟩ :=
          exists_split_of_two_le_card_fracCoords hM' hs_ge2
        have ih₁ := ih (fracCoords M₁).card (hs ▸ hc₁) M₁ hM₁ rfl
        have ih₂ := ih (fracCoords M₂).card (hs ▸ hc₂) M₂ hM₂ rfl
        rw [← hw_eq]
        exact (convex_convexHull ℝ (binaryMaskSet m n k)) ih₁ ih₂ hw₁ hw₂ hw_sum

/-- The extreme points of `unstructuredMaskPolytope m n k` are precisely the binary masks in
`binaryMaskSet m n k`. -/
theorem extremePoints_unstructuredMaskPolytope (k : ℕ) :
    (unstructuredMaskPolytope m n k).extremePoints ℝ = binaryMaskSet m n k := by
  apply Set.Subset.antisymm
  · rw [← convexHull_binaryMaskSet_eq_unstructuredMaskPolytope k]
    exact extremePoints_convexHull_subset
  · intro M hM
    rw [mem_extremePoints]
    refine ⟨binaryMaskSet_subset_unstructuredMaskPolytope k hM, fun M₁ hM₁ M₂ hM₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hentry : ∀ i j, M₁ i j = M i j ∧ M₂ i j = M i j := by
      intro i j
      have hij : a * M₁ i j + b * M₂ i j = M i j := by
        have h := congr_fun (congr_fun hcomb i) j
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
      have h1 := hM₁.1 i j
      have h2 := hM₂.1 i j
      rcases hM.1 i j with h0 | h1'
      · constructor <;> nlinarith [h1.1, h2.1]
      · constructor <;> nlinarith [h1.2, h2.2]
    exact ⟨Matrix.ext fun i j ↦ (hentry i j).1, Matrix.ext fun i j ↦ (hentry i j).2⟩

/-- Squared Frobenius diameter bound on `unstructuredMaskPolytope m n k`: for any
`M₁, M₂ ∈ unstructuredMaskPolytope m n k`, `‖M₁ - M₂‖_F^2 ≤ 2 k`. -/
theorem frobeniusNormSq_sub_le_two_mul_k {k : ℕ} {M₁ M₂ : Matrix m n ℝ}
    (h₁ : M₁ ∈ unstructuredMaskPolytope m n k) (h₂ : M₂ ∈ unstructuredMaskPolytope m n k) :
    ∑ i : m, ∑ j : n, (M₁ i j - M₂ i j) ^ 2 ≤ 2 * (k : ℝ) := by
  have hpoint : ∀ i : m, ∀ j : n, (M₁ i j - M₂ i j) ^ 2 ≤ M₁ i j + M₂ i j := by
    intro i j
    have hx := h₁.1 i j
    have hy := h₂.1 i j
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  calc
    ∑ i : m, ∑ j : n, (M₁ i j - M₂ i j) ^ 2 ≤
        ∑ i : m, ∑ j : n, (M₁ i j + M₂ i j) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
    _ = ∑ i : m, ∑ j : n, M₁ i j + ∑ i : m, ∑ j : n, M₂ i j := by
      simp [Finset.sum_add_distrib]
    _ ≤ (k : ℝ) + (k : ℝ) := add_le_add h₁.2 h₂.2
    _ = 2 * (k : ℝ) := by ring

/-- Concrete 3D polytope vertex check (`d_out = 3`, `d_in = 1`) for `k = 1` and `k = 2`:
for `k = 1`, `(0,0,0), (1,0,0), (0,1,0), (0,0,1) ∈ C_1` while `(1,1,0) ∉ C_1`;
for `k = 2`, `(1,1,0), (1,0,1), (0,1,1) ∈ C_2` while `(1,1,1) ∉ C_2`. -/
theorem polytope_3d_k1_and_k2_vertices :
    let v (a b c : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![a, b, c] i
    (v 0 0 0 ∈ unstructuredMaskPolytope (Fin 3) (Fin 1) 1 ∧
      v 1 0 0 ∈ unstructuredMaskPolytope (Fin 3) (Fin 1) 1 ∧
      v 0 1 0 ∈ unstructuredMaskPolytope (Fin 3) (Fin 1) 1 ∧
      v 0 0 1 ∈ unstructuredMaskPolytope (Fin 3) (Fin 1) 1 ∧
      v 1 1 0 ∉ unstructuredMaskPolytope (Fin 3) (Fin 1) 1) ∧
    (v 1 1 0 ∈ unstructuredMaskPolytope (Fin 3) (Fin 1) 2 ∧
      v 1 0 1 ∈ unstructuredMaskPolytope (Fin 3) (Fin 1) 2 ∧
      v 0 1 1 ∈ unstructuredMaskPolytope (Fin 3) (Fin 1) 2 ∧
      v 1 1 1 ∉ unstructuredMaskPolytope (Fin 3) (Fin 1) 2) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [mem_unstructuredMaskPolytope, Set.mem_Icc, Matrix.of_apply, Fin.sum_univ_three] <;>
    first
    | exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
    | (intro h; have := h.2; norm_num at this)

end UnstructuredMaskPolytope

section MatrixLMO

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Sparse matrix Linear Minimization Oracle over `unstructuredMaskPolytope m n k`: sets up to `k`
entries with most negative cost coefficients `G i j < 0` to `1`, and the rest to `0`. -/
noncomputable def matrixLMO (k : ℕ) (G : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ lmoVec k (fun p : m × n ↦ G p.1 p.2) (i, j)

/-- Entry evaluation for `matrixLMO`. -/
@[simp, grind =]
theorem matrixLMO_apply (k : ℕ) (G : Matrix m n ℝ) (i : m) (j : n) :
    matrixLMO k G i j = lmoVec k (fun p : m × n ↦ G p.1 p.2) (i, j) := by
  unfold matrixLMO
  rfl

/-- Every entry of `matrixLMO k G` is binary (`0` or `1`). -/
theorem matrixLMO_binary (k : ℕ) (G : Matrix m n ℝ) (i : m) (j : n) :
    matrixLMO k G i j = 0 ∨ matrixLMO k G i j = 1 :=
  lmoVec_binary k (fun p : m × n ↦ G p.1 p.2) (i, j)

/-- `matrixLMO k G` belongs to `binaryMaskSet m n k`. -/
theorem matrixLMO_mem_binaryMaskSet (k : ℕ) (G : Matrix m n ℝ) :
    matrixLMO k G ∈ binaryMaskSet m n k := by
  refine ⟨matrixLMO_binary k G, ?_⟩
  simp_rw [matrixLMO_apply]
  rw [← Fintype.sum_prod_type]
  exact (lmoVec_mem_cappedSimplex k (fun p : m × n ↦ G p.1 p.2)).2

/-- `matrixLMO k G` belongs to `unstructuredMaskPolytope m n k`. -/
theorem matrixLMO_mem_unstructuredMaskPolytope (k : ℕ) (G : Matrix m n ℝ) :
    matrixLMO k G ∈ unstructuredMaskPolytope m n k :=
  binaryMaskSet_subset_unstructuredMaskPolytope k (matrixLMO_mem_binaryMaskSet k G)

/-- **Exact matrix LMO optimality.** For every `V ∈ unstructuredMaskPolytope m n k`,
`matrixLMO k G` minimizes the Frobenius inner product `∑ i, ∑ j, V i j * G i j`. -/
theorem matrixLMO_inner_le (k : ℕ) (G : Matrix m n ℝ) {V : Matrix m n ℝ}
    (hV : V ∈ unstructuredMaskPolytope m n k) :
    ∑ i : m, ∑ j : n, matrixLMO k G i j * G i j ≤ ∑ i : m, ∑ j : n, V i j * G i j := by
  have hV_cap : (fun p : m × n ↦ V p.1 p.2) ∈ cappedSimplex (m × n) k := by
    refine ⟨fun p ↦ hV.1 p.1 p.2, ?_⟩
    rw [Fintype.sum_prod_type]
    exact hV.2
  simp_rw [matrixLMO_apply]
  rw [← Fintype.sum_prod_type
        (f := fun p : m × n ↦ lmoVec k (fun q : m × n ↦ G q.1 q.2) p * G p.1 p.2),
      ← Fintype.sum_prod_type (f := fun p : m × n ↦ V p.1 p.2 * G p.1 p.2)]
  exact lmoVec_inner_le k (fun p : m × n ↦ G p.1 p.2) hV_cap

end MatrixLMO

section SemiStructuredSparsity

/-- Semi-structured `n:m` mask relaxation polytope for `dOut` output rows and `numBlocks` blocks
of size `blockSize` per row, keeping at most `keepPerBlock` weights per block. -/
@[expose] def semiStructuredMaskPolytope (dOut numBlocks blockSize keepPerBlock : ℕ) :
    Set (Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ) :=
  {M | (∀ i q r, M i (q, r) ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i q, ∑ r : Fin blockSize, M i (q, r) ≤ (keepPerBlock : ℝ)}

/-- Membership characterization for `semiStructuredMaskPolytope`. -/
@[simp, grind =]
theorem mem_semiStructuredMaskPolytope {dOut numBlocks blockSize keepPerBlock : ℕ}
    {M : Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ} :
    M ∈ semiStructuredMaskPolytope dOut numBlocks blockSize keepPerBlock ↔
      (∀ i q r, M i (q, r) ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ i q, ∑ r : Fin blockSize, M i (q, r) ≤ (keepPerBlock : ℝ) :=
  Iff.rfl

/-- `semiStructuredMaskPolytope dOut numBlocks blockSize keepPerBlock` is convex over `ℝ`. -/
theorem convex_semiStructuredMaskPolytope (dOut numBlocks blockSize keepPerBlock : ℕ) :
    Convex ℝ (semiStructuredMaskPolytope dOut numBlocks blockSize keepPerBlock) := by
  intro M₁ h₁ M₂ h₂ a b ha hb hab
  refine ⟨fun i q r ↦ ?_, fun i q ↦ ?_⟩
  · constructor
    · exact add_nonneg (mul_nonneg ha (h₁.1 i q r).1) (mul_nonneg hb (h₂.1 i q r).1)
    · calc
        a * M₁ i (q, r) + b * M₂ i (q, r) ≤ a * 1 + b * 1 := by
          gcongr
          · exact (h₁.1 i q r).2
          · exact (h₂.1 i q r).2
        _ = 1 := by linarith
  · calc
      ∑ r : Fin blockSize, (a * M₁ i (q, r) + b * M₂ i (q, r)) =
          a * ∑ r : Fin blockSize, M₁ i (q, r) + b * ∑ r : Fin blockSize, M₂ i (q, r) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * (keepPerBlock : ℝ) + b * (keepPerBlock : ℝ) := by
        gcongr
        · exact h₁.2 i q
        · exact h₂.2 i q
      _ = (keepPerBlock : ℝ) := by linear_combination (keepPerBlock : ℝ) * hab

/-- Exact block-wise Linear Minimization Oracle over `semiStructuredMaskPolytope`. -/
noncomputable def semiStructuredLMO {dOut numBlocks blockSize : ℕ} (keepPerBlock : ℕ)
    (G : Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ) :
    Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ :=
  Matrix.of fun i p ↦ lmoVec keepPerBlock (fun r : Fin blockSize ↦ G i (p.1, r)) p.2

/-- Entry evaluation for `semiStructuredLMO`. -/
@[simp, grind =]
theorem semiStructuredLMO_apply {dOut numBlocks blockSize : ℕ} (keepPerBlock : ℕ)
    (G : Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ)
    (i : Fin dOut) (p : Fin numBlocks × Fin blockSize) :
    semiStructuredLMO keepPerBlock G i p =
      lmoVec keepPerBlock (fun r : Fin blockSize ↦ G i (p.1, r)) p.2 := by
  unfold semiStructuredLMO
  rfl

/-- `semiStructuredLMO keepPerBlock G` belongs to `semiStructuredMaskPolytope`. -/
theorem semiStructuredLMO_mem {dOut numBlocks blockSize : ℕ} (keepPerBlock : ℕ)
    (G : Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ) :
    semiStructuredLMO keepPerBlock G ∈
      semiStructuredMaskPolytope dOut numBlocks blockSize keepPerBlock := by
  refine ⟨fun i q r ↦ ?_, fun i q ↦ ?_⟩
  · exact (lmoVec_mem_cappedSimplex keepPerBlock (fun r' : Fin blockSize ↦ G i (q, r'))).1 r
  · exact (lmoVec_mem_cappedSimplex keepPerBlock (fun r' : Fin blockSize ↦ G i (q, r'))).2

/-- **Exact semi-structured `n:m` LMO optimality.** `semiStructuredLMO keepPerBlock G` minimizes
the Frobenius inner product over `semiStructuredMaskPolytope dOut numBlocks blockSize keepPerBlock`.
-/
theorem semiStructuredLMO_inner_le {dOut numBlocks blockSize : ℕ} (keepPerBlock : ℕ)
    (G : Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ)
    {V : Matrix (Fin dOut) (Fin numBlocks × Fin blockSize) ℝ}
    (hV : V ∈ semiStructuredMaskPolytope dOut numBlocks blockSize keepPerBlock) :
    ∑ i : Fin dOut, ∑ p : Fin numBlocks × Fin blockSize,
        semiStructuredLMO keepPerBlock G i p * G i p ≤
      ∑ i : Fin dOut, ∑ p : Fin numBlocks × Fin blockSize, V i p * G i p := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hVq : (fun r : Fin blockSize ↦ V i (q, r)) ∈ cappedSimplex (Fin blockSize) keepPerBlock :=
    ⟨fun r ↦ hV.1 i q r, hV.2 i q⟩
  exact lmoVec_inner_le keepPerBlock (fun r : Fin blockSize ↦ G i (q, r)) hVq

end SemiStructuredSparsity

end Papers.arxiv_2510_13713
