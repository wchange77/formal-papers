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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Order

/-!
# Signed Top-k Selection and Capped-Simplex Linear Minimization Oracle

Formalizes deterministic signed top-$k$ index selection, binary thresholding indicators, the
capped simplex `{x : ι → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ∑ i, x i ≤ k}`, and the exact
Linear Minimization Oracle (LMO) over the capped simplex for layerwise neural network pruning.

## Main declarations

- `Papers.arxiv_2510_13713.signedRank`: deterministic $0$-indexed descending rank of coordinates
  under a real-valued score function.
- `Papers.arxiv_2510_13713.topKSet`: the `Finset` of `min k (Fintype.card ι)` indices with
  largest score values.
- `Papers.arxiv_2510_13713.topKIndicator`: binary `{0, 1}` indicator vector of `topKSet k s`.
- `Papers.arxiv_2510_13713.cappedSimplex`: the convex polytope of vectors in `[0, 1]^ι` with
  coordinate sum at most `k`.
- `Papers.arxiv_2510_13713.lmoVec`: the sparse LMO selecting up to `k` indices with most
  negative cost coefficients (`g i < 0`).
- `Papers.arxiv_2510_13713.lmoVec_inner_le`: exact optimality of `lmoVec` for minimizing any
  linear functional over `cappedSimplex ι k`.

## Source correspondence

- `main.tex` (`eq:constraint_set`, `eq:LMO`, `eq:lmo-mask`,
  `alg:sparsefw`, `lem:sparsefw-optimality-formal`, `arXiv:2510.13713v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13713

open scoped BigOperators

section SignedTopK

variable {ι : Type*} [Fintype ι]

/-- Deterministic $0$-indexed rank of coordinate `j : ι` under a real score `s : ι → ℝ`,
ordered by decreasing score with ties broken via `Fintype.equivFin ι`. -/
noncomputable def signedRank (s : ι → ℝ) (j : ι) : ℕ :=
  let e := Fintype.equivFin ι
  (Finset.univ.filter fun i : ι ↦ s j < s i ∨ (s j = s i ∧ e i < e j)).card

private def signedBeats (s : ι → ℝ) (i j : ι) : Prop :=
  let e := Fintype.equivFin ι
  s j < s i ∨ (s j = s i ∧ e i < e j)

private lemma signedBeats_irrefl (s : ι → ℝ) (j : ι) : ¬ signedBeats s j j := by
  simp [signedBeats]

private lemma signedBeats_trans (s : ι → ℝ) {a b c : ι}
    (hab : signedBeats s a b) (hbc : signedBeats s b c) : signedBeats s a c := by
  rcases hab with hab_lt | ⟨hab_eq, hab_idx⟩
  · rcases hbc with hbc_lt | ⟨hbc_eq, _⟩
    · exact Or.inl (hbc_lt.trans hab_lt)
    · exact Or.inl (hbc_eq ▸ hab_lt)
  · rcases hbc with hbc_lt | ⟨hbc_eq, hbc_idx⟩
    · exact Or.inl (hab_eq ▸ hbc_lt)
    · exact Or.inr ⟨hbc_eq.trans hab_eq, hab_idx.trans hbc_idx⟩

private lemma signedBeats_trichotomy (s : ι → ℝ) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    signedBeats s j₁ j₂ ∨ signedBeats s j₂ j₁ := by
  let e := Fintype.equivFin ι
  rcases lt_trichotomy (s j₁) (s j₂) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · have he_ne : e j₁ ≠ e j₂ := e.injective.ne hne
    rcases lt_trichotomy (e j₁) (e j₂) with hij | heq_e | hji
    · exact Or.inl (Or.inr ⟨heq.symm, hij⟩)
    · exact False.elim (he_ne heq_e)
    · exact Or.inr (Or.inr ⟨heq, hji⟩)
  · exact Or.inl (Or.inl hgt)

private lemma signedRank_lt_of_beats (s : ι → ℝ) {a b : ι} (hab : signedBeats s a b) :
    signedRank s a < signedRank s b := by
  unfold signedRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ a, hab⟩
    · rw [Finset.mem_filter]
      exact fun h ↦ signedBeats_irrefl s a h.2
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, signedBeats_trans s hi.2 hab⟩

/-- Every coordinate rank `signedRank s j` is strictly less than `Fintype.card ι`. -/
theorem signedRank_lt (s : ι → ℝ) (j : ι) : signedRank s j < Fintype.card ι := by
  unfold signedRank
  have hsub :
      (Finset.univ.filter fun i : ι ↦
        let e := Fintype.equivFin ι
        s j < s i ∨ (s j = s i ∧ e i < e j)) ⊂ (Finset.univ : Finset ι) := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    simp
  exact Finset.card_lt_card hsub

/-- `signedRank s` is injective on `ι`. -/
theorem signedRank_injective (s : ι → ℝ) : Function.Injective (signedRank s) := by
  intro j₁ j₂ heq
  by_contra hne
  rcases signedBeats_trichotomy s hne with h12 | h21
  · exact (signedRank_lt_of_beats s h12).ne heq
  · exact (signedRank_lt_of_beats s h21).ne heq.symm

/-- Every rank `r < Fintype.card ι` is attained by a unique coordinate. -/
theorem exists_signedRank_eq (s : ι → ℝ) {r : ℕ} (hr : r < Fintype.card ι) :
    ∃ j : ι, signedRank s j = r := by
  have hbij :
      Function.Bijective
        (fun j : ι ↦ (⟨signedRank s j, signedRank_lt s j⟩ : Fin (Fintype.card ι))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun j₁ j₂ h ↦ signedRank_injective s (congr_arg Fin.val h),
      (Fintype.card_fin (Fintype.card ι)).symm⟩
  obtain ⟨j, hj⟩ := hbij.2 ⟨r, hr⟩
  exact ⟨j, congr_arg Fin.val hj⟩

/-- Smaller rank implies larger or equal score: if `signedRank s j < signedRank s j'`,
then `s j' ≤ s j`. -/
theorem le_of_signedRank_lt (s : ι → ℝ) {j j' : ι} (h : signedRank s j < signedRank s j') :
    s j' ≤ s j := by
  by_contra! hlt
  exact lt_asymm h (signedRank_lt_of_beats s (Or.inl hlt))

/-- The `Finset` of `min k (Fintype.card ι)` indices with largest values of `s : ι → ℝ`. -/
noncomputable def topKSet (k : ℕ) (s : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun j : ι ↦ signedRank s j < k

/-- Membership characterization for `topKSet`. -/
@[simp, grind =]
theorem mem_topKSet (k : ℕ) (s : ι → ℝ) (j : ι) :
    j ∈ topKSet k s ↔ signedRank s j < k := by
  unfold topKSet
  simp

/-- The cardinality of `topKSet k s` equals `min k (Fintype.card ι)`. -/
theorem card_topKSet (k : ℕ) (s : ι → ℝ) :
    (topKSet k s).card = min k (Fintype.card ι) := by
  have himg : (topKSet k s).image (signedRank s) = Finset.range (min k (Fintype.card ι)) := by
    ext r
    simp only [Finset.mem_image, mem_topKSet, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨j, hjk, rfl⟩
      exact ⟨hjk, signedRank_lt s j⟩
    · rintro ⟨hrk, hrd⟩
      obtain ⟨j, rfl⟩ := exists_signedRank_eq s hrd
      exact ⟨j, hrk, rfl⟩
  rw [← Finset.card_image_of_injective (topKSet k s) (signedRank_injective s), himg,
    Finset.card_range]

/-- When `k ≤ Fintype.card ι`, `topKSet k s` has cardinality `k`. -/
theorem card_topKSet_of_le {k : ℕ} (hk : k ≤ Fintype.card ι) (s : ι → ℝ) :
    (topKSet k s).card = k := by
  rw [card_topKSet, Nat.min_eq_left hk]

/-- Every index in `topKSet k s` has score at least as large as any index outside `topKSet k s`. -/
theorem le_of_mem_topKSet {k : ℕ} {s : ι → ℝ} {i j : ι}
    (hi : i ∈ topKSet k s) (hj : j ∉ topKSet k s) : s j ≤ s i := by
  rw [mem_topKSet] at hi hj
  push Not at hj
  exact le_of_signedRank_lt s (lt_of_lt_of_le hi hj)

/-- Binary `{0, 1}` indicator vector selecting `topKSet k s`. -/
noncomputable def topKIndicator (k : ℕ) (s : ι → ℝ) (i : ι) : ℝ :=
  by
    classical
    exact if i ∈ topKSet k s then 1 else 0

/-- Evaluation of `topKIndicator`. -/
@[simp, grind =]
theorem topKIndicator_apply (k : ℕ) (s : ι → ℝ) (i : ι) [Decidable (i ∈ topKSet k s)] :
    topKIndicator k s i = if i ∈ topKSet k s then 1 else 0 := by
  unfold topKIndicator
  split_ifs <;> rfl

/-- Each entry of `topKIndicator k s` lies in `[0, 1]`. -/
theorem topKIndicator_mem_Icc (k : ℕ) (s : ι → ℝ) (i : ι) :
    topKIndicator k s i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [topKIndicator_apply]
  split_ifs <;> simp

/-- Each entry of `topKIndicator k s` is binary (`0` or `1`). -/
theorem topKIndicator_binary (k : ℕ) (s : ι → ℝ) (i : ι) :
    topKIndicator k s i = 0 ∨ topKIndicator k s i = 1 := by
  classical
  rw [topKIndicator_apply]
  split_ifs <;> simp

/-- The sum of entries of `topKIndicator k s` equals `min k (Fintype.card ι)`. -/
theorem sum_topKIndicator (k : ℕ) (s : ι → ℝ) :
    ∑ i : ι, topKIndicator k s i = (min k (Fintype.card ι) : ℝ) := by
  classical
  simp only [topKIndicator_apply, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact_mod_cast card_topKSet k s

/-- When `k ≤ Fintype.card ι`, the sum of entries of `topKIndicator k s` equals `k`. -/
theorem sum_topKIndicator_of_le {k : ℕ} (hk : k ≤ Fintype.card ι) (s : ι → ℝ) :
    ∑ i : ι, topKIndicator k s i = (k : ℝ) := by
  rw [sum_topKIndicator]
  exact_mod_cast Nat.min_eq_left hk

end SignedTopK

section CappedSimplexLMO

variable (ι : Type*) [Fintype ι]

/-- The capped simplex `{x : ι → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ∑ i, x i ≤ k}`, i.e. the convex
hull of binary vectors with at most `k` ones. -/
@[expose] def cappedSimplex (k : ℕ) : Set (ι → ℝ) :=
  {x : ι → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, x i ≤ (k : ℝ)}

/-- Membership characterization for `cappedSimplex`. -/
@[simp, grind =]
theorem mem_cappedSimplex {k : ℕ} {x : ι → ℝ} :
    x ∈ cappedSimplex ι k ↔ (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, x i ≤ (k : ℝ) :=
  Iff.rfl

/-- The zero vector belongs to `cappedSimplex ι k`. -/
theorem zero_mem_cappedSimplex (k : ℕ) : (0 : ι → ℝ) ∈ cappedSimplex ι k := by
  simp [cappedSimplex]

/-- `cappedSimplex ι k` is convex over `ℝ`. -/
theorem convex_cappedSimplex (k : ℕ) : Convex ℝ (cappedSimplex ι k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · constructor
    · exact add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1)
    · calc
        a * x i + b * y i ≤ a * 1 + b * 1 := by
          gcongr
          · exact (hx.1 i).2
          · exact (hy.1 i).2
        _ = 1 := by linarith
  · calc
      ∑ i : ι, (a * x i + b * y i) = a * ∑ i : ι, x i + b * ∑ i : ι, y i := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * (k : ℝ) + b * (k : ℝ) := by
        gcongr
        · exact hx.2
        · exact hy.2
      _ = (k : ℝ) := by linear_combination (k : ℝ) * hab

/-- `topKIndicator k s` belongs to `cappedSimplex ι k`. -/
theorem topKIndicator_mem_cappedSimplex (k : ℕ) (s : ι → ℝ) :
    topKIndicator k s ∈ cappedSimplex ι k := by
  refine ⟨topKIndicator_mem_Icc k s, ?_⟩
  rw [sum_topKIndicator]
  exact_mod_cast Nat.min_le_left k (Fintype.card ι)

variable {ι}

/-- Sparse Linear Minimization Oracle over `cappedSimplex ι k` for a linear cost `g : ι → ℝ`:
sets coordinates in `topKSet k (-g)` with strictly negative cost `g i < 0` to `1`, and all
other coordinates to `0`. -/
noncomputable def lmoVec (k : ℕ) (g : ι → ℝ) (i : ι) : ℝ :=
  by
    classical
    exact if i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0 then 1 else 0

/-- Evaluation of `lmoVec`. -/
@[simp, grind =]
theorem lmoVec_apply (k : ℕ) (g : ι → ℝ) (i : ι)
    [Decidable (i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0)] :
    lmoVec k g i = if i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0 then 1 else 0 := by
  unfold lmoVec
  split_ifs <;> rfl

/-- Each coordinate of `lmoVec k g` is binary (`0` or `1`). -/
theorem lmoVec_binary (k : ℕ) (g : ι → ℝ) (i : ι) :
    lmoVec k g i = 0 ∨ lmoVec k g i = 1 := by
  classical
  rw [lmoVec_apply]
  split_ifs <;> simp

/-- `lmoVec k g` is feasible in `cappedSimplex ι k`. -/
theorem lmoVec_mem_cappedSimplex (k : ℕ) (g : ι → ℝ) :
    lmoVec k g ∈ cappedSimplex ι k := by
  classical
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [lmoVec_apply]
    split_ifs <;> simp
  · have hle : ∀ i : ι, lmoVec k g i ≤ topKIndicator k (fun j ↦ -g j) i := by
      intro i
      rw [lmoVec_apply, topKIndicator_apply]
      split_ifs with h1 h2 <;> simp_all
    calc
      ∑ i : ι, lmoVec k g i ≤ ∑ i : ι, topKIndicator k (fun j ↦ -g j) i :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (min k (Fintype.card ι) : ℝ) := sum_topKIndicator k _
      _ ≤ (k : ℝ) := by exact_mod_cast Nat.min_le_left k (Fintype.card ι)

/-- **Exact LMO optimality on the capped simplex.** For every `x ∈ cappedSimplex ι k`,
`lmoVec k g` minimizes the linear objective `x ↦ ∑ i, x i * g i`. -/
theorem lmoVec_inner_le (k : ℕ) (g : ι → ℝ) {x : ι → ℝ} (hx : x ∈ cappedSimplex ι k) :
    ∑ i : ι, lmoVec k g i * g i ≤ ∑ i : ι, x i * g i := by
  classical
  let S := topKSet k (fun j ↦ -g j)
  by_cases hcard : Fintype.card ι ≤ k
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    have hiS : i ∈ S := by
      rw [mem_topKSet]
      exact (signedRank_lt _ i).trans_le hcard
    rw [lmoVec_apply]
    by_cases hgi : g i < 0
    · have hcond : i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0 := ⟨hiS, hgi⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), one_mul]
      nlinarith [(hx.1 i).2, hgi]
    · push Not at hgi
      have hcond : ¬ (i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0) := fun h ↦ not_lt.mpr hgi h.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul]
      exact mul_nonneg (hx.1 i).1 hgi
  · push Not at hcard
    have hScard : S.card = k := card_topKSet_of_le hcard.le _
    by_cases hk0 : k = 0
    · subst hk0
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
      have hx0 : ∀ i : ι, x i = 0 := by
        have hsum0 : ∑ i : ι, x i = 0 :=
          le_antisymm (by simpa using hx.2) (Finset.sum_nonneg fun i _ ↦ (hx.1 i).1)
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hx.1 j).1).mp hsum0 i (Finset.mem_univ i)
      simp [S, hSempty, hx0]
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image (fun j ↦ -g j) hSne
      set θ : ℝ := -g i₀
      have hS_le : ∀ i ∈ S, g i ≤ -θ := by
        intro i hi
        have h1 : θ ≤ -g i := hi₀_min i hi
        linarith
      have hSc_ge : ∀ i ∉ S, -θ ≤ g i := by
        intro i hi
        have h1 : -g i ≤ -g i₀ := le_of_mem_topKSet (s := fun j ↦ -g j) hi₀S hi
        linarith
      by_cases hθ : 0 < θ
      · have hS_neg : ∀ i ∈ S, g i < 0 := fun i hi ↦ (hS_le i hi).trans_lt (neg_lt_zero.mpr hθ)
        have hdiff_le : ∑ i : ι, (lmoVec k g i - x i) * (g i + θ) ≤ 0 := by
          refine Finset.sum_nonpos fun i _ ↦ ?_
          by_cases hi : i ∈ S
          · have hcond : i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0 := ⟨hi, hS_neg i hi⟩
            have hli : lmoVec k g i = 1 := by
              rw [lmoVec_apply, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
            rw [hli]
            exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.1 i).2)
              (by linarith [hS_le i hi])
          · have hcond : ¬ (i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0) := fun h ↦ hi h.1
            have hli : lmoVec k g i = 0 := by
              rw [lmoVec_apply, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
            rw [hli, zero_sub]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hx.1 i).1)
              (by linarith [hSc_ge i hi])
        have hsum_lmo : ∑ i : ι, lmoVec k g i = (k : ℝ) := by
          have heq : ∀ i : ι, lmoVec k g i = topKIndicator k (fun j ↦ -g j) i := by
            intro i
            rw [lmoVec_apply, topKIndicator_apply]
            by_cases hi : i ∈ S
            · simp [S, hi, hS_neg i hi]
            · simp [S, hi]
          simp_rw [heq]
          exact sum_topKIndicator_of_le hcard.le _
        have hdecomp :
            ∑ i : ι, (lmoVec k g i - x i) * (g i + θ) =
              (∑ i : ι, lmoVec k g i * g i - ∑ i : ι, x i * g i) +
                θ * ((k : ℝ) - ∑ i : ι, x i) := by
          calc
            ∑ i : ι, (lmoVec k g i - x i) * (g i + θ) =
                (∑ i : ι, lmoVec k g i * g i - ∑ i : ι, x i * g i) +
                  (∑ i : ι, θ * lmoVec k g i - ∑ i : ι, θ * x i) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            _ = (∑ i : ι, lmoVec k g i * g i - ∑ i : ι, x i * g i) +
                  θ * ((k : ℝ) - ∑ i : ι, x i) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_lmo, ← mul_sub]
        have hθ_term : 0 ≤ θ * ((k : ℝ) - ∑ i : ι, x i) :=
          mul_nonneg hθ.le (sub_nonneg.mpr hx.2)
        linarith
      · push Not at hθ
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · rw [lmoVec_apply]
          by_cases hgi : g i < 0
          · have hcond : i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0 := ⟨hi, hgi⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), one_mul]
            nlinarith [(hx.1 i).2, hgi]
          · push Not at hgi
            have hcond : ¬ (i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0) := fun h ↦ not_lt.mpr hgi h.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul]
            exact mul_nonneg (hx.1 i).1 hgi
        · have hgi_nonneg : 0 ≤ g i := by linarith [hSc_ge i hi]
          have hcond : ¬ (i ∈ topKSet k (fun j ↦ -g j) ∧ g i < 0) := fun h ↦ hi h.1
          have hli : lmoVec k g i = 0 := by
            rw [lmoVec_apply, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          rw [hli, zero_mul]
          exact mul_nonneg (hx.1 i).1 hgi_nonneg

end CappedSimplexLMO

end Papers.arxiv_2510_13713
