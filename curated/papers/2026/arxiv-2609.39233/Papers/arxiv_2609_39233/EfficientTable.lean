module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Petkus, "MultiTable: A Faster Hash
   Table at any Physical Load Factor up to and Including One", arXiv:2609.39233 (v1),
   https://arxiv.org/abs/2609.39233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39233.CascadeChain
public import Papers.arxiv_2609_39233.OverflowBounds

/-!
# Efficient Multilevel Hash Table Construction and Guarantees

Formalizes the efficient multilevel table sizing construction for target physical load factors
$\alpha \in (0, 1)$, its deterministic capacity
bound, high-probability cascade overflow and full-storage guarantees, and realized slot load factor
chain, together with the refined active-level failure count excluding levels
governed by the deterministic overflow cap of Maksym Petkus, *MultiTable:
A Faster Hash Table at any Physical Load Factor up to and Including One* (`arXiv:2609.39233v1`).

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - , : `efficientFeasibleSet`,
    `mem_efficientFeasibleSet_iff`, `one_mem_efficientFeasibleSet`, `efficientNextBuckets`,
    `le_efficientNextBuckets_of_feasible`, `efficientLevels`, `efficientDepth`,
    `efficientPlannedInput`, `efficientBucketCounts`, `efficientCapacity`,
    `efficientDepth_le_ceil_div`, `efficientTable_step_props`, `efficientTable_last_props`.
  - , , ,
    , : `EfficientCascadeGood`,
    `sum_lt_efficientBucketCounts_le`, `efficientTable_capacity_le`,
    `canonicalSingleLevelMeasure_real_card_stepCascadedKeys_gt_le`,
    `efficientTable_success_prob_ge`, `efficientTable_loadFactor_ge`.
  - : `efficientActiveLevels`, `efficientActiveLevels_le`,
    `efficientTable_success_prob_ge_activeLevels`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Per-Level Feasible Bucket Selection and Recursive Sizing -/

/-- Finite set of feasible bucket counts $n \ge 1$ satisfying
$\alpha s n \le o - B(o, n, \delta)$, bounded above by $\lfloor o / (\alpha s) \rfloor$. -/
def efficientFeasibleSet (s : ℕ) (α δ : ℝ) (o : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor ((o : ℝ) / (α * (s : ℝ))))).filter fun n : ℕ ↦
    α * (s : ℝ) * (n : ℝ) ≤ (o : ℝ) - levelBound s o n δ

theorem efficientFeasibleSet_def (s : ℕ) (α δ : ℝ) (o : ℕ) :
    efficientFeasibleSet s α δ o =
      (Finset.Icc 1 (Nat.floor ((o : ℝ) / (α * (s : ℝ))))).filter fun n : ℕ ↦
        α * (s : ℝ) * (n : ℝ) ≤ (o : ℝ) - levelBound s o n δ := (rfl)

/-- Unbounded membership characterization of `efficientFeasibleSet` ($s \ge 1$, $\alpha > 0$,
$\delta \in (0, 1)$): nonnegativity of `levelBound` makes the $\lfloor o / (\alpha s) \rfloor$ cap
automatic. -/
theorem mem_efficientFeasibleSet_iff {s : ℕ} {α δ : ℝ} {o n : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    n ∈ efficientFeasibleSet s α δ o ↔
      1 ≤ n ∧ α * (s : ℝ) * (n : ℝ) ≤ (o : ℝ) - levelBound s o n δ := by
  rw [efficientFeasibleSet_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hn, hfeas⟩ ↦ ⟨⟨hn, ?_⟩, hfeas⟩⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hB_nn : 0 ≤ levelBound s o n δ := levelBound_nonneg hn hδ0 hδ1
  exact Nat.le_floor ((le_div_iff₀' (mul_pos hα0 hs_pos)).mpr (by linarith))

/-- For $1 \le s < o$, $\alpha \in (0, 1]$, and $\delta \in (0, 1)$, $n = 1$ belongs to
`efficientFeasibleSet`. -/
theorem one_mem_efficientFeasibleSet {s : ℕ} {α δ : ℝ} {o : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hso : s < o) :
    1 ∈ efficientFeasibleSet s α δ o := by
  rw [mem_efficientFeasibleSet_iff hs hα0 hδ0 hδ1]
  refine ⟨le_refl 1, ?_⟩
  rw [levelBound_one_bucket s o hδ0 hδ1, posPart_sub_natCast, Nat.cast_sub (by omega : s ≤ o),
    Nat.cast_one, mul_one]
  nlinarith [Nat.cast_nonneg (α := ℝ) s]

/-- Nonemptiness of `efficientFeasibleSet` when $1 \le s < o$, $\alpha \in (0, 1]$, and
$\delta \in (0, 1)$. -/
theorem efficientFeasibleSet_nonempty {s : ℕ} {α δ : ℝ} {o : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hso : s < o) :
    (efficientFeasibleSet s α δ o).Nonempty :=
  ⟨1, one_mem_efficientFeasibleSet hs hα0 hα1 hδ0 hδ1 hso⟩

/-- Maximal feasible bucket count $\max\{n \ge 1 : \alpha s n \le o - B(o, n, \delta)\}$ (defaulting
to $1$ if the feasible set is empty). -/
def efficientNextBuckets (s : ℕ) (α δ : ℝ) (o : ℕ) : ℕ :=
  if h : (efficientFeasibleSet s α δ o).Nonempty then (efficientFeasibleSet s α δ o).max' h else 1

theorem efficientNextBuckets_def (s : ℕ) (α δ : ℝ) (o : ℕ) :
    efficientNextBuckets s α δ o = if h : (efficientFeasibleSet s α δ o).Nonempty then
      (efficientFeasibleSet s α δ o).max' h else 1 := (rfl)

/-- Every level selected by `efficientNextBuckets` allocates at least one bucket. -/
theorem one_le_efficientNextBuckets (s : ℕ) (α δ : ℝ) (o : ℕ) :
    1 ≤ efficientNextBuckets s α δ o := by
  rw [efficientNextBuckets_def]; split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1).1
  · exact le_refl 1

/-- When $1 \le s < o$, $\alpha \in (0, 1]$, and $\delta \in (0, 1)$, `efficientNextBuckets` lies in
`efficientFeasibleSet`. -/
theorem efficientNextBuckets_mem_feasible {s : ℕ} {α δ : ℝ} {o : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hso : s < o) :
    efficientNextBuckets s α δ o ∈ efficientFeasibleSet s α δ o := by
  have hne := efficientFeasibleSet_nonempty hs hα0 hα1 hδ0 hδ1 hso
  simp only [efficientNextBuckets_def, hne, ↓reduceDIte]; exact Finset.max'_mem _ hne

/-- Any member of `efficientFeasibleSet` is bounded above by `efficientNextBuckets`. -/
theorem le_efficientNextBuckets {s : ℕ} {α δ : ℝ} {o n : ℕ}
    (hn : n ∈ efficientFeasibleSet s α δ o) : n ≤ efficientNextBuckets s α δ o := by
  have hne : (efficientFeasibleSet s α δ o).Nonempty := ⟨n, hn⟩
  simp only [efficientNextBuckets_def, hne, ↓reduceDIte]; exact Finset.le_max' _ n hn

/-- Direct maximality of `efficientNextBuckets` from $n \ge 1$ and the load constraint
$\alpha s n \le o - B(o, n, \delta)$ ($s \ge 1$, $\alpha > 0$, $\delta \in (0, 1)$). -/
theorem le_efficientNextBuckets_of_feasible {s : ℕ} {α δ : ℝ} {o n : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hn : 1 ≤ n)
    (hfeas : α * (s : ℝ) * (n : ℝ) ≤ (o : ℝ) - levelBound s o n δ) :
    n ≤ efficientNextBuckets s α δ o :=
  le_efficientNextBuckets ((mem_efficientFeasibleSet_iff hs hα0 hδ0 hδ1).mpr ⟨hn, hfeas⟩)

/-- Recursive list of `(plannedInput, bucketCount)` pairs produced by the efficient multilevel
construction starting from planned input `o`. -/
def efficientLevels (s : ℕ) (α δ : ℝ) (o : ℕ) : List (ℕ × ℕ) :=
  if h : s = 0 ∨ o ≤ s then [(o, 1)]
  else
    let n := efficientNextBuckets s α δ o
    have _hdec : Nat.floor (levelBound s o n δ) < o := by
      push Not at h
      have hle : Nat.floor (levelBound s o n δ) ≤ o - s := Nat.floor_le_of_le
        ((levelBound_le_posPart_sub s o n δ).trans_eq (posPart_sub_natCast o s))
      omega
    (o, n) :: efficientLevels s α δ (Nat.floor (levelBound s o n δ))
termination_by o

theorem efficientLevels_of_le {s : ℕ} {α δ : ℝ} {o : ℕ} (h : s = 0 ∨ o ≤ s) :
    efficientLevels s α δ o = [(o, 1)] := by rw [efficientLevels]; simp only [h, ↓reduceDIte]

theorem efficientLevels_of_gt {s : ℕ} {α δ : ℝ} {o : ℕ} (hs : 1 ≤ s) (hso : s < o) :
    efficientLevels s α δ o = (o, efficientNextBuckets s α δ o) ::
      efficientLevels s α δ (Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ)) := by
  have hnot : ¬ (s = 0 ∨ o ≤ s) := by push Not; omega
  rw [efficientLevels]; simp only [hnot, ↓reduceDIte]

/-- Number of levels $L \ge 1$ in the efficient multilevel table for $q$ keys. -/
def efficientDepth (s : ℕ) (α δ : ℝ) (q : ℕ) : ℕ := (efficientLevels s α δ q).length
theorem efficientDepth_def (s : ℕ) (α δ : ℝ) (q : ℕ) :
    efficientDepth s α δ q = (efficientLevels s α δ q).length := (rfl)

/-- Planned input budget $o_i$ at level $i \in \mathrm{Fin}\,L$ of the efficient construction. -/
def efficientPlannedInput (s : ℕ) (α δ : ℝ) (q : ℕ) (i : Fin (efficientDepth s α δ q)) : ℕ :=
  ((efficientLevels s α δ q)[i.1]'(by rw [← efficientDepth_def]; exact i.2)).1
theorem efficientPlannedInput_def (s : ℕ) (α δ : ℝ) (q : ℕ) (i : Fin (efficientDepth s α δ q)) :
    efficientPlannedInput s α δ q i =
      ((efficientLevels s α δ q)[i.1]'(by rw [← efficientDepth_def]; exact i.2)).1 := (rfl)

/-- Allocated bucket count $n_i$ at level $i \in \mathrm{Fin}\,L$ of the efficient construction. -/
def efficientBucketCounts (s : ℕ) (α δ : ℝ) (q : ℕ) (i : Fin (efficientDepth s α δ q)) : ℕ :=
  ((efficientLevels s α δ q)[i.1]'(by rw [← efficientDepth_def]; exact i.2)).2
theorem efficientBucketCounts_def (s : ℕ) (α δ : ℝ) (q : ℕ) (i : Fin (efficientDepth s α δ q)) :
    efficientBucketCounts s α δ q i =
      ((efficientLevels s α δ q)[i.1]'(by rw [← efficientDepth_def]; exact i.2)).2 := (rfl)

/-- Total slot capacity $C := \sum_{i=0}^{L-1} s \cdot n_i$ of the efficient multilevel table. -/
def efficientCapacity (s : ℕ) (α δ : ℝ) (q : ℕ) : ℕ :=
  ∑ i : Fin (efficientDepth s α δ q), s * efficientBucketCounts s α δ q i
theorem efficientCapacity_def (s : ℕ) (α δ : ℝ) (q : ℕ) :
    efficientCapacity s α δ q =
      ∑ i : Fin (efficientDepth s α δ q), s * efficientBucketCounts s α δ q i := (rfl)

/-- The efficient table always has at least one level. -/
theorem one_le_efficientDepth (s : ℕ) (α δ : ℝ) (q : ℕ) : 1 ≤ efficientDepth s α δ q := by
  rw [efficientDepth_def]
  by_cases h : s = 0 ∨ q ≤ s
  · rw [efficientLevels_of_le h]; simp
  · push Not at h; rw [efficientLevels_of_gt (Nat.pos_of_ne_zero h.1) h.2]; simp

instance instNeZeroEfficientDepth (s : ℕ) (α δ : ℝ) (q : ℕ) : NeZero (efficientDepth s α δ q) :=
  ⟨Nat.ne_of_gt (one_le_efficientDepth s α δ q)⟩

private lemma fst_head_efficientLevels (s : ℕ) (α δ : ℝ) (o : ℕ)
    (h0 : 0 < (efficientLevels s α δ o).length) : ((efficientLevels s α δ o)[0]'h0).1 = o := by
  by_cases h : s = 0 ∨ o ≤ s
  · simp [efficientLevels_of_le h]
  · push Not at h; simp [efficientLevels_of_gt (Nat.pos_of_ne_zero h.1) h.2]

/-- The initial planned input $o_0$ at the top level equals $q$. -/
@[simp]
theorem efficientPlannedInput_zero (s : ℕ) (α δ : ℝ) (q : ℕ) :
    efficientPlannedInput s α δ q 0 = q := by
  rw [efficientPlannedInput_def]; exact fst_head_efficientLevels s α δ q _

private lemma one_le_snd_mem_efficientLevels (s : ℕ) (α δ : ℝ) :
    ∀ o : ℕ, ∀ p ∈ efficientLevels s α δ o, 1 ≤ p.2 := by
  intro o; induction o using Nat.strong_induction_on with
  | ind o ih =>
    by_cases h : s = 0 ∨ o ≤ s
    · rw [efficientLevels_of_le h]; rintro p hp; rw [List.mem_singleton.mp hp]
    · push Not at h; rw [efficientLevels_of_gt (Nat.pos_of_ne_zero h.1) h.2]
      rintro p hp; rcases List.mem_cons.mp hp with rfl | htail
      · exact one_le_efficientNextBuckets s α δ o
      · have hle : Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ) ≤ o - s :=
          Nat.floor_le_of_le
            ((levelBound_le_posPart_sub s o _ δ).trans_eq (posPart_sub_natCast o s))
        exact ih _ (by omega) p htail

/-- Every level of the efficient multilevel table has at least one bucket. -/
theorem one_le_efficientBucketCounts (s : ℕ) (α δ : ℝ) (q : ℕ)
    (i : Fin (efficientDepth s α δ q)) : 1 ≤ efficientBucketCounts s α δ q i := by
  rw [efficientBucketCounts_def]
  exact one_le_snd_mem_efficientLevels s α δ q _ (List.getElem_mem _)

instance instNeZeroEfficientBucketCounts (s : ℕ) (α δ : ℝ) (q : ℕ)
    (i : Fin (efficientDepth s α δ q)) : NeZero (efficientBucketCounts s α δ q i) :=
  ⟨Nat.ne_of_gt (one_le_efficientBucketCounts s α δ q i)⟩

/-- Worst-case depth bound: for $s \ge 1$ and $q \ge 1$, each non-final level reduces the planned
input by at least $s$, so `efficientDepth s α δ q ≤ ⌈q / s⌉ = (q + s - 1) / s`. -/
theorem efficientDepth_le_ceil_div {s : ℕ} (α δ : ℝ) {q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) :
    efficientDepth s α δ q ≤ (q + s - 1) / s := by
  revert hq; induction q using Nat.strong_induction_on with
  | ind o ih =>
    intro ho; rw [efficientDepth_def]
    by_cases hle : o ≤ s
    · rw [efficientLevels_of_le (Or.inr hle), List.length_singleton]
      exact Nat.div_pos (by omega) (by omega)
    · have hso : s < o := Nat.lt_of_not_ge hle
      have ho'_le : Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ) ≤ o - s :=
        Nat.floor_le_of_le ((levelBound_le_posPart_sub s o _ δ).trans_eq (posPart_sub_natCast o s))
      rw [efficientLevels_of_gt hs hso, List.length_cons]
      rcases Nat.eq_zero_or_pos (Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ)) with
        ho'0 | ho'_pos
      · rw [ho'0, efficientLevels_of_le (Or.inr (Nat.zero_le s)), List.length_singleton]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by omega)
      · have hrec := ih _ (by omega) ho'_pos; rw [efficientDepth_def] at hrec
        calc (efficientLevels s α δ _).length + 1
          _ ≤ (Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ) + s - 1) / s + 1 :=
              Nat.add_le_add_right hrec 1
          _ = (Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ) + s - 1 + s) / s :=
              (Nat.add_div_right _ (by omega : 0 < s)).symm
          _ ≤ (o + s - 1) / s := Nat.div_le_div_right (by omega)

private lemma efficientLevels_step_aux {s : ℕ} (α δ : ℝ) (hs : 1 ≤ s) :
    ∀ (o idx : ℕ) (hlt : idx + 1 < (efficientLevels s α δ o).length),
      let p := (efficientLevels s α δ o)[idx]'(Nat.lt_of_succ_lt hlt)
      let p_next := (efficientLevels s α δ o)[idx + 1]'hlt
      s < p.1 ∧ p.2 = efficientNextBuckets s α δ p.1 ∧
        p_next.1 = Nat.floor (levelBound s p.1 p.2 δ) := by
  intro o; induction o using Nat.strong_induction_on with
  | ind o ih =>
    intro idx hlt
    by_cases hle : o ≤ s
    · rw [efficientLevels_of_le (Or.inr hle)] at hlt; simp at hlt
    · have hso : s < o := Nat.lt_of_not_ge hle
      have ho'_le : Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ) ≤ o - s :=
        Nat.floor_le_of_le ((levelBound_le_posPart_sub s o _ δ).trans_eq (posPart_sub_natCast o s))
      have hcons := efficientLevels_of_gt (α := α) (δ := δ) hs hso
      cases idx with
      | zero =>
        have hlen' : 0 < (efficientLevels s α δ
            (Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ))).length := by
          rw [← efficientDepth_def]; exact one_le_efficientDepth s α δ _
        have hp0 : ((efficientLevels s α δ o)[0]'(Nat.lt_of_succ_lt hlt)) =
            (o, efficientNextBuckets s α δ o) := by simp [hcons]
        have hp1 : ((efficientLevels s α δ o)[1]'hlt).1 =
            Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ) := by
          simpa [hcons] using fst_head_efficientLevels s α δ _ hlen'
        dsimp only; rw [hp0, hp1]; exact ⟨hso, rfl, rfl⟩
      | succ j =>
        have hlt' : j + 1 < (efficientLevels s α δ
            (Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ))).length := by
          rw [hcons, List.length_cons] at hlt; omega
        simpa [hcons] using ih _ (by omega) j hlt'

/-- **Stepwise invariants of the efficient construction**: at every non-final level $i$
($i + 1 < L$) with $s \ge 1$, $\alpha \in (0, 1)$, and $\delta \in (0, 1)$, $o_i > s$, $n_i$ is the
maximal feasible bucket count, $\alpha s n_i \le o_i - B(o_i, n_i, \delta)$,
$o_{i+1} = \lfloor B(o_i, n_i, \delta) \rfloor \le B(o_i, n_i, \delta)$, and
$o_{i+1} + s \le o_i$. -/
theorem efficientTable_step_props {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (i : Fin (efficientDepth s α δ q)) (hlt : i.1 + 1 < efficientDepth s α δ q) :
    s < efficientPlannedInput s α δ q i ∧
      efficientBucketCounts s α δ q i =
        efficientNextBuckets s α δ (efficientPlannedInput s α δ q i) ∧
      α * (s : ℝ) * (efficientBucketCounts s α δ q i : ℝ) ≤
        (efficientPlannedInput s α δ q i : ℝ) -
          levelBound s (efficientPlannedInput s α δ q i) (efficientBucketCounts s α δ q i) δ ∧
      efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ =
        Nat.floor (levelBound s (efficientPlannedInput s α δ q i)
          (efficientBucketCounts s α δ q i) δ) ∧
      (efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ : ℝ) ≤
        levelBound s (efficientPlannedInput s α δ q i) (efficientBucketCounts s α δ q i) δ ∧
      efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ + s ≤ efficientPlannedInput s α δ q i := by
  have hlt_len : i.1 + 1 < (efficientLevels s α δ q).length := by
    rw [← efficientDepth_def]; exact hlt
  rcases efficientLevels_step_aux α δ hs q i.1 hlt_len with ⟨hso_raw, hni_raw, ho_raw⟩
  have hso : s < efficientPlannedInput s α δ q i := by rw [efficientPlannedInput_def]; exact hso_raw
  have hni : efficientBucketCounts s α δ q i =
      efficientNextBuckets s α δ (efficientPlannedInput s α δ q i) := by
    rw [efficientBucketCounts_def, efficientPlannedInput_def]; exact hni_raw
  have ho_next : efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ =
      Nat.floor (levelBound s (efficientPlannedInput s α δ q i)
        (efficientBucketCounts s α δ q i) δ) := by
    rw [efficientPlannedInput_def, efficientPlannedInput_def, efficientBucketCounts_def]
    exact ho_raw
  have hmem := hni ▸ efficientNextBuckets_mem_feasible hs hα0 hα1.le hδ0 hδ1 hso
  have hfeas := ((mem_efficientFeasibleSet_iff hs hα0 hδ0 hδ1).mp hmem).2
  have hB_nn : 0 ≤ levelBound s (efficientPlannedInput s α δ q i)
      (efficientBucketCounts s α δ q i) δ :=
    levelBound_nonneg (one_le_efficientBucketCounts s α δ q i) hδ0 hδ1
  have hsub : efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ ≤
      efficientPlannedInput s α δ q i - s := by
    rw [ho_next]
    exact Nat.floor_le_of_le
      ((levelBound_le_posPart_sub _ _ _ _).trans_eq (posPart_sub_natCast _ _))
  exact ⟨hso, hni, hfeas, ho_next, ho_next ▸ Nat.floor_le hB_nn, by omega⟩

/-- Planned inputs $o_i$ decrease by at least $s$ at each non-final step ($s \ge 1$) and hence form
an antitone sequence. -/
theorem efficientPlannedInput_antitone {s : ℕ} (α δ : ℝ) (q : ℕ) (hs : 1 ≤ s) :
    Antitone (efficientPlannedInput s α δ q) := by
  let f : ℕ → ℕ := fun k ↦
    if hk : k < efficientDepth s α δ q then efficientPlannedInput s α δ q ⟨k, hk⟩ else 0
  have hf : Antitone f := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [f]
    by_cases hk1 : k + 1 < efficientDepth s α δ q
    · have hk0 : k < efficientDepth s α δ q := Nat.lt_of_succ_lt hk1
      simp only [hk1, hk0, ↓reduceDIte]
      have hk1_len : k + 1 < (efficientLevels s α δ q).length := by
        rw [← efficientDepth_def]; exact hk1
      rcases efficientLevels_step_aux α δ hs q k hk1_len with ⟨hso, _, ho_next⟩
      rw [efficientPlannedInput_def, efficientPlannedInput_def]; dsimp only
      have hle : ((efficientLevels s α δ q)[k + 1]'hk1_len).1 ≤
          ((efficientLevels s α δ q)[k]'(Nat.lt_of_succ_lt hk1_len)).1 - s := by
        rw [ho_next]
        exact Nat.floor_le_of_le
          ((levelBound_le_posPart_sub _ _ _ _).trans_eq (posPart_sub_natCast _ _))
      omega
    · simp only [hk1, ↓reduceDIte]; exact Nat.zero_le _
  intro i j hij; simpa [f, i.2, j.2] using hf hij

private lemma efficientLevels_last_aux {s : ℕ} (α δ : ℝ) (hs : 1 ≤ s) :
    ∀ (o : ℕ) (hL : (efficientLevels s α δ o).length - 1 < (efficientLevels s α δ o).length),
      ((efficientLevels s α δ o)[(efficientLevels s α δ o).length - 1]'hL).1 ≤ s ∧
        ((efficientLevels s α δ o)[(efficientLevels s α δ o).length - 1]'hL).2 = 1 := by
  intro o; induction o using Nat.strong_induction_on with
  | ind o ih =>
    intro hL
    by_cases hle : o ≤ s
    · simp [efficientLevels_of_le (Or.inr hle), hle]
    · have hso : s < o := Nat.lt_of_not_ge hle
      let o' := Nat.floor (levelBound s o (efficientNextBuckets s α δ o) δ)
      have ho'_le : o' ≤ o - s :=
        Nat.floor_le_of_le ((levelBound_le_posPart_sub s o _ δ).trans_eq (posPart_sub_natCast o s))
      have hcons := efficientLevels_of_gt (α := α) (δ := δ) hs hso
      have hlen' : 1 ≤ (efficientLevels s α δ o').length := by
        rw [← efficientDepth_def]; exact one_le_efficientDepth s α δ o'
      have hidx : (efficientLevels s α δ o).length - 1 =
          (efficientLevels s α δ o').length - 1 + 1 := by
        rw [hcons, List.length_cons, Nat.add_sub_cancel]; exact (Nat.sub_add_cancel hlen').symm
      have hget : ∀ (k : ℕ) (hk : k < (efficientLevels s α δ o).length),
          k = (efficientLevels s α δ o').length - 1 + 1 →
          ((efficientLevels s α δ o)[k]'hk) =
            ((efficientLevels s α δ o')[(efficientLevels s α δ o').length - 1]'
              (Nat.sub_lt hlen' zero_lt_one)) := by rintro _ hk rfl; simp [hcons, o']
      rw [hget _ hL hidx]; exact ih o' (by omega) (Nat.sub_lt hlen' zero_lt_one)

/-- **Final-level invariants of the efficient construction**: for $s \ge 1$, the terminal level
$L - 1$ has planned input $o_{L-1} \le s$ and allocates a single bucket $n_{L-1} = 1$. -/
theorem efficientTable_last_props {s : ℕ} (α δ : ℝ) (q : ℕ) (hs : 1 ≤ s) :
    let hlast : efficientDepth s α δ q - 1 < efficientDepth s α δ q :=
      Nat.sub_lt (one_le_efficientDepth s α δ q) zero_lt_one
    efficientPlannedInput s α δ q ⟨efficientDepth s α δ q - 1, hlast⟩ ≤ s ∧
      efficientBucketCounts s α δ q ⟨efficientDepth s α δ q - 1, hlast⟩ = 1 := by
  intro hlast; rw [efficientPlannedInput_def, efficientBucketCounts_def]
  have hlen : (efficientLevels s α δ q).length - 1 < (efficientLevels s α δ q).length := by
    rw [← efficientDepth_def]; exact hlast
  simpa [efficientDepth_def] using efficientLevels_last_aux α δ hs q hlen

/-! ### 2. Capacity, High-Probability Storage, Load Factor, and Active-Level Tail -/

/-- Cascade success event for the efficient multilevel table: every non-final level $i$ ($i + 1 <
L$) has overflow at most $o_{i+1}$. -/
def EfficientCascadeGood {Ω : Type*} (s : ℕ) (α δ : ℝ) (q : ℕ)
    (h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i))
    (ω : Ω) : Prop :=
  ∀ (i : Fin (efficientDepth s α δ q)) (hlt : i.1 + 1 < efficientDepth s α δ q),
    levelOverflow s (efficientBucketCounts s α δ q) h ω i ≤
      efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩

theorem efficientCascadeGood_def {Ω : Type*} (s : ℕ) (α δ : ℝ) (q : ℕ)
    (h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i))
    (ω : Ω) : EfficientCascadeGood s α δ q h ω =
      ∀ (i : Fin (efficientDepth s α δ q)) (hlt : i.1 + 1 < efficientDepth s α δ q),
        levelOverflow s (efficientBucketCounts s α δ q) h ω i ≤
          efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ := (rfl)

theorem efficientCascadeGood_iff {Ω : Type*} {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {ω : Ω} : EfficientCascadeGood s α δ q h ω ↔
      ∀ (i : Fin (efficientDepth s α δ q)) (hlt : i.1 + 1 < efficientDepth s α δ q),
        levelOverflow s (efficientBucketCounts s α δ q) h ω i ≤
          efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ := Iff.rfl

/-- On `EfficientCascadeGood`, the number of incoming keys reaching each level $i$ never exceeds its
planned input $o_i$. -/
theorem EfficientCascadeGood.card_cascadeIncoming_le {Ω : Type*} {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {ω : Ω} (hgood : EfficientCascadeGood s α δ q h ω) :
    ∀ i : Fin (efficientDepth s α δ q),
      (cascadeIncoming s (efficientBucketCounts s α δ q) h ω i.1).card ≤
        efficientPlannedInput s α δ q i := by
  have hind : ∀ (idx : ℕ) (hlt : idx < efficientDepth s α δ q),
      (cascadeIncoming s (efficientBucketCounts s α δ q) h ω idx).card ≤
        efficientPlannedInput s α δ q ⟨idx, hlt⟩
    | 0, hlt => by
      have h0 : (⟨0, hlt⟩ : Fin (efficientDepth s α δ q)) = 0 := rfl
      rw [cascadeIncoming_zero, Finset.card_univ, Fintype.card_fin, h0, efficientPlannedInput_zero]
    | idx + 1, hlt => by
      have hprev : idx < efficientDepth s α δ q := Nat.lt_of_succ_lt hlt
      have heq := levelOverflow_eq_card_cascadeIncoming_succ s (efficientBucketCounts s α δ q)
        h ω ⟨idx, hprev⟩
      dsimp only at heq; rw [← heq]; exact hgood ⟨idx, hprev⟩ hlt
  exact fun i ↦ hind i.1 i.2

/-- On `EfficientCascadeGood` ($s \ge 1$), the final level receives at most $s$ keys into a bucket
of capacity $s$, so no terminal overflow occurs. -/
theorem EfficientCascadeGood.not_terminalOverflow {Ω : Type*} {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {ω : Ω} (hs : 1 ≤ s) (hgood : EfficientCascadeGood s α δ q h ω) :
    ¬ TerminalOverflow s (efficientBucketCounts s α δ q) h ω := by
  rw [not_terminalOverflow_iff_card_eq_zero]
  have hL : 1 ≤ efficientDepth s α δ q := one_le_efficientDepth s α δ q
  let ilast : Fin (efficientDepth s α δ q) :=
    ⟨efficientDepth s α δ q - 1, Nat.sub_lt hL zero_lt_one⟩
  have hcard_le : (cascadeIncoming s (efficientBucketCounts s α δ q) h ω ilast.1).card ≤ s :=
    (hgood.card_cascadeIncoming_le ilast).trans (efficientTable_last_props α δ q hs).1
  let S := cascadeIncoming s (efficientBucketCounts s α δ q) h ω ilast.1
  have hov := levelOverflow_eq_singleLevelOverflow_restrict s (efficientBucketCounts s α δ q)
    h ω ilast S.equivFin.symm
  have hle_zero : levelOverflow s (efficientBucketCounts s α δ q) h ω ilast ≤ 0 := by
    rw [hov]; exact (singleLevelOverflow_le_sub s _ ω).trans (Nat.sub_eq_zero_of_le hcard_le).le
  have heq := levelOverflow_eq_card_cascadeIncoming_succ s (efficientBucketCounts s α δ q) h ω ilast
  have hsucc : ilast.1 + 1 = efficientDepth s α δ q := Nat.sub_add_cancel hL
  rw [hsucc] at heq; omega

/-- On `EfficientCascadeGood` ($s \ge 1$), all $q$ keys are stored in the table. -/
theorem EfficientCascadeGood.totalStoredCount_eq {Ω : Type*} {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {ω : Ω} (hs : 1 ≤ s) (hgood : EfficientCascadeGood s α δ q h ω) :
    totalStoredCount s (efficientBucketCounts s α δ q) h ω = q :=
  totalStoredCount_eq_of_not_terminalOverflow (hgood.not_terminalOverflow hs)

/-- **Prefix telescoping capacity bound**: for any level index $k < L$ with $s \ge 1$,
$\alpha \in (0, 1)$, and $\delta \in (0, 1)$, $\sum_{i < k} s n_i \le (q - o_k) / \alpha$. -/
theorem sum_lt_efficientBucketCounts_le {s : ℕ} {α δ : ℝ} {q k : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk : k < efficientDepth s α δ q) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (efficientDepth s α δ q) ↦ i.1 < k),
      (s : ℝ) * (efficientBucketCounts s α δ q i : ℝ)) ≤
      ((q : ℝ) - (efficientPlannedInput s α δ q ⟨k, hk⟩ : ℝ)) / α := by
  induction k with
  | zero =>
    have hemp : (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦ i.1 < 0) = ∅ := by
      ext i; simp
    have h0 : (⟨0, hk⟩ : Fin (efficientDepth s α δ q)) = 0 := rfl
    rw [hemp, Finset.sum_empty, h0, efficientPlannedInput_zero, sub_self, zero_div]
  | succ m ih =>
    have hm : m < efficientDepth s α δ q := Nat.lt_of_succ_lt hk
    let im : Fin (efficientDepth s α δ q) := ⟨m, hm⟩
    have hfilt : (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦ i.1 < m + 1) =
        insert im (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦ i.1 < m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, im]; omega
    have hnotmem : im ∉ Finset.univ.filter (fun i : Fin (efficientDepth s α δ q) ↦ i.1 < m) := by
      simp [im]
    rcases efficientTable_step_props hs hα0 hα1 hδ0 hδ1 im hk with ⟨_, _, hfeas, _, hfloor, _⟩
    have hstep : (s : ℝ) * (efficientBucketCounts s α δ q im : ℝ) ≤
        ((efficientPlannedInput s α δ q im : ℝ) -
          (efficientPlannedInput s α δ q ⟨m + 1, hk⟩ : ℝ)) / α :=
      (le_div_iff₀' hα0).mpr (by linarith)
    rw [hfilt, Finset.sum_insert hnotmem]
    calc (s : ℝ) * (efficientBucketCounts s α δ q im : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (efficientDepth s α δ q) ↦ i.1 < m),
            (s : ℝ) * (efficientBucketCounts s α δ q i : ℝ)
      _ ≤ ((efficientPlannedInput s α δ q im : ℝ) -
            (efficientPlannedInput s α δ q ⟨m + 1, hk⟩ : ℝ)) / α +
          ((q : ℝ) - (efficientPlannedInput s α δ q im : ℝ)) / α := add_le_add hstep (ih hm)
      _ = ((q : ℝ) - (efficientPlannedInput s α δ q ⟨m + 1, hk⟩ : ℝ)) / α := by ring

/-- **Deterministic total capacity bound**: for $s \ge 1$, $\alpha \in (0, 1)$, and
$\delta \in (0, 1)$, $C \le (q - o_{L-1}) / \alpha + s$. -/
theorem efficientTable_capacity_le {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let hlast : efficientDepth s α δ q - 1 < efficientDepth s α δ q :=
      Nat.sub_lt (one_le_efficientDepth s α δ q) zero_lt_one
    (efficientCapacity s α δ q : ℝ) ≤
      ((q : ℝ) - (efficientPlannedInput s α δ q ⟨efficientDepth s α δ q - 1, hlast⟩ : ℝ)) / α +
        (s : ℝ) := by
  intro hlast
  let ilast : Fin (efficientDepth s α δ q) := ⟨efficientDepth s α δ q - 1, hlast⟩
  have huniv : (Finset.univ : Finset (Fin (efficientDepth s α δ q))) =
      insert ilast (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
        i.1 < efficientDepth s α δ q - 1) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, ilast]
    exact (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2)).symm
  have hnotmem : ilast ∉ Finset.univ.filter (fun i : Fin (efficientDepth s α δ q) ↦
      i.1 < efficientDepth s α δ q - 1) := by simp [ilast]
  have hcap_cast : (efficientCapacity s α δ q : ℝ) =
      ∑ i : Fin (efficientDepth s α δ q), (s : ℝ) * (efficientBucketCounts s α δ q i : ℝ) := by
    rw [efficientCapacity_def, Nat.cast_sum]; simp_rw [Nat.cast_mul]
  rw [hcap_cast, huniv, Finset.sum_insert hnotmem, (efficientTable_last_props α δ q hs).2,
    Nat.cast_one, mul_one]
  linarith [sum_lt_efficientBucketCounts_le hs hα0 hα1 hδ0 hδ1 hlast]

/-- **Single-level conditioned overflow tail bound**: for any incoming set $S \subseteq
\mathrm{Fin}\,q$ of size $|S| \le o$, $m \ge 1$ buckets of capacity $s$, and $\delta \in (0, 1)$,
the canonical probability that `stepCascadedKeys s m S` exceeds $\lfloor B(o, m, \delta) \rfloor$
is at most $\delta$. -/
theorem canonicalSingleLevelMeasure_real_card_stepCascadedKeys_gt_le
    {q s o m : ℕ} {δ : ℝ} {S : Finset (Fin q)}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : S.card ≤ o) :
    (canonicalSingleLevelMeasure q m).real
      {x : CanonicalSingleLevelSpace q m |
        Nat.floor (levelBound s o m δ) < (stepCascadedKeys s m S x).card} ≤ δ := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hhS := isUniformHashFamily_canonical_restrict hm S e
  have hho := isUniformHashFamily_canonical o hm
  have hB_nn : 0 ≤ levelBound s o m δ := levelBound_nonneg hm hδ0 hδ1
  have hset : {x : CanonicalSingleLevelSpace q m |
      Nat.floor (levelBound s o m δ) < (stepCascadedKeys s m S x).card} =
      {x | levelBound s o m δ < (singleLevelOverflow s (fun j y ↦ y (e j).1) x : ℝ)} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, card_stepCascadedKeys_eq_singleLevelOverflow s m S e,
      Nat.floor_lt hB_nn]
  rw [hset]
  exact (measureReal_gt_singleLevelOverflow_le_of_le s hhS hho hS (levelBound s o m δ)).trans
    (measureReal_gt_levelBound_le hho hδ0 hδ1)

/-- Number of non-final levels $L^* \le L - 1$ whose planned next input $o_{i+1}$ lies strictly
below the deterministic cap $o_i - s$. -/
def efficientActiveLevels (s : ℕ) (α δ : ℝ) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
    ∃ hlt : i.1 + 1 < efficientDepth s α δ q,
      efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ <
        efficientPlannedInput s α δ q i - s).card

theorem efficientActiveLevels_def (s : ℕ) (α δ : ℝ) (q : ℕ) :
    efficientActiveLevels s α δ q =
      (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
        ∃ hlt : i.1 + 1 < efficientDepth s α δ q,
          efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ <
            efficientPlannedInput s α δ q i - s).card := (rfl)

/-- The active-level count $L^*$ never exceeds $L - 1$. -/
theorem efficientActiveLevels_le (s : ℕ) (α δ : ℝ) (q : ℕ) :
    efficientActiveLevels s α δ q ≤ efficientDepth s α δ q - 1 := by
  have hL := one_le_efficientDepth s α δ q
  let ilast : Fin (efficientDepth s α δ q) :=
    ⟨efficientDepth s α δ q - 1, Nat.sub_lt hL zero_lt_one⟩
  rw [efficientActiveLevels_def]
  refine (Finset.card_le_card (t := Finset.univ.erase ilast) fun i hi ↦ ?_).trans ?_
  · rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, _⟩
    exact Finset.mem_erase.mpr ⟨fun heq ↦ by rw [heq] at hlt; dsimp [ilast] at hlt; omega,
      Finset.mem_univ i⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ ilast), Finset.card_univ, Fintype.card_fin]

/-- **Refined active-level success probability**: levels with $o_{i+1} = o_i - s$ satisfy their
overflow bound with zero failure probability, so `EfficientCascadeGood` holds with probability at
least $(1 - \delta)^{L^*} \ge 1 - L^* \delta$ and fails with probability at most $L^* \delta$. -/
theorem efficientTable_success_prob_ge_activeLevels {Ω : Type*} [MeasurableSpace Ω]
    {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {P : Measure Ω} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hh : IsRandomOracleHash (efficientBucketCounts s α δ q) h P) :
    (1 - δ) ^ efficientActiveLevels s α δ q ≤ P.real {ω | EfficientCascadeGood s α δ q h ω} ∧
      1 - (efficientActiveLevels s α δ q : ℝ) * δ ≤ (1 - δ) ^ efficientActiveLevels s α δ q ∧
      P.real {ω | ¬ EfficientCascadeGood s α δ q h ω} ≤
        (efficientActiveLevels s α δ q : ℝ) * δ := by
  classical
  let actPred : Fin (efficientDepth s α δ q) → Prop := fun i ↦
    ∃ hlt : i.1 + 1 < efficientDepth s α δ q,
      efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ < efficientPlannedInput s α δ q i - s
  let δ_vec : Fin (efficientDepth s α δ q) → ℝ := fun i ↦ if actPred i then δ else 0
  let inv : ℕ → Finset (Fin q) → Prop := fun idx S ↦
    ∀ hlt : idx < efficientDepth s α δ q, S.card ≤ efficientPlannedInput s α δ q ⟨idx, hlt⟩
  let good : (i : Fin (efficientDepth s α δ q)) → Finset (Fin q) →
      (Fin q → Fin (efficientBucketCounts s α δ q i)) → Prop := fun i S x ↦
    ∀ hlt : i.1 + 1 < efficientDepth s α δ q,
      (stepCascadedKeys s (efficientBucketCounts s α δ q i) S x).card ≤
        efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩
  have h0 : inv 0 Finset.univ := fun hlt ↦ by
    have hz : (⟨0, hlt⟩ : Fin (efficientDepth s α δ q)) = 0 := rfl; simp [hz]
  have hstep : ∀ (i : Fin (efficientDepth s α δ q)) (S : Finset (Fin q))
      (x : Fin q → Fin (efficientBucketCounts s α δ q i)),
      inv i.1 S → good i S x →
        inv (i.1 + 1) (stepCascadedKeys s (efficientBucketCounts s α δ q i) S x) :=
    fun _ _ _ _ hg hlt ↦ hg hlt
  have hbad : ∀ (i : Fin (efficientDepth s α δ q)) (S : Finset (Fin q)), inv i.1 S →
      (canonicalSingleLevelMeasure q (efficientBucketCounts s α δ q i)).real
        {x | ¬ good i S x} ≤ δ_vec i := by
    intro i S hinv
    let _ := isProbabilityMeasure_canonicalSingleLevelMeasure q (hh.one_le i)
    by_cases hlt : i.1 + 1 < efficientDepth s α δ q
    · rcases efficientTable_step_props hs hα0 hα1 hδ0 hδ1 i hlt with
        ⟨_, _, _, ho_floor, _, ho_add⟩
      by_cases hact : actPred i
      · simp only [δ_vec, hact, ↓reduceIte]
        have hset : {x : Fin q → Fin (efficientBucketCounts s α δ q i) | ¬ good i S x} =
            {x | Nat.floor (levelBound s (efficientPlannedInput s α δ q i)
              (efficientBucketCounts s α δ q i) δ) <
              (stepCascadedKeys s (efficientBucketCounts s α δ q i) S x).card} := by
          ext x; simp only [Set.mem_ofPred_eq, good, not_forall, not_le]
          exact ⟨fun ⟨_, hx⟩ ↦ ho_floor ▸ hx, fun hx ↦ ⟨hlt, ho_floor.symm ▸ hx⟩⟩
        rw [hset]
        exact canonicalSingleLevelMeasure_real_card_stepCascadedKeys_gt_le
          (hh.one_le i) hδ0 hδ1 (hinv i.2)
      · simp only [δ_vec, hact, ↓reduceIte]
        have ho_eq : efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ =
            efficientPlannedInput s α δ q i - s := by
          have hge := Nat.le_of_not_lt fun h ↦ hact ⟨hlt, h⟩; omega
        have hemp : {x : Fin q → Fin (efficientBucketCounts s α δ q i) | ¬ good i S x} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, good]
          exact fun _ ↦ ((card_stepCascadedKeys_eq_singleLevelOverflow s
            (efficientBucketCounts s α δ q i) S S.equivFin.symm x).trans_le
            ((singleLevelOverflow_le_sub s _ x).trans
              (Nat.sub_le_sub_right (hinv i.2) s))).trans_eq ho_eq.symm
        rw [hemp]; simp
    · have hemp : {x : Fin q → Fin (efficientBucketCounts s α δ q i) | ¬ good i S x} = ∅ := by
        ext x; simp [good, hlt]
      simp only [hemp, measureReal_empty]; dsimp [δ_vec]; split_ifs <;> positivity
  have hchain := hh.measureReal_cascade_chain_ge inv good δ_vec
    (fun i ↦ by dsimp [δ_vec]; split_ifs <;> exact ⟨by linarith, by linarith⟩) h0 hbad hstep
  have hprod : ∏ i : Fin (efficientDepth s α δ q), (1 - δ_vec i) =
      (1 - δ) ^ efficientActiveLevels s α δ q := by
    have hfun : (fun i : Fin (efficientDepth s α δ q) ↦ 1 - δ_vec i) =
        fun i ↦ if actPred i then 1 - δ else 1 := by ext i; dsimp [δ_vec]; split_ifs <;> ring
    rw [hfun, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
  have hevent : {ω | ∀ i : Fin (efficientDepth s α δ q),
      good i (cascadeIncoming s (efficientBucketCounts s α δ q) h ω i.1) (fun k ↦ h i k ω)} =
      {ω | EfficientCascadeGood s α δ q h ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, efficientCascadeGood_iff, good]
    exact forall_congr' fun i ↦ forall_congr' fun hlt ↦ by
      rw [levelOverflow_eq_card_cascadeIncoming_succ, cascadeIncoming_succ_fin]
  rw [hprod, hevent] at hchain
  have hbern := one_sub_mul_le_pow_sub hδ0.le hδ1.le (efficientActiveLevels s α δ q)
  have hcompl : {ω | ¬ EfficientCascadeGood s α δ q h ω} =
      {ω | EfficientCascadeGood s α δ q h ω}ᶜ := rfl
  exact ⟨hchain.2.1, hbern, by rw [hcompl, hchain.2.2]; linarith [hchain.2.1, hbern]⟩

/-- **High-probability cascade success for the efficient multilevel table**: for $s \ge 1$,
$\alpha \in (0, 1)$, and $\delta \in (0, 1)$, `EfficientCascadeGood` holds with probability at
least $(1 - \delta)^{L - 1} \ge 1 - (L - 1)\delta$ (and has strictly positive probability). -/
theorem efficientTable_success_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {P : Measure Ω} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hh : IsRandomOracleHash (efficientBucketCounts s α δ q) h P) :
    (1 - δ) ^ (efficientDepth s α δ q - 1) ≤ P.real {ω | EfficientCascadeGood s α δ q h ω} ∧
      1 - ((efficientDepth s α δ q - 1 : ℕ) : ℝ) * δ ≤
        (1 - δ) ^ (efficientDepth s α δ q - 1) ∧
      0 < P.real {ω | EfficientCascadeGood s α δ q h ω} := by
  have hact := (efficientTable_success_prob_ge_activeLevels hs hα0 hα1 hδ0 hδ1 hh).1
  have hpow := pow_le_pow_of_le_one (a := 1 - δ) (by linarith) (by linarith)
    (efficientActiveLevels_le s α δ q)
  have hpos : 0 < (1 - δ) ^ (efficientDepth s α δ q - 1) := pow_pos (by linarith) _
  exact ⟨hpow.trans hact, one_sub_mul_le_pow_sub hδ0.le hδ1.le _, hpos.trans_le (hpow.trans hact)⟩

/-- **Realized slot load factor chain on `EfficientCascadeGood`**: for $s \ge 1$, $q \ge 1$,
$\alpha \in (0, 1)$, and $\delta \in (0, 1)$, every successful run stores all $q$ keys and achieves
$q / C \ge q \alpha / (q - o_{L-1} + \alpha s) \ge \alpha / (1 + \alpha s / q) \ge
\alpha - s / q$. -/
theorem efficientTable_loadFactor_ge {Ω : Type*} {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {ω : Ω} (hs : 1 ≤ s) (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgood : EfficientCascadeGood s α δ q h ω) :
    let hlast : efficientDepth s α δ q - 1 < efficientDepth s α δ q :=
      Nat.sub_lt (one_le_efficientDepth s α δ q) zero_lt_one
    let o_last := efficientPlannedInput s α δ q ⟨efficientDepth s α δ q - 1, hlast⟩
    let C := efficientCapacity s α δ q
    (totalStoredCount s (efficientBucketCounts s α δ q) h ω : ℝ) / (C : ℝ) = (q : ℝ) / (C : ℝ) ∧
      (q : ℝ) * α / ((q : ℝ) - (o_last : ℝ) + α * (s : ℝ)) ≤ (q : ℝ) / (C : ℝ) ∧
      α / (1 + α * (s : ℝ) / (q : ℝ)) ≤ (q : ℝ) * α / ((q : ℝ) - (o_last : ℝ) + α * (s : ℝ)) ∧
      α - (s : ℝ) / (q : ℝ) ≤ α / (1 + α * (s : ℝ) / (q : ℝ)) := by
  intro hlast o_last C
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hC_pos : (0 : ℝ) < (C : ℝ) := by
    have h0_le : s * efficientBucketCounts s α δ q 0 ≤ C := by
      dsimp only [C]; rw [efficientCapacity_def]
      exact Finset.single_le_sum (f := fun i : Fin (efficientDepth s α δ q) ↦
        s * efficientBucketCounts s α δ q i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    exact_mod_cast lt_of_lt_of_le zero_lt_one
      ((Nat.mul_le_mul hs (one_le_efficientBucketCounts s α δ q 0)).trans h0_le)
  have ho_le_q : (o_last : ℝ) ≤ (q : ℝ) := by
    have hant := efficientPlannedInput_antitone α δ q hs (Fin.zero_le ⟨_, hlast⟩)
    rw [efficientPlannedInput_zero] at hant; exact_mod_cast hant
  have hD_pos : 0 < (q : ℝ) - (o_last : ℝ) + α * (s : ℝ) := by nlinarith
  have hcap := efficientTable_capacity_le (q := q) hs hα0 hα1 hδ0 hδ1
  have hstep1 : (q : ℝ) * α / ((q : ℝ) - (o_last : ℝ) + α * (s : ℝ)) ≤ (q : ℝ) / (C : ℝ) := by
    rw [div_le_div_iff₀ hD_pos hC_pos]
    have hmul : (C : ℝ) * α ≤ (q : ℝ) - (o_last : ℝ) + α * (s : ℝ) := by
      have hc' := mul_le_mul_of_nonneg_right hcap hα0.le
      have hrhs : (((q : ℝ) - (o_last : ℝ)) / α + (s : ℝ)) * α =
          (q : ℝ) - (o_last : ℝ) + α * (s : ℝ) := by rw [add_mul, div_mul_cancel₀ _ hα0.ne']; ring
      linarith
    linarith [mul_le_mul_of_nonneg_left hmul hq_pos.le]
  have hdenom2_pos : 0 < 1 + α * (s : ℝ) / (q : ℝ) := by positivity
  have hstep2 : α / (1 + α * (s : ℝ) / (q : ℝ)) ≤
      (q : ℝ) * α / ((q : ℝ) - (o_last : ℝ) + α * (s : ℝ)) := by
    rw [div_le_div_iff₀ hdenom2_pos hD_pos]
    have hrew : (q : ℝ) * α * (1 + α * (s : ℝ) / (q : ℝ)) = α * ((q : ℝ) + α * (s : ℝ)) := by
      field_simp [hq_pos.ne']
    rw [hrew]; nlinarith [Nat.cast_nonneg (α := ℝ) o_last]
  have hstep3 : α - (s : ℝ) / (q : ℝ) ≤ α / (1 + α * (s : ℝ) / (q : ℝ)) := by
    rw [le_div_iff₀ hdenom2_pos]
    have h1_nn : 0 ≤ (1 - α ^ 2) * ((s : ℝ) / (q : ℝ)) :=
      mul_nonneg (by nlinarith) (by positivity)
    have h2_nn : 0 ≤ α * ((s : ℝ) / (q : ℝ)) ^ 2 := by positivity
    have hid : (α - (s : ℝ) / (q : ℝ)) * (1 + α * (s : ℝ) / (q : ℝ)) =
        α - (1 - α ^ 2) * ((s : ℝ) / (q : ℝ)) - α * ((s : ℝ) / (q : ℝ)) ^ 2 := by ring
    linarith
  exact ⟨by rw [hgood.totalStoredCount_eq hs], hstep1, hstep2, hstep3⟩

end Papers.arxiv_2609_39233

end
