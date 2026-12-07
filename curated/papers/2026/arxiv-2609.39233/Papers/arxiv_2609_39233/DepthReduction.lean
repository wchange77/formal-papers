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

public import Papers.arxiv_2609_39233.EfficientTable

/-!
# Depth Truncation, Sub-Planned Feed Monotonicity, and Framed Multitable

Formalizes early cascade tail truncation via a two-level wrap-up pair (,
, , `Multitable.tex:967-1011`) and the
arbitrary sub-planned feed monotonicity and two-stage framed multitable locality construction
(, `Multitable.tex:1443-1468`) of Maksym Petkus, *MultiTable: A Faster Hash
Table at any Physical Load Factor up to and Including One* (`arXiv:2609.39233v1`).

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - , ,
    (`Multitable.tex:967-1011`): `exists_levelBound_lt_add_one`, `shortCircuitBuckets`,
    `one_le_shortCircuitBuckets`, `levelBound_shortCircuitBuckets_lt`, `shortCircuitBuckets_le`,
    `shortCircuitBucketCounts`, `shortCircuitCapacity`, `shortCircuit_depth_le`,
    `ShortCircuitCascadeGood`, `shortCircuit_capacity_le`, `shortCircuit_success_prob_ge`,
    `shortCircuit_capacity_and_success_prob`.
  -  (`Multitable.tex:1443-1468`): `IsRandomOracleHash.comp_injective`,
    `IsRandomOracleHash.restrict_finset`, `SubfeedCascadeGood`,
    `efficientTable_subfeed_success_prob_ge`, `efficientTable_subset_success_prob_ge`,
    `framedLoadTarget`, `framed_efficientCapacity_le`, `measureReal_exists_bucketOccupancy_gt_le`,
    `CanonicalFramedSpace`, `canonicalFramedMeasure`, `framedRoutedKeys`, `framedCascadeHash`,
    `FramedTableGood`, `framedTable_capacity_and_success_prob`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

private lemma no_terminalOverflow_of_last_le {Ω : Type*} {q L s : ℕ} {n : Fin L → ℕ}
    {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {ω : Ω} (hL : 1 ≤ L)
    (hcard : (cascadeIncoming s n h ω (L - 1)).card ≤ s) :
    ¬ TerminalOverflow s n h ω ∧ totalStoredCount s n h ω = q := by
  have hno : ¬ TerminalOverflow s n h ω := by
    rw [not_terminalOverflow_iff_card_eq_zero]
    let ilast : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
    let S := cascadeIncoming s n h ω ilast.1
    have hov := levelOverflow_eq_singleLevelOverflow_restrict s n h ω ilast S.equivFin.symm
    have hle0 : levelOverflow s n h ω ilast ≤ 0 := by
      rw [hov]; exact (singleLevelOverflow_le_sub s _ ω).trans (Nat.sub_eq_zero_of_le hcard).le
    have heq := levelOverflow_eq_card_cascadeIncoming_succ s n h ω ilast
    rw [show ilast.1 + 1 = L from Nat.sub_add_cancel hL] at heq
    exact Nat.eq_zero_of_le_zero (heq ▸ hle0)
  exact ⟨hno, totalStoredCount_eq_of_not_terminalOverflow hno⟩

/-! ### 1. Depth Truncation via Minimal Wrap-Up Bucket Allocation -/

/-- For $s \ge 1$, $\delta > 0$, and any planned input $o$, there exists $n \ge 1$ satisfying
$B(o, n, \delta) < s + 1$. -/
theorem exists_levelBound_lt_add_one {s : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ0 : 0 < δ) (o : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ levelBound s o n δ < (s : ℝ) + 1 := by
  have hpos : 0 < ((s : ℝ) + 1) * δ := mul_pos (by positivity) hδ0
  rcases eventually_atTop.mp
      ((tendsto_expectedOverflow_atTop hs o).eventually (gt_mem_nhds hpos)) with ⟨N, hN⟩
  refine ⟨max N 1, le_max_right N 1, (levelBound_le_B2 s o (max N 1) δ).trans_lt ?_⟩
  rw [levelBoundB2_def, div_lt_iff₀ hδ0]; exact hN (max N 1) (le_max_left N 1)

/-- Minimal wrap-up bucket count $\min\{n \ge 1 : B(o, n, \delta) < s + 1\}$ when $1 \le s$ and
$0 < \delta$ (defaulting to $1$ outside that domain). -/
def shortCircuitBuckets (s : ℕ) (δ : ℝ) (o : ℕ) : ℕ :=
  if h : 1 ≤ s ∧ 0 < δ then
    @Nat.find _ (Classical.decPred _) (exists_levelBound_lt_add_one h.1 h.2 o) else 1
theorem shortCircuitBuckets_def (s : ℕ) (δ : ℝ) (o : ℕ) :
    shortCircuitBuckets s δ o = if h : 1 ≤ s ∧ 0 < δ then
      @Nat.find _ (Classical.decPred _) (exists_levelBound_lt_add_one h.1 h.2 o) else 1 := (rfl)
/-- `shortCircuitBuckets s δ o` always allocates at least one bucket. -/
theorem one_le_shortCircuitBuckets (s : ℕ) (δ : ℝ) (o : ℕ) : 1 ≤ shortCircuitBuckets s δ o := by
  rw [shortCircuitBuckets_def]; split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) (exists_levelBound_lt_add_one h.1 h.2 o)).1
  · exact le_refl 1
instance instNeZeroShortCircuitBuckets (s : ℕ) (δ : ℝ) (o : ℕ) :
    NeZero (shortCircuitBuckets s δ o) := ⟨Nat.ne_of_gt (one_le_shortCircuitBuckets s δ o)⟩
/-- For $s \ge 1$ and $\delta > 0$, `shortCircuitBuckets s δ o` obeys $B(o, n, \delta) < s + 1$. -/
theorem levelBound_shortCircuitBuckets_lt {s : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ0 : 0 < δ) (o : ℕ) :
    levelBound s o (shortCircuitBuckets s δ o) δ < (s : ℝ) + 1 := by
  have h : 1 ≤ s ∧ 0 < δ := ⟨hs, hδ0⟩
  rw [shortCircuitBuckets_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_levelBound_lt_add_one h.1 h.2 o)).2
/-- Minimality of `shortCircuitBuckets s δ o` among all $n \ge 1$ with $B(o, n, \delta) < s + 1$. -/
theorem shortCircuitBuckets_le {s : ℕ} {δ : ℝ} {o n : ℕ} (hs : 1 ≤ s) (hδ0 : 0 < δ)
    (hn : 1 ≤ n) (hlt : levelBound s o n δ < (s : ℝ) + 1) : shortCircuitBuckets s δ o ≤ n := by
  have h : 1 ≤ s ∧ 0 < δ := ⟨hs, hδ0⟩
  rw [shortCircuitBuckets_def, dite_eq_left_of_eq_true (eq_true h)]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_levelBound_lt_add_one h.1 h.2 o) n ⟨hn, hlt⟩

/-- Bucket allocations across the $(k + 2)$-level truncated cascade: prefix levels $j < k$ follow
`efficientBucketCounts`, level $k$ uses `shortCircuitBuckets`, and level $k + 1$ uses $1$ bucket. -/
def shortCircuitBucketCounts (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q) (j : Fin (k + 2)) : ℕ :=
  if hj : j.1 < k then efficientBucketCounts s α δ q ⟨j.1, hj.trans hk⟩
  else if j.1 = k then shortCircuitBuckets s δ (efficientPlannedInput s α δ q ⟨k, hk⟩) else 1
theorem shortCircuitBucketCounts_def (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q) (j : Fin (k + 2)) :
    shortCircuitBucketCounts s α δ q k hk j =
      if hj : j.1 < k then efficientBucketCounts s α δ q ⟨j.1, hj.trans hk⟩
      else if j.1 = k then shortCircuitBuckets s δ (efficientPlannedInput s α δ q ⟨k, hk⟩)
      else 1 := (rfl)
theorem shortCircuitBucketCounts_of_lt {s : ℕ} {α δ : ℝ} {q k : ℕ}
    (hk : k < efficientDepth s α δ q) {j : Fin (k + 2)} (hj : j.1 < k) :
    shortCircuitBucketCounts s α δ q k hk j = efficientBucketCounts s α δ q ⟨j.1, hj.trans hk⟩ := by
  simp [shortCircuitBucketCounts_def, hj]
@[simp] theorem shortCircuitBucketCounts_wrap (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q) :
    shortCircuitBucketCounts s α δ q k hk ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ =
      shortCircuitBuckets s δ (efficientPlannedInput s α δ q ⟨k, hk⟩) := by
  simp [shortCircuitBucketCounts_def]
@[simp] theorem shortCircuitBucketCounts_last (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q) :
    shortCircuitBucketCounts s α δ q k hk ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 1 := by
  simp [shortCircuitBucketCounts_def]
/-- Every level of the truncated $(k + 2)$-level cascade has at least one bucket. -/
theorem one_le_shortCircuitBucketCounts (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q) (j : Fin (k + 2)) :
    1 ≤ shortCircuitBucketCounts s α δ q k hk j := by
  rw [shortCircuitBucketCounts_def]; split_ifs with hj
  · exact one_le_efficientBucketCounts s α δ q ⟨j.1, hj.trans hk⟩
  · exact one_le_shortCircuitBuckets s δ _
  · exact le_refl 1
instance instNeZeroShortCircuitBucketCounts (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q) (j : Fin (k + 2)) :
    NeZero (shortCircuitBucketCounts s α δ q k hk j) :=
  ⟨Nat.ne_of_gt (one_le_shortCircuitBucketCounts s α δ q k hk j)⟩

/-- Total slot capacity $C := \sum_{j=0}^{k+1} s \cdot n_j$ of the truncated cascade. -/
def shortCircuitCapacity (s : ℕ) (α δ : ℝ) (q k : ℕ) (hk : k < efficientDepth s α δ q) : ℕ :=
  ∑ j : Fin (k + 2), s * shortCircuitBucketCounts s α δ q k hk j
theorem shortCircuitCapacity_def (s : ℕ) (α δ : ℝ) (q k : ℕ) (hk : k < efficientDepth s α δ q) :
    shortCircuitCapacity s α δ q k hk =
      ∑ j : Fin (k + 2), s * shortCircuitBucketCounts s α δ q k hk j := (rfl)

/-- Any level $k < L$ with $o_k > s$ ($s \ge 1$) is strictly non-final, so $k + 2 \le L$. -/
theorem shortCircuit_depth_le {s : ℕ} {α δ : ℝ} {q k : ℕ} (hs : 1 ≤ s)
    (hk : k < efficientDepth s α δ q) (hso : s < efficientPlannedInput s α δ q ⟨k, hk⟩) :
    k + 2 ≤ efficientDepth s α δ q := by
  by_contra hnot
  have hk_eq : (⟨k, hk⟩ : Fin (efficientDepth s α δ q)) =
      ⟨efficientDepth s α δ q - 1, Nat.sub_lt (one_le_efficientDepth s α δ q) zero_lt_one⟩ := by
    ext; dsimp only; omega
  have hlast := (efficientTable_last_props α δ q hs).1; rw [← hk_eq] at hlast; omega

/-- **Capacity bound for the truncated cascade**: for $s \ge 1$, $\alpha \in (0, 1)$,
$\delta \in (0, 1)$, and $k < L$, $C \le (q - o_k) / \alpha + s\,(n_k^{\mathrm{wrap}} + 1)$. -/
theorem shortCircuit_capacity_le {s : ℕ} {α δ : ℝ} {q k : ℕ} (hs : 1 ≤ s) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hk : k < efficientDepth s α δ q) :
    (shortCircuitCapacity s α δ q k hk : ℝ) ≤
      ((q : ℝ) - (efficientPlannedInput s α δ q ⟨k, hk⟩ : ℝ)) / α +
        (s : ℝ) * ((shortCircuitBuckets s δ (efficientPlannedInput s α δ q ⟨k, hk⟩) : ℝ) + 1) := by
  have hcast : (shortCircuitCapacity s α δ q k hk : ℝ) =
      ∑ j : Fin (k + 2), (s : ℝ) * (shortCircuitBucketCounts s α δ q k hk j : ℝ) := by
    rw [shortCircuitCapacity_def, Nat.cast_sum]; simp_rw [Nat.cast_mul]
  rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    show Fin.last (k + 1) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ from rfl,
    show (Fin.last k).castSucc = ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ from rfl,
    shortCircuitBucketCounts_last, shortCircuitBucketCounts_wrap, Nat.cast_one]
  have hpref : (∑ j : Fin k,
      (s : ℝ) * (shortCircuitBucketCounts s α δ q k hk j.castSucc.castSucc : ℝ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (efficientDepth s α δ q) ↦ i.1 < k),
        (s : ℝ) * (efficientBucketCounts s α δ q i : ℝ) := by
    refine Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.1, j.2.trans hk⟩ : Fin (efficientDepth s α δ q)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj_iff.mp heq))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
    rw [shortCircuitBucketCounts_of_lt hk (show j.castSucc.castSucc.1 < k from j.2)]; rfl
  rw [hpref]; linarith [sum_lt_efficientBucketCounts_le hs hα0 hα1 hδ0 hδ1 hk]

/-- Cascade success event for the truncated $(k + 2)$-level table: each prefix level $j < k$ has
overflow at most $o_{j+1}$, and the wrap-up level $k$ has overflow at most $s$. -/
def ShortCircuitCascadeGood {Ω : Type*} (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q)
    (h : (j : Fin (k + 2)) → Fin q → Ω → Fin (shortCircuitBucketCounts s α δ q k hk j))
    (ω : Ω) : Prop :=
  (∀ (j : Fin (k + 2)) (hj : j.1 < k),
    levelOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω j ≤
      efficientPlannedInput s α δ q ⟨j.1 + 1, (Nat.succ_le_of_lt hj).trans_lt hk⟩) ∧
  levelOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω
    ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤ s
theorem shortCircuitCascadeGood_def {Ω : Type*} (s : ℕ) (α δ : ℝ) (q k : ℕ)
    (hk : k < efficientDepth s α δ q)
    (h : (j : Fin (k + 2)) → Fin q → Ω → Fin (shortCircuitBucketCounts s α δ q k hk j)) (ω : Ω) :
    ShortCircuitCascadeGood s α δ q k hk h ω =
      ((∀ (j : Fin (k + 2)) (hj : j.1 < k),
        levelOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω j ≤
          efficientPlannedInput s α δ q ⟨j.1 + 1, (Nat.succ_le_of_lt hj).trans_lt hk⟩) ∧
      levelOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω
        ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤ s) := (rfl)
/-- Deterministic trajectory guarantees on `ShortCircuitCascadeGood`: wrap-up overflow is at most
$s$, no terminal overflow occurs past level $k + 1$, and all $q$ keys are stored. -/
theorem ShortCircuitCascadeGood.no_terminalOverflow_and_stored {Ω : Type*} {s : ℕ} {α δ : ℝ}
    {q k : ℕ} {hk : k < efficientDepth s α δ q}
    {h : (j : Fin (k + 2)) → Fin q → Ω → Fin (shortCircuitBucketCounts s α δ q k hk j)}
    {ω : Ω} (hgood : ShortCircuitCascadeGood s α δ q k hk h ω) :
    levelOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω
      ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤ s ∧
    ¬ TerminalOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω ∧
    totalStoredCount s (shortCircuitBucketCounts s α δ q k hk) h ω = q :=
  ⟨hgood.2, no_terminalOverflow_of_last_le (by omega)
    (by simpa [levelOverflow_eq_card_cascadeIncoming_succ] using hgood.2)⟩

private lemma canonicalSingleLevelMeasure_real_wrap_gt_le {q s o : ℕ} {δ : ℝ} {S : Finset (Fin q)}
    (hs : 1 ≤ s) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : S.card ≤ o) :
    (canonicalSingleLevelMeasure q (shortCircuitBuckets s δ o)).real
      {x : CanonicalSingleLevelSpace q (shortCircuitBuckets s δ o) |
        s < (stepCascadedKeys s (shortCircuitBuckets s δ o) S x).card} ≤ δ := by
  set m := shortCircuitBuckets s δ o; have hm : 1 ≤ m := one_le_shortCircuitBuckets s δ o
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hhS := isUniformHashFamily_canonical_restrict hm S e
  have hho := isUniformHashFamily_canonical o hm
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q m) := hhS.isProbabilityMeasure
  have hsub : {x : CanonicalSingleLevelSpace q m | s < (stepCascadedKeys s m S x).card} ⊆
      {x | levelBound s o m δ < (singleLevelOverflow s (fun j y ↦ y (e j).1) x : ℝ)} := by
    intro x hx; rw [Set.mem_ofPred_eq, card_stepCascadedKeys_eq_singleLevelOverflow s m S e] at hx
    exact (levelBound_shortCircuitBuckets_lt hs hδ0 o).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt hx)
  exact (measureReal_mono hsub).trans
    ((measureReal_gt_singleLevelOverflow_le_of_le s hhS hho hS _).trans
      (measureReal_gt_levelBound_le hho hδ0 hδ1))

/-- **High-probability cascade success for the truncated $(k + 2)$-level table**: for $s \ge 1$,
$\alpha \in (0, 1)$, $\delta \in (0, 1)$, and $k < L$, `ShortCircuitCascadeGood` holds with
probability at least $(1 - \delta)^{k + 1} \ge 1 - (k + 1)\delta$. -/
theorem shortCircuit_success_prob_ge {Ω : Type*} [MeasurableSpace Ω] {s : ℕ} {α δ : ℝ} {q k : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk : k < efficientDepth s α δ q)
    {h : (j : Fin (k + 2)) → Fin q → Ω → Fin (shortCircuitBucketCounts s α δ q k hk j)}
    {P : Measure Ω} (hh : IsRandomOracleHash (shortCircuitBucketCounts s α δ q k hk) h P) :
    (1 - δ) ^ (k + 1) ≤ P.real {ω | ShortCircuitCascadeGood s α δ q k hk h ω} ∧
      1 - ((k + 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (k + 1) ∧
      0 < P.real {ω | ShortCircuitCascadeGood s α δ q k hk h ω} := by
  let n_sc := shortCircuitBucketCounts s α δ q k hk
  let jw : Fin (k + 2) := ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
  let inv (idx : ℕ) (S : Finset (Fin q)) : Prop :=
    (∀ hle : idx ≤ k, S.card ≤ efficientPlannedInput s α δ q ⟨idx, hle.trans_lt hk⟩) ∧
      (idx = k + 1 → S.card ≤ s)
  let good (j : Fin (k + 2)) (S : Finset (Fin q)) (x : Fin q → Fin (n_sc j)) : Prop :=
    (∀ hj : j.1 < k, (stepCascadedKeys s (n_sc j) S x).card ≤
      efficientPlannedInput s α δ q ⟨j.1 + 1, (Nat.succ_le_of_lt hj).trans_lt hk⟩) ∧
    (j.1 = k → (stepCascadedKeys s (n_sc j) S x).card ≤ s)
  let δ_vec (j : Fin (k + 2)) : ℝ := if j.1 ≤ k then δ else 0
  have h0 : inv 0 Finset.univ := ⟨fun hle ↦ by
    simp [show (⟨0, hle.trans_lt hk⟩ : Fin _) = 0 from rfl], fun _ ↦ by omega⟩
  have hbad : ∀ (j : Fin (k + 2)) (S : Finset (Fin q)), inv j.1 S →
      (canonicalSingleLevelMeasure q (n_sc j)).real {x | ¬ good j S x} ≤ δ_vec j := by
    intro j S hinv; let _ := isProbabilityMeasure_canonicalSingleLevelMeasure q (hh.one_le j)
    by_cases hj : j.1 < k
    · simp only [δ_vec, hj.le, ↓reduceIte]
      rcases efficientTable_step_props hs hα0 hα1 hδ0 hδ1 ⟨j.1, hj.trans hk⟩
        ((Nat.succ_le_of_lt hj).trans_lt hk) with ⟨_, _, _, ho_floor, _, _⟩
      have hnj := shortCircuitBucketCounts_of_lt hk hj
      have hset : {x : Fin q → Fin (n_sc j) | ¬ good j S x} =
          {x | Nat.floor (levelBound s (efficientPlannedInput s α δ q ⟨j.1, hj.trans hk⟩)
            (n_sc j) δ) < (stepCascadedKeys s (n_sc j) S x).card} := by
        ext x; simp only [Set.mem_ofPred_eq, good, show j.1 ≠ k by omega, IsEmpty.forall_iff,
          and_true, not_forall, not_le]
        exact ⟨fun ⟨_, hx⟩ ↦ (hnj ▸ ho_floor) ▸ hx, fun hx ↦ ⟨hj, (hnj ▸ ho_floor).symm ▸ hx⟩⟩
      rw [hset]
      exact canonicalSingleLevelMeasure_real_card_stepCascadedKeys_gt_le
        (hh.one_le j) hδ0 hδ1 (hinv.1 hj.le)
    · by_cases hjk : j.1 = k
      · have hj_eq : j = jw := Fin.ext hjk; subst hj_eq
        have hnj : n_sc jw = shortCircuitBuckets s δ (efficientPlannedInput s α δ q ⟨k, hk⟩) :=
          shortCircuitBucketCounts_wrap s α δ q k hk
        have hset : {x : Fin q → Fin (n_sc jw) | ¬ good jw S x} =
            {x | s < (stepCascadedKeys s (n_sc jw) S x).card} := by ext x; simp [good, jw]
        rw [show δ_vec jw = δ by simp [δ_vec, jw], hset]
        exact hnj ▸ canonicalSingleLevelMeasure_real_wrap_gt_le hs hδ0 hδ1 (hinv.1 (le_refl k))
      · have hnle : ¬ j.1 ≤ k := fun hle ↦ hjk (Nat.le_antisymm hle (Nat.le_of_not_lt hj))
        have hemp : {x : Fin q → Fin (n_sc j) | ¬ good j S x} = ∅ := by ext x; simp [good, hj, hjk]
        simp [δ_vec, hnle, hemp]
  have hchain := hh.measureReal_cascade_chain_ge (s := s) inv good δ_vec
    (fun j ↦ by dsimp [δ_vec]; split_ifs <;> exact ⟨by linarith, by linarith⟩) h0 hbad
    (fun _ _ _ _ hg ↦ ⟨fun hle ↦ hg.1 (Nat.lt_of_succ_le hle), fun _ ↦ hg.2 (by omega)⟩)
  have hprod : ∏ j : Fin (k + 2), (1 - δ_vec j) = (1 - δ) ^ (k + 1) := by
    rw [Fin.prod_univ_castSucc, show 1 - δ_vec (Fin.last (k + 1)) = 1 by simp [δ_vec], mul_one,
      Finset.prod_congr rfl fun j _ ↦ show 1 - δ_vec j.castSucc = 1 - δ by
        simp [δ_vec, Nat.le_of_lt_succ j.2], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hevent : {ω | ∀ j : Fin (k + 2),
      good j (cascadeIncoming s n_sc h ω j.1) (fun r ↦ h j r ω)} =
      {ω | ShortCircuitCascadeGood s α δ q k hk h ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, shortCircuitCascadeGood_def, good]
    refine ⟨fun hω ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ j ↦ ⟨fun hj ↦ ?_, fun hjk ↦ ?_⟩⟩
    · rw [levelOverflow_eq_card_cascadeIncoming_succ, cascadeIncoming_succ_fin]; exact (hω j).1 hj
    · rw [levelOverflow_eq_card_cascadeIncoming_succ, cascadeIncoming_succ_fin]; exact (hω jw).2 rfl
    · rw [← cascadeIncoming_succ_fin, ← levelOverflow_eq_card_cascadeIncoming_succ]; exact h1 j hj
    · have hj_eq : j = jw := Fin.ext hjk; subst hj_eq
      rwa [← cascadeIncoming_succ_fin, ← levelOverflow_eq_card_cascadeIncoming_succ]
  rw [hprod, hevent] at hchain
  exact ⟨hchain.2.1, one_sub_mul_le_pow_sub hδ0.le hδ1.le (k + 1),
    (pow_pos (by linarith) (k + 1)).trans_le hchain.2.1⟩

/-- **Depth truncation capacity and high-probability full-storage theorem**: at any level $k < L$
with planned input $o_k > s$ ($s \ge 1$, $\alpha \in (0, 1)$, $\delta \in (0, 1)$), the truncated
$(k + 2)$-level cascade has depth $k + 2 \le L$, capacity at most
$(q - o_k)/\alpha + s(n_k^{\mathrm{wrap}} + 1)$, and with probability at least
$(1 - \delta)^{k + 1} \ge 1 - (k + 1)\delta$ achieves wrap-up overflow $\le s$, zero terminal
overflow, and storage of all $q$ keys. -/
theorem shortCircuit_capacity_and_success_prob {Ω : Type*} [MeasurableSpace Ω]
    {s : ℕ} {α δ : ℝ} {q k : ℕ} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hk : k < efficientDepth s α δ q)
    (hso : s < efficientPlannedInput s α δ q ⟨k, hk⟩)
    {h : (j : Fin (k + 2)) → Fin q → Ω → Fin (shortCircuitBucketCounts s α δ q k hk j)}
    {P : Measure Ω} (hh : IsRandomOracleHash (shortCircuitBucketCounts s α δ q k hk) h P) :
    k + 2 ≤ efficientDepth s α δ q ∧
    (shortCircuitCapacity s α δ q k hk : ℝ) ≤
      ((q : ℝ) - (efficientPlannedInput s α δ q ⟨k, hk⟩ : ℝ)) / α +
        (s : ℝ) * ((shortCircuitBuckets s δ (efficientPlannedInput s α δ q ⟨k, hk⟩) : ℝ) + 1) ∧
    (1 - δ) ^ (k + 1) ≤ P.real {ω | ShortCircuitCascadeGood s α δ q k hk h ω} ∧
    1 - ((k + 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (k + 1) ∧
    (∀ ω, ShortCircuitCascadeGood s α δ q k hk h ω →
      levelOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω
        ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ≤ s ∧
      ¬ TerminalOverflow s (shortCircuitBucketCounts s α δ q k hk) h ω ∧
      totalStoredCount s (shortCircuitBucketCounts s α δ q k hk) h ω = q) := by
  rcases shortCircuit_success_prob_ge hs hα0 hα1 hδ0 hδ1 hk hh with ⟨hp1, hp2, _⟩
  exact ⟨shortCircuit_depth_le hs hk hso, shortCircuit_capacity_le hs hα0 hα1 hδ0 hδ1 hk,
    hp1, hp2, fun _ hgood ↦ hgood.no_terminalOverflow_and_stored⟩

/-! ### 2. Sub-Planned Feed Monotonicity and Framed Multitable -/

/-- Reindexing keys along any injective map preserves `IsRandomOracleHash`. -/
theorem IsRandomOracleHash.comp_injective {Ω : Type*} [MeasurableSpace Ω] {r q L : ℕ}
    {n : Fin L → ℕ} {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {P : Measure Ω}
    (hh : IsRandomOracleHash n h P) {g : Fin r → Fin q} (hg : Function.Injective g) :
    IsRandomOracleHash n (fun i j ω ↦ h i (g j) ω) P :=
  (isRandomOracleHash_iff n _ P).mpr ⟨hh.one_le, hh.isProbabilityMeasure,
    hh.iIndepFun.precomp (g := fun p : Fin L × Fin r ↦ (p.1, g p.2))
      (fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ by simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.1, hg heq.2⟩),
    fun i j ↦ hh.aemeasurable i (g j), fun i j b ↦ hh.measureReal_eq i (g j) b⟩

/-- Restricting a multi-level random-oracle hash family to a subset $F \subseteq \mathrm{Fin}\,q$
enumerated by $e : \mathrm{Fin}\,|F| \simeq F$ yields a random-oracle hash family on $|F|$ keys. -/
theorem IsRandomOracleHash.restrict_finset {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ}
    {n : Fin L → ℕ} {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {P : Measure Ω}
    (hh : IsRandomOracleHash n h P) (F : Finset (Fin q)) (e : Fin F.card ≃ F) :
    IsRandomOracleHash n (fun i j ω ↦ h i (e j).1 ω) P :=
  hh.comp_injective (Subtype.val_injective.comp e.injective)

/-- Cascade success event when an efficient table sized for `(s, α, δ, q_max)` is fed `q'` keys:
every non-final level $i$ ($i + 1 < L$) has overflow at most $o_{i+1}$. -/
def SubfeedCascadeGood {Ω' : Type*} (s : ℕ) (α δ : ℝ) (q_max q' : ℕ)
    (h' : (i : Fin (efficientDepth s α δ q_max)) → Fin q' → Ω' →
      Fin (efficientBucketCounts s α δ q_max i)) (ω' : Ω') : Prop :=
  ∀ (i : Fin (efficientDepth s α δ q_max)) (hlt : i.1 + 1 < efficientDepth s α δ q_max),
    levelOverflow s (efficientBucketCounts s α δ q_max) h' ω' i ≤
      efficientPlannedInput s α δ q_max ⟨i.1 + 1, hlt⟩
theorem subfeedCascadeGood_def {Ω' : Type*} (s : ℕ) (α δ : ℝ) (q_max q' : ℕ)
    (h' : (i : Fin (efficientDepth s α δ q_max)) → Fin q' → Ω' →
      Fin (efficientBucketCounts s α δ q_max i)) (ω' : Ω') :
    SubfeedCascadeGood s α δ q_max q' h' ω' =
      ∀ (i : Fin (efficientDepth s α δ q_max)) (hlt : i.1 + 1 < efficientDepth s α δ q_max),
        levelOverflow s (efficientBucketCounts s α δ q_max) h' ω' i ≤
          efficientPlannedInput s α δ q_max ⟨i.1 + 1, hlt⟩ := (rfl)
/-- Deterministic trajectory guarantees on `SubfeedCascadeGood` whenever $q' \le q_{\max}$ and
$s \ge 1$: incoming load at each level $i$ never exceeds $o_i$, no terminal overflow occurs, and
all $q'$ keys are stored. -/
theorem SubfeedCascadeGood.no_terminalOverflow_and_stored {Ω' : Type*} {s : ℕ} {α δ : ℝ}
    {q_max q' : ℕ} {h' : (i : Fin (efficientDepth s α δ q_max)) → Fin q' → Ω' →
      Fin (efficientBucketCounts s α δ q_max i)} {ω' : Ω'} (hs : 1 ≤ s) (hq' : q' ≤ q_max)
    (hgood : SubfeedCascadeGood s α δ q_max q' h' ω') :
    (∀ i : Fin (efficientDepth s α δ q_max),
      (cascadeIncoming s (efficientBucketCounts s α δ q_max) h' ω' i.1).card ≤
        efficientPlannedInput s α δ q_max i) ∧
    ¬ TerminalOverflow s (efficientBucketCounts s α δ q_max) h' ω' ∧
    totalStoredCount s (efficientBucketCounts s α δ q_max) h' ω' = q' := by
  let L := efficientDepth s α δ q_max; let n_f := efficientBucketCounts s α δ q_max
  have hind : ∀ (idx : ℕ) (hlt : idx < L),
      (cascadeIncoming s n_f h' ω' idx).card ≤ efficientPlannedInput s α δ q_max ⟨idx, hlt⟩
    | 0, hlt => by
      rw [cascadeIncoming_zero, Finset.card_univ, Fintype.card_fin,
        show (⟨0, hlt⟩ : Fin L) = 0 from rfl, efficientPlannedInput_zero]; exact hq'
    | idx + 1, hlt => by
      simpa [levelOverflow_eq_card_cascadeIncoming_succ] using
        hgood ⟨idx, Nat.lt_of_succ_lt hlt⟩ hlt
  have hL : 1 ≤ L := one_le_efficientDepth s α δ q_max
  exact ⟨fun i ↦ hind i.1 i.2, no_terminalOverflow_of_last_le hL
    ((hind (L - 1) (Nat.sub_lt hL zero_lt_one)).trans (efficientTable_last_props α δ q_max hs).1)⟩

/-- **Sub-planned feed success probability**: if an efficient table sized for `(s, α, δ, q_max)`
($s \ge 1$, $\alpha \in (0, 1)$, $\delta \in (0, 1)$) receives $q' \le q_{\max}$ keys under any
random-oracle hash family `h'`, then `SubfeedCascadeGood` holds with probability at least
$(1 - \delta)^{L - 1} \ge 1 - (L - 1)\delta$, storing all $q'$ keys without terminal overflow. -/
theorem efficientTable_subfeed_success_prob_ge {Ω' : Type*} [MeasurableSpace Ω']
    {s : ℕ} {α δ : ℝ} {q_max q' : ℕ}
    {h' : (i : Fin (efficientDepth s α δ q_max)) → Fin q' → Ω' →
      Fin (efficientBucketCounts s α δ q_max i)}
    {P' : Measure Ω'} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq' : q' ≤ q_max) (hh' : IsRandomOracleHash (efficientBucketCounts s α δ q_max) h' P') :
    (1 - δ) ^ (efficientDepth s α δ q_max - 1) ≤
      P'.real {ω' | SubfeedCascadeGood s α δ q_max q' h' ω'} ∧
    1 - ((efficientDepth s α δ q_max - 1 : ℕ) : ℝ) * δ ≤
      (1 - δ) ^ (efficientDepth s α δ q_max - 1) ∧
    (∀ ω', SubfeedCascadeGood s α δ q_max q' h' ω' →
      ¬ TerminalOverflow s (efficientBucketCounts s α δ q_max) h' ω' ∧
      totalStoredCount s (efficientBucketCounts s α δ q_max) h' ω' = q') := by
  let L := efficientDepth s α δ q_max; let n_f := efficientBucketCounts s α δ q_max
  let ilast : Fin L := ⟨L - 1, Nat.sub_lt (one_le_efficientDepth s α δ q_max) zero_lt_one⟩
  let inv (idx : ℕ) (S : Finset (Fin q')) : Prop :=
    ∀ hlt : idx < L, S.card ≤ efficientPlannedInput s α δ q_max ⟨idx, hlt⟩
  let good (i : Fin L) (S : Finset (Fin q')) (x : Fin q' → Fin (n_f i)) : Prop :=
    ∀ hlt : i.1 + 1 < L,
      (stepCascadedKeys s (n_f i) S x).card ≤ efficientPlannedInput s α δ q_max ⟨i.1 + 1, hlt⟩
  let δ_vec (i : Fin L) : ℝ := if i.1 + 1 < L then δ else 0
  have h0 : inv 0 Finset.univ := fun hlt ↦ by
    have hz : (⟨0, hlt⟩ : Fin L) = 0 := rfl; simp [hz, hq']
  have hbad : ∀ (i : Fin L) (S : Finset (Fin q')), inv i.1 S →
      (canonicalSingleLevelMeasure q' (n_f i)).real {x | ¬ good i S x} ≤ δ_vec i := by
    intro i S hinv; let _ := isProbabilityMeasure_canonicalSingleLevelMeasure q' (hh'.one_le i)
    by_cases hlt : i.1 + 1 < L
    · simp only [δ_vec, hlt, ↓reduceIte]
      rcases efficientTable_step_props hs hα0 hα1 hδ0 hδ1 i hlt with ⟨_, _, _, ho_floor, _, _⟩
      have hset : {x : Fin q' → Fin (n_f i) | ¬ good i S x} =
          {x | Nat.floor (levelBound s (efficientPlannedInput s α δ q_max i) (n_f i) δ) <
            (stepCascadedKeys s (n_f i) S x).card} := by
        ext x; simp only [Set.mem_ofPred_eq, good, not_forall, not_le]
        exact ⟨fun ⟨_, hx⟩ ↦ ho_floor ▸ hx, fun hx ↦ ⟨hlt, ho_floor.symm ▸ hx⟩⟩
      rw [hset]
      exact canonicalSingleLevelMeasure_real_card_stepCascadedKeys_gt_le
        (hh'.one_le i) hδ0 hδ1 (hinv i.2)
    · have hemp : {x : Fin q' → Fin (n_f i) | ¬ good i S x} = ∅ := by ext x; simp [good, hlt]
      simp [δ_vec, hlt, hemp]
  have hchain := hh'.measureReal_cascade_chain_ge (s := s) inv good δ_vec
    (fun i ↦ by dsimp [δ_vec]; split_ifs <;> exact ⟨by linarith, by linarith⟩) h0 hbad
    (fun _ _ _ _ hg hlt ↦ hg hlt)
  have hprod : ∏ i : Fin L, (1 - δ_vec i) = (1 - δ) ^ (L - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ilast),
      show 1 - δ_vec ilast = 1 by simp [δ_vec, show ¬ (ilast.1 + 1 < L) by dsimp [ilast]; omega],
      one_mul, Finset.prod_congr rfl fun i hi ↦ show 1 - δ_vec i = 1 - δ by
        have hne : i.1 ≠ L - 1 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        simp [δ_vec, show i.1 + 1 < L by have := i.2; omega],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ilast), Finset.card_univ,
      Fintype.card_fin]
  have hevent : {ω' | ∀ i : Fin L, good i (cascadeIncoming s n_f h' ω' i.1) (fun k ↦ h' i k ω')} =
      {ω' | SubfeedCascadeGood s α δ q_max q' h' ω'} := by
    ext ω'; simp only [Set.mem_ofPred_eq, subfeedCascadeGood_def, good]
    exact forall_congr' fun i ↦ forall_congr' fun _ ↦ by
      rw [levelOverflow_eq_card_cascadeIncoming_succ, cascadeIncoming_succ_fin]
  rw [hprod, hevent] at hchain
  exact ⟨hchain.2.1, one_sub_mul_le_pow_sub hδ0.le hδ1.le (L - 1),
    fun _ hg ↦ (hg.no_terminalOverflow_and_stored hs hq').2⟩

/-- **Subset-feed cascade guarantee**: for any subset $F \subseteq \mathrm{Fin}\,q$ of size
$|F| \le q_{\max}$ enumerated by $e : \mathrm{Fin}\,|F| \simeq F$ under
`canonicalCascadeMeasure q (efficientBucketCounts s α δ q_max)`, `SubfeedCascadeGood` holds with
probability at least $(1 - \delta)^{L - 1} \ge 1 - (L - 1)\delta$, storing all $|F|$ keys. -/
theorem efficientTable_subset_success_prob_ge {s : ℕ} {α δ : ℝ} {q_max q : ℕ} (hs : 1 ≤ s)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {F : Finset (Fin q)}
    (hF : F.card ≤ q_max) (e : Fin F.card ≃ F) :
    let n_f := efficientBucketCounts s α δ q_max; let L := efficientDepth s α δ q_max
    let h_sub : (i : Fin L) → Fin F.card → CanonicalCascadeSpace q n_f → Fin (n_f i) :=
      fun i j y ↦ y i (e j).1
    (1 - δ) ^ (L - 1) ≤
      (canonicalCascadeMeasure q n_f).real {y | SubfeedCascadeGood s α δ q_max F.card h_sub y} ∧
    1 - ((L - 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (L - 1) ∧
    (∀ y, SubfeedCascadeGood s α δ q_max F.card h_sub y →
      ¬ TerminalOverflow s n_f h_sub y ∧ totalStoredCount s n_f h_sub y = F.card) :=
  efficientTable_subfeed_success_prob_ge hs hα0 hα1 hδ0 hδ1 hF
    ((isRandomOracleHash_canonical q (one_le_efficientBucketCounts s α δ q_max)).restrict_finset
      F e)

/-! #### Framed Multitable Construction and Union-Bound Guarantee -/

/-- Per-frame target load factor $\alpha_{\max} := q_{\max} / (S - s)$. -/
def framedLoadTarget (s S q_max : ℕ) : ℝ := (q_max : ℝ) / ((S - s : ℕ) : ℝ)
theorem framedLoadTarget_def (s S q_max : ℕ) :
    framedLoadTarget s S q_max = (q_max : ℝ) / ((S - s : ℕ) : ℝ) := (rfl)
/-- For $s < q_{\max}$ and $q_{\max} + s < S$, `framedLoadTarget s S q_max` is strictly positive. -/
theorem framedLoadTarget_pos {s S q_max : ℕ} (hsq : s < q_max) (hqS : q_max + s < S) :
    0 < framedLoadTarget s S q_max := by
  rw [framedLoadTarget_def]
  exact div_pos (by exact_mod_cast Nat.zero_lt_of_lt hsq) (by exact_mod_cast (by omega : 0 < S - s))
/-- For $q_{\max} + s < S$, `framedLoadTarget s S q_max < 1`. -/
theorem framedLoadTarget_lt_one {s S q_max : ℕ} (hqS : q_max + s < S) :
    framedLoadTarget s S q_max < 1 := by
  rw [framedLoadTarget_def, div_lt_one (by exact_mod_cast (by omega : 0 < S - s))]
  exact_mod_cast (by omega : q_max < S - s)

/-- **Per-frame capacity fits within region size $S$**: for $1 \le s < q_{\max}$,
$q_{\max} + s < S$, and $\delta \in (0, 1)$,
`efficientCapacity s (framedLoadTarget s S q_max) δ q_max ≤ S`. -/
theorem framed_efficientCapacity_le {s S q_max : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hsq : s < q_max)
    (hqS : q_max + s < S) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    efficientCapacity s (framedLoadTarget s S q_max) δ q_max ≤ S := by
  let α_max := framedLoadTarget s S q_max
  have hα0 : 0 < α_max := framedLoadTarget_pos hsq hqS
  have hα1 : α_max < 1 := framedLoadTarget_lt_one hqS
  have hcap := efficientTable_capacity_le (q := q_max) hs hα0 hα1 hδ0 hδ1
  let hlast : efficientDepth s α_max δ q_max - 1 < efficientDepth s α_max δ q_max :=
    Nat.sub_lt (one_le_efficientDepth s α_max δ q_max) zero_lt_one
  let o_last := efficientPlannedInput s α_max δ q_max ⟨efficientDepth s α_max δ q_max - 1, hlast⟩
  have hdiv_le : ((q_max : ℝ) - (o_last : ℝ)) / α_max ≤ (q_max : ℝ) / α_max :=
    div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg o_last)) hα0.le
  have hqm_ne : (q_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_eq : (q_max : ℝ) / α_max = (S : ℝ) - (s : ℝ) := by
    dsimp [α_max]; rw [framedLoadTarget_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hqm_ne,
      Nat.cast_sub (by omega : s ≤ S)]
  have hreal : (efficientCapacity s α_max δ q_max : ℝ) ≤ (S : ℝ) := by linarith
  exact_mod_cast hreal

/-- **Frame-routing overflow bound via expected overloaded frame count**: under uniform placement of
$q$ keys into $N \ge 1$ frames, the probability that some frame receives more than $q_{\max}$ keys
is at most $N\,\mathbb{P}[\mathrm{Bin}(q, 1/N) \ge q_{\max} + 1]$. -/
theorem measureReal_exists_bucketOccupancy_gt_le {q N q_max : ℕ} {δ : ℝ} (hN : 1 ≤ N) :
    (canonicalSingleLevelMeasure q N).real
      {x : CanonicalSingleLevelSpace q N |
        ∃ f : Fin N, q_max < bucketOccupancy (fun j y ↦ y j) f x} ≤
      (N : ℝ) * binomOccupancyTail (q_max + 1) q N ∧
    ((N : ℝ) * binomOccupancyTail (q_max + 1) q N ≤ δ →
      (canonicalSingleLevelMeasure q N).real
        {x : CanonicalSingleLevelSpace q N |
          ∃ f : Fin N, q_max < bucketOccupancy (fun j y ↦ y j) f x} ≤ δ) := by
  have hhc := isUniformHashFamily_canonical q hN
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q N) := hhc.isProbabilityMeasure
  let hc : Fin q → CanonicalSingleLevelSpace q N → Fin N := fun j y ↦ y j
  let A : Set (CanonicalSingleLevelSpace q N) := {x | ∃ f : Fin N, q_max < bucketOccupancy hc f x}
  let cnt : CanonicalSingleLevelSpace q N → ℝ :=
    fun x ↦ ∑ f : Fin N, if q_max + 1 ≤ bucketOccupancy hc f x then (1 : ℝ) else 0
  have hpt : ∀ x, A.indicator (1 : CanonicalSingleLevelSpace q N → ℝ) x ≤ cnt x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply]; rcases hx with ⟨f₀, hf₀⟩
      have hle := Finset.single_le_sum
        (f := fun f : Fin N ↦ if q_max + 1 ≤ bucketOccupancy hc f x then (1 : ℝ) else 0)
        (fun _ _ ↦ by positivity) (Finset.mem_univ f₀)
      simp only [Nat.succ_le_of_lt hf₀, ↓reduceIte] at hle; exact hle
    · rw [Set.indicator_of_notMem hx]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hbound : (canonicalSingleLevelMeasure q N).real A ≤
      (N : ℝ) * binomOccupancyTail (q_max + 1) q N :=
    (integral_indicator_one MeasurableSet.of_discrete).symm.trans_le
      ((integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq
        (integral_count_ge_eq hhc (Nat.succ_pos q_max)).1)
  exact ⟨hbound, fun hδ ↦ hbound.trans hδ⟩

/-- Canonical two-stage sample space for an $N$-frame multitable: first-stage frame routing
`Fin q → Fin N` paired with independent per-frame multi-level cascades. -/
abbrev CanonicalFramedSpace (s : ℕ) (α δ : ℝ) (q_max q N : ℕ) : Type :=
  CanonicalSingleLevelSpace q N ×
    (Fin N → CanonicalCascadeSpace q (efficientBucketCounts s α δ q_max))
/-- Canonical two-stage product probability measure for an $N$-frame multitable. -/
def canonicalFramedMeasure (s : ℕ) (α δ : ℝ) (q_max q N : ℕ) :
    Measure (CanonicalFramedSpace s α δ q_max q N) :=
  (canonicalSingleLevelMeasure q N).prod
    (Measure.pi fun _ : Fin N ↦ canonicalCascadeMeasure q (efficientBucketCounts s α δ q_max))
theorem canonicalFramedMeasure_def (s : ℕ) (α δ : ℝ) (q_max q N : ℕ) :
    canonicalFramedMeasure s α δ q_max q N =
      (canonicalSingleLevelMeasure q N).prod (Measure.pi fun _ : Fin N ↦
        canonicalCascadeMeasure q (efficientBucketCounts s α δ q_max)) := (rfl)

/-- Keys routed to frame `f : Fin N` by first-stage hash `x : Fin q → Fin N`. -/
def framedRoutedKeys {q N : ℕ} (x : Fin q → Fin N) (f : Fin N) : Finset (Fin q) :=
  Finset.univ.filter fun k : Fin q ↦ x k = f
theorem framedRoutedKeys_def {q N : ℕ} (x : Fin q → Fin N) (f : Fin N) :
    framedRoutedKeys x f = Finset.univ.filter fun k : Fin q ↦ x k = f := (rfl)
@[simp] theorem card_framedRoutedKeys {q N : ℕ} (x : Fin q → Fin N) (f : Fin N) :
    (framedRoutedKeys x f).card = bucketOccupancy (fun j y ↦ y j) f x := by
  rw [framedRoutedKeys_def, bucketOccupancy_def]

/-- Per-frame multi-level hash family induced on `framedRoutedKeys x f`. -/
def framedCascadeHash (s : ℕ) (α δ : ℝ) (q_max : ℕ) {q N : ℕ} (x : Fin q → Fin N) (f : Fin N)
    (i : Fin (efficientDepth s α δ q_max)) (j : Fin (framedRoutedKeys x f).card)
    (y : CanonicalCascadeSpace q (efficientBucketCounts s α δ q_max)) :
    Fin (efficientBucketCounts s α δ q_max i) :=
  y i ((framedRoutedKeys x f).equivFin.symm j).1
theorem framedCascadeHash_def (s : ℕ) (α δ : ℝ) (q_max : ℕ) {q N : ℕ} (x : Fin q → Fin N)
    (f : Fin N) : framedCascadeHash s α δ q_max x f =
      fun i j y ↦ y i ((framedRoutedKeys x f).equivFin.symm j).1 := (rfl)

/-- Joint success event for the $N$-frame multitable: no frame receives more than $q_{\max}$ keys,
and every frame satisfies `SubfeedCascadeGood` on its routed key set. -/
def FramedTableGood (s : ℕ) (α δ : ℝ) (q_max q N : ℕ)
    (z : CanonicalFramedSpace s α δ q_max q N) : Prop :=
  (∀ f : Fin N, (framedRoutedKeys z.1 f).card ≤ q_max) ∧
    ∀ f : Fin N, SubfeedCascadeGood s α δ q_max (framedRoutedKeys z.1 f).card
      (framedCascadeHash s α δ q_max z.1 f) (z.2 f)
theorem framedTableGood_def (s : ℕ) (α δ : ℝ) (q_max q N : ℕ)
    (z : CanonicalFramedSpace s α δ q_max q N) : FramedTableGood s α δ q_max q N z =
      ((∀ f : Fin N, (framedRoutedKeys z.1 f).card ≤ q_max) ∧
        ∀ f : Fin N, SubfeedCascadeGood s α δ q_max (framedRoutedKeys z.1 f).card
          (framedCascadeHash s α δ q_max z.1 f) (z.2 f)) := (rfl)

private lemma pow_le_prod_of_forall_le {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → ℝ) (hg : ∀ i ∈ s, c ≤ g i) : c ^ s.card ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.card_insert_of_notMem hat, pow_succ', Finset.prod_insert hat]
    exact mul_le_mul (hg a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) (pow_nonneg hc _)
      (hc.trans (hg a (Finset.mem_insert_self a t)))

/-- **Framed multitable capacity and union-bound storage guarantee**: for $1 \le s < q_{\max}$,
$q_{\max} + s < S$, $N \ge 1$, and $\delta \in (0, 1)$, setting
$\alpha_{\max} := q_{\max} / (S - s)$ sizes each frame within $S$ slots, and whenever frame routing
exceeds $q_{\max}$ with probability at most $\delta$, `FramedTableGood` holds with probability at
least $(1 - \delta)^{1 + N(L - 1)} \ge 1 - \delta - N(L - 1)\delta$, storing all $q$ keys across the
$N$ frames without terminal overflow. -/
theorem framedTable_capacity_and_success_prob {s S q_max q N : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hN : 1 ≤ N) (hsq : s < q_max) (hqS : q_max + s < S) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hroute : (canonicalSingleLevelMeasure q N).real
      {x : CanonicalSingleLevelSpace q N |
        ∃ f : Fin N, q_max < bucketOccupancy (fun j y ↦ y j) f x} ≤ δ) :
    let α_max := framedLoadTarget s S q_max; let L := efficientDepth s α_max δ q_max
    let n_f := efficientBucketCounts s α_max δ q_max
    efficientCapacity s α_max δ q_max ≤ S ∧
    (1 - δ) ^ (1 + N * (L - 1)) ≤
      (canonicalFramedMeasure s α_max δ q_max q N).real
        {z | FramedTableGood s α_max δ q_max q N z} ∧
    1 - δ - (N : ℝ) * ((L - 1 : ℕ) : ℝ) * δ ≤
      (canonicalFramedMeasure s α_max δ q_max q N).real
        {z | FramedTableGood s α_max δ q_max q N z} ∧
    (∀ z, FramedTableGood s α_max δ q_max q N z →
      (∀ f : Fin N, (framedRoutedKeys z.1 f).card ≤ q_max ∧
        ¬ TerminalOverflow s n_f (framedCascadeHash s α_max δ q_max z.1 f) (z.2 f) ∧
        totalStoredCount s n_f (framedCascadeHash s α_max δ q_max z.1 f) (z.2 f) =
          (framedRoutedKeys z.1 f).card) ∧
      (∑ f : Fin N,
        totalStoredCount s n_f (framedCascadeHash s α_max δ q_max z.1 f) (z.2 f)) = q) := by
  intro α_max L n_f
  have hα0 : 0 < α_max := framedLoadTarget_pos hsq hqS
  have hα1 : α_max < 1 := framedLoadTarget_lt_one hqS
  let μ₁ := canonicalSingleLevelMeasure q N; let ν := canonicalCascadeMeasure q n_f
  let μ₂ := Measure.pi fun _ : Fin N ↦ ν
  have _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_canonicalSingleLevelMeasure q hN
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_canonicalCascadeMeasure q (one_le_efficientBucketCounts s α_max δ q_max)
  let G_fin : Finset (CanonicalSingleLevelSpace q N) :=
    Finset.univ.filter fun x ↦ ∀ f : Fin N, (framedRoutedKeys x f).card ≤ q_max
  let B (x : CanonicalSingleLevelSpace q N) : Set (Fin N → CanonicalCascadeSpace q n_f) :=
    Set.univ.pi fun f : Fin N ↦ {y | SubfeedCascadeGood s α_max δ q_max (framedRoutedKeys x f).card
      (framedCascadeHash s α_max δ q_max x f) y}
  have hdecomp : {z : CanonicalFramedSpace s α_max δ q_max q N |
      FramedTableGood s α_max δ q_max q N z} = ⋃ x ∈ G_fin, ({x} : Set _) ×ˢ B x := by
    ext ⟨x, w⟩; simp [framedTableGood_def, G_fin, B]
  have hdisj : (G_fin : Set (CanonicalSingleLevelSpace q N)).PairwiseDisjoint
      (fun x ↦ ({x} : Set _) ×ˢ B x) := fun x₁ _ x₂ _ hne ↦
    Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hmeas_rect : ∀ x ∈ G_fin, MeasurableSet (({x} : Set _) ×ˢ B x) := fun x _ ↦
    (MeasurableSet.singleton x).prod (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)
  have hrect_real : ∀ x : CanonicalSingleLevelSpace q N,
      (μ₁.prod μ₂).real (({x} : Set _) ×ˢ B x) = μ₁.real {x} * μ₂.real (B x) := fun x ↦ by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hB_ge : ∀ x ∈ G_fin, (1 - δ) ^ (N * (L - 1)) ≤ μ₂.real (B x) := fun x hx ↦ by
    have hpi : μ₂.real (B x) = ∏ f : Fin N, ν.real {y | SubfeedCascadeGood s α_max δ q_max
        (framedRoutedKeys x f).card (framedCascadeHash s α_max δ q_max x f) y} := by
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl
    rw [hpi, mul_comm N (L - 1), pow_mul]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      pow_le_prod_of_forall_le (Finset.univ : Finset (Fin N)) (c := (1 - δ) ^ (L - 1))
        (pow_nonneg (by linarith) (L - 1)) _ fun f _ ↦ by
        rw [framedCascadeHash_def]
        exact (efficientTable_subset_success_prob_ge hs hα0 hα1 hδ0 hδ1
          ((Finset.mem_filter.mp hx).2 f) (framedRoutedKeys x f).equivFin.symm).1
  have hG_set : (G_fin : Set (CanonicalSingleLevelSpace q N)) =
      ({x | ∃ f : Fin N, q_max < bucketOccupancy (fun j y ↦ y j) f x}ᶜ) := by ext x; simp [G_fin]
  have hG_prob : 1 - δ ≤ μ₁.real (G_fin : Set _) := by
    rw [hG_set, probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith
  have hprob_pow : (1 - δ) ^ (1 + N * (L - 1)) ≤
      (canonicalFramedMeasure s α_max δ q_max q N).real
        {z | FramedTableGood s α_max δ q_max q N z} := by
    rw [canonicalFramedMeasure_def, hdecomp, measureReal_biUnion_finset hdisj hmeas_rect]
    calc (1 - δ) ^ (1 + N * (L - 1))
      _ = (1 - δ) * (1 - δ) ^ (N * (L - 1)) := by rw [pow_add, pow_one]
      _ ≤ μ₁.real (G_fin : Set _) * (1 - δ) ^ (N * (L - 1)) :=
          mul_le_mul_of_nonneg_right hG_prob (pow_nonneg (by linarith) _)
      _ = ∑ x ∈ G_fin, μ₁.real {x} * (1 - δ) ^ (N * (L - 1)) := by
          rw [← sum_measureReal_singleton, Finset.sum_mul]
      _ ≤ ∑ x ∈ G_fin, μ₁.real {x} * μ₂.real (B x) :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hB_ge x hx) measureReal_nonneg
      _ = ∑ x ∈ G_fin, (μ₁.prod μ₂).real (({x} : Set _) ×ˢ B x) :=
          Finset.sum_congr rfl fun x _ ↦ (hrect_real x).symm
  have hbern : 1 - δ - (N : ℝ) * ((L - 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (1 + N * (L - 1)) := by
    linarith [one_sub_mul_le_pow_sub hδ0.le hδ1.le (1 + N * (L - 1)),
      show ((1 + N * (L - 1) : ℕ) : ℝ) * δ = δ + (N : ℝ) * ((L - 1 : ℕ) : ℝ) * δ by push_cast; ring]
  refine ⟨framed_efficientCapacity_le hs hsq hqS hδ0 hδ1, hprob_pow, hbern.trans hprob_pow,
    fun z ⟨hz1, hz2⟩ ↦ ⟨fun f ↦ ⟨hz1 f, ((hz2 f).no_terminalOverflow_and_stored hs (hz1 f)).2⟩,
      (Finset.sum_congr rfl fun f _ ↦
        (((hz2 f).no_terminalOverflow_and_stored hs (hz1 f)).2.2).trans
          (card_framedRoutedKeys z.1 f)).trans (sum_bucketOccupancy_eq (fun j y ↦ y j) z.1)⟩⟩

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Non-degenerate short-circuit witness at $s = 2$, $\alpha = 1/2$, $\delta = 1/4$, $q = 6$,
$k = 0$: $o_0 = 6 > 2$, $2 \le L$, success probability $\ge 3/4 > 0$, and full storage of all $6$
keys on `canonicalCascadeMeasure`. -/
theorem exists_nontrivial_shortCircuit_witness :
    let hk : 0 < efficientDepth 2 (1 / 2) (1 / 4) 6 := one_le_efficientDepth 2 (1 / 2) (1 / 4) 6
    let n_sc := shortCircuitBucketCounts 2 (1 / 2) (1 / 4) 6 0 hk
    let P := canonicalCascadeMeasure 6 n_sc
    let h : (j : Fin 2) → Fin 6 → CanonicalCascadeSpace 6 n_sc → Fin (n_sc j) := fun j r y ↦ y j r
    2 < efficientPlannedInput 2 (1 / 2) (1 / 4) 6 ⟨0, hk⟩ ∧
    2 ≤ efficientDepth 2 (1 / 2) (1 / 4) 6 ∧ IsRandomOracleHash n_sc h P ∧
    (3 / 4 : ℝ) ≤ P.real {ω | ShortCircuitCascadeGood 2 (1 / 2) (1 / 4) 6 0 hk h ω} ∧
    (shortCircuitCapacity 2 (1 / 2) (1 / 4) 6 0 hk : ℝ) ≤
      2 * ((shortCircuitBuckets 2 (1 / 4) 6 : ℝ) + 1) ∧
    ∀ ω, ShortCircuitCascadeGood 2 (1 / 2) (1 / 4) 6 0 hk h ω →
      ¬ TerminalOverflow 2 n_sc h ω ∧ totalStoredCount 2 n_sc h ω = 6 := by
  intro hk n_sc P h
  have ho0 : efficientPlannedInput 2 (1 / 2) (1 / 4) 6 ⟨0, hk⟩ = 6 :=
    efficientPlannedInput_zero 2 (1 / 2) (1 / 4) 6
  have hso : 2 < efficientPlannedInput 2 (1 / 2) (1 / 4) 6 ⟨0, hk⟩ := by omega
  have hh :=
    isRandomOracleHash_canonical 6 (one_le_shortCircuitBucketCounts 2 (1 / 2) (1 / 4) 6 0 hk)
  rcases shortCircuit_capacity_and_success_prob (s := 2) (α := (1 / 2 : ℝ)) (δ := (1 / 4 : ℝ))
    (q := 6) (k := 0) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hk hso hh with ⟨hdep, hcap, hp1, _, hdet⟩
  rw [ho0] at hcap
  exact ⟨hso, hdep, hh, by linarith, by linarith, fun ω hω ↦ ⟨(hdet ω hω).2.1, (hdet ω hω).2.2⟩⟩

/-- Non-degenerate two-frame witness at $s = 2$, $S = 10$, $q_{\max} = 6$, $N = 2$, $q = 2$,
$\delta = 1/4$: each frame fits in $10$ slots and `FramedTableGood` holds with strictly positive
probability on `canonicalFramedMeasure`. -/
theorem exists_nontrivial_framedTable_witness :
    let α_max := framedLoadTarget 2 10 6
    efficientCapacity 2 α_max (1 / 4) 6 ≤ 10 ∧
    0 < (canonicalFramedMeasure 2 α_max (1 / 4) 6 2 2).real
      {z | FramedTableGood 2 α_max (1 / 4) 6 2 2 z} := by
  intro α_max
  have htail0 : (2 : ℝ) * binomOccupancyTail 7 2 2 ≤ (1 / 4 : ℝ) := by
    rw [binomOccupancyTail_eq_zero_of_gt (by decide : 2 < 7)]; norm_num
  rcases framedTable_capacity_and_success_prob (s := 2) (S := 10) (q_max := 6) (q := 2) (N := 2)
    (δ := (1 / 4 : ℝ)) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    ((measureReal_exists_bucketOccupancy_gt_le (by decide)).2 htail0) with ⟨hcap, hpow, _, _⟩
  exact ⟨hcap, (pow_pos (by norm_num) _).trans_le hpow⟩

end Papers.arxiv_2609_39233
end
