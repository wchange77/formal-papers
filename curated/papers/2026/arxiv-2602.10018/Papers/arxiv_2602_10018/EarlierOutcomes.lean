module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10018.CovariateAndConformal

/-!
# PEMI for Selection Rules Based on Earlier Outcomes

Formalizes Section 3.3 (`instantiation.tex:229–292`), Section 4.3 (`real.tex:152–175`), and
Appendix B.8 (`appendix.tex:860–892`) of `arXiv:2602.10018v1`: earlier-outcome selection and its
tail-$p$-value characterization (`earlierOutcomeSel`, `earlierOutcomePValue_eq`), the real-line
partition by sorted earlier covariate scores (`μSorted`, `earlierOutcomeInterval`,
`iUnion_earlierOutcomeInterval_union_range_μSorted`), repaired Proposition 3
(`prop_earlier_outcome_partition`), Algorithm 3 with selection-conditional coverage
(`alg3EarlierOutcomesPEMI`, `alg3_earlier_outcomes_scc`), transformed-outcome specializations
(`transformedOutcomeSel`, `residualOutcomeSel`, `mulOutcomeSel`), and equal/exponentially decayed
weights (`equalWeights`, `expDecayWeights`).

## Main declarations

- `Papers.arxiv_2602_10018.earlierOutcomeSel`,
  `Papers.arxiv_2602_10018.earlierOutcomePValue_eq`
- `Papers.arxiv_2602_10018.μSorted`, `Papers.arxiv_2602_10018.earlierOutcomeInterval`,
  `Papers.arxiv_2602_10018.iUnion_earlierOutcomeInterval_union_range_μSorted`
- `Papers.arxiv_2602_10018.earlierOutcomePermPVal`,
  `Papers.arxiv_2602_10018.earlierOutcomeRefInterval`,
  `Papers.arxiv_2602_10018.earlierOutcomeInfInterval`,
  `Papers.arxiv_2602_10018.earlierOutcomeIntervalSet`,
  `Papers.arxiv_2602_10018.earlierOutcomeBdSet`,
  `Papers.arxiv_2602_10018.earlierOutcomePredSet`,
  `Papers.arxiv_2602_10018.prop_earlier_outcome_partition`
- `Papers.arxiv_2602_10018.alg3EarlierOutcomesPEMI`,
  `Papers.arxiv_2602_10018.alg3_earlier_outcomes_scc`
- `Papers.arxiv_2602_10018.transformedOutcomeSel`,
  `Papers.arxiv_2602_10018.residualOutcomeSel`, `Papers.arxiv_2602_10018.mulOutcomeSel`,
  `Papers.arxiv_2602_10018.equalWeights`, `Papers.arxiv_2602_10018.expDecayWeights`

## Source correspondence

- `instantiation.tex` §3.3 (`prop: earlier outcome partition`,
  `eq: final set for earlier outcomes`, `eq: prediction set for bd`,
  `eq: prediction set for open intervals`, `eq: ref set of open intervals`, Algorithm 3
  `alg: earlier outcomes jomi online`).
- `real.tex` §4.3 (equal and exponentially decayed weights `0.5 ^ (t - i)`).
- `appendix.tex` §B.8 (proof of `prop: earlier outcome partition`).

## Formalization Notes

- In `prop: earlier outcome partition` (`instantiation.tex:241–268`) and `appendix.tex:860–892`,
  three statement discrepancies are repaired here (see `README.md#formalization-notes`): (1)
  `eq: ref set of open
  intervals` compares $p_\pi^{(k)}$ against the conformal level $\alpha$ rather than the quantile
  tail level $\beta$; (2) the weighted tail sum uses non-strict $\ge$ rather than strict $>$,
  whereas $\widehat{\mu} \ge \mathrm{wQ}(1 - \beta; y)$ is equivalent to
  $\sum_i w_i \mathbf{1}\{y_i > \widehat{\mu}\} / \sum_i w_i \le \beta$; and (3) permutations
  with $\pi(t) = t$ are evaluated via the $y$-independent permuted selection condition on
  $D_{\pi,t}$ rather than the endpoint branches (as $\widehat{\mu}(X_t)$ may lie inside $I_j$).
  Also, `appendix.tex:892` writes $p_t^{\mathrm{rand}}$ in prose where `eq: prediction set for bd`
  uses deterministic $p_t$.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section EarlierOutcomeSelection

/-- Selection rule based on earlier outcomes (`instantiation.tex:232, 242`): selects the test
unit at `Fin.last n` when `μhat (z (Fin.last n)).1` is at least the `(1 - β)`-th weighted
quantile of the earlier outcomes `(z i.castSucc).2` (`i : Fin n`). -/
noncomputable def earlierOutcomeSel {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ) (w : Fin n → ℝ)
    (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) : Bool :=
  decide (μhat (z (Fin.last n)).1 ≥
    weightedQuantile (1 - β) w (fun i : Fin n ↦ (z i.castSucc).2))

/-- Definitional equation for `earlierOutcomeSel`. -/
theorem earlierOutcomeSel_def {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ) (w : Fin n → ℝ)
    (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) :
    earlierOutcomeSel μhat w β z = decide (μhat (z (Fin.last n)).1 ≥
      weightedQuantile (1 - β) w (fun i : Fin n ↦ (z i.castSucc).2)) := by
  rfl

@[simp]
theorem earlierOutcomeSel_eq_true_iff {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ) (w : Fin n → ℝ)
    (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) :
    earlierOutcomeSel μhat w β z = true ↔
      weightedQuantile (1 - β) w (fun i : Fin n ↦ (z i.castSucc).2) ≤
        μhat (z (Fin.last n)).1 := by
  simp [earlierOutcomeSel_def, ge_iff_le]

/-- **Weighted upper-tail $p$-value characterization of `earlierOutcomeSel`** (`appendix.tex:865`,
repaired with strict `>`): for nonnegative weights with positive sum and `0 ≤ β < 1`,
`earlierOutcomeSel μhat w β z = true` iff the weighted fraction of earlier outcomes strictly
exceeding `μhat (z (Fin.last n)).1` is at most `β`. -/
theorem earlierOutcomePValue_eq {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ) {w : Fin n → ℝ}
    {β : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (z : Fin (n + 1) → 𝒳 × ℝ) :
    earlierOutcomeSel μhat w β z = true ↔
      (∑ i : Fin n, if (z i.castSucc).2 > μhat (z (Fin.last n)).1 then w i else 0) /
        (∑ i : Fin n, w i) ≤ β := by
  rw [earlierOutcomeSel_eq_true_iff]
  simpa only [gt_iff_lt] using ge_weightedQuantile_iff hw hw_pos hβ0 hβ1 (μhat (z (Fin.last n)).1)

/-- Measurability of `earlierOutcomeSel μhat w β` under measurable `μhat` and `0 ≤ β < 1`. -/
theorem measurable_earlierOutcomeSel {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {μhat : 𝒳 → ℝ} (hμhat : Measurable μhat) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : 0 < ∑ i, w i) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Measurable (earlierOutcomeSel μhat w β) := by
  classical
  have hfun : earlierOutcomeSel μhat w β = fun z : Fin (n + 1) → 𝒳 × ℝ ↦
      if (∑ i : Fin n, if μhat (z (Fin.last n)).1 < (z i.castSucc).2 then w i else 0) /
          (∑ i : Fin n, w i) ≤ β then true else false := by
    ext z; by_cases h : earlierOutcomeSel μhat w β z = true
    · have hle := (earlierOutcomePValue_eq μhat hw hw_pos hβ0 hβ1 z).1 h
      simp only [gt_iff_lt] at hle; simp [h, hle]
    · have hnot : ¬ (∑ i : Fin n, if μhat (z (Fin.last n)).1 < (z i.castSucc).2
          then w i else 0) / (∑ i : Fin n, w i) ≤ β := fun hle ↦
        h ((earlierOutcomePValue_eq μhat hw hw_pos hβ0 hβ1 z).2 (by simpa [gt_iff_lt] using hle))
      simp [Bool.eq_false_iff.2 h, hnot]
  rw [hfun]
  have hμlast : Measurable fun z : Fin (n + 1) → 𝒳 × ℝ ↦ μhat (z (Fin.last n)).1 :=
    hμhat.comp (measurable_fst.comp (measurable_pi_apply (Fin.last n)))
  have hsum : Measurable fun z : Fin (n + 1) → 𝒳 × ℝ ↦
      (∑ i : Fin n, if μhat (z (Fin.last n)).1 < (z i.castSucc).2 then w i else 0) /
        (∑ i : Fin n, w i) :=
    (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_lt hμlast (measurable_snd.comp (measurable_pi_apply i.castSucc)))
      measurable_const measurable_const).div_const _
  exact Measurable.ite (measurableSet_le hsum measurable_const) measurable_const measurable_const

end EarlierOutcomeSelection

section ScorePartition

/-- Sorted sequence `\widehat{\mu}_{(0)} ≤ \cdots ≤ \widehat{\mu}_{(n-1)}` of the earlier
covariate scores `μhat (z i.castSucc).1` (`i : Fin n`, `instantiation.tex:242`). -/
noncomputable def μSorted {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (z : Fin (n + 1) → 𝒳 × ℝ) (k : Fin n) : ℝ :=
  Fintype.orderStatistic (k.cast (Fintype.card_fin n).symm)
    (fun i : Fin n ↦ μhat (z i.castSucc).1)

/-- Definitional equation for `μSorted`. -/
theorem μSorted_def {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) (k : Fin n) :
    μSorted μhat z k = Fintype.orderStatistic (k.cast (Fintype.card_fin n).symm)
      (fun i : Fin n ↦ μhat (z i.castSucc).1) := by simp only [μSorted]

/-- `μSorted μhat z` is monotone in the order-statistic rank `k : Fin n`. -/
theorem μSorted_mono {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) :
    Monotone (μSorted μhat z) := fun _ _ hle ↦
  Fintype.orderStatistic_mono _ (by simpa using hle)

/-- The range of `μSorted μhat z` equals `{μhat (z i.castSucc).1 | i : Fin n}`. -/
theorem range_μSorted_eq {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) :
    Set.range (μSorted μhat z) = Set.range (fun i : Fin n ↦ μhat (z i.castSucc).1) := by
  ext t; simp only [Set.mem_range]; constructor
  · rintro ⟨k, rfl⟩; exact Fintype.exists_eq_orderStatistic _ _
  · rintro ⟨i₀, rfl⟩
    let Slt := Finset.univ.filter fun i : Fin n ↦ μhat (z i.castSucc).1 < μhat (z i₀.castSucc).1
    let Sle := Finset.univ.filter fun i : Fin n ↦ μhat (z i.castSucc).1 ≤ μhat (z i₀.castSucc).1
    have hi₀_not : i₀ ∉ Slt := by simp [Slt]
    have hlt_n : Slt.card < n := by
      have hcard := Finset.card_le_card (Finset.subset_univ (insert i₀ Slt))
      rw [Finset.card_insert_of_notMem hi₀_not, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hlt_le : Slt.card < Sle.card := by
      have hsub : insert i₀ Slt ⊆ Sle := fun i hi ↦ by
        rcases Finset.mem_insert.1 hi with heq | hi'
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, heq ▸ le_rfl⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi').2.le⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hi₀_not] at hcard; omega
    refine ⟨⟨Slt.card, hlt_n⟩, ?_⟩
    rw [μSorted, Fintype.orderStatistic_eq_iff]
    exact ⟨by simpa only [Fin.val_cast] using hlt_le, by simp only [Fin.val_cast]; exact le_rfl⟩

/-- Open interval `I_j` (`j : Fin (n + 1)`) induced by `μSorted μhat z`
(`instantiation.tex:243–246, 262`), covering `(-∞, μ_(0))`, `(μ_(j-1), μ_(j))`, `(μ_(n-1), +∞)`,
and `Set.univ` when `n = 0`. -/
noncomputable def earlierOutcomeInterval {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (z : Fin (n + 1) → 𝒳 × ℝ) (j : Fin (n + 1)) : Set ℝ :=
  if hn : n = 0 then Set.univ
  else if _hj0 : j.val = 0 then Set.Iio (μSorted μhat z ⟨0, Nat.pos_of_ne_zero hn⟩)
  else if hjn : j.val < n then
    Set.Ioo (μSorted μhat z ⟨j.val - 1, by omega⟩) (μSorted μhat z ⟨j.val, hjn⟩)
  else Set.Ioi (μSorted μhat z ⟨n - 1, by omega⟩)

/-- Unified endpoint characterization of membership in `earlierOutcomeInterval μhat z j`. -/
theorem mem_earlierOutcomeInterval_iff {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (z : Fin (n + 1) → 𝒳 × ℝ) (j : Fin (n + 1)) (y : ℝ) :
    y ∈ earlierOutcomeInterval μhat z j ↔
      (∀ h0 : 0 < j.val, μSorted μhat z
        ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Fin.is_le j)⟩ < y) ∧
      (∀ hn : j.val < n, y < μSorted μhat z ⟨j.val, hn⟩) := by
  dsimp only [earlierOutcomeInterval]; split_ifs with hn hj0 hjn
  · subst hn; simp
  · simp [hj0, Nat.pos_of_ne_zero hn]
  · simp [Set.mem_Ioo, Nat.pos_of_ne_zero hj0, hjn]
  · have hj_eq : j.val = n := by omega
    simp [Set.mem_Ioi, hj_eq, Nat.pos_of_ne_zero hn]

private lemma not_mem_range_μSorted_of_mem_interval {𝒳 : Type*} {n : ℕ} {μhat : 𝒳 → ℝ}
    {z : Fin (n + 1) → 𝒳 × ℝ} {j : Fin (n + 1)} {y : ℝ}
    (hy : y ∈ earlierOutcomeInterval μhat z j) : y ∉ Set.range (μSorted μhat z) := by
  rw [mem_earlierOutcomeInterval_iff] at hy; rintro ⟨k, rfl⟩
  rcases lt_or_ge k.val j.val with hkj | hjk
  · have h0 : 0 < j.val := by omega
    have hk_le : k ≤ ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Fin.is_le j)⟩ :=
      Fin.mk_le_mk.2 (by omega)
    exact (lt_of_le_of_lt (μSorted_mono μhat z hk_le) (hy.1 h0)).ne rfl
  · have hjn : j.val < n := lt_of_le_of_lt hjk k.isLt
    exact (lt_of_lt_of_le (hy.2 hjn) (μSorted_mono μhat z (Fin.mk_le_mk.2 hjk))).ne rfl

/-- The open intervals `earlierOutcomeInterval μhat z j` (`j : Fin (n + 1)`) are pairwise
disjoint. -/
theorem pairwise_disjoint_earlierOutcomeInterval {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (z : Fin (n + 1) → 𝒳 × ℝ) :
    Pairwise fun j₁ j₂ ↦
      Disjoint (earlierOutcomeInterval μhat z j₁) (earlierOutcomeInterval μhat z j₂) := by
  have hlt_disj : ∀ {j₁ j₂ : Fin (n + 1)}, j₁.val < j₂.val →
      Disjoint (earlierOutcomeInterval μhat z j₁) (earlierOutcomeInterval μhat z j₂) := by
    intro j₁ j₂ hlt; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rw [mem_earlierOutcomeInterval_iff] at hy₁ hy₂
    have hj₁n : j₁.val < n := by omega
    have hj₂0 : 0 < j₂.val := by omega
    have hle : (⟨j₁.val, hj₁n⟩ : Fin n) ≤
        ⟨j₂.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hj₂0 Nat.one_pos) (Fin.is_le j₂)⟩ :=
      Fin.mk_le_mk.2 (by omega)
    exact (lt_irrefl y) ((hy₁.2 hj₁n).trans ((μSorted_mono μhat z hle).trans_lt (hy₂.1 hj₂0)))
  intro j₁ j₂ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- **Real-line partition by sorted earlier covariate scores** (`instantiation.tex:242–246`):
the union of the `n + 1` open intervals `earlierOutcomeInterval μhat z j` together with the
boundary points `Set.range (μSorted μhat z)` equals `Set.univ`. -/
theorem iUnion_earlierOutcomeInterval_union_range_μSorted {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (z : Fin (n + 1) → 𝒳 × ℝ) :
    (⋃ j : Fin (n + 1), earlierOutcomeInterval μhat z j) ∪ Set.range (μSorted μhat z) =
      Set.univ := by
  ext y; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hbd : y ∈ Set.range (μSorted μhat z); · exact Or.inr hbd
  refine Or.inl ?_
  let S := Finset.univ.filter fun k : Fin n ↦ μSorted μhat z k < y
  let m := S.card
  have hm_le : m ≤ n := by simpa [m, Fintype.card_fin] using Finset.card_le_univ S
  refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ?_⟩
  rw [mem_earlierOutcomeInterval_iff]; simp only [Fin.val_mk]
  refine ⟨fun h0 ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hnot
    let idx : Fin n := ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) hm_le⟩
    have hle : y ≤ μSorted μhat z idx := not_lt.1 hnot
    have hsub : S ⊆ Finset.Iio idx := fun k hk ↦ by
      rw [Finset.mem_Iio, Fin.lt_def]; by_contra hk_ge
      exact (not_le_of_gt (Finset.mem_filter.1 hk).2)
        (hle.trans (μSorted_mono μhat z (Fin.mk_le_mk.2 (not_lt.1 hk_ge))))
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard
    change m ≤ m - 1 at hcard; omega
  · by_contra hnot
    have hne : μSorted μhat z ⟨m, hn⟩ ≠ y := fun heq ↦ hbd ⟨⟨m, hn⟩, heq⟩
    have hlt : μSorted μhat z ⟨m, hn⟩ < y := lt_of_le_of_ne (not_lt.1 hnot) hne
    have hsub : Finset.Iic (⟨m, hn⟩ : Fin n) ⊆ S := fun k hk ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ k,
        (μSorted_mono μhat z (Finset.mem_Iic.1 hk)).trans_lt hlt⟩
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard
    change m + 1 ≤ m at hcard; omega

end ScorePartition

section EarlierOutcomePartition

/-- Repaired permuted earlier-outcome tail $p$-value `p_π^{(k)}` (`instantiation.tex:267`,
repaired with strict `>` in place of `≥`), where `k = false` (`0`) corresponds to
`y ≤ μhat (z (π (Fin.last n))).1` and `k = true` (`1`) to `y > μhat (z (π (Fin.last n))).1`. -/
noncomputable def earlierOutcomePermPVal {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (π : Equiv.Perm (Fin (n + 1))) (k : Bool) : ℝ :=
  (∑ i : Fin n,
    if (if π i.castSucc = Fin.last n then k
        else decide ((z (π i.castSucc)).2 > μhat (z (π (Fin.last n))).1)) = true
    then w i else 0) / (∑ i : Fin n, w i)

private lemma earlierOutcomeSel_pemiPermute_of_fix_last {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) (y : ℝ)
    {π : Equiv.Perm (Fin (n + 1))} (hfix : π (Fin.last n) = Fin.last n) :
    earlierOutcomeSel μhat w β (pemiPermute (Fin.last n) z y π) =
      earlierOutcomeSel μhat w β (DomMulAct.mk π • z) := by
  have hprev : (fun i : Fin n ↦ (pemiPermute (Fin.last n) z y π i.castSucc).2) =
      (fun i : Fin n ↦ ((DomMulAct.mk π • z) i.castSucc).2) := by
    ext i
    have hne : π i.castSucc ≠ Fin.last n := fun h ↦
      Fin.castSucc_ne_last i (π.injective (h.trans hfix.symm))
    simp [pemiPermute_apply, replaceAt_of_ne _ _ _ hne, DomMulAct.smul_apply]
  rw [earlierOutcomeSel_def, earlierOutcomeSel_def, hprev]
  simp [pemiPermute_apply, DomMulAct.smul_apply]

private lemma earlierOutcomeSel_pemiPermute_eq_true_iff {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    {w : Fin n → ℝ} {β : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : Fin (n + 1) → 𝒳 × ℝ) (y : ℝ)
    (π : Equiv.Perm (Fin (n + 1))) :
    earlierOutcomeSel μhat w β (pemiPermute (Fin.last n) z y π) = true ↔
      earlierOutcomePermPVal μhat w z π (decide (y > μhat (z (π (Fin.last n))).1)) ≤ β := by
  rw [earlierOutcomePValue_eq μhat hw hw_pos hβ0 hβ1, earlierOutcomePermPVal]
  have hsum : (∑ i : Fin n, if (pemiPermute (Fin.last n) z y π i.castSucc).2 >
        μhat (pemiPermute (Fin.last n) z y π (Fin.last n)).1 then w i else 0) =
      ∑ i : Fin n, if (if π i.castSucc = Fin.last n then decide (y > μhat (z (π (Fin.last n))).1)
        else decide ((z (π i.castSucc)).2 > μhat (z (π (Fin.last n))).1)) = true
        then w i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hlast : π i.castSucc = Fin.last n <;> simp [pemiPermute_apply, hlast]
  rw [hsum]

/-- Repaired interval-wise Monte Carlo reference set `\widehat{R}_t^{(j)}`
(`eq: ref set of open intervals`, `instantiation.tex:264`), handling `o = none`, permutations
fixing `Fin.last n` via `earlierOutcomeSel` on `DomMulAct.mk π • z`, and permutations moving
`Fin.last n` via the lower/upper endpoint comparisons and threshold `≤ β`. -/
noncomputable def earlierOutcomeRefInterval {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Finset (Option (Fin M)) := by
  classical
  exact Finset.univ.filter fun o : Option (Fin M) ↦
    let π := optPermAct πs o
    o = none ∨
      (π (Fin.last n) = Fin.last n ∧ earlierOutcomeSel μhat w β (DomMulAct.mk π • z) = true) ∨
      (π (Fin.last n) ≠ Fin.last n ∧
        ((∃ h0 : 0 < j.val, μhat (z (π (Fin.last n))).1 ≤ μSorted μhat z
            ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Fin.is_le j)⟩ ∧
            earlierOutcomePermPVal μhat w z π true ≤ β) ∨
         (∃ hn : j.val < n, μSorted μhat z ⟨j.val, hn⟩ ≤ μhat (z (π (Fin.last n))).1 ∧
            earlierOutcomePermPVal μhat w z π false ≤ β)))

@[simp]
theorem none_mem_earlierOutcomeRefInterval {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (none : Option (Fin M)) ∈ earlierOutcomeRefInterval μhat w β z πs j := by
  classical simp [earlierOutcomeRefInterval]

/-- Interval-wise informative Monte Carlo permutation subset `B_t^{(j)}`
(`instantiation.tex:262`), filtering `some m ∈ earlierOutcomeRefInterval` with
`πs m (Fin.last n) ≠ Fin.last n`. -/
noncomputable def earlierOutcomeInfInterval {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Finset (Fin M) :=
  Finset.univ.filter fun m : Fin M ↦
    some m ∈ earlierOutcomeRefInterval μhat w β z πs j ∧ πs m (Fin.last n) ≠ Fin.last n

/-- Interval-wise prediction subset `\widehat{C}_{\alpha,t}^{(j)}` on `earlierOutcomeInterval`
(`eq: prediction set for open intervals`, `instantiation.tex:258–261`). -/
noncomputable def earlierOutcomeIntervalSet {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (v : 𝒳 × ℝ → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) (j : Fin (n + 1)) : Set ℝ :=
  let R := earlierOutcomeRefInterval μhat w β z πs j
  let B := earlierOutcomeInfInterval μhat w β z πs j
  let qLevel : ℝ≥0∞ := (Nat.ceil ((1 - α) * (R.card : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞)
  let q : EReal := conformalQuantile qLevel fun m : B ↦ v (z (πs m.1 (Fin.last n)))
  {y : ℝ | y ∈ earlierOutcomeInterval μhat z j ∧ (v ((z (Fin.last n)).1, y) : EReal) ≤ q}

/-- Boundary prediction subset `\widehat{C}_{\alpha,t}^{\mathrm{bd}}` on sorted score endpoints
(`eq: prediction set for bd`, `instantiation.tex:253–255`). -/
noncomputable def earlierOutcomeBdSet {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (v : 𝒳 × ℝ → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Set ℝ :=
  {y : ℝ | y ∈ Set.range (μSorted μhat z) ∧
    α < pemiPValueMC (earlierOutcomeSel μhat w β) (fun d ↦ v (d (Fin.last n)))
      (Fin.last n) z y πs}

/-- Closed-form partitioned PEMI prediction set for earlier-outcome selection
(`eq: final set for earlier outcomes`, `instantiation.tex:248–251`). -/
noncomputable def earlierOutcomePredSet {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (v : 𝒳 × ℝ → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Set ℝ :=
  (⋃ j : Fin (n + 1), earlierOutcomeIntervalSet μhat w β v z πs α j) ∪
    earlierOutcomeBdSet μhat w β v z πs α

private lemma pemiRefOpt_earlierOutcome_eq_on_interval {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    {w : Fin n → ℝ} {β : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) {y : ℝ}
    (hy : y ∈ earlierOutcomeInterval μhat z j) :
    pemiRefOpt (earlierOutcomeSel μhat w β) (Fin.last n) z y πs =
      earlierOutcomeRefInterval μhat w β z πs j := by
  classical
  rw [mem_earlierOutcomeInterval_iff] at hy; ext o
  simp only [mem_pemiRefOpt_iff, earlierOutcomeRefInterval, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rcases o with _ | m; · simp
  simp only [reduceCtorEq, false_or, optPermAct_some]
  by_cases hfix : πs m (Fin.last n) = Fin.last n
  · rw [earlierOutcomeSel_pemiPermute_of_fix_last μhat w β z y hfix]; simp [hfix]
  · simp only [ne_eq, hfix, not_false_eq_true, false_and, false_or, true_and]
    rw [earlierOutcomeSel_pemiPermute_eq_true_iff μhat hw hw_pos hβ0 hβ1 z y (πs m)]
    have hlt_n : (πs m (Fin.last n)).val < n :=
      Nat.lt_of_le_of_ne (Fin.is_le _) fun hval ↦ hfix (Fin.ext hval)
    have hmem : μhat (z (πs m (Fin.last n))).1 ∈ Set.range (μSorted μhat z) := by
      rw [range_μSorted_eq]; exact ⟨⟨(πs m (Fin.last n)).val, hlt_n⟩, by congr 2⟩
    rcases hmem with ⟨k, hk⟩
    rcases lt_or_ge k.val j.val with hkj | hjk
    · have h0 : 0 < j.val := by omega
      have hk_le : k ≤ ⟨j.val - 1,
          Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Fin.is_le j)⟩ :=
        Fin.mk_le_mk.2 (by omega)
      have hμ_le : μhat (z (πs m (Fin.last n))).1 ≤ μSorted μhat z
          ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Fin.is_le j)⟩ :=
        hk ▸ μSorted_mono μhat z hk_le
      have hμ_lt_y : μhat (z (πs m (Fin.last n))).1 < y := hμ_le.trans_lt (hy.1 h0)
      have hnot_upper : ¬ ∃ hn : j.val < n,
          μSorted μhat z ⟨j.val, hn⟩ ≤ μhat (z (πs m (Fin.last n))).1 ∧
          earlierOutcomePermPVal μhat w z (πs m) false ≤ β := fun ⟨hn, hge, _⟩ ↦
        (not_le_of_gt (hμ_lt_y.trans (hy.2 hn))) hge
      rw [decide_eq_true (gt_iff_lt.2 hμ_lt_y)]
      exact ⟨fun hle ↦ Or.inl ⟨h0, hμ_le, hle⟩, fun h ↦ (h.resolve_right hnot_upper).2.2⟩
    · have hjn : j.val < n := lt_of_le_of_lt hjk k.isLt
      have hμ_ge : μSorted μhat z ⟨j.val, hjn⟩ ≤ μhat (z (πs m (Fin.last n))).1 :=
        hk ▸ μSorted_mono μhat z (Fin.mk_le_mk.2 hjk)
      have hy_lt_μ : y < μhat (z (πs m (Fin.last n))).1 := (hy.2 hjn).trans_le hμ_ge
      have hnot_lower : ¬ ∃ h0 : 0 < j.val, μhat (z (πs m (Fin.last n))).1 ≤ μSorted μhat z
          ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Fin.is_le j)⟩ ∧
          earlierOutcomePermPVal μhat w z (πs m) true ≤ β := fun ⟨h0, hle, _⟩ ↦
        (not_le_of_gt ((hy.1 h0).trans hy_lt_μ)) hle
      rw [decide_eq_false (not_lt.2 hy_lt_μ.le)]
      exact ⟨fun hle ↦ Or.inr ⟨hjn, hμ_ge, hle⟩, fun h ↦ (h.resolve_left hnot_lower).2.2⟩

private lemma mem_pemiDetSetMC_iff_of_ref_eq {𝒳 𝒴 ι : Type*} [DecidableEq ι] {M : ℕ}
    {sel : (ι → 𝒳 × 𝒴) → Bool} (v : 𝒳 × 𝒴 → ℝ) (i₀ : ι) (z : ι → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm ι) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {y : 𝒴} {R : Finset (Option (Fin M))} (hnone : none ∈ R)
    (hR_eq : pemiRefOpt sel i₀ z y πs = R) :
    y ∈ pemiDetSetMC sel (fun d ↦ v (d i₀)) i₀ z πs α ↔
      let B := Finset.univ.filter fun m : Fin M ↦ some m ∈ R ∧ πs m i₀ ≠ i₀
      let qLevel : ℝ≥0∞ := (Nat.ceil ((1 - α) * (R.card : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞)
      (v ((z i₀).1, y) : EReal) ≤ conformalQuantile qLevel fun m : B ↦ v (z (πs m.1 i₀)) := by
  classical
  simp only [mem_pemiDetSetMC_iff, pemiPValueMC_def]; rw [hR_eq]
  let B := Finset.univ.filter fun m : Fin M ↦ some m ∈ R ∧ πs m i₀ ≠ i₀
  let P : 𝒳 × 𝒴 → Prop := fun p ↦ v ((z i₀).1, y) ≤ v p
  let Q : Option (Fin M) → Prop := fun o ↦ ∃ m ∈ B, o = some m
  have hB_succ : B.card + 1 ≤ R.card := by
    have hsub : insert none (B.map ⟨some, Option.some_injective _⟩) ⊆ R := fun o ho ↦ by
      rcases Finset.mem_insert.1 ho with rfl | hm; · exact hnone
      rcases Finset.mem_map.1 hm with ⟨m, hmB, rfl⟩; exact (Finset.mem_filter.1 hmB).2.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at hcard; omega
  have hB_le : B.card ≤ R.card := Nat.le_of_succ_le hB_succ
  have hR1 : 1 ≤ R.card := by omega
  have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 hR1
  have hBR : Fintype.card B ≤ R.card := by simpa [Fintype.card_coe] using hB_le
  have h1 : v (pemiPermute i₀ z y 1 i₀) = v ((z i₀).1, y) := by simp [pemiPermute_apply]
  have hQ_eq : R.filter Q = B.map ⟨some, Option.some_injective _⟩ := by
    ext (_ | m); · simp [Q]
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
      Q, B, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, m', hm', heq⟩ ↦ ⟨m', hm', heq.symm⟩,
      fun ⟨m', hm', heq⟩ ↦ ⟨heq ▸ hm'.1, m', hm', heq.symm⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := R) Q
  rw [hQ_eq, Finset.card_map] at hpart
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)) Q
  have hnotQ_eq : (R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)).filter
      (fun o ↦ ¬ Q o) = R.filter (fun o ↦ ¬ Q o) := by
    ext o; simp only [Finset.mem_filter]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hoR, hnotQ⟩ ↦ ⟨⟨hoR, ?_⟩, hnotQ⟩⟩
    rcases o with _ | m; · simp [P, pemiPermute_apply]
    have hfix : πs m i₀ = i₀ := by
      by_contra hne; exact hnotQ ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, ⟨hoR, hne⟩⟩, rfl⟩
    simp [P, pemiPermute_apply, hfix]
  have hQ_sub : (R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)).filter Q =
      (B.filter fun m ↦ P (z (πs m i₀))).map ⟨some, Option.some_injective _⟩ := by
    ext (_ | m); · simp [Q]
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
      Q, B, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hP⟩, m', hm', heq⟩; subst heq
      rw [pemiPermute_apply, optPermAct_some, replaceAt_of_ne _ _ _ hm'.2] at hP
      exact ⟨m, ⟨hm', hP⟩, rfl⟩
    · rintro ⟨m', ⟨hm', hP⟩, heq⟩; subst heq
      refine ⟨⟨hm'.1, ?_⟩, m', hm', rfl⟩
      rwa [pemiPermute_apply, optPermAct_some, replaceAt_of_ne _ _ _ hm'.2]
  rw [hQ_sub, hnotQ_eq, Finset.card_map] at hsplit
  have hnat : (R.filter fun o ↦ P (pemiPermute i₀ z y (optPermAct πs o) i₀)).card =
      (R.card - B.card) + (B.filter fun m ↦ P (z (πs m i₀))).card := by omega
  have hsub : ((B.filter fun m ↦ P (z (πs m i₀))).card : ℝ) =
      ((Finset.univ.filter fun m : B ↦ v ((z i₀).1, y) ≤ v (z (πs m.1 i₀))).card : ℝ) := by
    congr 1; refine Finset.card_bij (fun m hm ↦ ⟨m, (Finset.mem_filter.1 hm).1⟩)
      (fun _ hm ↦ by simp [P, (Finset.mem_filter.1 hm).2])
      (fun _ _ _ _ h ↦ Subtype.mk.inj h) fun ⟨m, hmB⟩ hm ↦
        ⟨m, Finset.mem_filter.2 ⟨hmB, (Finset.mem_filter.1 hm).2⟩, rfl⟩
  have hBcoe : (B.card : ℝ) = Fintype.card B := by exact_mod_cast (Fintype.card_coe B).symm
  simp only [h1]
  rw [lt_div_iff₀ hRpos, hnat, Nat.cast_add, Nat.cast_sub hB_le, hsub, hBcoe,
    ← le_conformalQuantile_div_iff (fun m : B ↦ v (z (πs m.1 i₀))) hα0 hα1 hR1 hBR
      (v ((z i₀).1, y))]
  simp only [Fintype.card_coe]; rfl

/-- **Repaired Proposition 3 (`prop: earlier outcome partition`, `instantiation.tex:241–268`)**:
for nonnegative weights with positive sum, quantile tail level `0 ≤ β < 1`, and miscoverage level
`0 ≤ α < 1`, `pemiRefOpt` is constant on each open interval `earlierOutcomeInterval μhat z j`
(equal to `earlierOutcomeRefInterval μhat w β z πs j`), and `pemiDetSetMC` equals the closed-form
partitioned prediction set `earlierOutcomePredSet μhat w β v z πs α`. -/
theorem prop_earlier_outcome_partition {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    {w : Fin n → ℝ} {β : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (v : 𝒳 × ℝ → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∀ (j : Fin (n + 1)) {y : ℝ}, y ∈ earlierOutcomeInterval μhat z j →
      pemiRefOpt (earlierOutcomeSel μhat w β) (Fin.last n) z y πs =
        earlierOutcomeRefInterval μhat w β z πs j) ∧
    pemiDetSetMC (earlierOutcomeSel μhat w β) (fun d ↦ v (d (Fin.last n)))
        (Fin.last n) z πs α = earlierOutcomePredSet μhat w β v z πs α := by
  refine ⟨fun j _ hy ↦
    pemiRefOpt_earlierOutcome_eq_on_interval μhat hw hw_pos hβ0 hβ1 z πs j hy, ?_⟩
  ext y
  have huniv : y ∈ (⋃ j : Fin (n + 1), earlierOutcomeInterval μhat z j) ∪
      Set.range (μSorted μhat z) := by
    rw [iUnion_earlierOutcomeInterval_union_range_μSorted]; exact Set.mem_univ y
  rcases huniv with hy_int | hy_bd
  · rcases Set.mem_iUnion.1 hy_int with ⟨j₀, hyj₀⟩
    rw [mem_pemiDetSetMC_iff_of_ref_eq v (Fin.last n) z πs hα0 hα1
      (none_mem_earlierOutcomeRefInterval μhat w β z πs j₀)
      (pemiRefOpt_earlierOutcome_eq_on_interval μhat hw hw_pos hβ0 hβ1 z πs j₀ hyj₀)]
    simp only [earlierOutcomePredSet, earlierOutcomeIntervalSet, earlierOutcomeInfInterval,
      Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    have hnot_bd : y ∉ earlierOutcomeBdSet μhat w β v z πs α := fun h ↦
      not_mem_range_μSorted_of_mem_interval hyj₀ h.1
    refine ⟨fun h ↦ Or.inl ⟨j₀, hyj₀, h⟩, ?_⟩
    rintro (⟨j, hj_mem, hj_q⟩ | hbd)
    · by_cases hjj₀ : j = j₀; · subst hjj₀; exact hj_q
      exact False.elim ((Set.disjoint_left.1
        (pairwise_disjoint_earlierOutcomeInterval μhat z hjj₀) hj_mem) hyj₀)
    · exact False.elim (hnot_bd hbd)
  · have hnot_int : ∀ j : Fin (n + 1), y ∉ earlierOutcomeIntervalSet μhat w β v z πs α j :=
      fun _ hj ↦ not_mem_range_μSorted_of_mem_interval hj.1 hy_bd
    simp only [mem_pemiDetSetMC_iff, earlierOutcomePredSet, earlierOutcomeBdSet,
      Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ Or.inr ⟨hy_bd, hp⟩,
      fun h ↦ (h.resolve_left fun ⟨j, hj⟩ ↦ hnot_int j hj).2⟩

end EarlierOutcomePartition

section Algorithm3

/-- **Algorithm 3 (`alg: earlier outcomes jomi online`, `instantiation.tex:271–292`)**:
computes the closed-form partitioned PEMI prediction set for earlier-outcome selection. -/
noncomputable def alg3EarlierOutcomesPEMI {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (v : 𝒳 × ℝ → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Set ℝ :=
  earlierOutcomePredSet μhat w β v z πs α

/-- **Selection-conditional coverage of Algorithm 3**: under an exchangeable process `Z`,
measurable `μhat` and `v`, nonnegative weights with positive sum, `0 ≤ β < 1`, and `0 ≤ α < 1`,
`alg3EarlierOutcomesPEMI` achieves selection-conditional coverage at least `1 - α`. -/
theorem alg3_earlier_outcomes_scc {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → 𝒳 × ℝ} {n M : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {μhat : 𝒳 → ℝ} (hμhat : Measurable μhat)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {v : 𝒳 × ℝ → ℝ} (hv_meas : Measurable v)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpos : μ {ω : Ω | earlierOutcomeSel μhat w β (obsPrefix Z n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    let Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
    ((μ.prod Q)[|{p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        earlierOutcomeSel μhat w β (obsPrefix Z n p.1) = true}]).real
      {p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        (Z n p.1).2 ∈ alg3EarlierOutcomesPEMI μhat w β v (obsPrefix Z n p.1) p.2 α} ≥
      1 - α := by
  let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (DomMulAct (Equiv.Perm (Fin (n + 1)))) := ⊤
  have _ : MeasurableSingletonClass (DomMulAct (Equiv.Perm (Fin (n + 1)))) := ⟨fun _ ↦ trivial⟩
  let Obs := obsPrefix Z n
  let sel := earlierOutcomeSel μhat w β
  have hObs_meas : Measurable Obs := measurable_obsPrefix hZ
  have hsel_meas : Measurable sel := measurable_earlierOutcomeSel hμhat hw hw_pos hβ0 hβ1
  have hP_inv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1)))) (μ.map Obs) := by
    rw [map_obsPrefix_eq_prefixLaw]
    exact isGroupInvariantLaw_domMulAct_prefixLaw hexch fun i ↦ (hZ i).aemeasurable
  let Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  let Q_G := Measure.pi fun _ : Fin M ↦
    uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin (n + 1)))))
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure
      (uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin (n + 1)))))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  let P := μ.map Obs
  have hP_pos : P {z | sel z = true} ≠ 0 := by
    change (μ.map Obs) (sel ⁻¹' {true}) ≠ 0
    rw [Measure.map_apply hObs_meas (hsel_meas (measurableSet_singleton true))]; exact hpos
  have hV_meas : Measurable fun z : Fin (n + 1) → 𝒳 × ℝ ↦ v (z (Fin.last n)) :=
    hv_meas.comp (measurable_pi_apply (Fin.last n))
  have hmc := cond_measureReal_prod_selMCPValue_le (M := M) hP_inv hsel_meas hV_meas hα0 hP_pos
  have hmk_single : Measurable
      (DomMulAct.mk : Equiv.Perm (Fin (n + 1)) → DomMulAct (Equiv.Perm (Fin (n + 1)))) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmk_meas : Measurable
      (fun πs : Fin M → Equiv.Perm (Fin (n + 1)) ↦ fun m ↦ DomMulAct.mk (πs m)) :=
    measurable_pi_iff.2 fun m ↦ hmk_single.comp (measurable_pi_apply m)
  have hQ_map : Q.map (fun πs m ↦ DomMulAct.mk (πs m)) = Q_G := by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hmk_meas (MeasurableSet.univ_pi hs)]
    have hpre_pi : (fun πs : Fin M → Equiv.Perm (Fin (n + 1)) ↦ fun m ↦ DomMulAct.mk (πs m)) ⁻¹'
        Set.univ.pi s = Set.univ.pi fun m ↦ DomMulAct.mk ⁻¹' s m := by ext πs; simp
    rw [hpre_pi, Measure.pi_pi]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← DomMulAct.mk.bijective.bijOn_univ.map_uniformOn, Measure.map_apply hmk_single (hs m)]
  let Φ : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) →
      (Fin (n + 1) → 𝒳 × ℝ) × (Fin M → DomMulAct (Equiv.Perm (Fin (n + 1)))) :=
    Prod.map Obs (fun πs m ↦ DomMulAct.mk (πs m))
  have hΦ : Measurable Φ := hObs_meas.prodMap hmk_meas
  have hprod_map : (μ.prod Q).map Φ = P.prod Q_G := by
    rw [← Measure.map_prod_map μ Q hObs_meas hmk_meas, hQ_map]
  let S : Set ((Fin (n + 1) → 𝒳 × ℝ) × (Fin M → DomMulAct (Equiv.Perm (Fin (n + 1))))) :=
    {q | sel q.1 = true}
  let E : Set ((Fin (n + 1) → 𝒳 × ℝ) × (Fin M → DomMulAct (Equiv.Perm (Fin (n + 1))))) :=
    {q | selMCPValue sel (fun d ↦ v (d (Fin.last n))) q.1 q.2 ≤ α}
  have hS_meas : MeasurableSet S :=
    (hsel_meas (measurableSet_singleton true)).preimage measurable_fst
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_selMCPValue hsel_meas hV_meas) measurable_const
  have hcond_eq : ((μ.prod Q)[|Φ ⁻¹' S]).real (Φ ⁻¹' E) = ((P.prod Q_G)[|S]).real E := by
    rw [Measure.real, Measure.real, ProbabilityTheory.cond_apply (hS_meas.preimage hΦ),
      ProbabilityTheory.cond_apply hS_meas, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ← Set.preimage_inter,
      ← Measure.map_apply hΦ (hS_meas.inter hE_meas), ← Measure.map_apply hΦ hS_meas, hprod_map]
  have hcompl : ((μ.prod Q)[|Φ ⁻¹' S]).real (Φ ⁻¹' E) +
      ((μ.prod Q)[|Φ ⁻¹' S]).real (Φ ⁻¹' E)ᶜ = 1 := by
    have : IsProbabilityMeasure ((μ.prod Q)[|Φ ⁻¹' S]) :=
      ProbabilityTheory.cond_isProbabilityMeasure (by
        rw [← Measure.map_apply hΦ hS_meas, hprod_map]
        have hS_prod : S = {z | sel z = true} ×ˢ Set.univ := by ext ⟨z, gs⟩; simp [S]
        rw [hS_prod, Measure.prod_prod, measure_univ, mul_one]; exact hP_pos)
    exact probReal_add_probReal_compl (hE_meas.preimage hΦ)
  have hcov_sub : (Φ ⁻¹' E)ᶜ ⊆
      {p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        (Z n p.1).2 ∈ alg3EarlierOutcomesPEMI μhat w β v (Obs p.1) p.2 α} := by
    intro ⟨ω, πs⟩ hp
    simp only [Set.mem_compl_iff, Set.mem_preimage, Φ, Prod.map_apply, E,
      Set.mem_ofPred_eq, not_le] at hp ⊢
    have hlast : (Obs ω (Fin.last n)).2 = (Z n ω).2 := by simp [Obs, obsPrefix_apply]
    rw [← hlast, alg3EarlierOutcomesPEMI,
      ← (prop_earlier_outcome_partition μhat hw hw_pos hβ0 hβ1 v (Obs ω) πs hα0 hα1).2,
      mem_pemiDetSetMC_true_label]
    exact hp
  have hmono := measureReal_mono hcov_sub (measure_ne_top ((μ.prod Q)[|Φ ⁻¹' S]) _)
  rw [hcond_eq] at hcompl
  change 1 - α ≤ ((μ.prod Q)[|Φ ⁻¹' S]).real _
  linarith

end Algorithm3

section TransformedAndExpDecay

/-- Pair transformation `(x, y) ↦ (x, g x y)` reducing transformed-outcome selection rules to
`earlierOutcomeSel` (`instantiation.tex:233`). -/
def transformPair {𝒳 : Type*} (g : 𝒳 → ℝ → ℝ) (p : 𝒳 × ℝ) : 𝒳 × ℝ := (p.1, g p.1 p.2)

/-- Transformed-outcome selection rule (`instantiation.tex:233`): selects `Fin.last n` when
`μhat (z (Fin.last n)).1` is at least the `(1 - β)`-th weighted quantile of
`g (z i.castSucc).1 (z i.castSucc).2` (`i : Fin n`). -/
noncomputable def transformedOutcomeSel {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (g : 𝒳 → ℝ → ℝ) (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) : Bool :=
  decide (μhat (z (Fin.last n)).1 ≥
    weightedQuantile (1 - β) w (fun i : Fin n ↦ g (z i.castSucc).1 (z i.castSucc).2))

@[simp]
theorem transformedOutcomeSel_eq_earlierOutcomeSel {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (g : 𝒳 → ℝ → ℝ) (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) :
    transformedOutcomeSel μhat g w β z =
      earlierOutcomeSel μhat w β (transformPair g ∘ z) := by
  rfl

/-- Residual-outcome selection rule (`instantiation.tex:233`, `g x y = y - f x`). -/
noncomputable def residualOutcomeSel {𝒳 : Type*} {n : ℕ} (μhat f : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) : Bool :=
  transformedOutcomeSel μhat (fun x y ↦ y - f x) w β z

/-- Multiplicative-outcome selection rule (`instantiation.tex:233`, `g x y = y * f x`). -/
noncomputable def mulOutcomeSel {𝒳 : Type*} {n : ℕ} (μhat f : 𝒳 → ℝ)
    (w : Fin n → ℝ) (β : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ) : Bool :=
  transformedOutcomeSel μhat (fun x y ↦ y * f x) w β z

/-- Exact interval reference-set reduction for `transformedOutcomeSel`: whenever
`g (z (Fin.last n)).1 y` lies in `earlierOutcomeInterval μhat (transformPair g ∘ z) j`,
`pemiRefOpt` equals `earlierOutcomeRefInterval μhat w β (transformPair g ∘ z) πs j`. -/
theorem pemiRefOpt_transformedOutcomeSel_eq {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (g : 𝒳 → ℝ → ℝ) {w : Fin n → ℝ} {β : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) {y : ℝ}
    (hy : g (z (Fin.last n)).1 y ∈ earlierOutcomeInterval μhat (transformPair g ∘ z) j) :
    pemiRefOpt (transformedOutcomeSel μhat g w β) (Fin.last n) z y πs =
      earlierOutcomeRefInterval μhat w β (transformPair g ∘ z) πs j := by
  have hperm : ∀ π : Equiv.Perm (Fin (n + 1)),
      transformPair g ∘ pemiPermute (Fin.last n) z y π =
        pemiPermute (Fin.last n) (transformPair g ∘ z) (g (z (Fin.last n)).1 y) π := fun π ↦ by
    ext k <;> by_cases hk : π k = Fin.last n <;> simp [transformPair, pemiPermute_apply, hk]
  have href : pemiRefOpt (transformedOutcomeSel μhat g w β) (Fin.last n) z y πs =
      pemiRefOpt (earlierOutcomeSel μhat w β) (Fin.last n) (transformPair g ∘ z)
        (g (z (Fin.last n)).1 y) πs := by ext o; simp [mem_pemiRefOpt_iff, hperm]
  rw [href]
  exact pemiRefOpt_earlierOutcome_eq_on_interval μhat hw hw_pos hβ0 hβ1
    (transformPair g ∘ z) πs j hy

/-- Specialization of `pemiRefOpt_transformedOutcomeSel_eq` to `residualOutcomeSel`. -/
theorem pemiRefOpt_residualOutcomeSel_eq {𝒳 : Type*} {n M : ℕ} (μhat f : 𝒳 → ℝ)
    {w : Fin n → ℝ} {β : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) {y : ℝ}
    (hy : y - f (z (Fin.last n)).1 ∈
      earlierOutcomeInterval μhat (transformPair (fun x r ↦ r - f x) ∘ z) j) :
    pemiRefOpt (residualOutcomeSel μhat f w β) (Fin.last n) z y πs =
      earlierOutcomeRefInterval μhat w β (transformPair (fun x r ↦ r - f x) ∘ z) πs j :=
  pemiRefOpt_transformedOutcomeSel_eq μhat (fun x r ↦ r - f x) hw hw_pos hβ0 hβ1 z πs j hy

/-- Specialization of `pemiRefOpt_transformedOutcomeSel_eq` to `mulOutcomeSel`. -/
theorem pemiRefOpt_mulOutcomeSel_eq {𝒳 : Type*} {n M : ℕ} (μhat f : 𝒳 → ℝ)
    {w : Fin n → ℝ} {β : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) {y : ℝ}
    (hy : y * f (z (Fin.last n)).1 ∈
      earlierOutcomeInterval μhat (transformPair (fun x r ↦ r * f x) ∘ z) j) :
    pemiRefOpt (mulOutcomeSel μhat f w β) (Fin.last n) z y πs =
      earlierOutcomeRefInterval μhat w β (transformPair (fun x r ↦ r * f x) ∘ z) πs j :=
  pemiRefOpt_transformedOutcomeSel_eq μhat (fun x r ↦ r * f x) hw hw_pos hβ0 hβ1 z πs j hy

/-- Equal unit weights `w_i = 1` on `Fin n` (`real.tex:155`, unweighted quantile selection). -/
def equalWeights (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Pointwise evaluation of `equalWeights`. -/
@[simp] theorem equalWeights_apply (n : ℕ) (i : Fin n) : equalWeights n i = 1 := by
  simp only [equalWeights]

/-- Every entry of `equalWeights n` is non-negative. -/
theorem equalWeights_nonneg (n : ℕ) (i : Fin n) : 0 ≤ equalWeights n i := zero_le_one

/-- For `1 ≤ n`, `equalWeights n` has strictly positive sum. -/
theorem sum_equalWeights_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ i : Fin n, equalWeights n i := by
  simp only [equalWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact_mod_cast hn

/-- Exponentially decayed weights `w_i = (1 / 2) ^ (n - i.val)` on `Fin n` (`real.tex:155`,
corresponding to `0.5 ^ (t - i)` for 1-indexed `i ∈ {1, ..., t - 1}` at `t = n + 1`). -/
noncomputable def expDecayWeights (n : ℕ) (i : Fin n) : ℝ := (1 / 2 : ℝ) ^ (n - i.val)

/-- Every entry of `expDecayWeights n` is strictly positive. -/
theorem expDecayWeights_pos (n : ℕ) (i : Fin n) : 0 < expDecayWeights n i :=
  pow_pos (by norm_num) _

/-- Every entry of `expDecayWeights n` is non-negative. -/
theorem expDecayWeights_nonneg (n : ℕ) (i : Fin n) : 0 ≤ expDecayWeights n i :=
  (expDecayWeights_pos n i).le

/-- `expDecayWeights n` is monotone in `i : Fin n`, giving higher weight to recent candidates. -/
theorem expDecayWeights_mono (n : ℕ) : Monotone (expDecayWeights n) := fun _ _ hle ↦
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hle n)

/-- For `1 ≤ n`, the sum of `expDecayWeights n` is strictly positive. -/
theorem sum_expDecayWeights_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ i : Fin n, expDecayWeights n i :=
  Finset.sum_pos (fun i _ ↦ expDecayWeights_pos n i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

end TransformedAndExpDecay

end Papers.arxiv_2602_10018
