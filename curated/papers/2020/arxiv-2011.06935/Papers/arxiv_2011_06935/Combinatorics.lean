module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishfaq Hussain, Janibul Bashir,
   "Mathematical Analysis of Path MTU Discovery With New Generation Networks", arXiv:2011.06935
   (v2), https://arxiv.org/abs/2011.06935. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2011_06935.Theorems

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Analysis of Drop Subsets and Symmetry (`arXiv:2011.06935v2`, Section VI)

This module formalizes the single-drop monotonicity analysis (Sections VI-A and VI-B) and the
combinatorial subsequence-sum theory (Section VI-C, Theorems 6 and 7, relative min/max/average
time wastage, distinct subset sums, and sum-frequency symmetry) from Ishfaq Hussain and Janibul
Bashir, *"Mathematical Analysis of Path MTU Discovery With New Generation Networks"*
(`arXiv:2011.06935v2`), inside `namespace Papers.arxiv_2011_06935`.

## Main declarations

- **Single-drop linear variation (Sections VI-A and VI-B, Table II)**:
  - `singleDropWastage_strictMono`: strictly increasing wastage as the drop node moves from source
    toward destination under `PositiveDelays d`.
  - `singleDropWastage_min_max_midpoint`: endpoint extrema and midpoint average formula.
  - `table_2_single_drop_values`: exact verification of Table II (`^p T_d = 1`, `^p T'_d = 0.5`,
    `T_f = 1`, `n = 17`).
- **Combination space and Theorem 6 (Section VI-C, `math.tex:411--464`)**:
  - `dropCombs n a`: `Finset.powersetCard a (Finset.Icc 1 n)`, proved to have cardinality
    `Nat.choose n a` (`dropCombs_card`).
  - `subsetSum`, `minSubsetSum`, `maxSubsetSum`: subset sum `∑ x ∈ s, x` and extremal sums
    `a (a + 1) / 2` and `a (2n - a + 1) / 2`.
  - `theorem_6_general_bounds`: for any strictly increasing `b : ℕ → ℕ` and `StrictDropSeq n a
    drops`, `∑ k ∈ Icc 1 a, b k ≤ ∑ i, b (drops i) ≤ ∑ k ∈ Icc 1 a, b (n - k + 1)`.
  - `theorem_6_canonical_nat`, `theorem_6_canonical_real`, `theorem_6_finset`: canonical node
    sequence `b_k = k` bounds `a(a + 1)/2 ≤ ∑ drops ≤ (a/2)(2n - a + 1)`.
- **Relative minimum, maximum, and average time wastage (Equations (44)--(48))**:
  - `relMinWastage`, `relMaxWastage`, `relAvgWastage`, `subsetDropWastage`.
  - `relMinWastage_le_networkWastage_le_relMaxWastage`: sharp bounds for every `PmtudPath n` with
    `a` drops, attained by explicit admissible networks `relMinDropPath` and `relMaxDropPath`.
  - `relAvgWastage_eq_midpoint` and `relAvgWastage_eq_mean_over_dropCombs`: `relAvgWastage` is
    both the midpoint of min/max wastage and the exact uniform average over all `C(n, a)` drop
    combinations.
- **Theorem 7 and sum-frequency symmetry (`math.tex:483--787`, Equations (49)--(52))**:
  - `distinctSubsetSums n a`: proved equal to `Finset.Icc (minSubsetSum a) (maxSubsetSum n a)` for
    `a ≤ n` (`distinctSubsetSums_eq_Icc`), with cardinality `a (n - a) + 1`
    (`theorem_7_card_distinctSubsetSums`) and strictly increasing enumeration
    `theorem_7_monotone_enum`.
  - `sumFreq n a S` (`ν(S_i)`): total sum `∑ sumFreq = C(n, a)` (`sum_sumFreq_eq_choose`),
    within-`a` mirror symmetry (`sumFreq_mirror_symm`), complement symmetry across `a` and `n - a`
    (`sumFreq_complement_symm`), unique extremal sums `sumFreq n a (minSubsetSum a) = 1` and
    `sumFreq n a (maxSubsetSum n a) = 1`, parity characterization
    `odd_numDistinctSums_iff_even_avgNum`, and exact verification of Tables III and V (`n = 6`).

## Source correspondence

- `math.tex` (`arXiv:2011.06935v2`, Section VI):
  - Sections VI-A and VI-B (lines 343--409, Table II): `singleDropWastage_strictMono`,
    `singleDropWastage_min_max_midpoint`, `table_2_single_drop_values`.
  - Section VI-C combinations & Theorem 6 (lines 411--464): `dropCombs`, `dropCombs_card`,
    `theorem_6_general_bounds`, `theorem_6_canonical_nat`, `theorem_6_canonical_real`,
    `theorem_6_finset`.
  - Equations (44)--(48) (lines 466--478): `relMaxWastage`, `relMinWastage`, `relAvgWastage`,
    `relMinDropPath`, `relMaxDropPath`, `relMinWastage_le_networkWastage_le_relMaxWastage`,
    `relAvgWastage_eq_midpoint`, `relAvgWastage_eq_mean_over_dropCombs`.
  - Theorem 7 & Equations (49)--(52) (lines 483--494, 781--787): `distinctSubsetSums`,
    `distinctSubsetSums_eq_Icc`, `theorem_7_card_distinctSubsetSums`, `enumDistinctSum`,
    `theorem_7_monotone_enum`.
  - Tables III & V and symmetry analysis (lines 500--780, 889): `sumFreq`,
    `sum_sumFreq_eq_choose`, `sumFreq_mirror_symm`, `sumFreq_complement_symm`,
    `sumFreq_minSubsetSum`, `sumFreq_maxSubsetSum`, `table_3_n6_a2_frequencies`,
    `table_5_n6_a3_frequencies`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for the restriction of Theorem 6's
upper bound `(a / 2)(2n - a + 1)` to the canonical node sequence `b_k = k` and the proof typo in
Theorem 7 (`math.tex:489`).
-/

public section

namespace Papers.arxiv_2011_06935

/-! ### 1. Single-Drop Linear Variation (Sections VI-A and VI-B, Table II) -/

/-- Under positive hop delays, single-node time wastage increases strictly as the dropping node
moves away from the source toward the destination (`math.tex:346, 355`). -/
theorem singleDropWastage_strictMono {d : HopDelays} (hd : PositiveDelays d) :
    StrictMono (singleDropWastage d) := by
  intro k₁ k₂ hlt
  simp only [singleDropWastage_eq]
  have hcast : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hlt
  have hmul := mul_lt_mul_of_pos_right hcast hd.roundTrip_pos
  linarith

/-- For any `n ≥ 1` and `1 ≤ k ≤ n` under nonnegative delays, single-drop wastage lies between
the source-adjacent minimum (`k = 1`) and destination-adjacent maximum (`k = n`), and their
arithmetic mean equals `((n + 1) / 2)(^p T_d + ^p T'_d) + T_f` (`math.tex:346`). -/
theorem singleDropWastage_min_max_midpoint {n k : ℕ} (hk : 1 ≤ k ∧ k ≤ n)
    {d : HopDelays} (hd : NonnegDelays d) :
    singleDropWastage d 1 ≤ singleDropWastage d k ∧
      singleDropWastage d k ≤ singleDropWastage d n ∧
      (singleDropWastage d 1 + singleDropWastage d n) / 2 =
        (((1 : ℝ) + (n : ℝ)) / 2) * (d.fwdDelay + d.icmpDelay) + d.fragDelay := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
  simp only [singleDropWastage_eq, Nat.cast_one]
  refine ⟨?_, ?_, by ring⟩
  · linarith [mul_le_mul_of_nonneg_right hk1 hd.roundTrip_nonneg]
  · linarith [mul_le_mul_of_nonneg_right hkn hd.roundTrip_nonneg]

/-- Exact verification of Table II (`math.tex:358--400`): with `^p T_d = 1`, `^p T'_d = 0.5`,
`T_f = 1`, single-drop time wastage at node `k` equals `1.5 * k + 1` ms (`2.5` ms at `k = 1`
through `26.5` ms at `k = 17`). -/
theorem table_2_single_drop_values :
    let d : HopDelays := ⟨1, 1 / 2, 1⟩
    PositiveDelays d ∧
      (∀ k : ℕ, singleDropWastage d k = (3 / 2 : ℝ) * (k : ℝ) + 1) ∧
      singleDropWastage d 1 = 5 / 2 ∧
      singleDropWastage d 9 = 29 / 2 ∧
      singleDropWastage d 17 = 53 / 2 := by
  refine ⟨?_, fun k => ?_, ?_, ?_, ?_⟩
  · simp only [positiveDelays_iff]
    norm_num
  · simp only [singleDropWastage_eq]
    ring
  · simp only [singleDropWastage_eq]
    norm_num
  · simp only [singleDropWastage_eq]
    norm_num
  · simp only [singleDropWastage_eq]
    norm_num

/-! ### 2. Combination Space and Subset Sums (Section VI-C) -/

/-- Set of all `a`-element combinations (without repetition) of intermediate node positions
`{1, ..., n}` (`math.tex:440`). -/
@[expose] def dropCombs (n a : ℕ) : Finset (Finset ℕ) :=
  Finset.powersetCard a (Finset.Icc 1 n)

@[simp]
theorem mem_dropCombs {n a : ℕ} {s : Finset ℕ} :
    s ∈ dropCombs n a ↔ s ⊆ Finset.Icc 1 n ∧ s.card = a := by
  simp [dropCombs, Finset.mem_powersetCard]

/-- There are `Nat.choose n a` distinct `a`-node drop combinations in `{1, ..., n}`
(`math.tex:440, 450`). -/
theorem dropCombs_card (n a : ℕ) : (dropCombs n a).card = Nat.choose n a := by
  simp [dropCombs]

/-- Sum of the node positions in a drop combination `s : Finset ℕ`. -/
@[expose] def subsetSum (s : Finset ℕ) : ℕ :=
  ∑ x ∈ s, x

@[simp]
theorem subsetSum_eq (s : Finset ℕ) : subsetSum s = ∑ x ∈ s, x :=
  rfl

/-- Minimum sum `a (a + 1) / 2` of an `a`-element subset of `{1, ..., n}` (achieved by
`{1, ..., a}`). -/
@[expose] def minSubsetSum (a : ℕ) : ℕ :=
  a * (a + 1) / 2

/-- Maximum sum `a (2n - a + 1) / 2` of an `a`-element subset of `{1, ..., n}` (achieved by
`{n - a + 1, ..., n}` when `a ≤ n`). -/
@[expose] def maxSubsetSum (n a : ℕ) : ℕ :=
  a * (2 * n - a + 1) / 2

theorem minSubsetSum_eq_triangular (a : ℕ) : minSubsetSum a = triangular a := by
  have h := two_mul_triangular a
  unfold minSubsetSum
  omega

theorem two_mul_minSubsetSum (a : ℕ) : 2 * minSubsetSum a = a * (a + 1) := by
  rw [minSubsetSum_eq_triangular, two_mul_triangular]

theorem minSubsetSum_cast_real (a : ℕ) :
    (minSubsetSum a : ℝ) = ((a : ℝ) / 2) * ((a : ℝ) + 1) := by
  have h : (2 : ℝ) * (minSubsetSum a : ℝ) = (a : ℝ) * ((a : ℝ) + 1) := by
    exact_mod_cast two_mul_minSubsetSum a
  linarith

theorem minSubsetSum_eq_sum_Icc (a : ℕ) :
    minSubsetSum a = ∑ k ∈ Finset.Icc 1 a, k := by
  rw [minSubsetSum_eq_triangular, triangular_eq]

private theorem two_dvd_mul_two_mul_sub_add_one (n a : ℕ) (ha : a ≤ n) :
    2 ∣ a * (2 * n - a + 1) := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * n - (k + k) + 1), by ring⟩
  · refine ⟨(2 * k + 1) * (n - k), ?_⟩
    have hsub : 2 * n - (2 * k + 1) + 1 = 2 * (n - k) := by omega
    rw [hsub]
    ring

theorem two_mul_maxSubsetSum {n a : ℕ} (ha : a ≤ n) :
    2 * maxSubsetSum n a = a * (2 * n - a + 1) := by
  unfold maxSubsetSum
  exact Nat.mul_div_cancel' (two_dvd_mul_two_mul_sub_add_one n a ha)

theorem maxSubsetSum_eq_min_add {n a : ℕ} (ha : a ≤ n) :
    maxSubsetSum n a = minSubsetSum a + a * (n - a) := by
  have hmin := two_mul_minSubsetSum a
  have hmax := two_mul_maxSubsetSum ha
  have halg : a * (2 * n - a + 1) = a * (a + 1) + 2 * (a * (n - a)) := by
    zify [ha, (by omega : a ≤ 2 * n)]
    ring
  omega

theorem maxSubsetSum_cast_real {n a : ℕ} (ha : a ≤ n) :
    (maxSubsetSum n a : ℝ) = ((a : ℝ) / 2) * (2 * (n : ℝ) - (a : ℝ) + 1) := by
  have hnat : (2 : ℝ) * (maxSubsetSum n a : ℝ) = (a : ℝ) * (2 * (n : ℝ) - (a : ℝ) + 1) := by
    have h2 := two_mul_maxSubsetSum ha
    have hcast : (2 : ℝ) * (maxSubsetSum n a : ℝ) =
        ((a : ℝ) * ((2 * n - a + 1 : ℕ) : ℝ)) := by
      exact_mod_cast h2
    have hsub : ((2 * n - a + 1 : ℕ) : ℝ) = 2 * (n : ℝ) - (a : ℝ) + 1 := by
      have hle : a ≤ 2 * n := by omega
      push_cast [hle]
      ring
    rw [hcast, hsub]
  linarith

theorem maxSubsetSum_eq_sum_rev {n a : ℕ} (ha : a ≤ n) :
    maxSubsetSum n a = ∑ k ∈ Finset.Icc 1 a, (n - k + 1) := by
  have hadd :
      (∑ k ∈ Finset.Icc 1 a, (n - k + 1)) + ∑ k ∈ Finset.Icc 1 a, k = a * (n + 1) := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ k ∈ Finset.Icc 1 a, (n - k + 1) + k = n + 1 := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      smul_eq_mul]
  have htri : ∑ k ∈ Finset.Icc 1 a, k = minSubsetSum a := (minSubsetSum_eq_sum_Icc a).symm
  have hmin := two_mul_minSubsetSum a
  have hmax := two_mul_maxSubsetSum ha
  have hsum_eq : a * (2 * n - a + 1) + a * (a + 1) = 2 * (a * (n + 1)) := by
    zify [ha, (by omega : a ≤ 2 * n)]
    ring
  omega

theorem maxSubsetSum_eq_sum_top_Icc {n a : ℕ} (ha : a ≤ n) :
    maxSubsetSum n a = ∑ x ∈ Finset.Icc (n - a + 1) n, x := by
  rw [maxSubsetSum_eq_sum_rev ha]
  refine Finset.sum_nbij (fun k ↦ n - k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
    dsimp only at heq
    omega
  · intro x hx
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx
    refine ⟨n - x + 1, Finset.mem_Icc.mpr (by omega), ?_⟩
    dsimp only
    omega
  · intro _ _
    rfl

/-! ### 3. Theorem 6: Subsequence-Sum Bounds (`math.tex:460--464`) -/

private theorem strictDropSeq_lower_bound {n a : ℕ} {drops : Fin a → ℕ}
    (hdrops : StrictDropSeq n a drops) :
    ∀ k : ℕ, (hk : k < a) → k + 1 ≤ drops ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact (hdrops.1 ⟨0, hk⟩).1
  | succ m ih =>
    intro hm
    have hm' : m < a := Nat.lt_of_succ_lt hm
    have hih := ih hm'
    have hlt : drops ⟨m, hm'⟩ < drops ⟨m + 1, hm⟩ :=
      hdrops.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    omega

private theorem strictDropSeq_upper_gap {n a : ℕ} {drops : Fin a → ℕ}
    (hdrops : StrictDropSeq n a drops) :
    ∀ d k : ℕ, (hk : k < a) → k + d = a - 1 → drops ⟨k, hk⟩ + d ≤ n := by
  intro d
  induction d with
  | zero =>
    intro k hk _
    simpa using (hdrops.1 ⟨k, hk⟩).2
  | succ m ih =>
    intro k hk hsum
    have hk1 : k + 1 < a := by omega
    have hih := ih (k + 1) hk1 (by omega)
    have hlt : drops ⟨k, hk⟩ < drops ⟨k + 1, hk1⟩ :=
      hdrops.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

/-- Any `StrictDropSeq n a drops` satisfies `a ≤ n`. -/
theorem strictDropSeq_le_n {n a : ℕ} {drops : Fin a → ℕ} (hdrops : StrictDropSeq n a drops) :
    a ≤ n := by
  cases a with
  | zero => exact Nat.zero_le n
  | succ m =>
    have hlo := strictDropSeq_lower_bound hdrops m (Nat.lt_succ_self m)
    have hhi := (hdrops.1 ⟨m, Nat.lt_succ_self m⟩).2
    omega

/-- Pointwise position bounds for any `StrictDropSeq n a drops`:
`i + 1 ≤ drops i ≤ n - a + i + 1` for every `i : Fin a`. -/
theorem strictDropSeq_index_bounds {n a : ℕ} {drops : Fin a → ℕ}
    (hdrops : StrictDropSeq n a drops) (i : Fin a) :
    i.1 + 1 ≤ drops i ∧ drops i ≤ n - a + i.1 + 1 := by
  have ha : a ≤ n := strictDropSeq_le_n hdrops
  have hlo : i.1 + 1 ≤ drops i := strictDropSeq_lower_bound hdrops i.1 i.2
  have hsub : i.1 + (a - 1 - i.1) = a - 1 := by omega
  have hhi : drops i + (a - 1 - i.1) ≤ n :=
    strictDropSeq_upper_gap hdrops (a - 1 - i.1) i.1 i.2 hsub
  exact ⟨hlo, by omega⟩

private theorem sum_fin_succ_eq_sum_Icc {β : Type*} [AddCommMonoid β] (a : ℕ) (f : ℕ → β) :
    (∑ i : Fin a, f (i.1 + 1)) = ∑ k ∈ Finset.Icc 1 a, f k := by
  refine Finset.sum_nbij (fun i : Fin a ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _
    rfl

/-- General version of Theorem 6 (`math.tex:460--464`): for ANY strictly increasing sequence
`b : ℕ → ℕ` and any strictly increasing `a`-element index subsequence `drops` of `{1, ..., n}`,
`∑ k ∈ Icc 1 a, b k ≤ ∑ i, b (drops i) ≤ ∑ k ∈ Icc 1 a, b (n - k + 1)`. -/
theorem theorem_6_general_bounds {n a : ℕ} {b : ℕ → ℕ} (hb : StrictMono b)
    {drops : Fin a → ℕ} (hdrops : StrictDropSeq n a drops) :
    (∑ k ∈ Finset.Icc 1 a, b k) ≤ (∑ i : Fin a, b (drops i)) ∧
      (∑ i : Fin a, b (drops i)) ≤ ∑ k ∈ Finset.Icc 1 a, b (n - k + 1) := by
  have ha : a ≤ n := strictDropSeq_le_n hdrops
  have hlow_sum : ∑ k ∈ Finset.Icc 1 a, b k = ∑ i : Fin a, b (i.1 + 1) :=
    (sum_fin_succ_eq_sum_Icc a b).symm
  have hhi_sum :
      ∑ k ∈ Finset.Icc 1 a, b (n - k + 1) = ∑ i : Fin a, b (n - a + i.1 + 1) := by
    symm
    refine Finset.sum_nbij (fun i : Fin a ↦ a - i.1) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.coe_Icc, Set.mem_Icc] at hk
      exact ⟨⟨a - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro i _
      congr 1
      omega
  refine ⟨?_, ?_⟩
  · rw [hlow_sum]
    exact Finset.sum_le_sum fun i _ ↦ hb.monotone (strictDropSeq_index_bounds hdrops i).1
  · rw [hhi_sum]
    exact Finset.sum_le_sum fun i _ ↦ hb.monotone (strictDropSeq_index_bounds hdrops i).2

/-- Theorem 6 (`math.tex:460--464`) for the canonical node-position sequence `b_k = k` over `ℕ`:
`minSubsetSum a ≤ ∑ i, drops i ≤ maxSubsetSum n a`. -/
theorem theorem_6_canonical_nat {n a : ℕ} {drops : Fin a → ℕ}
    (hdrops : StrictDropSeq n a drops) :
    minSubsetSum a ≤ (∑ i : Fin a, drops i) ∧
      (∑ i : Fin a, drops i) ≤ maxSubsetSum n a := by
  have ha : a ≤ n := strictDropSeq_le_n hdrops
  have hgen := theorem_6_general_bounds (b := id) strictMono_id hdrops
  simp only [id_eq] at hgen
  rw [← minSubsetSum_eq_sum_Icc a, ← maxSubsetSum_eq_sum_rev ha] at hgen
  exact hgen

/-- Theorem 6 (`math.tex:460--464`) for the canonical node-position sequence `b_k = k` over `ℝ`:
`∑ k ∈ Icc 1 a, (k : ℝ) ≤ ∑ i, (drops i : ℝ) ≤ (a / 2) * (2n - a + 1)`. -/
theorem theorem_6_canonical_real {n a : ℕ} {drops : Fin a → ℕ}
    (hdrops : StrictDropSeq n a drops) :
    (∑ k ∈ Finset.Icc 1 a, (k : ℝ)) ≤ (∑ i : Fin a, (drops i : ℝ)) ∧
      (∑ i : Fin a, (drops i : ℝ)) ≤
        ((a : ℝ) / 2) * (2 * (n : ℝ) - (a : ℝ) + 1) := by
  have ha : a ≤ n := strictDropSeq_le_n hdrops
  have hnat := theorem_6_canonical_nat hdrops
  have hcast_lo : (minSubsetSum a : ℝ) ≤ ((∑ i : Fin a, drops i : ℕ) : ℝ) := by
    exact_mod_cast hnat.1
  have hcast_hi : ((∑ i : Fin a, drops i : ℕ) : ℝ) ≤ (maxSubsetSum n a : ℝ) := by
    exact_mod_cast hnat.2
  have hmin_eq : (minSubsetSum a : ℝ) = ∑ k ∈ Finset.Icc 1 a, (k : ℝ) := by
    rw [minSubsetSum_eq_sum_Icc]
    push_cast
    rfl
  rw [hmin_eq, Nat.cast_sum] at hcast_lo
  rw [Nat.cast_sum, maxSubsetSum_cast_real ha] at hcast_hi
  exact ⟨hcast_lo, hcast_hi⟩

/-- Canonical strictly increasing drop sequence associated to an `a`-element subset
`s ∈ dropCombs n a`. -/
@[expose] def dropCombSeq {n a : ℕ} (s : Finset ℕ) (hs : s ∈ dropCombs n a) : Fin a → ℕ :=
  fun i ↦ s.orderEmbOfFin (mem_dropCombs.mp hs).2 i

theorem dropCombSeq_strictDropSeq {n a : ℕ} (s : Finset ℕ) (hs : s ∈ dropCombs n a) :
    StrictDropSeq n a (dropCombSeq s hs) := by
  have hsub := (mem_dropCombs.mp hs).1
  refine ⟨fun i ↦ ?_, (s.orderEmbOfFin (mem_dropCombs.mp hs).2).strictMono⟩
  exact Finset.mem_Icc.mp (hsub (Finset.orderEmbOfFin_mem s (mem_dropCombs.mp hs).2 i))

theorem sum_dropCombSeq {n a : ℕ} (s : Finset ℕ) (hs : s ∈ dropCombs n a) :
    (∑ i : Fin a, dropCombSeq s hs i) = subsetSum s := by
  rw [subsetSum_eq]
  refine Finset.sum_nbij (fun i : Fin a ↦ dropCombSeq s hs i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.orderEmbOfFin_mem s (mem_dropCombs.mp hs).2 i
  · intro i₁ _ i₂ _ heq
    exact (s.orderEmbOfFin (mem_dropCombs.mp hs).2).injective heq
  · intro x hx
    have hrange := Finset.range_orderEmbOfFin s (mem_dropCombs.mp hs).2
    have hx' : x ∈ Set.range (s.orderEmbOfFin (mem_dropCombs.mp hs).2) := by
      rw [hrange]
      exact hx
    rcases hx' with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, hi⟩
  · intro _ _
    rfl

/-- Theorem 6 (`math.tex:460--464`) formulated directly over `dropCombs n a`. -/
theorem theorem_6_finset {n a : ℕ} {s : Finset ℕ} (hs : s ∈ dropCombs n a) :
    minSubsetSum a ≤ subsetSum s ∧ subsetSum s ≤ maxSubsetSum n a := by
  rw [← sum_dropCombSeq s hs]
  exact theorem_6_canonical_nat (dropCombSeq_strictDropSeq s hs)

/-! ### 4. Relative Minimum, Maximum, and Average Time Wastage (Equations (44)--(48)) -/

/-- Relative maximum time wastage for `a` packet drops along an `n`-node path (Equation (45)):
`(a / 2)(2n - a + 1)(^p T_d + ^p T'_d) + a T_f`. -/
@[expose] noncomputable def relMaxWastage (n a : ℕ) (d : HopDelays) : ℝ :=
  ((a : ℝ) / 2) * (2 * (n : ℝ) - (a : ℝ) + 1) * (d.fwdDelay + d.icmpDelay) +
    (a : ℝ) * d.fragDelay

/-- Relative minimum time wastage for `a` packet drops (Equation (47)):
`(a / 2)(a + 1)(^p T_d + ^p T'_d) + a T_f`. -/
@[expose] noncomputable def relMinWastage (a : ℕ) (d : HopDelays) : ℝ :=
  ((a : ℝ) / 2) * ((a : ℝ) + 1) * (d.fwdDelay + d.icmpDelay) + (a : ℝ) * d.fragDelay

/-- Relative average time wastage for `a` packet drops along an `n`-node path (Equation (48)):
`(a / 2)(n + 1)(^p T_d + ^p T'_d) + a T_f`. -/
@[expose] noncomputable def relAvgWastage (n a : ℕ) (d : HopDelays) : ℝ :=
  ((a : ℝ) / 2) * ((n : ℝ) + 1) * (d.fwdDelay + d.icmpDelay) + (a : ℝ) * d.fragDelay

/-- Time wastage incurred by dropping at the 1-based node positions in `s : Finset ℕ`. -/
@[expose] def subsetDropWastage (d : HopDelays) (s : Finset ℕ) : ℝ :=
  (subsetSum s : ℝ) * (d.fwdDelay + d.icmpDelay) + (s.card : ℝ) * d.fragDelay

/-- Sum form of Equation (44) (`math.tex:467`):
`relMaxWastage n a d = ∑ i ∈ Icc 1 a, (n - i + 1)(^p T_d + ^p T'_d) + a T_f`. -/
theorem relMaxWastage_eq_sum {n a : ℕ} (ha : a ≤ n) (d : HopDelays) :
    relMaxWastage n a d =
      (∑ i ∈ Finset.Icc 1 a, ((n - i + 1 : ℕ) : ℝ) * (d.fwdDelay + d.icmpDelay)) +
        (a : ℝ) * d.fragDelay := by
  rw [relMaxWastage, ← maxSubsetSum_cast_real ha, maxSubsetSum_eq_sum_rev ha, Nat.cast_sum,
    Finset.sum_mul]

/-- Sum form of Equation (46) (`math.tex:472`):
`relMinWastage a d = ∑ i ∈ Icc 1 a, i (^p T_d + ^p T'_d) + a T_f`. -/
theorem relMinWastage_eq_sum (a : ℕ) (d : HopDelays) :
    relMinWastage a d =
      (∑ i ∈ Finset.Icc 1 a, (i : ℝ) * (d.fwdDelay + d.icmpDelay)) +
        (a : ℝ) * d.fragDelay := by
  rw [relMinWastage, ← minSubsetSum_cast_real a, minSubsetSum_eq_sum_Icc a, Nat.cast_sum,
    Finset.sum_mul]

/-- The first `a` intermediate nodes `1, ..., a` form a `StrictDropSeq n a` whenever `a ≤ n`. -/
theorem relMinDropSeq_strict {n a : ℕ} (ha : a ≤ n) :
    StrictDropSeq n a (fun i : Fin a ↦ i.1 + 1) :=
  ⟨fun i ↦ ⟨by dsimp only; omega, by dsimp only; have := i.2; omega⟩,
    fun _ _ hij ↦ Nat.add_lt_add_right hij 1⟩

/-- The last `a` intermediate nodes `n - a + 1, ..., n` form a `StrictDropSeq n a` whenever
`a ≤ n`. -/
theorem relMaxDropSeq_strict {n a : ℕ} (ha : a ≤ n) :
    StrictDropSeq n a (fun i : Fin a ↦ n - a + i.1 + 1) :=
  ⟨fun i ↦ ⟨by dsimp only; omega, by dsimp only; have := i.2; omega⟩,
    fun _ _ hij ↦ by dsimp only; omega⟩

/-- Admissible `n`-node path realizing `a` drops at the `a` nodes nearest the source
(`{1, ..., a}`), achieving `relMinWastage a d`. -/
@[expose] def relMinDropPath (n a : ℕ) (ha : a ≤ n) : PmtudPath n :=
  multiDropPath n a (fun i : Fin a ↦ i.1 + 1) (relMinDropSeq_strict ha)

/-- Admissible `n`-node path realizing `a` drops at the `a` nodes nearest the destination
(`{n - a + 1, ..., n}`), achieving `relMaxWastage n a d`. -/
@[expose] def relMaxDropPath (n a : ℕ) (ha : a ≤ n) : PmtudPath n :=
  multiDropPath n a (fun i : Fin a ↦ n - a + i.1 + 1) (relMaxDropSeq_strict ha)

theorem relMinDropPath_admissible (n a : ℕ) (ha : a ≤ n) :
    AdmissiblePath (relMinDropPath n a ha) :=
  multiDropPath_admissible n a _ _

theorem relMaxDropPath_admissible (n a : ℕ) (ha : a ≤ n) :
    AdmissiblePath (relMaxDropPath n a ha) :=
  multiDropPath_admissible n a _ _

theorem networkWastage_relMinDropPath (n a : ℕ) (ha : a ≤ n) (d : HopDelays) :
    networkWastage (relMinDropPath n a ha) d = relMinWastage a d := by
  rw [relMinDropPath, theorem_3_multiDropPath, relMinWastage_eq_sum]
  congr 1
  exact sum_fin_succ_eq_sum_Icc a (fun k ↦ (k : ℝ) * (d.fwdDelay + d.icmpDelay))

theorem networkWastage_relMaxDropPath (n a : ℕ) (ha : a ≤ n) (d : HopDelays) :
    networkWastage (relMaxDropPath n a ha) d = relMaxWastage n a d := by
  rw [relMaxDropPath, theorem_3_multiDropPath, relMaxWastage_eq_sum ha]
  congr 1
  refine Finset.sum_nbij (fun i : Fin a ↦ a - i.1) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    exact ⟨⟨a - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro i _
    have hidx : n - a + i.1 + 1 = n - (a - i.1) + 1 := by omega
    rw [hidx]

/-- For any strictly increasing `a`-drop sequence on an `n`-node path under nonnegative delays,
sequence time wastage is bounded between `relMinWastage a d` and `relMaxWastage n a d`
(Equations (45) and (47)). -/
theorem relMinWastage_le_seqDropWastage_le_relMaxWastage {n a : ℕ} {drops : Fin a → ℕ}
    (hdrops : StrictDropSeq n a drops) {d : HopDelays} (hd : NonnegDelays d) :
    relMinWastage a d ≤ seqDropWastage d drops ∧
      seqDropWastage d drops ≤ relMaxWastage n a d := by
  have ha : a ≤ n := strictDropSeq_le_n hdrops
  have h6 := theorem_6_canonical_real hdrops
  have hmin_eq : ∑ k ∈ Finset.Icc 1 a, (k : ℝ) = ((a : ℝ) / 2) * ((a : ℝ) + 1) := by
    rw [← minSubsetSum_cast_real a, minSubsetSum_eq_sum_Icc a]
    push_cast
    rfl
  rw [hmin_eq] at h6
  rw [theorem_3_formula, relMinWastage, relMaxWastage]
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right h6.1 hd.roundTrip_nonneg]
  · linarith [mul_le_mul_of_nonneg_right h6.2 hd.roundTrip_nonneg]

/-- Operational relative min/max wastage sandwich: for every path `path : PmtudPath n` incurring
`a` drops under nonnegative delays, `relMinWastage a d ≤ networkWastage path d ≤ relMaxWastage n a
d`. -/
theorem relMinWastage_le_networkWastage_le_relMaxWastage {n a : ℕ} (path : PmtudPath n)
    (hlen : (pmtudExecute path).length = a) {d : HopDelays} (hd : NonnegDelays d) :
    relMinWastage a d ≤ networkWastage path d ∧
      networkWastage path d ≤ relMaxWastage n a d := by
  rcases hlen with rfl
  let drops : Fin (pmtudExecute path).length → ℕ := fun i ↦ (pmtudExecute path)[i]
  have hdrops : StrictDropSeq n (pmtudExecute path).length drops :=
    pmtudExecute_strictDropSeq path
  have hseq : networkWastage path d = seqDropWastage d drops := by
    rw [networkWastage_eq, ← listDropWastage_ofFn]
    congr 1
    exact (List.ofFn_getElem (xs := pmtudExecute path)).symm
  rw [hseq]
  exact relMinWastage_le_seqDropWastage_le_relMaxWastage hdrops hd

/-- Relative average time wastage (Equation (48)) equals the midpoint of relative minimum and
relative maximum time wastage. -/
theorem relAvgWastage_eq_midpoint (n a : ℕ) (d : HopDelays) :
    relAvgWastage n a d = (relMinWastage a d + relMaxWastage n a d) / 2 := by
  simp only [relAvgWastage, relMinWastage, relMaxWastage]
  ring

/-! ### 5. Involution Symmetry and Exact Mean over All `C(n, a)` Combinations -/

/-- Mirror reflection `x ↦ n + 1 - x` on subsets of `{1, ..., n}`. -/
@[expose] def reflectSubset (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image (fun x ↦ n + 1 - x)

private theorem reflectSubset_mem_dropCombs {n a : ℕ} {s : Finset ℕ} (hs : s ∈ dropCombs n a) :
    reflectSubset n s ∈ dropCombs n a := by
  rw [mem_dropCombs] at hs ⊢
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [reflectSubset, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxI := Finset.mem_Icc.mp (hs.1 hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [reflectSubset, Finset.card_image_of_injOn]
    · exact hs.2
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Finset.mem_Icc.mp (hs.1 hx₁)
      have h2 := Finset.mem_Icc.mp (hs.1 hx₂)
      dsimp only at heq
      omega

private theorem reflectSubset_involutive {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 n) :
    reflectSubset n (reflectSubset n s) = s := by
  ext x
  simp only [reflectSubset, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hzI := Finset.mem_Icc.mp (hs hz)
    have hxz : n + 1 - (n + 1 - z) = z := by omega
    rw [hxz]
    exact hz
  · intro hx
    have hxI := Finset.mem_Icc.mp (hs hx)
    exact ⟨n + 1 - x, ⟨x, hx, rfl⟩, by omega⟩

theorem subsetSum_reflectSubset {n a : ℕ} {s : Finset ℕ} (hs : s ∈ dropCombs n a) :
    subsetSum (reflectSubset n s) + subsetSum s = a * (n + 1) := by
  have hs' := mem_dropCombs.mp hs
  rw [subsetSum_eq, subsetSum_eq, reflectSubset, Finset.sum_image]
  · rw [← Finset.sum_add_distrib]
    have hcongr : ∀ x ∈ s, (n + 1 - x) + x = n + 1 := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hs'.1 hx)
      omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hs'.2, smul_eq_mul]
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := Finset.mem_Icc.mp (hs'.1 hx₁)
    have h2 := Finset.mem_Icc.mp (hs'.1 hx₂)
    dsimp only at heq
    omega

/-- The sum of `subsetSum s` over all `C(n, a)` combinations satisfies
`2 * ∑ s ∈ dropCombs n a, subsetSum s = Nat.choose n a * (a * (n + 1))`. -/
theorem two_mul_sum_subsetSum_dropCombs (n a : ℕ) :
    2 * (∑ s ∈ dropCombs n a, subsetSum s) = Nat.choose n a * (a * (n + 1)) := by
  have hbij :
      (∑ s ∈ dropCombs n a, subsetSum (reflectSubset n s)) =
        ∑ s ∈ dropCombs n a, subsetSum s := by
    refine Finset.sum_nbij (reflectSubset n) ?_ ?_ ?_ ?_
    · intro s hs
      exact reflectSubset_mem_dropCombs hs
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := reflectSubset_involutive (mem_dropCombs.mp hs₁).1
      have h2 := reflectSubset_involutive (mem_dropCombs.mp hs₂).1
      rw [← h1, ← h2, heq]
    · intro s hs
      exact ⟨reflectSubset n s, reflectSubset_mem_dropCombs hs,
        reflectSubset_involutive (mem_dropCombs.mp hs).1⟩
    · intro _ _
      rfl
  calc
    2 * (∑ s ∈ dropCombs n a, subsetSum s)
        = (∑ s ∈ dropCombs n a, subsetSum (reflectSubset n s)) +
            ∑ s ∈ dropCombs n a, subsetSum s := by
          rw [hbij, two_mul]
    _ = ∑ s ∈ dropCombs n a, (subsetSum (reflectSubset n s) + subsetSum s) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ _s ∈ dropCombs n a, (a * (n + 1)) := by
          refine Finset.sum_congr rfl fun s hs ↦ subsetSum_reflectSubset hs
    _ = Nat.choose n a * (a * (n + 1)) := by
          rw [Finset.sum_const, dropCombs_card, smul_eq_mul]

/-- For `a ≤ n`, `relAvgWastage n a d` (Equation (48)) equals the exact uniform average of
`subsetDropWastage d s` across all `C(n, a)` size-`a` drop combinations. -/
theorem relAvgWastage_eq_mean_over_dropCombs {n a : ℕ} (ha : a ≤ n) (d : HopDelays) :
    (∑ s ∈ dropCombs n a, subsetDropWastage d s) / (Nat.choose n a : ℝ) =
      relAvgWastage n a d := by
  have hch_pos : (0 : ℝ) < (Nat.choose n a : ℝ) := by
    exact_mod_cast Nat.choose_pos ha
  have hsum_nat :
      (2 : ℝ) * (∑ s ∈ dropCombs n a, (subsetSum s : ℝ)) =
        (Nat.choose n a : ℝ) * ((a : ℝ) * ((n : ℝ) + 1)) := by
    have h := two_mul_sum_subsetSum_dropCombs n a
    have hcast : (2 : ℝ) * ((∑ s ∈ dropCombs n a, subsetSum s : ℕ) : ℝ) =
        ((Nat.choose n a * (a * (n + 1)) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    exact hcast
  have hsum_drop :
      ∑ s ∈ dropCombs n a, subsetDropWastage d s =
        (∑ s ∈ dropCombs n a, (subsetSum s : ℝ)) * (d.fwdDelay + d.icmpDelay) +
          (Nat.choose n a : ℝ) * ((a : ℝ) * d.fragDelay) := by
    have hcongr : ∀ s ∈ dropCombs n a,
        subsetDropWastage d s =
          (subsetSum s : ℝ) * (d.fwdDelay + d.icmpDelay) + (a : ℝ) * d.fragDelay := by
      intro s hs
      rw [subsetDropWastage, (mem_dropCombs.mp hs).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      dropCombs_card, nsmul_eq_mul]
  rw [hsum_drop, relAvgWastage]
  have hmul :
      2 * (∑ s ∈ dropCombs n a, (subsetSum s : ℝ)) * (d.fwdDelay + d.icmpDelay) =
        (Nat.choose n a : ℝ) * ((a : ℝ) * ((n : ℝ) + 1)) * (d.fwdDelay + d.icmpDelay) := by
    rw [hsum_nat]
  field_simp [hch_pos.ne']
  linarith

/-! ### 6. Theorem 7: Exact Count of Distinct Subset Sums (`math.tex:483--494`) -/

/-- Set of distinct partial sums `S_i` realized by `a`-element subsets of `{1, ..., n}`
(`math.tex:483--494`). -/
@[expose] def distinctSubsetSums (n a : ℕ) : Finset ℕ :=
  (dropCombs n a).image subsetSum

private theorem exists_shift_succ {n a : ℕ} {s : Finset ℕ} (hs : s ∈ dropCombs n a)
    (hlt : subsetSum s < maxSubsetSum n a) :
    ∃ x ∈ s, x < n ∧ x + 1 ∉ s := by
  by_contra hnone
  push Not at hnone
  have ha : a ≤ n := by
    have hle := Finset.card_le_card (mem_dropCombs.mp hs).1
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    rw [(mem_dropCombs.mp hs).2] at hle
    exact hle
  cases a with
  | zero =>
    have hempty : s = ∅ := Finset.card_eq_zero.mp (mem_dropCombs.mp hs).2
    rw [hempty] at hlt
    simp [subsetSum, maxSubsetSum] at hlt
  | succ m =>
    have hne : s.Nonempty := Finset.card_pos.mp (by rw [(mem_dropCombs.mp hs).2]; omega)
    set k := s.min' hne
    have hk_mem : k ∈ s := Finset.min'_mem s hne
    have hk_bounds := Finset.mem_Icc.mp ((mem_dropCombs.mp hs).1 hk_mem)
    have hup : ∀ j : ℕ, k ≤ j → j ≤ n → j ∈ s := by
      intro j hkj hjn
      induction j with
      | zero => omega
      | succ j ih =>
        rcases eq_or_lt_of_le hkj with heq | hlt'
        · rw [← heq]
          exact hk_mem
        · have hj_mem : j ∈ s := ih (by omega) (by omega)
          exact hnone j hj_mem (by omega)
    have hs_eq : s = Finset.Icc k n := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le s x hx,
          (Finset.mem_Icc.mp ((mem_dropCombs.mp hs).1 hx)).2⟩
      · intro hx
        have hx' := Finset.mem_Icc.mp hx
        exact hup x hx'.1 hx'.2
    have hcard : n + 1 - k = m + 1 := by
      have hc := (mem_dropCombs.mp hs).2
      rw [hs_eq, Nat.card_Icc] at hc
      exact hc
    have hk_eq : k = n - (m + 1) + 1 := by omega
    rw [hs_eq, hk_eq, subsetSum_eq, ← maxSubsetSum_eq_sum_top_Icc ha] at hlt
    exact lt_irrefl _ hlt

private theorem exists_comb_with_sum_add {n a : ℕ} (ha : a ≤ n) :
    ∀ k : ℕ, k ≤ a * (n - a) →
      ∃ s ∈ dropCombs n a, subsetSum s = minSubsetSum a + k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Finset.Icc 1 a, ?_, ?_⟩
    · rw [mem_dropCombs]
      refine ⟨Finset.Icc_subset_Icc le_rfl ha, ?_⟩
      simp
    · rw [subsetSum_eq, minSubsetSum_eq_sum_Icc, add_zero]
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨s, hs, hsum⟩
    have hlt : subsetSum s < maxSubsetSum n a := by
      rw [hsum, maxSubsetSum_eq_min_add ha]
      omega
    rcases exists_shift_succ hs hlt with ⟨x, hx, hxn, hx1⟩
    set s' := insert (x + 1) (s.erase x)
    have hx1_erase : x + 1 ∉ s.erase x := fun h ↦ hx1 (Finset.mem_of_mem_erase h)
    have hs' : s' ∈ dropCombs n a := by
      rw [mem_dropCombs]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy'
        · have hxI := Finset.mem_Icc.mp ((mem_dropCombs.mp hs).1 hx)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact (mem_dropCombs.mp hs).1 (Finset.mem_of_mem_erase hy')
      · rw [Finset.card_insert_of_notMem hx1_erase, Finset.card_erase_of_mem hx,
          (mem_dropCombs.mp hs).2]
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨x, hx⟩
        rw [(mem_dropCombs.mp hs).2] at hpos
        omega
    refine ⟨s', hs', ?_⟩
    rw [subsetSum_eq, Finset.sum_insert hx1_erase]
    have herase : (∑ y ∈ s.erase x, y) + x = subsetSum s := by
      rw [subsetSum_eq, Finset.sum_erase_add s _ hx]
    omega

/-- For `a ≤ n`, the set of distinct subset sums of `a`-element subsets of `{1, ..., n}` is the
contiguous integer interval `[minSubsetSum a, maxSubsetSum n a]` (`math.tex:483--494, 787`). -/
theorem distinctSubsetSums_eq_Icc {n a : ℕ} (ha : a ≤ n) :
    distinctSubsetSums n a = Finset.Icc (minSubsetSum a) (maxSubsetSum n a) := by
  ext S
  simp only [distinctSubsetSums, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact theorem_6_finset hs
  · rintro ⟨hlo, hhi⟩
    have hk : S - minSubsetSum a ≤ a * (n - a) := by
      rw [maxSubsetSum_eq_min_add ha] at hhi
      omega
    rcases exists_comb_with_sum_add ha (S - minSubsetSum a) hk with ⟨s, hs, hsum⟩
    exact ⟨s, hs, by omega⟩

/-- **Theorem 7** (`math.tex:483--494`, Equation (50)): for `a ≤ n`, there are exactly
`a * (n - a) + 1` distinct subset sums among the `C(n, a)` size-`a` subsequences of
`{1, ..., n}`. -/
theorem theorem_7_card_distinctSubsetSums {n a : ℕ} (ha : a ≤ n) :
    (distinctSubsetSums n a).card = a * (n - a) + 1 := by
  rw [distinctSubsetSums_eq_Icc ha, Nat.card_Icc, maxSubsetSum_eq_min_add ha]
  omega

/-- Strictly increasing 1-based enumeration `S_i = minSubsetSum a + (i - 1)` of the distinct
subset sums for `i ∈ {1, ..., a(n - a) + 1}` (`math.tex:493, 782--787`). -/
@[expose] def enumDistinctSum (a i : ℕ) : ℕ :=
  minSubsetSum a + (i - 1)

/-- `enumDistinctSum a` is strictly increasing on `i ≥ 1`, maps `{1, ..., a(n - a) + 1}` onto
`distinctSubsetSums n a`, and satisfies Equations (51)--(52): `S_1 = a(a + 1)/2` and
`S_{a(n - a) + 1} = a(2n - a + 1)/2`. -/
theorem theorem_7_monotone_enum {n a : ℕ} (ha : a ≤ n) :
    (∀ i j : ℕ, 1 ≤ i → i < j → enumDistinctSum a i < enumDistinctSum a j) ∧
      (Finset.Icc 1 (a * (n - a) + 1)).image (enumDistinctSum a) = distinctSubsetSums n a ∧
      enumDistinctSum a 1 = minSubsetSum a ∧
      enumDistinctSum a (a * (n - a) + 1) = maxSubsetSum n a := by
  refine ⟨fun i j hi hij ↦ by unfold enumDistinctSum; omega, ?_, ?_, ?_⟩
  · rw [distinctSubsetSums_eq_Icc ha, maxSubsetSum_eq_min_add ha]
    ext S
    simp only [Finset.mem_image, Finset.mem_Icc, enumDistinctSum]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      omega
    · rintro ⟨hlo, hhi⟩
      exact ⟨S - minSubsetSum a + 1, ⟨by omega, by omega⟩, by omega⟩
  · simp [enumDistinctSum]
  · rw [enumDistinctSum, maxSubsetSum_eq_min_add ha]
    omega

/-! ### 7. Sum Frequencies `ν(S_i)`, Symmetry, and Extremal Uniqueness -/

/-- Frequency `ν(S_i)` of a subset sum `S`: the number of `a`-element combinations in `{1, ..., n}`
whose elements sum to `S` (`math.tex:39, 500--787`). -/
@[expose] def sumFreq (n a S : ℕ) : ℕ :=
  ((dropCombs n a).filter (fun s ↦ subsetSum s = S)).card

/-- Partition identity (`math.tex:889`): summing `ν(S_i)` over all distinct sums `S_i` yields
`Nat.choose n a`. -/
theorem sum_sumFreq_eq_choose (n a : ℕ) :
    ∑ S ∈ distinctSubsetSums n a, sumFreq n a S = Nat.choose n a := by
  rw [← dropCombs_card n a, distinctSubsetSums]
  have h := Finset.card_eq_sum_card_fiberwise (f := subsetSum) (s := dropCombs n a)
    (t := (dropCombs n a).image subsetSum) (fun s hs ↦ Finset.mem_image_of_mem subsetSum hs)
  simpa [sumFreq] using h.symm

/-- Within-`a` mirror symmetry of sum frequencies (`math.tex:766, 779`):
for `S ≤ a * (n + 1)`, `ν(S) = ν(a(n + 1) - S)`. -/
theorem sumFreq_mirror_symm (n a S : ℕ) (hS : S ≤ a * (n + 1)) :
    sumFreq n a S = sumFreq n a (a * (n + 1) - S) := by
  unfold sumFreq
  refine Finset.card_nbij (reflectSubset n) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter] at hs ⊢
    refine ⟨reflectSubset_mem_dropCombs hs.1, ?_⟩
    have hsum := subsetSum_reflectSubset hs.1
    omega
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
    have h1 := reflectSubset_involutive (mem_dropCombs.mp hs₁.1).1
    have h2 := reflectSubset_involutive (mem_dropCombs.mp hs₂.1).1
    rw [← h1, ← h2, heq]
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter] at hs
    refine ⟨reflectSubset n s, ?_, reflectSubset_involutive (mem_dropCombs.mp hs.1).1⟩
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨reflectSubset_mem_dropCombs hs.1, ?_⟩
    have hsum := subsetSum_reflectSubset hs.1
    omega

/-- Indexed mirror symmetry: for `a ≤ n` and `k ≤ a * (n - a)`,
`ν(minSubsetSum a + k) = ν(maxSubsetSum n a - k)`. -/
theorem sumFreq_mirror_symm_offset {n a k : ℕ} (ha : a ≤ n) (hk : k ≤ a * (n - a)) :
    sumFreq n a (minSubsetSum a + k) = sumFreq n a (maxSubsetSum n a - k) := by
  have hsum : minSubsetSum a + maxSubsetSum n a = a * (n + 1) := by
    have h1 := two_mul_minSubsetSum a
    have h2 := two_mul_maxSubsetSum ha
    have halg : a * (a + 1) + a * (2 * n - a + 1) = 2 * (a * (n + 1)) := by
      zify [ha, (by omega : a ≤ 2 * n)]
      ring
    omega
  have hmax : maxSubsetSum n a = minSubsetSum a + a * (n - a) := maxSubsetSum_eq_min_add ha
  have hle : minSubsetSum a + k ≤ a * (n + 1) := by omega
  have hsym := sumFreq_mirror_symm n a (minSubsetSum a + k) hle
  have heq : a * (n + 1) - (minSubsetSum a + k) = maxSubsetSum n a - k := by omega
  rwa [heq] at hsym

/-- Complement symmetry across `a` and `n - a` (`math.tex:769`):
for `a ≤ n` and `S ≤ triangular n`, `sumFreq n a S = sumFreq n (n - a) (triangular n - S)`. -/
theorem sumFreq_complement_symm {n a S : ℕ} (ha : a ≤ n) (hS : S ≤ triangular n) :
    sumFreq n a S = sumFreq n (n - a) (triangular n - S) := by
  unfold sumFreq
  refine Finset.card_nbij (fun s ↦ Finset.Icc 1 n \ s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, mem_dropCombs] at hs ⊢
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hs.1.1, Nat.card_Icc, Nat.add_sub_cancel, hs.1.2]
    · have hsum : subsetSum (Finset.Icc 1 n \ s) + subsetSum s = triangular n := by
        rw [subsetSum_eq, subsetSum_eq, triangular_eq, Finset.sum_sdiff hs.1.1]
      omega
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_dropCombs] at hs₁ hs₂
    have h1 : Finset.Icc 1 n \ (Finset.Icc 1 n \ s₁) = s₁ := Finset.sdiff_sdiff_eq_self hs₁.1.1
    have h2 : Finset.Icc 1 n \ (Finset.Icc 1 n \ s₂) = s₂ := Finset.sdiff_sdiff_eq_self hs₂.1.1
    rw [← h1, ← h2]
    exact congrArg (fun t ↦ Finset.Icc 1 n \ t) heq
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, mem_dropCombs] at hs
    refine ⟨Finset.Icc 1 n \ s, ?_, Finset.sdiff_sdiff_eq_self hs.1.1⟩
    simp only [Finset.mem_coe, Finset.mem_filter, mem_dropCombs]
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hs.1.1, Nat.card_Icc, Nat.add_sub_cancel, hs.1.2]
      omega
    · have hsum : subsetSum (Finset.Icc 1 n \ s) + subsetSum s = triangular n := by
        rw [subsetSum_eq, subsetSum_eq, triangular_eq, Finset.sum_sdiff hs.1.1]
      omega

/-- Uniqueness of the minimum subset sum (`math.tex:779, 889`): for `a ≤ n`, `Icc 1 a` is the
unique `a`-element subset of `{1, ..., n}` with sum `minSubsetSum a`, so
`sumFreq n a (minSubsetSum a) = 1`. -/
theorem sumFreq_minSubsetSum {n a : ℕ} (ha : a ≤ n) :
    sumFreq n a (minSubsetSum a) = 1 := by
  have hfilt :
      (dropCombs n a).filter (fun s ↦ subsetSum s = minSubsetSum a) = {Finset.Icc 1 a} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hsum⟩
      let f := dropCombSeq s hs
      have hdrops : StrictDropSeq n a f := dropCombSeq_strictDropSeq s hs
      have hsum_f : ∑ i : Fin a, f i = ∑ i : Fin a, (i.1 + 1) := by
        rw [sum_dropCombSeq s hs, hsum, minSubsetSum_eq_sum_Icc]
        exact (sum_fin_succ_eq_sum_Icc a id).symm
      have hpoint : ∀ i : Fin a, f i = i.1 + 1 := by
        have hle : ∀ i ∈ (Finset.univ : Finset (Fin a)), i.1 + 1 ≤ f i :=
          fun i _ ↦ (strictDropSeq_index_bounds hdrops i).1
        have heq_all := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_f.symm
        exact fun i ↦ (heq_all i (Finset.mem_univ i)).symm
      ext x
      constructor
      · intro hx
        have hrange := Finset.range_orderEmbOfFin s (mem_dropCombs.mp hs).2
        have hx' : x ∈ Set.range (s.orderEmbOfFin (mem_dropCombs.mp hs).2) := by
          rw [hrange]
          exact hx
        rcases hx' with ⟨i, rfl⟩
        change f i ∈ Finset.Icc 1 a
        rw [hpoint i, Finset.mem_Icc]
        omega
      · intro hx
        simp only [Finset.mem_Icc] at hx
        have hmem := Finset.orderEmbOfFin_mem s (mem_dropCombs.mp hs).2 ⟨x - 1, by omega⟩
        change f ⟨x - 1, by omega⟩ ∈ s at hmem
        rw [hpoint ⟨x - 1, by omega⟩] at hmem
        have hxeq : x - 1 + 1 = x := by omega
        rwa [hxeq] at hmem
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [mem_dropCombs]
        exact ⟨Finset.Icc_subset_Icc le_rfl ha, by simp⟩
      · rw [subsetSum_eq, minSubsetSum_eq_sum_Icc]
  rw [sumFreq, hfilt, Finset.card_singleton]

/-- Uniqueness of the maximum subset sum (`math.tex:779, 889`): for `a ≤ n`,
`sumFreq n a (maxSubsetSum n a) = 1`. -/
theorem sumFreq_maxSubsetSum {n a : ℕ} (ha : a ≤ n) :
    sumFreq n a (maxSubsetSum n a) = 1 := by
  have hsym := sumFreq_mirror_symm_offset ha (Nat.zero_le (a * (n - a)))
  simpa [sumFreq_minSubsetSum ha] using hsym.symm

/-- Endpoint drop-count frequencies (`math.tex:774`): for `a = 0` and `a = n`, the unique subset
sum occurs with frequency `1`. -/
theorem sumFreq_zero_and_all (n : ℕ) :
    sumFreq n 0 0 = 1 ∧ sumFreq n n (triangular n) = 1 := by
  have h0 : minSubsetSum 0 = 0 := by simp [minSubsetSum]
  have hn : minSubsetSum n = triangular n := minSubsetSum_eq_triangular n
  exact ⟨h0 ▸ sumFreq_minSubsetSum (Nat.zero_le n), hn ▸ sumFreq_minSubsetSum le_rfl⟩

/-- Parity characterization for the midpoint sum: for `a ≤ n`, the number of distinct sums
`a(n - a) + 1` is odd if and only if `a(n + 1)` is even (so the average sum `a(n + 1) / 2` is an
exact integer). -/
theorem odd_numDistinctSums_iff_even_avgNum {n a : ℕ} (ha : a ≤ n) :
    Odd (a * (n - a) + 1) ↔ Even (a * (n + 1)) := by
  rw [Nat.odd_iff, Nat.even_iff]
  have h1 : a * (n - a) + a * (a + 1) = a * (n + 1) := by
    zify [ha]
    ring
  have h2 : a * (a + 1) % 2 = 0 := by
    have hmul := two_mul_minSubsetSum a
    omega
  omega

/-- When `a ≤ n` and `a(n - a) + 1` is odd, the exact integer average sum `a(n + 1) / 2` lies in
`distinctSubsetSums n a`. -/
theorem avgSubsetSum_mem_distinctSubsetSums {n a : ℕ} (ha : a ≤ n)
    (hodd : Odd (a * (n - a) + 1)) :
    a * (n + 1) / 2 ∈ distinctSubsetSums n a := by
  rw [distinctSubsetSums_eq_Icc ha, Finset.mem_Icc]
  have hev : Even (a * (n + 1)) := (odd_numDistinctSums_iff_even_avgNum ha).mp hodd
  rcases hev with ⟨m, hm⟩
  have hdiv : a * (n + 1) / 2 = m := by omega
  have h1 := two_mul_minSubsetSum a
  have h2 := two_mul_maxSubsetSum ha
  have hlo : a * (a + 1) ≤ a * (n + 1) := Nat.mul_le_mul_left a (Nat.add_le_add_right ha 1)
  have hhi : a * (n + 1) ≤ a * (2 * n - a + 1) := by
    apply Nat.mul_le_mul_left a
    omega
  omega

/-- Exact verification of Table III (`math.tex:500--511`, `n = 6, a = 2`): there are `9` distinct
sums `3, ..., 11` with symmetric frequencies `[1, 1, 2, 2, 3, 2, 2, 1, 1]`. -/
theorem table_3_n6_a2_frequencies :
    (distinctSubsetSums 6 2).card = 9 ∧
      (List.range 9).map (fun k ↦ sumFreq 6 2 (3 + k)) = [1, 1, 2, 2, 3, 2, 2, 1, 1] := by
  refine ⟨by rw [theorem_7_card_distinctSubsetSums (by omega)], ?_⟩
  decide

/-- Exact verification of Table V (`math.tex:540--574`, `n = 6, a = 3`): there are `10` distinct
sums `6, ..., 15` with symmetric frequencies `[1, 1, 2, 3, 3, 3, 3, 2, 1, 1]` summing to
`C(6, 3) = 20`. -/
theorem table_5_n6_a3_frequencies :
    (distinctSubsetSums 6 3).card = 10 ∧
      (List.range 10).map (fun k ↦ sumFreq 6 3 (6 + k)) = [1, 1, 2, 3, 3, 3, 3, 2, 1, 1] := by
  refine ⟨by rw [theorem_7_card_distinctSubsetSums (by omega)], ?_⟩
  decide

end Papers.arxiv_2011_06935
