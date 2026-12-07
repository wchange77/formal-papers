module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ding Jia, Jingyu Zhu, Yu Sun, Aoqian Zhang,
   Shaoxu Song, Haiwei Zhang, Xiaojie Yuan, "Sync Without Guesswork: Incomplete Time Series
   Alignment", arXiv:2512.18238, https://arxiv.org/abs/2512.18238. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Dist

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, Constraints, Weights, and Exact Alignment (`arXiv:2512.18238`)

Core mathematical definitions and foundational combinatorial bounds for Sections 2 and 3 of
Ding Jia, Jingyu Zhu, Yu Sun, Aoqian Zhang, Shaoxu Song, Haiwei Zhang, and Xiaojie Yuan,
*"Sync Without Guesswork: Incomplete Time Series Alignment"* (`arXiv:2512.18238`,
`main.tex`).

## Main definitions

- `IncompleteTimeSeries`, `AlignedTuple`, `TimeSeriesModel`, `WeightParams`: core data carriers
  for incomplete multivariate time series with missing timestamps and values, aligned tuples,
  prediction models, and weight parameters (`main.tex:125-183`).
- `timestampSimilarity` ($\Theta$) and `SatisfiesTimeConstraint` (`def:time`, `main.tex:128-137`).
- `positionSimilarity` ($\Phi$) and `SatisfiesPositionConstraint` (`def:position`,
  `main.tex:139-149`).
- `modelConsistency` ($\Delta$) and `SatisfiesModelConstraint` (`def:model`, `main.tex:153-164`).
- `pairCount` ($p$), `positionDistance` ($d$), `tupleWeight` ($W$), `theoreticalMinWeight`,
  `theoreticalMaxWeight` (`def:weight`, `main.tex:169-183`, `739-747`).
- `Conflicts` ($\asymp$), `PairwiseNonConflicting`, `candidateSet` ($R_c$),
  `IsFeasibleAlignment`, `totalWeight`, `IsOptimalAlignment` (`problem statement`,
  `main.tex:186-198`).
- `exactCompose`: exhaustive exact composition algorithm corresponding to Algorithm 1
  (`pseudo-exact`, `main.tex:225-254`).

## Main results

- `tupleWeight_pos`, `weightBound_le_tupleWeight`, `tupleWeight_le_weightBound`,
  `theoreticalMinWeight_le_tupleWeight`, `tupleWeight_le_theoreticalMaxWeight`: weight positivity
  and envelope bounds matching `main.tex:739-747`.
- `card_conflicting_le_of_pairwiseNonConflicting` and `ceil_div_le_card_of_maximal_packing`:
  each tuple conflicts with at most $m$ pairwise non-conflicting tuples, so every maximal
  packing has cardinality at least $\lceil N / m \rceil$ (`main.tex:736`).
- `card_clique_le_four_mul_beta_add_one_pow`: any clique of position-constrained tuples has
  cardinality at most $(4\beta + 1)^m$ (`main.tex:311`).
- `exactCompose_isOptimal`: soundness and global optimality of Algorithm 1 (`main.tex:225-254`).
-/

public section

namespace Papers.arxiv_2512_18238

/-- An incomplete multivariate time series consisting of `m` series of `n` rows each, where
timestamps (`timestamp`) and values (`value`) may independently be missing (`none`).
Corresponds to `T, V ∈ ℝ^{n × m}` with missing masks (`main.tex:125-127, 153`). -/
@[ext]
structure IncompleteTimeSeries (n m : ℕ) where
  /-- Timestamp entry `T_{i,j}` at row `i` of the `j`-th time series (`none` if missing). -/
  timestamp : Fin n → Fin m → Option ℝ
  /-- Value entry `V_{i,j}` at row `i` of the `j`-th time series (`none` if missing). -/
  value : Fin n → Fin m → Option ℝ

attribute [nolint defsWithUnderscore]
  IncompleteTimeSeries.timestamp IncompleteTimeSeries.value

/-- An aligned tuple selects one row index `I[(T_k, V_k)] ∈ Fin n` from each of the `m` time
series (`main.tex:127, 146, 188`). -/
@[nolint defsWithUnderscore]
abbrev AlignedTuple (n m : ℕ) : Type := Fin m → Fin n

/-- A time series prediction model `M` assigning a predicted value `M_{i,j}` to each tuple `r`
and series `j` of a composed aligned result `R_m` (`main.tex:153-159`, MARSS in §3.2). -/
@[ext]
structure TimeSeriesModel (n m : ℕ) where
  /-- Predicted value for tuple `r` in column `j` given the composed alignment `R_m`. -/
  predict : Finset (AlignedTuple n m) → AlignedTuple n m → Fin m → ℝ

attribute [nolint defsWithUnderscore] TimeSeriesModel.predict

/-- Parameters `(k₁, k₂, b, c)` governing the tuple weight
`W(r) = (k₁ · p(r) + b) / (k₂ · d(r) + c)` (`def:weight`, `main.tex:172-183, 724`). -/
@[ext]
structure WeightParams where
  /-- Weight coefficient for non-missing pair completeness `p(r)`. -/
  k₁ : ℝ
  /-- Weight coefficient for positional distance `d(r)`. -/
  k₂ : ℝ
  /-- Positive numerator bias preventing zero tuple weights. -/
  b : ℝ
  /-- Positive denominator bias preventing zero-division. -/
  c : ℝ
  /-- Nonnegativity of `k₁`. -/
  hk₁ : 0 ≤ k₁
  /-- Nonnegativity of `k₂`. -/
  hk₂ : 0 ≤ k₂
  /-- Positivity of numerator bias `b`. -/
  hb : 0 < b
  /-- Positivity of denominator bias `c`. -/
  hc : 0 < c

attribute [nolint defsWithUnderscore]
  WeightParams.k₁ WeightParams.k₂ WeightParams.b WeightParams.c

section Constraints

variable {n m : ℕ}

/-- Pairwise absolute timestamp difference between columns `i` and `j` of tuple `r`, defaulting
to `0` when either timestamp is missing (`main.tex:128-133`). -/
def pairTimestampDiff (D : IncompleteTimeSeries n m) (r : AlignedTuple n m)
    (i j : Fin m) : ℝ :=
  match D.timestamp (r i) i, D.timestamp (r j) j with
  | some t₁, some t₂ => |t₁ - t₂|
  | _, _ => 0

/-- `pairTimestampDiff` is always nonnegative. -/
theorem pairTimestampDiff_nonneg (D : IncompleteTimeSeries n m) (r : AlignedTuple n m)
    (i j : Fin m) : 0 ≤ pairTimestampDiff D r i j := by
  unfold pairTimestampDiff
  cases D.timestamp (r i) i with
  | none => exact le_refl 0
  | some t₁ =>
    cases D.timestamp (r j) j with
    | none => exact le_refl 0
    | some t₂ => exact abs_nonneg (t₁ - t₂)

/-- Definition 1 & Eq. (1) (`main.tex:128-133`): timestamp similarity `Θ(r)` of an aligned tuple,
defined as the maximum absolute difference `|T_i - T_j|` over all pairs of non-missing
timestamps in `r` (and `0` if fewer than two timestamps are present). -/
def timestampSimilarity (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) : ℝ :=
  (Finset.univ : Finset (Fin m × Fin m)).fold max 0 (fun p ↦ pairTimestampDiff D r p.1 p.2)

/-- `timestampSimilarity` is always nonnegative. -/
theorem timestampSimilarity_nonneg (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) :
    0 ≤ timestampSimilarity D r := by
  unfold timestampSimilarity
  exact (Finset.le_fold_max (0 : ℝ)).2 (Or.inl (le_refl 0))

/-- Definition 2 (`def:time`, `main.tex:135-137`): an aligned tuple `r` satisfies the time
constraint with threshold `θ` if `Θ(r) ≤ θ`. -/
def SatisfiesTimeConstraint (D : IncompleteTimeSeries n m) (θ : ℝ)
    (r : AlignedTuple n m) : Prop :=
  timestampSimilarity D r ≤ θ

/-- Characterization of `SatisfiesTimeConstraint` via pairwise non-missing timestamp gaps. -/
theorem satisfiesTimeConstraint_iff (D : IncompleteTimeSeries n m) (θ : ℝ)
    (r : AlignedTuple n m) :
    SatisfiesTimeConstraint D θ r ↔
      0 ≤ θ ∧ ∀ i j : Fin m, ∀ t₁ t₂ : ℝ,
        D.timestamp (r i) i = some t₁ → D.timestamp (r j) j = some t₂ → |t₁ - t₂| ≤ θ := by
  unfold SatisfiesTimeConstraint timestampSimilarity
  rw [Finset.fold_max_le]
  constructor
  · rintro ⟨hθ, hall⟩
    refine ⟨hθ, fun i j t₁ t₂ h₁ h₂ ↦ ?_⟩
    have hpair := hall (i, j) (Finset.mem_univ _)
    unfold pairTimestampDiff at hpair
    rw [h₁, h₂] at hpair
    exact hpair
  · rintro ⟨hθ, hall⟩
    refine ⟨hθ, fun ⟨i, j⟩ _ ↦ ?_⟩
    unfold pairTimestampDiff
    cases h₁ : D.timestamp (r i) i with
    | none => exact hθ
    | some t₁ =>
      cases h₂ : D.timestamp (r j) j with
      | none => exact hθ
      | some t₂ => exact hall i j t₁ t₂ h₁ h₂

/-- Definition 3 & Eq. (2) (`main.tex:139-145`): position similarity `Φ(r)` of an aligned tuple,
defined as `max_{i,j} |I[(T_i, V_i)] - I[(T_j, V_j)]|`. -/
def positionSimilarity (r : AlignedTuple n m) : ℕ :=
  (Finset.univ : Finset (Fin m × Fin m)).sup (fun p ↦ Nat.dist (r p.1).1 (r p.2).1)

/-- Definition 4 (`def:position`, `main.tex:147-149`): an aligned tuple `r` satisfies the position
constraint with threshold `β` if `Φ(r) ≤ β`. -/
def SatisfiesPositionConstraint (β : ℕ) (r : AlignedTuple n m) : Prop :=
  positionSimilarity r ≤ β

/-- Computable decidability of `SatisfiesPositionConstraint`. -/
instance instDecidableSatisfiesPositionConstraint (β : ℕ) (r : AlignedTuple n m) :
    Decidable (SatisfiesPositionConstraint β r) :=
  inferInstanceAs (Decidable (positionSimilarity r ≤ β))

/-- Characterization of `SatisfiesPositionConstraint` via pairwise row-index distances. -/
theorem satisfiesPositionConstraint_iff (β : ℕ) (r : AlignedTuple n m) :
    SatisfiesPositionConstraint β r ↔ ∀ i j : Fin m, Nat.dist (r i).1 (r j).1 ≤ β := by
  unfold SatisfiesPositionConstraint positionSimilarity
  rw [Finset.sup_le_iff]
  constructor
  · intro h i j
    exact h (i, j) (Finset.mem_univ _)
  · intro h ⟨i, j⟩ _
    exact h i j

/-- Pairwise index difference bound from `SatisfiesPositionConstraint`. -/
theorem natDist_le_of_satisfiesPositionConstraint {β : ℕ} {r : AlignedTuple n m}
    (h : SatisfiesPositionConstraint β r) (i j : Fin m) :
    Nat.dist (r i).1 (r j).1 ≤ β :=
  (satisfiesPositionConstraint_iff β r).1 h i j

/-- Number `F_j` of non-missing values in the `j`-th time series (`main.tex:153`). -/
def nonMissingCount (D : IncompleteTimeSeries n m) (j : Fin m) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ (D.value i j).isSome)).card

/-- Finite set of non-missing values in column `j`. -/
private noncomputable def columnValues (D : IncompleteTimeSeries n m) (j : Fin m) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion fun i : Fin n ↦
    match D.value i j with
    | none => ∅
    | some v => {v}

/-- Maximum non-missing value `V_j^{max}` in the `j`-th time series (`0` if all missing;
`main.tex:153`). -/
noncomputable def seriesMax (D : IncompleteTimeSeries n m) (j : Fin m) : ℝ :=
  if h : (columnValues D j).Nonempty then (columnValues D j).max' h else 0

/-- Minimum non-missing value `V_j^{min}` in the `j`-th time series (`0` if all missing;
`main.tex:153`). -/
noncomputable def seriesMin (D : IncompleteTimeSeries n m) (j : Fin m) : ℝ :=
  if h : (columnValues D j).Nonempty then (columnValues D j).min' h else 0

/-- Value range `V_j^{max} - V_j^{min}` of the `j`-th time series (`main.tex:153`). -/
noncomputable def seriesRange (D : IncompleteTimeSeries n m) (j : Fin m) : ℝ :=
  seriesMax D j - seriesMin D j

/-- `seriesMin ≤ seriesMax` holds for every column. -/
theorem seriesMin_le_seriesMax (D : IncompleteTimeSeries n m) (j : Fin m) :
    seriesMin D j ≤ seriesMax D j := by
  unfold seriesMin seriesMax
  split_ifs with h
  · exact Finset.min'_le _ _ (Finset.max'_mem (columnValues D j) h)
  · exact le_refl 0

/-- `seriesRange` is always nonnegative. -/
theorem seriesRange_nonneg (D : IncompleteTimeSeries n m) (j : Fin m) :
    0 ≤ seriesRange D j :=
  sub_nonneg.2 (seriesMin_le_seriesMax D j)

/-- Normalization denominator `μ_j = F_j · (V_j^{max} - V_j^{min})` (`main.tex:153`). -/
noncomputable def normFactor (D : IncompleteTimeSeries n m) (j : Fin m) : ℝ :=
  (nonMissingCount D j : ℝ) * seriesRange D j

/-- `normFactor` is always nonnegative. -/
theorem normFactor_nonneg (D : IncompleteTimeSeries n m) (j : Fin m) :
    0 ≤ normFactor D j :=
  mul_nonneg (Nat.cast_nonneg _) (seriesRange_nonneg D j)

/-- Masked prediction absolute error `A_{i,j} = |M_{i,j} - V_{i,j}| · mask_{i,j}` for tuple `r`
in aligned result `R` and column `j` (`main.tex:153`). -/
def entryLoss (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) (r : AlignedTuple n m) (j : Fin m) : ℝ :=
  match D.value (r j) j with
  | none => 0
  | some v => |M.predict R r j - v|

/-- `entryLoss` is always nonnegative. -/
theorem entryLoss_nonneg (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) (r : AlignedTuple n m) (j : Fin m) :
    0 ≤ entryLoss D M R r j := by
  unfold entryLoss
  cases D.value (r j) j with
  | none => exact le_refl 0
  | some v => exact abs_nonneg _

/-- `entryLoss` vanishes on missing entries. -/
theorem entryLoss_of_none (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) {r : AlignedTuple n m} {j : Fin m}
    (h : D.value (r j) j = none) : entryLoss D M R r j = 0 := by
  unfold entryLoss
  rw [show D.value (r j) j = none from h]

/-- `entryLoss` equals `|M.predict R r j - v|` on non-missing entries. -/
theorem entryLoss_of_some (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) {r : AlignedTuple n m} {j : Fin m} {v : ℝ}
    (h : D.value (r j) j = some v) : entryLoss D M R r j = |M.predict R r j - v| := by
  unfold entryLoss
  rw [show D.value (r j) j = some v from h]

/-- Normalized mean absolute error `L_j = ∑_{r ∈ R_m} A_{r,j} / μ_j` of the `j`-th time series
(`main.tex:153`). -/
noncomputable def seriesNMAE (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) (j : Fin m) : ℝ :=
  ∑ r ∈ R, entryLoss D M R r j / normFactor D j

/-- `seriesNMAE` is always nonnegative. -/
theorem seriesNMAE_nonneg (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) (j : Fin m) :
    0 ≤ seriesNMAE D M R j := by
  unfold seriesNMAE
  exact Finset.sum_nonneg fun r _ ↦ div_nonneg (entryLoss_nonneg D M R r j) (normFactor_nonneg D j)

/-- Definition 5 & Eq. (3) (`main.tex:154-159`): model consistency
`Δ(R_m, M) = (1 / m) · ∑_{j=1}^m L_j`. -/
noncomputable def modelConsistency (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, seriesNMAE D M R j

/-- `modelConsistency` is always nonnegative. -/
theorem modelConsistency_nonneg (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (R : Finset (AlignedTuple n m)) :
    0 ≤ modelConsistency D M R := by
  unfold modelConsistency
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun j _ ↦ seriesNMAE_nonneg D M R j)

/-- The empty alignment has model consistency `0`. -/
@[simp]
theorem modelConsistency_empty (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m) :
    modelConsistency D M ∅ = 0 := by
  change (1 / (m : ℝ)) *
    ∑ j : Fin m, ∑ r ∈ (∅ : Finset (AlignedTuple n m)), entryLoss D M ∅ r j / normFactor D j = 0
  simp

/-- If `M` predicts every non-missing entry in `R` exactly, then `Δ(R, M) = 0`. -/
theorem modelConsistency_eq_zero_of_exact (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    {R : Finset (AlignedTuple n m)}
    (hexact : ∀ r ∈ R, ∀ j : Fin m, ∀ v : ℝ, D.value (r j) j = some v → M.predict R r j = v) :
    modelConsistency D M R = 0 := by
  unfold modelConsistency seriesNMAE
  suffices h : ∀ j : Fin m, ∑ r ∈ R, entryLoss D M R r j / normFactor D j = 0 by
    simp [h]
  intro j
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  cases hv : D.value (r j) j with
  | none => simp [entryLoss, hv]
  | some v => simp [entryLoss, hv, hexact r hr j v hv]

/-- If column `j` has two distinct non-missing values and `M` incurs a nonzero prediction error
on some tuple `r ∈ R` at column `j`, then `Δ(R, M) > 0`. -/
theorem modelConsistency_pos_of_entry_error (hm : 0 < m)
    (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    {R : Finset (AlignedTuple n m)} {r : AlignedTuple n m} (hr : r ∈ R)
    {j : Fin m} {v v₁ v₂ : ℝ} {i₁ i₂ : Fin n}
    (hv : D.value (r j) j = some v) (herr : M.predict R r j ≠ v)
    (hv₁ : D.value i₁ j = some v₁) (hv₂ : D.value i₂ j = some v₂) (hlt : v₁ < v₂) :
    0 < modelConsistency D M R := by
  classical
  have hv₁_mem : v₁ ∈ columnValues D j := by
    unfold columnValues
    exact Finset.mem_biUnion.2 ⟨i₁, Finset.mem_univ _, by simp [hv₁]⟩
  have hv₂_mem : v₂ ∈ columnValues D j := by
    unfold columnValues
    exact Finset.mem_biUnion.2 ⟨i₂, Finset.mem_univ _, by simp [hv₂]⟩
  have hcol_ne : (columnValues D j).Nonempty := ⟨v₁, hv₁_mem⟩
  have hrange_pos : 0 < seriesRange D j := by
    unfold seriesRange seriesMax seriesMin
    simp only [hcol_ne, ↓reduceDIte]
    have hmin_le : (columnValues D j).min' hcol_ne ≤ v₁ := Finset.min'_le _ _ hv₁_mem
    have hle_max : v₂ ≤ (columnValues D j).max' hcol_ne := Finset.le_max' _ _ hv₂_mem
    linarith
  have hcnt_pos : 0 < nonMissingCount D j := by
    unfold nonMissingCount
    exact Finset.card_pos.2 ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hv₁]⟩⟩
  have hnorm_pos : 0 < normFactor D j :=
    mul_pos (Nat.cast_pos.2 hcnt_pos) hrange_pos
  have hloss_pos : 0 < entryLoss D M R r j := by
    rw [entryLoss_of_some D M R hv]
    exact abs_pos.2 (sub_ne_zero.2 herr)
  have hterm_pos : 0 < entryLoss D M R r j / normFactor D j := div_pos hloss_pos hnorm_pos
  have hnmae_pos : 0 < seriesNMAE D M R j := by
    unfold seriesNMAE
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun x _ ↦ div_nonneg (entryLoss_nonneg D M R x j) (le_of_lt hnorm_pos))
        hr)
  have hsum_pos : 0 < ∑ k : Fin m, seriesNMAE D M R k :=
    lt_of_lt_of_le hnmae_pos
      (Finset.single_le_sum (fun k _ ↦ seriesNMAE_nonneg D M R k) (Finset.mem_univ j))
  unfold modelConsistency
  exact mul_pos (div_pos one_pos (Nat.cast_pos.2 hm)) hsum_pos

/-- Definition 6 (`def:model`, `main.tex:162-164`): an aligned result `R` satisfies the model
constraint with threshold `δ` if `Δ(R, M) ≤ δ`. -/
def SatisfiesModelConstraint (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (δ : ℝ) (R : Finset (AlignedTuple n m)) : Prop :=
  modelConsistency D M R ≤ δ

/-- Characterization of `SatisfiesModelConstraint`. -/
theorem satisfiesModelConstraint_iff (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (δ : ℝ) (R : Finset (AlignedTuple n m)) :
    SatisfiesModelConstraint D M δ R ↔ modelConsistency D M R ≤ δ := by rfl

/-- The empty alignment satisfies the model constraint whenever `0 ≤ δ`. -/
theorem satisfiesModelConstraint_empty (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    {δ : ℝ} (hδ : 0 ≤ δ) : SatisfiesModelConstraint D M δ ∅ := by
  rw [satisfiesModelConstraint_iff, modelConsistency_empty D M]
  exact hδ

attribute [nolint defsWithUnderscore]
  pairTimestampDiff timestampSimilarity SatisfiesTimeConstraint positionSimilarity
  SatisfiesPositionConstraint instDecidableSatisfiesPositionConstraint nonMissingCount
  seriesMax seriesMin seriesRange normFactor entryLoss seriesNMAE modelConsistency
  SatisfiesModelConstraint

end Constraints

section Weights

variable {n m : ℕ}

/-- Number `λ(r)` of non-missing values in aligned tuple `r` (`main.tex:181`). -/
def nonMissingInTuple (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) : ℕ :=
  (Finset.univ.filter (fun j : Fin m ↦ (D.value (r j) j).isSome)).card

/-- `λ(r) ≤ m` for every tuple `r`. -/
theorem nonMissingInTuple_le (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) :
    nonMissingInTuple D r ≤ m := by
  unfold nonMissingInTuple
  calc (Finset.univ.filter (fun j : Fin m ↦ (D.value (r j) j).isSome)).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m

/-- Indicator-sum formula for `nonMissingInTuple`. -/
theorem nonMissingInTuple_eq_sum (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) :
    nonMissingInTuple D r = ∑ j : Fin m, if (D.value (r j) j).isSome then 1 else 0 := by
  unfold nonMissingInTuple
  rw [Finset.card_filter (fun j : Fin m ↦ (D.value (r j) j).isSome)]

/-- Number of non-missing aligned pairs `p(r) = λ(λ - 1) / 2` in Eq. (4) (`main.tex:175`). -/
def pairCount (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) : ℕ :=
  nonMissingInTuple D r * (nonMissingInTuple D r - 1) / 2

/-- `pairCount D r` equals `(nonMissingInTuple D r).choose 2`. -/
theorem pairCount_eq_choose (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) :
    pairCount D r = (nonMissingInTuple D r).choose 2 := by
  unfold pairCount
  rw [Nat.choose_two_right (nonMissingInTuple D r)]

/-- Real-valued formula `p(r) = λ(λ - 1) / 2` matching Eq. (4) (`main.tex:175`). -/
theorem pairCount_cast_eq (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) :
    (pairCount D r : ℝ) =
      (nonMissingInTuple D r : ℝ) * ((nonMissingInTuple D r : ℝ) - 1) / 2 := by
  unfold pairCount
  generalize nonMissingInTuple D r = k
  have heven : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  rcases heven with ⟨q, hq⟩
  have hdiv : k * (k - 1) / 2 = q := by
    rw [hq, Nat.mul_div_cancel_left q (by norm_num)]
  rw [hdiv]
  have hcast : ((k * (k - 1) : ℕ) : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.cast_zero] at hcast
    linarith
  | succ k' =>
    have hpred : ((Nat.succ k' - 1 : ℕ) : ℝ) = (Nat.succ k' : ℝ) - 1 := by
      simp [Nat.cast_succ]
    rw [Nat.cast_mul, hpred] at hcast
    linarith

/-- `p(r) ≤ m.choose 2` for every tuple `r`. -/
theorem pairCount_le_choose_two (D : IncompleteTimeSeries n m) (r : AlignedTuple n m) :
    pairCount D r ≤ m.choose 2 := by
  rw [pairCount_eq_choose]
  exact Nat.choose_le_choose 2 (nonMissingInTuple_le D r)

/-- Sum of pairwise row-index distances `d(r) = ∑_{i < j} |I[(T_i, V_i)] - I[(T_j, V_j)]|`
in Eq. (4) (`main.tex:176`). -/
def positionDistance (r : AlignedTuple n m) : ℕ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), Nat.dist (r i).1 (r j).1

/-- Number of strictly ordered pairs `(i, j)` in `Fin m` with `i < j` is `m.choose 2`. -/
private theorem sum_card_filter_lt_fin (m : ℕ) :
    ∑ i : Fin m, (Finset.univ.filter (fun j : Fin m ↦ i < j)).card = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.univ.filter (fun j : Fin (m + 1) ↦ Fin.last m < j)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      exact not_lt.2 (Fin.le_last j)
    rw [hlast, add_zero]
    have hstep : ∀ i : Fin m,
        (Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j)).card =
          (Finset.univ.filter (fun j : Fin m ↦ i < j)).card + 1 := by
      intro i
      have hsplit : Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j) =
          insert (Fin.last m)
            ((Finset.univ.filter (fun j : Fin m ↦ i < j)).map
              ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.castSucc_lt_last]
        · intro k
          simp [Fin.castSucc_ne_last, Fin.castSucc_lt_castSucc_iff]
      rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map]
      simp [Fin.castSucc_ne_last]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Under position constraint `Φ(r) ≤ β`, `d(r) ≤ m.choose 2 * β`. -/
theorem positionDistance_le_of_positionConstraint {β : ℕ} {r : AlignedTuple n m}
    (hβ : SatisfiesPositionConstraint β r) :
    positionDistance r ≤ m.choose 2 * β := by
  unfold positionDistance
  calc ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), Nat.dist (r i).1 (r j).1
      ≤ ∑ i : Fin m, ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), β := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact natDist_le_of_satisfiesPositionConstraint hβ i j
    _ = ∑ i : Fin m, (Finset.univ.filter (fun j : Fin m ↦ i < j)).card * β := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = (∑ i : Fin m, (Finset.univ.filter (fun j : Fin m ↦ i < j)).card) * β := by
        rw [Finset.sum_mul]
    _ = m.choose 2 * β := by rw [sum_card_filter_lt_fin]

/-- For `m = 2` time series, `positionDistance r` is the single row-index gap `|r[0] - r[1]|`. -/
theorem positionDistance_fin2 (r : AlignedTuple n 2) :
    positionDistance r = Nat.dist (r 0).1 (r 1).1 := by
  unfold positionDistance
  have h0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have h1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  rw [Fin.sum_univ_two, h0, h1]
  simp

/-- A constant-row tuple has zero position distance `d(r) = 0`. -/
theorem positionDistance_eq_zero_of_const {r : AlignedTuple n m}
    (h : ∀ i j : Fin m, r i = r j) : positionDistance r = 0 := by
  unfold positionDistance
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp [h i j]

/-- Definition 7 & Eq. (4) (`def:weight`, `main.tex:169-183`): weight
`W(r) = (k₁ · p(r) + b) / (k₂ · d(r) + c)` of an aligned tuple `r`. -/
noncomputable def tupleWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    (r : AlignedTuple n m) : ℝ :=
  (wp.k₁ * (pairCount D r : ℝ) + wp.b) / (wp.k₂ * (positionDistance r : ℝ) + wp.c)

/-- Every aligned tuple has strictly positive weight `0 < W(r)` (`main.tex:183, 724`). -/
theorem tupleWeight_pos (D : IncompleteTimeSeries n m) (wp : WeightParams)
    (r : AlignedTuple n m) : 0 < tupleWeight D wp r := by
  unfold tupleWeight
  have hnum : 0 < wp.k₁ * (pairCount D r : ℝ) + wp.b := by
    have h1 : 0 ≤ wp.k₁ * (pairCount D r : ℝ) := mul_nonneg wp.hk₁ (Nat.cast_nonneg _)
    linarith [wp.hb]
  have hden : 0 < wp.k₂ * (positionDistance r : ℝ) + wp.c := by
    have h2 : 0 ≤ wp.k₂ * (positionDistance r : ℝ) := mul_nonneg wp.hk₂ (Nat.cast_nonneg _)
    linarith [wp.hc]
  exact div_pos hnum hden

/-- Every aligned tuple has nonnegative weight `0 ≤ W(r)`. -/
theorem tupleWeight_nonneg (D : IncompleteTimeSeries n m) (wp : WeightParams)
    (r : AlignedTuple n m) : 0 ≤ tupleWeight D wp r :=
  le_of_lt (tupleWeight_pos D wp r)

/-- Closed-form evaluation of `tupleWeight D wp r` from known `pairCount` and `positionDistance`. -/
theorem tupleWeight_eq_div_of_eq (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {r : AlignedTuple n m} {p d : ℕ}
    (hp : pairCount D r = p) (hd : positionDistance r = d) :
    tupleWeight D wp r = (wp.k₁ * (p : ℝ) + wp.b) / (wp.k₂ * (d : ℝ) + wp.c) := by
  unfold tupleWeight
  rw [show pairCount D r = p from hp, hd]

/-- Lower weight envelope `W_min = (k₁ · p_min + b) / (k₂ · d_max + c)` from `main.tex:743`. -/
noncomputable def weightMinFormula (wp : WeightParams) (pMin dMax : ℕ) : ℝ :=
  (wp.k₁ * (pMin : ℝ) + wp.b) / (wp.k₂ * (dMax : ℝ) + wp.c)

/-- Upper weight envelope `W_max = (k₁ · p_max + b) / (k₂ · d_min + c)` from `main.tex:742`. -/
noncomputable def weightMaxFormula (wp : WeightParams) (pMax dMin : ℕ) : ℝ :=
  (wp.k₁ * (pMax : ℝ) + wp.b) / (wp.k₂ * (dMin : ℝ) + wp.c)

/-- `weightMinFormula` is strictly positive. -/
theorem weightMinFormula_pos (wp : WeightParams) (pMin dMax : ℕ) :
    0 < weightMinFormula wp pMin dMax := by
  unfold weightMinFormula
  have h1 : 0 ≤ wp.k₁ * (pMin : ℝ) := mul_nonneg wp.hk₁ (Nat.cast_nonneg _)
  have h2 : 0 ≤ wp.k₂ * (dMax : ℝ) := mul_nonneg wp.hk₂ (Nat.cast_nonneg _)
  exact div_pos (by linarith [wp.hb]) (by linarith [wp.hc])

/-- `weightMaxFormula` is strictly positive. -/
theorem weightMaxFormula_pos (wp : WeightParams) (pMax dMin : ℕ) :
    0 < weightMaxFormula wp pMax dMin := by
  unfold weightMaxFormula
  have h1 : 0 ≤ wp.k₁ * (pMax : ℝ) := mul_nonneg wp.hk₁ (Nat.cast_nonneg _)
  have h2 : 0 ≤ wp.k₂ * (dMin : ℝ) := mul_nonneg wp.hk₂ (Nat.cast_nonneg _)
  exact div_pos (by linarith [wp.hb]) (by linarith [wp.hc])

/-- Lower bound `W_min ≤ W(r)` matching `main.tex:743`. -/
theorem weightMinFormula_le_tupleWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {r : AlignedTuple n m} {pMin dMax : ℕ}
    (hp : pMin ≤ pairCount D r) (hd : positionDistance r ≤ dMax) :
    weightMinFormula wp pMin dMax ≤ tupleWeight D wp r := by
  unfold weightMinFormula tupleWeight
  have hnum_le : wp.k₁ * (pMin : ℝ) + wp.b ≤ wp.k₁ * (pairCount D r : ℝ) + wp.b := by
    have : (pMin : ℝ) ≤ (pairCount D r : ℝ) := Nat.cast_le.2 hp
    nlinarith [wp.hk₁]
  have hden_le : wp.k₂ * (positionDistance r : ℝ) + wp.c ≤ wp.k₂ * (dMax : ℝ) + wp.c := by
    have : (positionDistance r : ℝ) ≤ (dMax : ℝ) := Nat.cast_le.2 hd
    nlinarith [wp.hk₂]
  have hnum_pos : 0 ≤ wp.k₁ * (pMin : ℝ) + wp.b := by
    have : 0 ≤ wp.k₁ * (pMin : ℝ) := mul_nonneg wp.hk₁ (Nat.cast_nonneg _)
    linarith [wp.hb]
  have hden_pos : 0 < wp.k₂ * (positionDistance r : ℝ) + wp.c := by
    have : 0 ≤ wp.k₂ * (positionDistance r : ℝ) := mul_nonneg wp.hk₂ (Nat.cast_nonneg _)
    linarith [wp.hc]
  exact div_le_div₀ (by linarith) hnum_le hden_pos hden_le

/-- Upper bound `W(r) ≤ W_max` matching `main.tex:742`. -/
theorem tupleWeight_le_weightMaxFormula (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {r : AlignedTuple n m} {pMax dMin : ℕ}
    (hp : pairCount D r ≤ pMax) (hd : dMin ≤ positionDistance r) :
    tupleWeight D wp r ≤ weightMaxFormula wp pMax dMin := by
  unfold weightMaxFormula tupleWeight
  have hnum_le : wp.k₁ * (pairCount D r : ℝ) + wp.b ≤ wp.k₁ * (pMax : ℝ) + wp.b := by
    have : (pairCount D r : ℝ) ≤ (pMax : ℝ) := Nat.cast_le.2 hp
    nlinarith [wp.hk₁]
  have hden_le : wp.k₂ * (dMin : ℝ) + wp.c ≤ wp.k₂ * (positionDistance r : ℝ) + wp.c := by
    have : (dMin : ℝ) ≤ (positionDistance r : ℝ) := Nat.cast_le.2 hd
    nlinarith [wp.hk₂]
  have hnum_pos : 0 ≤ wp.k₁ * (pMax : ℝ) + wp.b := by
    have : 0 ≤ wp.k₁ * (pMax : ℝ) := mul_nonneg wp.hk₁ (Nat.cast_nonneg _)
    linarith [wp.hb]
  have hden_pos : 0 < wp.k₂ * (dMin : ℝ) + wp.c := by
    have : 0 ≤ wp.k₂ * (dMin : ℝ) := mul_nonneg wp.hk₂ (Nat.cast_nonneg _)
    linarith [wp.hc]
  exact div_le_div₀ hnum_pos hnum_le hden_pos hden_le

/-- Canonical theoretical minimum weight `b / (k₂ · (m.choose 2 · β) + c)` over all tuples
satisfying position constraint `β`. -/
noncomputable def theoreticalMinWeight (wp : WeightParams) (m β : ℕ) : ℝ :=
  weightMinFormula wp 0 (m.choose 2 * β)

/-- Canonical theoretical maximum weight `(k₁ · m.choose 2 + b) / c` over all `m`-tuples. -/
noncomputable def theoreticalMaxWeight (wp : WeightParams) (m : ℕ) : ℝ :=
  weightMaxFormula wp (m.choose 2) 0

/-- `theoreticalMinWeight` is strictly positive. -/
theorem theoreticalMinWeight_pos (wp : WeightParams) (m β : ℕ) :
    0 < theoreticalMinWeight wp m β :=
  weightMinFormula_pos wp 0 (m.choose 2 * β)

/-- `theoreticalMaxWeight` is strictly positive. -/
theorem theoreticalMaxWeight_pos (wp : WeightParams) (m : ℕ) :
    0 < theoreticalMaxWeight wp m :=
  weightMaxFormula_pos wp (m.choose 2) 0

/-- Explicit formula `b / (k₂ · (m.choose 2 · β) + c)` for `theoreticalMinWeight`. -/
theorem theoreticalMinWeight_eq_div (wp : WeightParams) (m β : ℕ) :
    theoreticalMinWeight wp m β = wp.b / (wp.k₂ * ((m.choose 2 * β : ℕ) : ℝ) + wp.c) := by
  simp [theoreticalMinWeight, weightMinFormula]

/-- Explicit formula `(k₁ · m.choose 2 + b) / c` for `theoreticalMaxWeight`. -/
theorem theoreticalMaxWeight_eq_div (wp : WeightParams) (m : ℕ) :
    theoreticalMaxWeight wp m = (wp.k₁ * ((m.choose 2 : ℕ) : ℝ) + wp.b) / wp.c := by
  simp [theoreticalMaxWeight, weightMaxFormula]

/-- Every position-constrained tuple has weight at least `theoreticalMinWeight wp m β`. -/
theorem theoreticalMinWeight_le_tupleWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {β : ℕ} {r : AlignedTuple n m} (hβ : SatisfiesPositionConstraint β r) :
    theoreticalMinWeight wp m β ≤ tupleWeight D wp r :=
  weightMinFormula_le_tupleWeight D wp (Nat.zero_le _)
    (positionDistance_le_of_positionConstraint hβ)

/-- Every tuple has weight at most `theoreticalMaxWeight wp m`. -/
theorem tupleWeight_le_theoreticalMaxWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    (r : AlignedTuple n m) :
    tupleWeight D wp r ≤ theoreticalMaxWeight wp m :=
  tupleWeight_le_weightMaxFormula D wp (pairCount_le_choose_two D r) (Nat.zero_le _)

/-- A tuple with `pairCount = 0` and maximal position distance attains `theoreticalMinWeight`. -/
theorem tupleWeight_eq_theoreticalMinWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {β : ℕ} {r : AlignedTuple n m}
    (hp : pairCount D r = 0) (hd : positionDistance r = m.choose 2 * β) :
    tupleWeight D wp r = theoreticalMinWeight wp m β := by
  rw [tupleWeight_eq_div_of_eq D wp hp hd, theoreticalMinWeight_eq_div]
  simp

/-- A completely non-missing constant-row tuple attains `theoreticalMaxWeight`. -/
theorem tupleWeight_eq_theoreticalMaxWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {r : AlignedTuple n m}
    (hfull : nonMissingInTuple D r = m) (hconst : ∀ i j : Fin m, r i = r j) :
    tupleWeight D wp r = theoreticalMaxWeight wp m := by
  have hp : pairCount D r = m.choose 2 := by rw [pairCount_eq_choose, hfull]
  have hd : positionDistance r = 0 := positionDistance_eq_zero_of_const hconst
  rw [tupleWeight_eq_div_of_eq D wp hp hd, theoreticalMaxWeight_eq_div]
  simp

attribute [nolint defsWithUnderscore]
  nonMissingInTuple pairCount positionDistance tupleWeight
  weightMinFormula weightMaxFormula theoreticalMinWeight theoreticalMaxWeight

end Weights

section ProblemStatement

variable {n m : ℕ}

/-- Two aligned tuples conflict (`r₁ ≍ r₂`, `main.tex:198`) iff they reuse the same `(T, V)`
entry (same row index) in at least one column `k : Fin m`. -/
def Conflicts (r₁ r₂ : AlignedTuple n m) : Prop :=
  ∃ k : Fin m, r₁ k = r₂ k

/-- Characterization of `Conflicts`. -/
theorem conflicts_iff (r₁ r₂ : AlignedTuple n m) :
    Conflicts r₁ r₂ ↔ ∃ k : Fin m, r₁ k = r₂ k := by
  rfl

/-- Computable decidability of the tuple conflict relation. -/
instance instDecidableRelConflicts : DecidableRel (Conflicts (n := n) (m := m)) :=
  fun r₁ r₂ ↦ inferInstanceAs (Decidable (∃ k : Fin m, r₁ k = r₂ k))

/-- Conflict is symmetric. -/
theorem conflicts_symm {r₁ r₂ : AlignedTuple n m} (h : Conflicts r₁ r₂) :
    Conflicts r₂ r₁ := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

/-- Conflict is reflexive whenever there is at least one time series (`1 ≤ m`). -/
theorem conflicts_refl (hm : 1 ≤ m) (r : AlignedTuple n m) : Conflicts r r :=
  ⟨⟨0, hm⟩, rfl⟩

/-- Requirement (1) of Problem 1 (`main.tex:188`): distinct tuples in `R` are pairwise
non-conflicting (`r_i ≭ r_j`). -/
def PairwiseNonConflicting (R : Finset (AlignedTuple n m)) : Prop :=
  ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ Conflicts r₁ r₂

/-- Characterization of `PairwiseNonConflicting`. -/
theorem pairwiseNonConflicting_iff (R : Finset (AlignedTuple n m)) :
    PairwiseNonConflicting R ↔ ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ Conflicts r₁ r₂ := by
  rfl

/-- Computable decidability of `PairwiseNonConflicting`. -/
instance instDecidablePairwiseNonConflicting (R : Finset (AlignedTuple n m)) :
    Decidable (PairwiseNonConflicting R) :=
  inferInstanceAs (Decidable (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ¬ Conflicts r₁ r₂))

/-- The empty alignment is pairwise non-conflicting. -/
@[simp]
theorem pairwiseNonConflicting_empty :
    PairwiseNonConflicting (∅ : Finset (AlignedTuple n m)) := by
  intro _ h
  exact absurd h (Finset.notMem_empty _)

/-- Monotonicity of `PairwiseNonConflicting` under subset inclusion. -/
theorem PairwiseNonConflicting.subset {R₁ R₂ : Finset (AlignedTuple n m)}
    (h₂ : PairwiseNonConflicting R₂) (hsub : R₁ ⊆ R₂) : PairwiseNonConflicting R₁ :=
  fun r₁ hr₁ r₂ hr₂ hne ↦ h₂ r₁ (hsub hr₁) r₂ (hsub hr₂) hne

/-- Inserting a tuple non-conflicting with all of `R` preserves `PairwiseNonConflicting`. -/
theorem PairwiseNonConflicting.insert {R : Finset (AlignedTuple n m)} {r : AlignedTuple n m}
    (hR : PairwiseNonConflicting R) (hfree : ∀ x ∈ R, ¬ Conflicts r x) :
    PairwiseNonConflicting (insert r R) := by
  intro a ha b hb hne
  rcases Finset.mem_insert.1 ha with rfl | ha' <;>
    rcases Finset.mem_insert.1 hb with rfl | hb'
  · exact absurd rfl hne
  · exact hfree b hb'
  · exact fun hc ↦ hfree a ha' (conflicts_symm hc)
  · exact hR a ha' b hb' hne

/-- Candidate tuple set `R_c` (`main.tex:206`): all aligned tuples satisfying both the time
constraint `Θ(r) ≤ θ` and the position constraint `Φ(r) ≤ β`. -/
noncomputable def candidateSet (D : IncompleteTimeSeries n m) (θ : ℝ) (β : ℕ) :
    Finset (AlignedTuple n m) := by
  classical
  exact Finset.univ.filter fun r ↦
    SatisfiesTimeConstraint D θ r ∧ SatisfiesPositionConstraint β r

/-- Membership characterization of `candidateSet`. -/
theorem mem_candidateSet_iff (D : IncompleteTimeSeries n m) (θ : ℝ) (β : ℕ)
    (r : AlignedTuple n m) :
    r ∈ candidateSet D θ β ↔
      SatisfiesTimeConstraint D θ r ∧ SatisfiesPositionConstraint β r := by
  classical
  change r ∈ Finset.univ.filter
    (fun r ↦ SatisfiesTimeConstraint D θ r ∧ SatisfiesPositionConstraint β r) ↔ _
  simp

/-- Problem 1 feasibility (`problem statement`, `main.tex:186-191`): an alignment `R` satisfies
requirements (1)–(4) (pairwise non-conflict, time constraint, position constraint, and model
constraint). -/
def IsFeasibleAlignment (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (θ δ : ℝ) (β : ℕ) (R : Finset (AlignedTuple n m)) : Prop :=
  PairwiseNonConflicting R ∧
    (∀ r ∈ R, SatisfiesTimeConstraint D θ r) ∧
    (∀ r ∈ R, SatisfiesPositionConstraint β r) ∧
    SatisfiesModelConstraint D M δ R

/-- Characterization of `IsFeasibleAlignment`. -/
theorem isFeasibleAlignment_iff (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (θ δ : ℝ) (β : ℕ) (R : Finset (AlignedTuple n m)) :
    IsFeasibleAlignment D M θ δ β R ↔
      PairwiseNonConflicting R ∧
        (∀ r ∈ R, SatisfiesTimeConstraint D θ r) ∧
        (∀ r ∈ R, SatisfiesPositionConstraint β r) ∧
        SatisfiesModelConstraint D M δ R := by rfl

/-- Every feasible alignment is a subset of `candidateSet D θ β`. -/
theorem IsFeasibleAlignment.subset_candidateSet {D : IncompleteTimeSeries n m}
    {M : TimeSeriesModel n m} {θ δ : ℝ} {β : ℕ} {R : Finset (AlignedTuple n m)}
    (h : IsFeasibleAlignment D M θ δ β R) : R ⊆ candidateSet D θ β := by
  intro r hr
  exact (mem_candidateSet_iff D θ β r).2 ⟨h.2.1 r hr, h.2.2.1 r hr⟩

/-- Total alignment weight `∑_{r ∈ R} W(r)` (`main.tex:194, 198`). -/
noncomputable def totalWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    (R : Finset (AlignedTuple n m)) : ℝ :=
  ∑ r ∈ R, tupleWeight D wp r

/-- Sum expression for `totalWeight`. -/
theorem totalWeight_eq_sum (D : IncompleteTimeSeries n m) (wp : WeightParams)
    (R : Finset (AlignedTuple n m)) :
    totalWeight D wp R = ∑ r ∈ R, tupleWeight D wp r := by rfl

/-- Total weight of the empty alignment is `0`. -/
@[simp]
theorem totalWeight_empty (D : IncompleteTimeSeries n m) (wp : WeightParams) :
    totalWeight D wp ∅ = 0 := by
  change ∑ r ∈ (∅ : Finset (AlignedTuple n m)), tupleWeight D wp r = 0
  exact Finset.sum_empty

/-- Total weight is nonnegative on any alignment. -/
theorem totalWeight_nonneg (D : IncompleteTimeSeries n m) (wp : WeightParams)
    (R : Finset (AlignedTuple n m)) :
    0 ≤ totalWeight D wp R :=
  Finset.sum_nonneg fun r _ ↦ tupleWeight_nonneg D wp r

/-- Total weight is strictly positive on any nonempty alignment. -/
theorem totalWeight_pos_of_nonempty (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {R : Finset (AlignedTuple n m)} (hR : R.Nonempty) :
    0 < totalWeight D wp R :=
  Finset.sum_pos (fun r _ ↦ tupleWeight_pos D wp r) hR

/-- Insertion formula for `totalWeight`. -/
theorem totalWeight_insert (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {R : Finset (AlignedTuple n m)} {r : AlignedTuple n m} (hr : r ∉ R) :
    totalWeight D wp (insert r R) = tupleWeight D wp r + totalWeight D wp R := by
  unfold totalWeight
  exact Finset.sum_insert (f := fun r ↦ tupleWeight D wp r) hr

/-- Upper bound `totalWeight D wp R ≤ R.card * wMax` from a pointwise upper bound. -/
theorem totalWeight_le_card_mul (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {R : Finset (AlignedTuple n m)} {wMax : ℝ}
    (h : ∀ r ∈ R, tupleWeight D wp r ≤ wMax) :
    totalWeight D wp R ≤ (R.card : ℝ) * wMax := by
  calc totalWeight D wp R
      = ∑ r ∈ R, tupleWeight D wp r := rfl
    _ ≤ ∑ _r ∈ R, wMax := Finset.sum_le_sum h
    _ = (R.card : ℝ) * wMax := by simp

/-- Lower bound `R.card * wMin ≤ totalWeight D wp R` from a pointwise lower bound. -/
theorem card_mul_le_totalWeight (D : IncompleteTimeSeries n m) (wp : WeightParams)
    {R : Finset (AlignedTuple n m)} {wMin : ℝ}
    (h : ∀ r ∈ R, wMin ≤ tupleWeight D wp r) :
    (R.card : ℝ) * wMin ≤ totalWeight D wp R := by
  calc (R.card : ℝ) * wMin
      = ∑ _r ∈ R, wMin := by simp
    _ ≤ ∑ r ∈ R, tupleWeight D wp r := Finset.sum_le_sum h
    _ = totalWeight D wp R := rfl

/-- Problem 1 optimality (`problem statement`, `main.tex:186-196`): `R_opt` is a feasible
alignment maximizing `∑_{r ∈ R} W(r)`. -/
def IsOptimalAlignment (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ) (R_opt : Finset (AlignedTuple n m)) : Prop :=
  IsFeasibleAlignment D M θ δ β R_opt ∧
    ∀ R : Finset (AlignedTuple n m),
      IsFeasibleAlignment D M θ δ β R → totalWeight D wp R ≤ totalWeight D wp R_opt

/-- Characterization of `IsOptimalAlignment`. -/
theorem isOptimalAlignment_iff (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ) (R_opt : Finset (AlignedTuple n m)) :
    IsOptimalAlignment D M wp θ δ β R_opt ↔
      IsFeasibleAlignment D M θ δ β R_opt ∧
        ∀ R : Finset (AlignedTuple n m),
          IsFeasibleAlignment D M θ δ β R → totalWeight D wp R ≤ totalWeight D wp R_opt := by rfl

/-- Extract pairwise non-conflict from `IsFeasibleAlignment`. -/
theorem IsFeasibleAlignment.pairwiseNonConflicting {D : IncompleteTimeSeries n m}
    {M : TimeSeriesModel n m} {θ δ : ℝ} {β : ℕ} {R : Finset (AlignedTuple n m)}
    (h : IsFeasibleAlignment D M θ δ β R) : PairwiseNonConflicting R :=
  h.1

/-- Extract the model constraint from `IsFeasibleAlignment`. -/
theorem IsFeasibleAlignment.modelConstraint {D : IncompleteTimeSeries n m}
    {M : TimeSeriesModel n m} {θ δ : ℝ} {β : ℕ} {R : Finset (AlignedTuple n m)}
    (h : IsFeasibleAlignment D M θ δ β R) : SatisfiesModelConstraint D M δ R :=
  h.2.2.2

/-- Extract feasibility from `IsOptimalAlignment`. -/
theorem IsOptimalAlignment.feasible {D : IncompleteTimeSeries n m}
    {M : TimeSeriesModel n m} {wp : WeightParams} {θ δ : ℝ} {β : ℕ}
    {R_opt : Finset (AlignedTuple n m)} (h : IsOptimalAlignment D M wp θ δ β R_opt) :
    IsFeasibleAlignment D M θ δ β R_opt :=
  h.1

/-- Extract optimality inequality from `IsOptimalAlignment`. -/
theorem IsOptimalAlignment.weight_le {D : IncompleteTimeSeries n m}
    {M : TimeSeriesModel n m} {wp : WeightParams} {θ δ : ℝ} {β : ℕ}
    {R_opt : Finset (AlignedTuple n m)} (h : IsOptimalAlignment D M wp θ δ β R_opt)
    {R : Finset (AlignedTuple n m)} (hR : IsFeasibleAlignment D M θ δ β R) :
    totalWeight D wp R ≤ totalWeight D wp R_opt :=
  h.2 R hR

attribute [nolint defsWithUnderscore]
  Conflicts instDecidableRelConflicts PairwiseNonConflicting
  instDecidablePairwiseNonConflicting candidateSet IsFeasibleAlignment totalWeight
  IsOptimalAlignment

end ProblemStatement

section CombinatorialBounds

variable {n m : ℕ}

/-- Key `(m + 1)`-claw-freeness lemma (`main.tex:736`): any single tuple `x` conflicts with at
most `m` tuples in any pairwise non-conflicting set `T`, because at most one tuple in `T` can
match `x` in each column `k : Fin m`. -/
theorem card_conflicting_le_of_pairwiseNonConflicting
    {T : Finset (AlignedTuple n m)} (hT : PairwiseNonConflicting T)
    (x : AlignedTuple n m) :
    (T.filter (fun t ↦ Conflicts x t)).card ≤ m := by
  classical
  have hex : ∀ t : {t // t ∈ T.filter (fun t ↦ Conflicts x t)},
      ∃ k : Fin m, x k = t.1 k := by
    intro ⟨t, ht⟩
    exact (Finset.mem_filter.1 ht).2
  choose col hcol using hex
  have hinj : Function.Injective col := by
    intro a b hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun heq ↦ hne (Subtype.ext heq)
    have haT : a.1 ∈ T := (Finset.mem_filter.1 a.2).1
    have hbT : b.1 ∈ T := (Finset.mem_filter.1 b.2).1
    have hconf : Conflicts a.1 b.1 := by
      refine ⟨col a, ?_⟩
      rw [← hcol a, hab, hcol b]
    exact hT a.1 haT b.1 hbT hval_ne hconf
  calc (T.filter (fun t ↦ Conflicts x t)).card
      = Fintype.card {t // t ∈ T.filter (fun t ↦ Conflicts x t)} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective col hinj
    _ = m := Fintype.card_fin m

/-- A packing `R ⊆ R_c` is maximal in `R_c` if every tuple in `R_c` conflicts with at least one
tuple in `R` (`main.tex:736`). -/
def IsMaximalPacking (R_c R : Finset (AlignedTuple n m)) : Prop :=
  R ⊆ R_c ∧ PairwiseNonConflicting R ∧ ∀ r ∈ R_c, ∃ x ∈ R, Conflicts x r

/-- Characterization of `IsMaximalPacking`. -/
theorem isMaximalPacking_iff (R_c R : Finset (AlignedTuple n m)) :
    IsMaximalPacking R_c R ↔
      R ⊆ R_c ∧ PairwiseNonConflicting R ∧ ∀ r ∈ R_c, ∃ x ∈ R, Conflicts x r := by
  rfl

/-- Cardinality lower bound for maximal packings (`main.tex:736`): if `R` is a maximal packing
in `R_c` and `T ⊆ R_c` is pairwise non-conflicting, then `T.card ≤ m * R.card`. -/
theorem card_le_mul_card_of_maximal_packing
    {R_c R T : Finset (AlignedTuple n m)}
    (hR : IsMaximalPacking R_c R) (hT_sub : T ⊆ R_c) (hT : PairwiseNonConflicting T) :
    T.card ≤ m * R.card := by
  classical
  have hcover : T ⊆ R.biUnion (fun x ↦ T.filter (fun t ↦ Conflicts x t)) := by
    intro t ht
    obtain ⟨x, hxR, hconf⟩ := hR.2.2 t (hT_sub ht)
    exact Finset.mem_biUnion.2 ⟨x, hxR, Finset.mem_filter.2 ⟨ht, hconf⟩⟩
  calc T.card
      ≤ (R.biUnion (fun x ↦ T.filter (fun t ↦ Conflicts x t))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ x ∈ R, (T.filter (fun t ↦ Conflicts x t)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ R, m :=
        Finset.sum_le_sum fun x _ ↦ card_conflicting_le_of_pairwiseNonConflicting hT x
    _ = R.card * m := by simp
    _ = m * R.card := mul_comm _ _

/-- Ceiling form of the maximal-packing cardinality lower bound (`main.tex:736`):
`⌈T.card / m⌉₊ ≤ R.card` whenever `1 ≤ m`. -/
theorem ceil_div_le_card_of_maximal_packing (hm : 1 ≤ m)
    {R_c R T : Finset (AlignedTuple n m)}
    (hR : IsMaximalPacking R_c R) (hT_sub : T ⊆ R_c) (hT : PairwiseNonConflicting T) :
    ⌈(T.card : ℝ) / (m : ℝ)⌉₊ ≤ R.card := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [Nat.ceil_le]
  rw [div_le_iff₀ hm_pos]
  have hle := card_le_mul_card_of_maximal_packing hR hT_sub hT
  have hcast : (T.card : ℝ) ≤ (m : ℝ) * (R.card : ℝ) := by exact_mod_cast hle
  linarith

/-- Clique cardinality bound (`main.tex:311`): if `G` is a nonempty pairwise-conflicting set of
tuples each satisfying position constraint `Φ(g) ≤ β`, then `G.card ≤ (4 * β + 1) ^ m`. -/
theorem card_clique_le_four_mul_beta_add_one_pow {β : ℕ}
    {G : Finset (AlignedTuple n m)} (hG_ne : G.Nonempty)
    (hclique : ∀ g₁ ∈ G, ∀ g₂ ∈ G, Conflicts g₁ g₂)
    (hpos : ∀ g ∈ G, SatisfiesPositionConstraint β g) :
    G.card ≤ (4 * β + 1) ^ m := by
  obtain ⟨g₀, hg₀⟩ := hG_ne
  let box : Finset (AlignedTuple n m) :=
    Fintype.piFinset fun j : Fin m ↦
      Finset.univ.filter fun a : Fin n ↦ Nat.dist a.1 (g₀ j).1 ≤ 2 * β
  have hsub : G ⊆ box := by
    intro g hg
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨k, hk⟩ := hclique g hg g₀ hg₀
    have h1 : Nat.dist (g j).1 (g k).1 ≤ β :=
      natDist_le_of_satisfiesPositionConstraint (hpos g hg) j k
    have h2 : Nat.dist (g₀ k).1 (g₀ j).1 ≤ β :=
      natDist_le_of_satisfiesPositionConstraint (hpos g₀ hg₀) k j
    rw [hk] at h1
    unfold Nat.dist at h1 h2 ⊢
    omega
  have hcoord : ∀ j : Fin m,
      (Finset.univ.filter fun a : Fin n ↦ Nat.dist a.1 (g₀ j).1 ≤ 2 * β).card ≤ 4 * β + 1 := by
    intro j
    let s := Finset.univ.filter fun a : Fin n ↦ Nat.dist a.1 (g₀ j).1 ≤ 2 * β
    let f : {a // a ∈ s} → Fin (4 * β + 1) := fun a ↦
      ⟨a.1.1 + 2 * β - (g₀ j).1, by
        have hd : Nat.dist a.1.1 (g₀ j).1 ≤ 2 * β := (Finset.mem_filter.1 a.2).2
        unfold Nat.dist at hd
        omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hval : a.1.1 + 2 * β - (g₀ j).1 = b.1.1 + 2 * β - (g₀ j).1 := congrArg Fin.val hab
      have hda : Nat.dist a.1.1 (g₀ j).1 ≤ 2 * β := (Finset.mem_filter.1 a.2).2
      have hdb : Nat.dist b.1.1 (g₀ j).1 ≤ 2 * β := (Finset.mem_filter.1 b.2).2
      unfold Nat.dist at hda hdb
      apply Subtype.ext
      apply Fin.ext
      omega
    calc s.card
        = Fintype.card {a // a ∈ s} := (Fintype.card_coe s).symm
      _ ≤ Fintype.card (Fin (4 * β + 1)) := Fintype.card_le_of_injective f hf_inj
      _ = 4 * β + 1 := Fintype.card_fin _
  calc G.card
      ≤ box.card := Finset.card_le_card hsub
    _ = ∏ j : Fin m,
          (Finset.univ.filter fun a : Fin n ↦ Nat.dist a.1 (g₀ j).1 ≤ 2 * β).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _j : Fin m, (4 * β + 1) := Finset.prod_le_prod fun j _ ↦ hcoord j
    _ = (4 * β + 1) ^ m := by simp

attribute [nolint defsWithUnderscore] IsMaximalPacking

end CombinatorialBounds

section ExactAlgorithm

variable {n m : ℕ}

/-- Finite family of all feasible alignments drawn from `candidateSet D θ β`
(search space of Algorithm 1, `pseudo-exact`, `main.tex:225-254`). -/
@[nolint defsWithUnderscore]
noncomputable def feasibleAlignments (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (θ δ : ℝ) (β : ℕ) : Finset (Finset (AlignedTuple n m)) := by
  classical
  exact (candidateSet D θ β).powerset.filter fun S ↦
    PairwiseNonConflicting S ∧ SatisfiesModelConstraint D M δ S

/-- Membership in `feasibleAlignments` is equivalent to `IsFeasibleAlignment`. -/
theorem mem_feasibleAlignments_iff (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (θ δ : ℝ) (β : ℕ) (S : Finset (AlignedTuple n m)) :
    S ∈ feasibleAlignments D M θ δ β ↔ IsFeasibleAlignment D M θ δ β S := by
  classical
  simp only [feasibleAlignments, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hnc, hmod⟩
    refine ⟨hnc, fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hsub hr)).1,
      fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hsub hr)).2, hmod⟩
  · intro h
    exact ⟨h.subset_candidateSet, h.1, h.2.2.2⟩

/-- Algorithm 1 (`Time Series Compose`, `pseudo-exact`, `main.tex:225-254`): exhaustively
enumerates all feasible subsets of `R_c` and returns one maximizing total weight `W_O`
(or `none` if no alignment satisfies the model constraint). -/
@[nolint defsWithUnderscore]
noncomputable def exactCompose (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ) : Option (Finset (AlignedTuple n m)) := by
  classical
  let feas := feasibleAlignments D M θ δ β
  exact if h : feas.Nonempty then
    some (Finset.exists_max_image feas (totalWeight D wp) h).choose
  else none

/-- Soundness and optimality of Algorithm 1 (`main.tex:225-254`): whenever at least one
feasible alignment exists, `exactCompose` returns a globally optimal alignment `R_opt`. -/
theorem exactCompose_isOptimal (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ)
    (hfeas : ∃ R : Finset (AlignedTuple n m), IsFeasibleAlignment D M θ δ β R) :
    ∃ R_opt, exactCompose D M wp θ δ β = some R_opt ∧
      IsOptimalAlignment D M wp θ δ β R_opt := by
  classical
  obtain ⟨R₀, hR₀⟩ := hfeas
  have hne : (feasibleAlignments D M θ δ β).Nonempty :=
    ⟨R₀, (mem_feasibleAlignments_iff D M θ δ β R₀).2 hR₀⟩
  set R_opt :=
    (Finset.exists_max_image (feasibleAlignments D M θ δ β) (totalWeight D wp) hne).choose
  have hspec :=
    (Finset.exists_max_image (feasibleAlignments D M θ δ β) (totalWeight D wp) hne).choose_spec
  refine ⟨R_opt, ?_, ?_⟩
  · unfold exactCompose
    simp only [hne, ↓reduceDIte]
    rfl
  · refine ⟨(mem_feasibleAlignments_iff D M θ δ β R_opt).1 hspec.1, fun R hR ↦ ?_⟩
    exact hspec.2 R ((mem_feasibleAlignments_iff D M θ δ β R).2 hR)

end ExactAlgorithm

end Papers.arxiv_2512_18238

end
