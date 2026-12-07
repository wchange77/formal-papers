module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources",
   arXiv:2102.03245 (v1), https://arxiv.org/abs/2102.03245. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03245.CausalMDP
public import Papers.arxiv_2102_03245.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Multi-User Whittle Index Scheduling Policy and Empirical AoII Transition Kernel

Deterministic tie-broken top-$M$ Whittle index selection, causal multi-user Whittle index
scheduling policy feasibility and resource-utilization identities, and the empirical Age of
Incorrect Information transition kernel under standard Lean axioms for Saad Kriouile and Mohamad
Assaad, *Minimizing the Age of Incorrect Information for Real-time Tracking of Markov Remote
Sources* (`arXiv:2102.03245v1`).

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. III (`\label{sec:prob_form}`, Eq. `\ref{eq:original_problem}`): per-slot channel budget
    feasibility `isInstantResourceFeasible_whittleSchedulingPolicy`, relaxed feasibility
    `isRelaxedResourceFeasible_whittleSchedulingPolicy`, and exact active channel usage
    `multiCausalFiniteActive_whittleSchedulingPolicy` and
    `multiCausalLongRunActive_whittleSchedulingPolicy`.
  * Sec. IV-C (Algorithm 1, `\label{euclid}`): `whittleHigherCount`, `selectTopWhittle`,
    `IsTopMSelection`, `sum_whittle_selectTopWhittle_ge`, and `whittleSchedulingPolicy`.
  * Sec. V (`\label{sec:num_reslt}`, Eqs. (33)–(35)): `empiricalAoIIPMF`, `empiricalAoIIKernel`,
    singleton transition probability identities, and `integral_empiricalAoIIKernel`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2102_03245

/-! ### 1. Top-`M` Whittle Index Selection and Scheduling Policy -/

section WhittleSelection

/-- Strict priority order on users under index vector `w`, ordering higher index values first and
breaking ties in favor of smaller user indices. -/
private def whittlePrecedes {Nu : ℕ} (w : Fin Nu → ℝ) (k i : Fin Nu) : Prop :=
  w i < w k ∨ (w i = w k ∧ k < i)

private lemma whittlePrecedes_irrefl {Nu : ℕ} (w : Fin Nu → ℝ) (i : Fin Nu) :
    ¬ whittlePrecedes w i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma whittlePrecedes_trans {Nu : ℕ} {w : Fin Nu → ℝ} {k m i : Fin Nu}
    (hkm : whittlePrecedes w k m) (hmi : whittlePrecedes w m i) :
    whittlePrecedes w k i := by
  rcases hkm with hkm | ⟨heq₁, hkm⟩ <;> rcases hmi with hmi | ⟨heq₂, hmi⟩
  · exact .inl (hmi.trans hkm)
  · exact .inl (heq₂ ▸ hkm)
  · exact .inl (heq₁ ▸ hmi)
  · exact .inr ⟨heq₂.trans heq₁, hkm.trans hmi⟩

private lemma whittlePrecedes_total_of_ne {Nu : ℕ} (w : Fin Nu → ℝ) {i j : Fin Nu}
    (hij : i ≠ j) : whittlePrecedes w i j ∨ whittlePrecedes w j i := by
  rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
  · exact .inr (.inl hlt)
  · rcases lt_trichotomy i j with hij' | rfl | hji'
    · exact .inl (.inr ⟨heq.symm, hij'⟩)
    · exact absurd rfl hij
    · exact .inr (.inr ⟨heq, hji'⟩)
  · exact .inl (.inl hgt)

/-- Number of users strictly preceding user `i` in descending Whittle-index order, breaking equal
index ties in favor of smaller user indices. -/
noncomputable def whittleHigherCount {Nu : ℕ} (w : Fin Nu → ℝ) (i : Fin Nu) : ℕ :=
  ((Finset.univ : Finset (Fin Nu)).filter fun k ↦ w i < w k ∨ (w i = w k ∧ k < i)).card

theorem whittleHigherCount_def {Nu : ℕ} (w : Fin Nu → ℝ) :
    whittleHigherCount w = fun i ↦
      ((Finset.univ : Finset (Fin Nu)).filter
        fun k ↦ w i < w k ∨ (w i = w k ∧ k < i)).card := by rfl

@[simp, grind =]
theorem whittleHigherCount_apply {Nu : ℕ} (w : Fin Nu → ℝ) (i : Fin Nu) :
    whittleHigherCount w i =
      ((Finset.univ : Finset (Fin Nu)).filter
        fun k ↦ w i < w k ∨ (w i = w k ∧ k < i)).card := by rfl

private lemma whittleHigherCount_lt_of_precedes {Nu : ℕ} {w : Fin Nu → ℝ} {i j : Fin Nu}
    (hij : whittlePrecedes w i j) :
    whittleHigherCount w i < whittleHigherCount w j := by
  rw [whittleHigherCount_apply, whittleHigherCount_apply]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, ?_⟩)
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, whittlePrecedes_trans hk.2 hij⟩
  · intro hEq
    have hi_mem : i ∈ (Finset.univ : Finset (Fin Nu)).filter
        (fun k ↦ w j < w k ∨ (w j = w k ∧ k < j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
    rw [← hEq, Finset.mem_filter] at hi_mem
    exact whittlePrecedes_irrefl w i hi_mem.2

/-- A user with a strictly larger index has a strictly smaller higher-priority count. -/
theorem whittleHigherCount_lt_of_index_lt {Nu : ℕ} {w : Fin Nu → ℝ} {i j : Fin Nu}
    (hw : w j < w i) : whittleHigherCount w i < whittleHigherCount w j :=
  whittleHigherCount_lt_of_precedes (.inl hw)

/-- Tie-broken Whittle rank `whittleHigherCount w` is strictly injective on `Fin Nu`. -/
theorem whittleHigherCount_injective {Nu : ℕ} (w : Fin Nu → ℝ) :
    Function.Injective (whittleHigherCount w) := by
  intro i j hEq
  by_contra hij
  rcases whittlePrecedes_total_of_ne w hij with hprec | hprec
  · exact (whittleHigherCount_lt_of_precedes hprec).ne hEq
  · exact (whittleHigherCount_lt_of_precedes hprec).ne hEq.symm

/-- Every user's higher-priority count lies strictly below `Nu`. -/
theorem whittleHigherCount_lt {Nu : ℕ} (w : Fin Nu → ℝ) (i : Fin Nu) :
    whittleHigherCount w i < Nu := by
  have hlt : ((Finset.univ : Finset (Fin Nu)).filter
      fun k ↦ w i < w k ∨ (w i = w k ∧ k < i)).card < (Finset.univ : Finset (Fin Nu)).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro hEq
    have hi : i ∈ (Finset.univ : Finset (Fin Nu)).filter
        fun k ↦ w i < w k ∨ (w i = w k ∧ k < i) := by
      rw [hEq]
      exact Finset.mem_univ i
    rw [Finset.mem_filter] at hi
    exact whittlePrecedes_irrefl w i hi.2
  simpa only [whittleHigherCount_apply, Finset.card_fin] using hlt

/-- `whittleHigherCount w` maps `Finset.univ` bijectively onto `Finset.range Nu`. -/
theorem image_whittleHigherCount {Nu : ℕ} (w : Fin Nu → ℝ) :
    (Finset.univ : Finset (Fin Nu)).image (whittleHigherCount w) = Finset.range Nu := by
  refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
  · rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (whittleHigherCount_lt w i)
  · rw [Finset.card_range, Finset.card_image_of_injective _ (whittleHigherCount_injective w),
      Finset.card_fin]

/-- `whittleHigherCount w` establishes a bijection from `Set.univ` onto `{n : ℕ | n < Nu}`. -/
theorem bijOn_whittleHigherCount {Nu : ℕ} (w : Fin Nu → ℝ) :
    Set.BijOn (whittleHigherCount w) Set.univ {n : ℕ | n < Nu} := by
  refine ⟨fun i _ ↦ whittleHigherCount_lt w i, (whittleHigherCount_injective w).injOn, ?_⟩
  intro n hn
  have hmem : n ∈ (Finset.univ : Finset (Fin Nu)).image (whittleHigherCount w) := by
    rw [image_whittleHigherCount]
    exact Finset.mem_range.mpr hn
  rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
  exact ⟨i, trivial, rfl⟩

/-- Deterministic one-slot top-`M` Whittle index selection rule. -/
noncomputable def selectTopWhittle {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) (i : Fin Nu) : Bool :=
  decide (whittleHigherCount w i < M)

theorem selectTopWhittle_def {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) :
    selectTopWhittle M w = fun i ↦ decide (whittleHigherCount w i < M) := by rfl

@[simp, grind =]
theorem selectTopWhittle_apply {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) (i : Fin Nu) :
    selectTopWhittle M w i = decide (whittleHigherCount w i < M) := by rfl

theorem selectTopWhittle_eq_true_iff {Nu : ℕ} {M : ℕ} {w : Fin Nu → ℝ} {i : Fin Nu} :
    selectTopWhittle M w i = true ↔ whittleHigherCount w i < M := by
  rw [selectTopWhittle_apply, decide_eq_true_eq]

theorem selectTopWhittle_eq_false_iff {Nu : ℕ} {M : ℕ} {w : Fin Nu → ℝ} {i : Fin Nu} :
    selectTopWhittle M w i = false ↔ M ≤ whittleHigherCount w i := by
  rw [selectTopWhittle_apply, decide_eq_false_iff_not, not_lt]

/-- Exactly `min M Nu` users are scheduled by `selectTopWhittle M w`. -/
theorem card_selectTopWhittle {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) :
    ((Finset.univ : Finset (Fin Nu)).filter fun i ↦ selectTopWhittle M w i = true).card =
      min M Nu := by
  let s := (Finset.univ : Finset (Fin Nu)).filter fun i ↦ selectTopWhittle M w i = true
  have himg : s.image (whittleHigherCount w) = Finset.range (min M Nu) := by
    ext n
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      selectTopWhittle_eq_true_iff, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨i, hiM, rfl⟩
      exact ⟨hiM, whittleHigherCount_lt w i⟩
    · rintro ⟨hnM, hnNu⟩
      obtain ⟨i, _, rfl⟩ := (bijOn_whittleHigherCount w).surjOn hnNu
      exact ⟨i, hnM, rfl⟩
  have hcard := congr_arg Finset.card himg
  rwa [Finset.card_image_of_injective _ (whittleHigherCount_injective w),
    Finset.card_range] at hcard

private lemma sum_boolInd_eq_card_filter {Nu : ℕ} (d : Fin Nu → Bool) :
    ∑ i : Fin Nu, boolInd (d i) =
      (((Finset.univ : Finset (Fin Nu)).filter fun i ↦ d i = true).card : ℝ) := by
  have hfun : ∀ i : Fin Nu, boolInd (d i) = if d i = true then (1 : ℝ) else 0 := by
    intro i
    cases d i <;> rfl
  simp_rw [hfun, Finset.sum_boole]

/-- Total active indicator sum of `selectTopWhittle M w` equals `min M Nu`. -/
theorem sum_boolInd_selectTopWhittle {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) :
    ∑ i : Fin Nu, boolInd (selectTopWhittle M w i) = (min M Nu : ℝ) := by
  rw [sum_boolInd_eq_card_filter, card_selectTopWhittle, Nat.cast_min]

/-- When `M ≤ Nu`, `selectTopWhittle M w` activates exactly `M` users. -/
theorem sum_boolInd_selectTopWhittle_eq_of_le {Nu M : ℕ} (hM : M ≤ Nu) (w : Fin Nu → ℝ) :
    ∑ i : Fin Nu, boolInd (selectTopWhittle M w i) = (M : ℝ) := by
  rw [sum_boolInd_selectTopWhittle, min_eq_left (Nat.cast_le.mpr hM)]

/-- Every user scheduled by `selectTopWhittle M w` has Whittle index at least that of every
unscheduled user. -/
theorem whittleIndex_ge_of_selectTopWhittle {Nu : ℕ} {M : ℕ} {w : Fin Nu → ℝ} {i j : Fin Nu}
    (hi : selectTopWhittle M w i = true) (hj : selectTopWhittle M w j = false) :
    w j ≤ w i := by
  rw [selectTopWhittle_eq_true_iff] at hi
  rw [selectTopWhittle_eq_false_iff] at hj
  by_contra hlt
  have hcnt := whittleHigherCount_lt_of_index_lt (not_le.mp hlt)
  omega

/-- Strict index monotonicity of `selectTopWhittle`: if `w j < w i` and `j` is scheduled, then `i`
is also scheduled. -/
theorem selectTopWhittle_mono_of_lt {Nu : ℕ} {M : ℕ} {w : Fin Nu → ℝ} {i j : Fin Nu}
    (hw : w j < w i) (hj : selectTopWhittle M w j = true) :
    selectTopWhittle M w i = true := by
  cases hi : selectTopWhittle M w i with
  | true => rfl
  | false => linarith [whittleIndex_ge_of_selectTopWhittle hj hi]

/-- Predicate characterizing any binary scheduling vector `d` that activates `min M Nu` users of
highest Whittle index. -/
def IsTopMSelection {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) (d : Fin Nu → Bool) : Prop :=
  (∑ i : Fin Nu, boolInd (d i)) = (min M Nu : ℝ) ∧
    ∀ i j : Fin Nu, d i = true → d j = false → w j ≤ w i

theorem isTopMSelection_def {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) (d : Fin Nu → Bool) :
    IsTopMSelection M w d =
      ((∑ i : Fin Nu, boolInd (d i)) = (min M Nu : ℝ) ∧
        ∀ i j : Fin Nu, d i = true → d j = false → w j ≤ w i) := by rfl

@[simp, grind =]
theorem isTopMSelection_iff {Nu : ℕ} {M : ℕ} {w : Fin Nu → ℝ} {d : Fin Nu → Bool} :
    IsTopMSelection M w d ↔
      (∑ i : Fin Nu, boolInd (d i)) = (min M Nu : ℝ) ∧
        ∀ i j : Fin Nu, d i = true → d j = false → w j ≤ w i := by rfl

/-- `selectTopWhittle M w` satisfies `IsTopMSelection M w`. -/
theorem isTopMSelection_selectTopWhittle {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ) :
    IsTopMSelection M w (selectTopWhittle M w) :=
  ⟨sum_boolInd_selectTopWhittle M w, fun _ _ ↦ whittleIndex_ge_of_selectTopWhittle⟩

private lemma sum_mul_boolInd_eq_filter {Nu : ℕ} (w : Fin Nu → ℝ) (d : Fin Nu → Bool) :
    ∑ i : Fin Nu, w i * boolInd (d i) =
      ∑ i ∈ (Finset.univ : Finset (Fin Nu)).filter (fun i ↦ d i = true), w i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases d i <;> simp

/-- Any top-`M` selection maximizes total scheduled Whittle index among all binary vectors of the
same active cardinality `min M Nu`. -/
theorem IsTopMSelection.sum_whittle_ge {Nu : ℕ} {M : ℕ} {w : Fin Nu → ℝ}
    {d₀ d : Fin Nu → Bool} (hd₀ : IsTopMSelection M w d₀)
    (hd : (∑ i : Fin Nu, boolInd (d i)) = (min M Nu : ℝ)) :
    ∑ i : Fin Nu, w i * boolInd (d i) ≤ ∑ i : Fin Nu, w i * boolInd (d₀ i) := by
  rw [isTopMSelection_iff] at hd₀
  let A := (Finset.univ : Finset (Fin Nu)).filter fun i ↦ d₀ i = true
  let B := (Finset.univ : Finset (Fin Nu)).filter fun i ↦ d i = true
  have hcardAB : A.card = B.card := by
    have hAB : (A.card : ℝ) = (B.card : ℝ) := by
      simpa only [A, B, sum_boolInd_eq_card_filter] using hd₀.1.trans hd.symm
    exact Nat.cast_injective hAB
  have hdiff_card : (A \ B).card = (B \ A).card := by
    have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hB
    omega
  have hsdiff_le : ∑ j ∈ B \ A, w j ≤ ∑ i ∈ A \ B, w i := by
    rcases Nat.eq_zero_or_pos (A \ B).card with h0 | hpos
    · have hA0 : A \ B = ∅ := Finset.card_eq_zero.mp h0
      have hB0 : B \ A = ∅ := Finset.card_eq_zero.mp (hdiff_card.symm.trans h0)
      simp [hA0, hB0]
    · have hpair : ∀ i ∈ A \ B, ∀ j ∈ B \ A, w j ≤ w i := by
        intro i hi j hj
        simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.not_eq_true] at hi hj
        exact hd₀.2 i j hi.1 hj.2
      have hprod : ((A \ B).card : ℝ) * (∑ j ∈ B \ A, w j) ≤
          ((B \ A).card : ℝ) * (∑ i ∈ A \ B, w i) := by
        have h1 : ∑ _i ∈ A \ B, ∑ j ∈ B \ A, w j ≤ ∑ i ∈ A \ B, ∑ _j ∈ B \ A, w i :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
        simpa only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] using h1
      rw [hdiff_card] at hprod
      have hcpos : (0 : ℝ) < ((B \ A).card : ℝ) := Nat.cast_pos.mpr (hdiff_card ▸ hpos)
      exact le_of_mul_le_mul_left hprod hcpos
  have hsplit : ∀ S T : Finset (Fin Nu),
      ∑ x ∈ S, w x = (∑ x ∈ S \ T, w x) + ∑ x ∈ S ∩ T, w x := by
    intro S T
    have hdisj : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hunion : (S \ T) ∪ (S ∩ T) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hxT : x ∈ T <;> simp [hxT]
    rw [← Finset.sum_union hdisj, hunion]
  rw [sum_mul_boolInd_eq_filter w d, sum_mul_boolInd_eq_filter w d₀]
  change ∑ j ∈ B, w j ≤ ∑ i ∈ A, w i
  rw [hsplit B A, hsplit A B, Finset.inter_comm B A]
  linarith

/-- `selectTopWhittle M w` maximizes the total scheduled Whittle index sum over all binary
allocations activating `min M Nu` users. -/
theorem sum_whittle_selectTopWhittle_ge {Nu : ℕ} (M : ℕ) (w : Fin Nu → ℝ)
    {d : Fin Nu → Bool} (hd : (∑ i : Fin Nu, boolInd (d i)) = (min M Nu : ℝ)) :
    ∑ i : Fin Nu, w i * boolInd (d i) ≤
      ∑ i : Fin Nu, w i * boolInd (selectTopWhittle M w i) :=
  (isTopMSelection_selectTopWhittle M w).sum_whittle_ge hd

/-! ### 2. Multi-User Causal Whittle Index Scheduling Policy -/

/-- Causal multi-user Whittle index scheduling policy allocating up to `M` channels at each slot
to the users with largest current Whittle indices. -/
noncomputable def whittleSchedulingPolicy {Nu : ℕ} (M : ℕ) (idx : Fin Nu → ℕ+ → ℝ) :
    MultiCausalPolicy Nu :=
  fun t h ↦ selectTopWhittle M (fun i ↦ idx i (h (Fin.last t) i))

theorem whittleSchedulingPolicy_def {Nu : ℕ} (M : ℕ) (idx : Fin Nu → ℕ+ → ℝ) :
    whittleSchedulingPolicy M idx =
      fun t h ↦ selectTopWhittle M (fun i ↦ idx i (h (Fin.last t) i)) := by rfl

@[simp, grind =]
theorem whittleSchedulingPolicy_apply {Nu : ℕ} (M : ℕ) (idx : Fin Nu → ℕ+ → ℝ) (t : ℕ)
    (h : Fin (t + 1) → (Fin Nu → ℕ+)) (i : Fin Nu) :
    whittleSchedulingPolicy M idx t h i =
      selectTopWhittle M (fun k ↦ idx k (h (Fin.last t) k)) i := by rfl

/-- `whittleSchedulingPolicy M idx` satisfies the hard per-slot channel constraint `≤ M` for all
`M` and `Nu`. -/
theorem isInstantResourceFeasible_whittleSchedulingPolicy {Nu : ℕ} (M : ℕ)
    (idx : Fin Nu → ℕ+ → ℝ) :
    IsInstantResourceFeasible M (whittleSchedulingPolicy M idx) := by
  rw [isInstantResourceFeasible_iff]
  intro t h
  simp only [whittleSchedulingPolicy_apply, sum_boolInd_selectTopWhittle]
  exact min_le_left (M : ℝ) (Nu : ℝ)

/-- `whittleSchedulingPolicy M idx` satisfies the relaxed long-run average channel constraint. -/
theorem isRelaxedResourceFeasible_whittleSchedulingPolicy {Nu : ℕ} (ρ : Fin Nu → ℝ)
    (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∀ i, ρ i ≤ 1) (M : ℕ) (idx : Fin Nu → ℕ+ → ℝ)
    (j₀ : Fin Nu → ℕ+) :
    IsRelaxedResourceFeasible ρ hρ₀ hρ₁ M (whittleSchedulingPolicy M idx) j₀ :=
  (isInstantResourceFeasible_whittleSchedulingPolicy M idx).isRelaxedResourceFeasible
    ρ hρ₀ hρ₁ j₀

private lemma pmf_tsum_toReal_mul_const {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (c : ℝ) : ∑' x, (μ x).toReal * c = c := by
  have h1 : ∑' x, (μ x).toReal = ∑ x ∈ hμ.toFinset, (μ x).toReal :=
    tsum_eq_sum fun x hx ↦ by
      have h0 : μ x = 0 := by
        by_contra hne
        exact hx (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ x).mpr hne))
      simp [h0]
  have h2 : ∑ x ∈ hμ.toFinset, μ x = 1 := by
    rw [← μ.tsum_coe]
    symm
    refine tsum_eq_sum fun x hx ↦ ?_
    by_contra hne
    exact hx (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ x).mpr hne))
  rw [tsum_mul_right, h1, ← ENNReal.toReal_sum fun x _ ↦ μ.apply_ne_top x, h2,
    ENNReal.toReal_one, one_mul]

/-- Expected number of scheduled users at every slot `t` under `whittleSchedulingPolicy M idx`
equals `min M Nu`. -/
theorem multiCausalStepExpected_active_whittleSchedulingPolicy {Nu : ℕ}
    (ρ : Fin Nu → ℝ) (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∀ i, ρ i ≤ 1) (M : ℕ)
    (idx : Fin Nu → ℕ+ → ℝ) (j₀ : Fin Nu → ℕ+) (t : ℕ) :
    multiCausalStepExpected ρ hρ₀ hρ₁ (fun _ d ↦ ∑ i : Fin Nu, boolInd (d i))
      (whittleSchedulingPolicy M idx) j₀ t = (min M Nu : ℝ) := by
  rw [multiCausalStepExpected_def]
  simp_rw [whittleSchedulingPolicy_apply, sum_boolInd_selectTopWhittle]
  exact pmf_tsum_toReal_mul_const
    (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ _ j₀ t) _

/-- Finite-horizon average active channel count of `whittleSchedulingPolicy M idx` equals `M` for
every horizon `1 ≤ T` whenever `M ≤ Nu`. -/
theorem multiCausalFiniteActive_whittleSchedulingPolicy {Nu M : ℕ}
    (ρ : Fin Nu → ℝ) (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∀ i, ρ i ≤ 1) (hM : M ≤ Nu)
    (idx : Fin Nu → ℕ+ → ℝ) (j₀ : Fin Nu → ℕ+) {T : ℕ} (hT : 1 ≤ T) :
    multiCausalFiniteActive ρ hρ₀ hρ₁ (whittleSchedulingPolicy M idx) j₀ T = (M : ℝ) := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (∑ t ∈ Finset.range T,
      multiCausalStepExpected ρ hρ₀ hρ₁ (fun _ d ↦ ∑ i : Fin Nu, boolInd (d i))
        (whittleSchedulingPolicy M idx) j₀ t) / (T : ℝ) = (M : ℝ)
  simp_rw [multiCausalStepExpected_active_whittleSchedulingPolicy,
    min_eq_left (Nat.cast_le.mpr hM)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hT0]

/-- Long-run average active channel count of `whittleSchedulingPolicy M idx` equals `M` whenever
`M ≤ Nu`. -/
theorem multiCausalLongRunActive_whittleSchedulingPolicy {Nu M : ℕ}
    (ρ : Fin Nu → ℝ) (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∀ i, ρ i ≤ 1) (hM : M ≤ Nu)
    (idx : Fin Nu → ℕ+ → ℝ) (j₀ : Fin Nu → ℕ+) :
    multiCausalLongRunActive ρ hρ₀ hρ₁ (whittleSchedulingPolicy M idx) j₀ =
      ((M : ℝ) : EReal) := by
  change limsup (fun T : ℕ ↦
      (multiCausalFiniteActive ρ hρ₀ hρ₁ (whittleSchedulingPolicy M idx) j₀ T : EReal)) atTop =
    ((M : ℝ) : EReal)
  have hev : (fun T : ℕ ↦
      (multiCausalFiniteActive ρ hρ₀ hρ₁ (whittleSchedulingPolicy M idx) j₀ T : EReal)) =ᶠ[atTop]
      fun _ : ℕ ↦ ((M : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [multiCausalFiniteActive_whittleSchedulingPolicy ρ hρ₀ hρ₁ hM idx j₀ hT]
  rw [limsup_congr hev, limsup_const]

end WhittleSelection

/-! ### 3. Empirical Age of Incorrect Information Transition Kernel -/

section EmpiricalAoII

/-- One-step transition PMF of a user's empirical Age of Incorrect Information `m ∈ ℕ` under
source parameters `(p, r)`, channel success probability `ρ`, and scheduling action `d : Bool`. -/
noncomputable def empiricalAoIIPMF (p r ρ : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (m : ℕ) (d : Bool) : PMF ℕ :=
  match m with
  | 0 => (channelPMF p hp₀ hp₁).bind fun s ↦ PMF.pure (if s then 0 else 1)
  | k + 1 =>
    if d then
      (channelPMF ρ hρ₀ hρ₁).bind fun c ↦
        if c then (channelPMF p hp₀ hp₁).bind fun s ↦ PMF.pure (if s then 0 else 1)
        else (channelPMF r hr₀ hr₁).bind fun s ↦ PMF.pure (if s then 0 else k + 2)
    else
      (channelPMF r hr₀ hr₁).bind fun s ↦ PMF.pure (if s then 0 else k + 2)

variable (p r ρ : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
  (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)

theorem empiricalAoIIPMF_def (m : ℕ) (d : Bool) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ m d =
      match m with
      | 0 => (channelPMF p hp₀ hp₁).bind fun s ↦ PMF.pure (if s then 0 else 1)
      | k + 1 =>
        if d then
          (channelPMF ρ hρ₀ hρ₁).bind fun c ↦
            if c then (channelPMF p hp₀ hp₁).bind fun s ↦ PMF.pure (if s then 0 else 1)
            else (channelPMF r hr₀ hr₁).bind fun s ↦ PMF.pure (if s then 0 else k + 2)
        else
          (channelPMF r hr₀ hr₁).bind fun s ↦ PMF.pure (if s then 0 else k + 2) := by rfl

/-- From synced empirical state `0`, empirical AoII stays at `0` with probability `p`. -/
@[simp, grind =]
theorem empiricalAoIIPMF_zero_zero (d : Bool) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ 0 d 0 = ENNReal.ofReal p := by
  rw [empiricalAoIIPMF_def]
  simp

/-- From synced empirical state `0`, empirical AoII transitions to `1` with probability `1 - p`.
-/
@[simp, grind =]
theorem empiricalAoIIPMF_zero_one (d : Bool) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ 0 d 1 = ENNReal.ofReal (1 - p) := by
  rw [empiricalAoIIPMF_def]
  simp

/-- From synced empirical state `0`, transitions outside `{0, 1}` have probability zero. -/
theorem empiricalAoIIPMF_zero_of_ne (d : Bool) {y : ℕ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ 0 d y = 0 := by
  rw [empiricalAoIIPMF_def]
  simp [hy0, hy1]

/-- From positive empirical state `k + 1` under active scheduling (`d = true`), empirical AoII
resets to `0` with total probability `ρ * p + (1 - ρ) * r`. -/
@[simp, grind =]
theorem empiricalAoIIPMF_succ_true_zero (k : ℕ) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ (k + 1) true 0 =
      ENNReal.ofReal (ρ * p + (1 - ρ) * r) := by
  rw [empiricalAoIIPMF_def]
  simp only [↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    channelPMF_true hρ₀ hρ₁, channelPMF_false hρ₀ hρ₁]
  simp [← ENNReal.ofReal_mul hρ₀, ← ENNReal.ofReal_mul (sub_nonneg.mpr hρ₁),
    ← ENNReal.ofReal_add (mul_nonneg hρ₀ hp₀) (mul_nonneg (sub_nonneg.mpr hρ₁) hr₀)]

/-- From positive empirical state `k + 1` under active scheduling (`d = true`), empirical AoII
transitions to `1` with probability `ρ * (1 - p)`. -/
@[simp, grind =]
theorem empiricalAoIIPMF_succ_true_one (k : ℕ) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ (k + 1) true 1 =
      ENNReal.ofReal (ρ * (1 - p)) := by
  rw [empiricalAoIIPMF_def]
  simp only [↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    channelPMF_true hρ₀ hρ₁, channelPMF_false hρ₀ hρ₁]
  simp [← ENNReal.ofReal_mul hρ₀]

/-- From positive empirical state `k + 1` under active scheduling (`d = true`), empirical AoII
increments to `k + 2` with probability `(1 - ρ) * (1 - r)`. -/
@[simp, grind =]
theorem empiricalAoIIPMF_succ_true_succ (k : ℕ) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ (k + 1) true (k + 2) =
      ENNReal.ofReal ((1 - ρ) * (1 - r)) := by
  have hne1 : k + 2 ≠ 1 := by omega
  rw [empiricalAoIIPMF_def]
  simp only [↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    channelPMF_true hρ₀ hρ₁, channelPMF_false hρ₀ hρ₁]
  simp [hne1, ← ENNReal.ofReal_mul (sub_nonneg.mpr hρ₁)]

/-- From positive empirical state `k + 1` under active scheduling (`d = true`), transitions
outside `{0, 1, k + 2}` have probability zero. -/
theorem empiricalAoIIPMF_succ_true_of_ne (k : ℕ) {y : ℕ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hys : y ≠ k + 2) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ (k + 1) true y = 0 := by
  rw [empiricalAoIIPMF_def]
  simp only [↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    channelPMF_true hρ₀ hρ₁, channelPMF_false hρ₀ hρ₁]
  simp [hy0, hy1, hys]

/-- From positive empirical state `k + 1` under passive action (`d = false`), empirical AoII
resets to `0` with probability `r`. -/
@[simp, grind =]
theorem empiricalAoIIPMF_succ_false_zero (k : ℕ) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ (k + 1) false 0 = ENNReal.ofReal r := by
  rw [empiricalAoIIPMF_def]
  simp

/-- From positive empirical state `k + 1` under passive action (`d = false`), empirical AoII
increments to `k + 2` with probability `1 - r`. -/
@[simp, grind =]
theorem empiricalAoIIPMF_succ_false_succ (k : ℕ) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ (k + 1) false (k + 2) =
      ENNReal.ofReal (1 - r) := by
  rw [empiricalAoIIPMF_def]
  simp

/-- From positive empirical state `k + 1` under passive action (`d = false`), transitions outside
`{0, k + 2}` have probability zero. -/
theorem empiricalAoIIPMF_succ_false_of_ne (k : ℕ) {y : ℕ} (hy0 : y ≠ 0) (hys : y ≠ k + 2) :
    empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ (k + 1) false y = 0 := by
  rw [empiricalAoIIPMF_def]
  simp [hy0, hys]

/-- Controlled Markov transition kernel on `ℕ` for a user's empirical Age of Incorrect
Information. -/
noncomputable def empiricalAoIIKernel (d : Bool) : Kernel ℕ ℕ :=
  Kernel.ofPMF fun m ↦ empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ m d

theorem empiricalAoIIKernel_def (d : Bool) :
    empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d =
      Kernel.ofPMF fun m ↦ empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ m d := by rfl

/-- `empiricalAoIIKernel` is a Markov kernel for every scheduling action `d : Bool`. -/
instance instIsMarkovKernelEmpiricalAoIIKernel (d : Bool) :
    IsMarkovKernel (empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d) := by
  rw [empiricalAoIIKernel_def]
  infer_instance

/-- Singleton transition probability of `empiricalAoIIKernel`. -/
@[simp, grind =]
theorem empiricalAoIIKernel_apply_singleton (d : Bool) (m y : ℕ) :
    empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d m {y} =
      empiricalAoIIPMF p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ m d y := by
  simp [empiricalAoIIKernel_def]

private lemma measure_nat_eq_two_dirac {μ : Measure ℕ} {c₁ c₂ : ℝ≥0∞} {a₁ a₂ : ℕ}
    (ha : a₁ ≠ a₂) (h1 : μ {a₁} = c₁) (h2 : μ {a₂} = c₂)
    (hne : ∀ y, y ≠ a₁ → y ≠ a₂ → μ {y} = 0) :
    μ = c₁ • Measure.dirac a₁ + c₂ • Measure.dirac a₂ := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hy1 : y = a₁
  · subst hy1
    simp [h1, ha]
  · by_cases hy2 : y = a₂
    · subst hy2
      simp [h2, hy1]
    · simp [hne y hy1 hy2, hy1, hy2]

private lemma empiricalAoIIKernel_zero_measure (d : Bool) :
    empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d 0 =
      ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac 1 :=
  measure_nat_eq_two_dirac (by decide) (by simp) (by simp) fun _ hy0 hy1 ↦ by
    simpa using empiricalAoIIPMF_zero_of_ne p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d hy0 hy1

private lemma empiricalAoIIKernel_succ_false_measure (k : ℕ) :
    empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ false (k + 1) =
      ENNReal.ofReal r • Measure.dirac 0 + ENNReal.ofReal (1 - r) • Measure.dirac (k + 2) :=
  measure_nat_eq_two_dirac (by omega) (by simp) (by simp) fun _ hy0 hys ↦ by
    simpa using empiricalAoIIPMF_succ_false_of_ne p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ k hy0 hys

private lemma empiricalAoIIKernel_succ_true_measure (k : ℕ) :
    empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ true (k + 1) =
      ENNReal.ofReal (ρ * p + (1 - ρ) * r) • Measure.dirac 0 +
        ENNReal.ofReal (ρ * (1 - p)) • Measure.dirac 1 +
        ENNReal.ofReal ((1 - ρ) * (1 - r)) • Measure.dirac (k + 2) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [empiricalAoIIKernel_apply_singleton]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hy0 : y = 0
  · subst hy0
    simp
  · by_cases hy1 : y = 1
    · subst hy1
      simp
    · by_cases hys : y = k + 2
      · subst hys
        simp
      · simp [empiricalAoIIPMF_succ_true_of_ne p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ k hy0 hy1 hys,
          Pi.single_eq_of_ne (Ne.symm hy0), Pi.single_eq_of_ne (Ne.symm hy1),
          Pi.single_eq_of_ne (Ne.symm hys)]

private lemma integrable_two_dirac (c₁ c₂ : ℝ) (a₁ a₂ : ℕ) (f : ℕ → ℝ) :
    Integrable f (ENNReal.ofReal c₁ • Measure.dirac a₁ + ENNReal.ofReal c₂ • Measure.dirac a₂) :=
  integrable_add_measure.mpr
    ⟨(integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top⟩

private lemma integral_two_dirac {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (a₁ a₂ : ℕ)
    (f : ℕ → ℝ) :
    ∫ y, f y ∂(ENNReal.ofReal c₁ • Measure.dirac a₁ + ENNReal.ofReal c₂ • Measure.dirac a₂) =
      c₁ * f a₁ + c₂ * f a₂ := by
  have h1 : Integrable f (ENNReal.ofReal c₁ • Measure.dirac a₁) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal c₂ • Measure.dirac a₂) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc₁,
    ENNReal.toReal_ofReal hc₂]

/-- Every observable `f : ℕ → ℝ` is integrable against `empiricalAoIIKernel` at any state `m`. -/
theorem integrable_empiricalAoIIKernel (d : Bool) (m : ℕ) (f : ℕ → ℝ) :
    Integrable f (empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d m) := by
  rcases m with _ | k
  · rw [empiricalAoIIKernel_zero_measure]
    exact integrable_two_dirac _ _ _ _ f
  · cases d
    · rw [empiricalAoIIKernel_succ_false_measure]
      exact integrable_two_dirac _ _ _ _ f
    · rw [empiricalAoIIKernel_succ_true_measure]
      exact integrable_add_measure.mpr ⟨integrable_two_dirac _ _ _ _ f,
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top⟩

/-- One-step Bochner integral of any observable `f : ℕ → ℝ` against `empiricalAoIIKernel`. -/
theorem integral_empiricalAoIIKernel_eq (d : Bool) (m : ℕ) (f : ℕ → ℝ) :
    ∫ y, f y ∂(empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d m) =
      if m = 0 then p * f 0 + (1 - p) * f 1
      else if d then
        (ρ * p + (1 - ρ) * r) * f 0 + ρ * (1 - p) * f 1 + (1 - ρ) * (1 - r) * f (m + 1)
      else r * f 0 + (1 - r) * f (m + 1) := by
  rcases m with _ | k
  · rw [empiricalAoIIKernel_zero_measure]
    exact integral_two_dirac hp₀ (sub_nonneg.mpr hp₁) 0 1 f
  · cases d
    · rw [empiricalAoIIKernel_succ_false_measure]
      simpa using integral_two_dirac hr₀ (sub_nonneg.mpr hr₁) 0 (k + 2) f
    · rw [empiricalAoIIKernel_succ_true_measure]
      have h0 : 0 ≤ ρ * p + (1 - ρ) * r :=
        add_nonneg (mul_nonneg hρ₀ hp₀) (mul_nonneg (sub_nonneg.mpr hρ₁) hr₀)
      have h1 : 0 ≤ ρ * (1 - p) := mul_nonneg hρ₀ (sub_nonneg.mpr hp₁)
      have h2 : 0 ≤ (1 - ρ) * (1 - r) := mul_nonneg (sub_nonneg.mpr hρ₁) (sub_nonneg.mpr hr₁)
      have hi12 := integrable_two_dirac (ρ * p + (1 - ρ) * r) (ρ * (1 - p)) 0 1 f
      have hi3 : Integrable f (ENNReal.ofReal ((1 - ρ) * (1 - r)) • Measure.dirac (k + 2)) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure hi12 hi3, integral_two_dirac h0 h1 0 1 f]
      simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h2]

/-- One-step expected empirical Age of Incorrect Information under `empiricalAoIIKernel`. -/
theorem integral_empiricalAoIIKernel (d : Bool) (m : ℕ) :
    ∫ y, (y : ℝ) ∂(empiricalAoIIKernel p r ρ hp₀ hp₁ hr₀ hr₁ hρ₀ hρ₁ d m) =
      if m = 0 then 1 - p
      else if d then ρ * (1 - p) + (1 - ρ) * (1 - r) * ((m : ℝ) + 1)
      else (1 - r) * ((m : ℝ) + 1) := by
  rw [integral_empiricalAoIIKernel_eq]
  split_ifs <;> push_cast <;> ring

end EmpiricalAoII

end Papers.arxiv_2102_03245
