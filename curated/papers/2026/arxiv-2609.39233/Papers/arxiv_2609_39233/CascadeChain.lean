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

public import Papers.arxiv_2609_39233.Cascade

/-!
# Cascade Lookup Probe Counts and Multi-Level Conditional Probability Chains

Formalizes positive and negative sequential lookup probe counts, Abel summation over stored level
counts, Bernoulli's inequality, and the invariant-guided multi-level conditional probability chain
for the cascade model of Maksym Petkus, *MultiTable: A Faster Hash Table at
any Physical Load Factor up to and Including One* (`arXiv:2609.39233v1`).

## Main declarations

- `lookupProbeCount`, `sum_lookupProbeCount_eq_sum_card_cascadeIncoming`,
  `sum_lookupProbeCount_eq_of_not_terminalOverflow`,
  `sum_mul_levelStoredCount_eq_of_not_terminalOverflow`
- `negativeLookupProbes`, `negativeLookupProbes_eq_of_first_underfull`,
  `AllLevelsSaturated.negativeLookupProbes_eq`
- `one_sub_sum_le_prod_one_sub`, `one_sub_mul_le_pow_sub`, `cascade_invariant_of_forall_good`,
  `measurableSet_cascade_forall_good`, `IsRandomOracleHash.measureReal_cascade_chain_ge`,
  `IsRandomOracleHash.measureReal_not_forall_good_le`

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - , : `lookupProbeCount`,
    `negativeLookupProbes`, `one_sub_mul_le_pow_sub`,
    `IsRandomOracleHash.measureReal_cascade_chain_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

section LookupDefs

variable {Ω : Type*} {q L : ℕ} (s : ℕ) (n : Fin L → ℕ) (h : (i : Fin L) → Fin q → Ω → Fin (n i))
  (ω : Ω)

/-- Number of levels in $1, \dots, L$ probed during sequential lookup of key $k$. -/
def lookupProbeCount (k : Fin q) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ k ∈ cascadeIncoming s n h ω i.1).card
theorem lookupProbeCount_def (k : Fin q) :
    lookupProbeCount s n h ω k =
      (Finset.univ.filter fun i : Fin L ↦ k ∈ cascadeIncoming s n h ω i.1).card := (rfl)

/-- Unconditional double-counting identity: total positive lookup probes across all $q$ keys equal
the sum of incoming key counts across levels $0, \dots, L - 1$. -/
theorem sum_lookupProbeCount_eq_sum_card_cascadeIncoming :
    ∑ k : Fin q, lookupProbeCount s n h ω k =
      ∑ i : Fin L, (cascadeIncoming s n h ω i.1).card := by
  calc ∑ k : Fin q, lookupProbeCount s n h ω k
    _ = ∑ k : Fin q, ∑ i : Fin L, if k ∈ cascadeIncoming s n h ω i.1 then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [lookupProbeCount_def, Finset.card_filter]
    _ = ∑ i : Fin L, ∑ k : Fin q, if k ∈ cascadeIncoming s n h ω i.1 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin L, (cascadeIncoming s n h ω i.1).card := Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Number of levels probed during lookup of a non-member key hashing to `missBuckets`. -/
def negativeLookupProbes (missBuckets : ∀ i : Fin L, Fin (n i)) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, j < i →
    ((levelStoredKeys s n h ω j).filter (fun k ↦ h j k ω = missBuckets j)).card = s).card

theorem negativeLookupProbes_def (missBuckets : ∀ i : Fin L, Fin (n i)) :
    negativeLookupProbes s n h ω missBuckets =
      (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, j < i →
        ((levelStoredKeys s n h ω j).filter (fun k ↦ h j k ω = missBuckets j)).card = s).card :=
  (rfl)

theorem negativeLookupProbes_le (missBuckets : ∀ i : Fin L, Fin (n i)) :
    negativeLookupProbes s n h ω missBuckets ≤ L := by
  rw [negativeLookupProbes_def]; exact (Finset.card_filter_le _ _).trans (by simp)

end LookupDefs

section CascadeTrajectoryProps

variable {Ω : Type*} {q L s : ℕ} {n : Fin L → ℕ} {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {ω : Ω}

theorem IsLevelSaturated.levelStoredCount_eq {i : Fin L} (hsat : IsLevelSaturated s n h ω i) :
    levelStoredCount s n h ω i = s * n i := by
  have hsat' := (isLevelSaturated_iff s n h ω i).mp hsat
  rw [levelStoredCount_eq_sum_min]; simp [fun b ↦ Nat.min_eq_right (hsat' b), Nat.mul_comm]

theorem IsLevelSaturated.card_cascadeIncoming_succ_eq {i : Fin L}
    (hsat : IsLevelSaturated s n h ω i) :
    (cascadeIncoming s n h ω (i.1 + 1)).card = (cascadeIncoming s n h ω i.1).card - s * n i := by
  have h1 := levelStoredCount_add_card_cascadeIncoming_succ s n h ω i
  rw [hsat.levelStoredCount_eq] at h1; omega

@[simp] theorem terminalOverflow_iff_card_pos :
    TerminalOverflow s n h ω ↔ 0 < (cascadeIncoming s n h ω L).card := by
  rw [terminalOverflow_def]; exact Finset.card_pos.symm
theorem not_terminalOverflow_iff_eq_empty :
    ¬ TerminalOverflow s n h ω ↔ cascadeIncoming s n h ω L = ∅ := by
  rw [terminalOverflow_def]; exact Finset.not_nonempty_iff_eq_empty
theorem not_terminalOverflow_iff_card_eq_zero :
    ¬ TerminalOverflow s n h ω ↔ (cascadeIncoming s n h ω L).card = 0 := by
  rw [not_terminalOverflow_iff_eq_empty, Finset.card_eq_zero]

theorem totalStoredCount_eq_of_not_terminalOverflow (hno : ¬ TerminalOverflow s n h ω) :
    totalStoredCount s n h ω = q := by
  rw [totalStoredCount_eq_sub, not_terminalOverflow_iff_card_eq_zero.mp hno, Nat.sub_zero]

theorem AllLevelsSaturated.totalStoredCount_eq (hsat : AllLevelsSaturated s n h ω) :
    totalStoredCount s n h ω = ∑ i : Fin L, s * n i := by
  have hsat' := (allLevelsSaturated_iff s n h ω).mp hsat
  rw [totalStoredCount_def]; exact Finset.sum_congr rfl fun i _ ↦ (hsat' i).levelStoredCount_eq

theorem AllLevelsSaturated.not_terminalOverflow_of_capacity_eq
    (hsat : AllLevelsSaturated s n h ω) (hcap : ∑ i : Fin L, s * n i = q) :
    ¬ TerminalOverflow s n h ω := by
  rw [not_terminalOverflow_iff_card_eq_zero]
  have h1 := totalStoredCount_add_terminal s n h ω
  rw [hsat.totalStoredCount_eq, hcap] at h1; omega

/-- Any key stored at level `i` is found after probing `(i : ℕ) + 1` levels (`0, ..., i`). -/
theorem lookupProbeCount_of_mem_levelStoredKeys {i : Fin L} {k : Fin q}
    (hk : k ∈ levelStoredKeys s n h ω i) : lookupProbeCount s n h ω k = (i : ℕ) + 1 := by
  rw [lookupProbeCount_def]
  have hset : (Finset.univ.filter fun j : Fin L ↦ k ∈ cascadeIncoming s n h ω j.1) =
      Finset.Iic i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    refine ⟨fun hj ↦ ?_, fun hj ↦ cascadeIncoming_antitone s n h ω hj
      (levelStoredKeys_subset_cascadeIncoming s n h ω i hk)⟩
    by_contra hnot
    exact Finset.disjoint_left.mp (disjoint_levelStoredKeys_cascadeIncoming_succ s n h ω i) hk
      (cascadeIncoming_antitone s n h ω (Nat.succ_le_of_lt (lt_of_not_ge hnot)) hj)
  rw [hset, Fin.card_Iic]

/-- If key $k$ cascades past all $L$ levels, sequential lookup probes all $L$ levels. -/
theorem lookupProbeCount_of_mem_terminal {k : Fin q} (hk : k ∈ cascadeIncoming s n h ω L) :
    lookupProbeCount s n h ω k = L := by
  rw [lookupProbeCount_def]
  have hset : (Finset.univ.filter fun j : Fin L ↦ k ∈ cascadeIncoming s n h ω j.1) =
      Finset.univ := by ext j; simp [cascadeIncoming_antitone s n h ω (Nat.le_of_lt j.2) hk]
  rw [hset, Finset.card_univ, Fintype.card_fin]

/-- For any key $k$ stored at level $i$ and any earlier level $j < i$, $k$ is not stored at level
$j$ and bucket $h_j(k, \omega)$ at level $j$ holds $s$ stored keys. -/
theorem card_storedBucket_eq_of_mem_levelStoredKeys_of_lt {j i : Fin L} {k : Fin q}
    (hk : k ∈ levelStoredKeys s n h ω i) (hji : j < i) :
    k ∉ levelStoredKeys s n h ω j ∧
      ((levelStoredKeys s n h ω j).filter (fun r ↦ h j r ω = h j k ω)).card = s := by
  have hk_succ : k ∈ cascadeIncoming s n h ω (j.1 + 1) :=
    cascadeIncoming_antitone s n h ω (Nat.succ_le_of_lt hji)
      (levelStoredKeys_subset_cascadeIncoming s n h ω i hk)
  refine ⟨fun hkj ↦ Finset.disjoint_left.mp
    (disjoint_levelStoredKeys_cascadeIncoming_succ s n h ω j) hkj hk_succ, ?_⟩
  rw [levelStoredKeys_def, stepStoredKeys_filter_eq_bucketStoredKeys, card_bucketStoredKeys]
  rw [cascadeIncoming_succ_fin, mem_stepCascadedKeys] at hk_succ
  exact Nat.min_eq_right (le_card_of_mem_bucketCascadedKeys hk_succ)

/-- On `¬ TerminalOverflow`, summing `lookupProbeCount` over all $q$ stored keys groups by storage
level as $\sum_{i=0}^{L-1} (i + 1)\,\mathrm{levelStoredCount}_i$. -/
theorem sum_lookupProbeCount_eq_of_not_terminalOverflow (hno : ¬ TerminalOverflow s n h ω) :
    ∑ k : Fin q, lookupProbeCount s n h ω k =
      ∑ i : Fin L, ((i : ℕ) + 1) * levelStoredCount s n h ω i := by
  have huniv : (Finset.univ : Finset (Fin q)) = Finset.univ.biUnion (levelStoredKeys s n h ω) := by
    have h1 := biUnion_levelStoredKeys_union_terminal s n h ω
    rw [not_terminalOverflow_iff_eq_empty.mp hno, Finset.union_empty] at h1; exact h1.symm
  conv_lhs => rw [huniv]
  rw [Finset.sum_biUnion (fun i _ j _ hne ↦ pairwiseDisjoint_levelStoredKeys s n h ω
    (Set.mem_univ i) (Set.mem_univ j) hne)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun _ hk ↦ lookupProbeCount_of_mem_levelStoredKeys hk),
    Finset.sum_const, smul_eq_mul, mul_comm, levelStoredCount_def]

/-- **Abel summation for cascade lookup probes**: on `¬ TerminalOverflow`,
$\sum_{i=0}^{L-1} (i + 1)\,\mathrm{levelStoredCount}_i = \sum_{i=0}^{L-1} |S_i|$. -/
theorem sum_mul_levelStoredCount_eq_of_not_terminalOverflow (hno : ¬ TerminalOverflow s n h ω) :
    ∑ i : Fin L, ((i : ℕ) + 1) * levelStoredCount s n h ω i =
      ∑ i : Fin L, (cascadeIncoming s n h ω i.1).card :=
  (sum_lookupProbeCount_eq_of_not_terminalOverflow hno).symm.trans
    (sum_lookupProbeCount_eq_sum_card_cascadeIncoming s n h ω)

/-- If `i₀` is the first level where `missBuckets i₀` holds `< s` stored keys, negative lookup
stops at `i₀` after `(i₀ : ℕ) + 1` probes. -/
theorem negativeLookupProbes_eq_of_first_underfull {missBuckets : ∀ i : Fin L, Fin (n i)}
    {i₀ : Fin L}
    (hprev : ∀ j : Fin L, j < i₀ →
      ((levelStoredKeys s n h ω j).filter (fun k ↦ h j k ω = missBuckets j)).card = s)
    (hstop : ((levelStoredKeys s n h ω i₀).filter (fun k ↦ h i₀ k ω = missBuckets i₀)).card < s) :
    negativeLookupProbes s n h ω missBuckets = (i₀ : ℕ) + 1 := by
  rw [negativeLookupProbes_def]
  have hset : (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, j < i →
      ((levelStoredKeys s n h ω j).filter (fun k ↦ h j k ω = missBuckets j)).card = s) =
      Finset.Iic i₀ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    refine ⟨fun hi ↦ ?_, fun hi j hji ↦ hprev j (lt_of_lt_of_le hji hi)⟩
    by_contra hnot; exact (ne_of_lt hstop) (hi i₀ (lt_of_not_ge hnot))
  rw [hset, Fin.card_Iic]

/-- On `AllLevelsSaturated`, every negative lookup probes all `L` levels. -/
theorem AllLevelsSaturated.negativeLookupProbes_eq (hsat : AllLevelsSaturated s n h ω)
    (missBuckets : ∀ i : Fin L, Fin (n i)) :
    negativeLookupProbes s n h ω missBuckets = L := by
  have hsat' := (allLevelsSaturated_iff s n h ω).mp hsat
  rw [negativeLookupProbes_def]
  have hset : (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, j < i →
      ((levelStoredKeys s n h ω j).filter (fun k ↦ h j k ω = missBuckets j)).card = s) =
      Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; intro j _
    rw [levelStoredKeys_def, stepStoredKeys_filter_eq_bucketStoredKeys, card_bucketStoredKeys,
      ← levelBucketLoad_def]
    exact Nat.min_eq_right ((isLevelSaturated_iff s n h ω j).mp (hsat' j) (missBuckets j))
  rw [hset, Finset.card_univ, Fintype.card_fin]

end CascadeTrajectoryProps

/-! #### Bernoulli's inequality and invariant-guided conditional probability chain -/

/-- Finite-product Weierstrass/Bernoulli lower bound: for $\delta_i \in [0, 1]$,
$1 - \sum_{i \in s} \delta_i \le \prod_{i \in s} (1 - \delta_i)$. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ (ht i hi).1
    have hstep := mul_le_mul_of_nonneg_left (ih ht) (show 0 ≤ 1 - f a by linarith)
    nlinarith

/-- **Bernoulli's inequality** for $(1 - \delta)^m$: for $0 \le \delta \le 1$ and $m : \mathbb{N}$,
$(1 - \delta)^m \ge 1 - m\delta$. -/
theorem one_sub_mul_le_pow_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * δ ≤ (1 - δ) ^ m := by
  simpa using one_sub_sum_le_prod_one_sub (Finset.range m) (fun _ ↦ δ) (fun _ _ ↦ ⟨hδ0, hδ1⟩)

/-- Deterministic invariant propagation along the cascade when every level $i$ satisfies
`good i`. -/
theorem cascade_invariant_of_forall_good {Ω : Type*} {q L s : ℕ} {n : Fin L → ℕ}
    {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {inv : ℕ → Finset (Fin q) → Prop}
    {good : (i : Fin L) → Finset (Fin q) → (Fin q → Fin (n i)) → Prop}
    (h0 : inv 0 Finset.univ)
    (hstep : ∀ (i : Fin L) (S : Finset (Fin q)) (x : Fin q → Fin (n i)),
      inv i.1 S → good i S x → inv (i.1 + 1) (stepCascadedKeys s (n i) S x))
    {ω : Ω} (hω : ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)) :
    ∀ idx ≤ L, inv idx (cascadeIncoming s n h ω idx)
  | 0, _ => by rw [cascadeIncoming_zero]; exact h0
  | idx + 1, hle => by
    have hlt : idx < L := Nat.lt_of_succ_le hle
    rw [cascadeIncoming_succ_of_lt s n h ω hlt]
    exact hstep ⟨idx, hlt⟩ (cascadeIncoming s n h ω idx) (fun k ↦ h ⟨idx, hlt⟩ k ω)
      (cascade_invariant_of_forall_good h0 hstep hω idx (Nat.le_of_lt hlt)) (hω ⟨idx, hlt⟩)

private lemma cascadeIncoming_eq_canonical {Ω : Type*} {q L : ℕ} (s : ℕ) (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) :
    ∀ idx, cascadeIncoming s n h ω idx =
      cascadeIncoming s n (fun i k (y : CanonicalCascadeSpace q n) ↦ y i k)
        (fun i k ↦ h i k ω) idx
  | 0 => by simp
  | idx + 1 => by
    by_cases hlt : idx < L
    · rw [cascadeIncoming_succ_of_lt s n h ω hlt,
        cascadeIncoming_succ_of_lt s n _ _ hlt, cascadeIncoming_eq_canonical s n h ω idx]
    · have hge := Nat.le_of_not_lt hlt
      rw [cascadeIncoming_succ_of_ge s n h ω hge,
        cascadeIncoming_succ_of_ge s n _ _ hge, cascadeIncoming_eq_canonical s n h ω idx]

private lemma cascadeIncoming_snoc_eq {q m : ℕ} (s : ℕ) (n : Fin (m + 1) → ℕ)
    (y₀ : CanonicalCascadeSpace q (fun j : Fin m ↦ n j.castSucc))
    (x_last : Fin q → Fin (n (Fin.last m))) :
    ∀ idx ≤ m,
      cascadeIncoming s (fun j : Fin m ↦ n j.castSucc)
        (fun (j : Fin m) (k : Fin q)
          (y : CanonicalCascadeSpace q (fun j : Fin m ↦ n j.castSucc)) ↦ y j k) y₀ idx =
      cascadeIncoming s n
        (fun (i : Fin (m + 1)) (k : Fin q) (y : CanonicalCascadeSpace q n) ↦ y i k)
        (Fin.snoc (α := fun i : Fin (m + 1) ↦ Fin q → Fin (n i)) y₀ x_last) idx
  | 0, _ => by simp
  | idx + 1, hle => by
    have hlt : idx < m := Nat.lt_of_succ_le hle
    have hlt' : idx < m + 1 := Nat.lt_succ_of_lt hlt
    rw [cascadeIncoming_succ_of_lt _ _ _ _ hlt, cascadeIncoming_succ_of_lt _ _ _ _ hlt',
      cascadeIncoming_snoc_eq s n y₀ x_last idx (Nat.le_of_lt hlt)]
    exact congrArg (stepCascadedKeys s (n ⟨idx, hlt'⟩) _)
      (Fin.snoc_castSucc (α := fun i : Fin (m + 1) ↦ Fin q → Fin (n i)) x_last y₀ ⟨idx, hlt⟩).symm

private lemma measureReal_fintype_setOf_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : X → Prop) [DecidablePred p] :
    μ.real {x : X | p x} = ∑ x : X, if p x then μ.real {x} else 0 := by
  let F : Finset X := Finset.univ.filter p
  have hA : {x : X | p x} = ⋃ x ∈ F, ({x} : Set X) := by ext x; simp [F]
  have hdisj : (F : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hA, measureReal_biUnion_finset hdisj (fun x _ ↦ MeasurableSet.singleton x),
    Finset.sum_filter]

private lemma probReal_finite_compl {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] (p : X → Prop) :
    μ.real ({x : X | p x}ᶜ) = 1 - μ.real {x : X | p x} := by
  classical
  cases nonempty_fintype X
  have hc : ({x : X | p x}ᶜ) = {x : X | ¬ p x} := rfl
  have huniv : (1 : ℝ) = ∑ x : X, μ.real {x} := by
    simpa only [Set.ofPred_true, probReal_univ, ↓reduceIte] using
      measureReal_fintype_setOf_eq_sum μ (fun _ : X ↦ True)
  rw [hc, measureReal_fintype_setOf_eq_sum μ (fun x ↦ ¬ p x),
    measureReal_fintype_setOf_eq_sum μ p, huniv, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : p x <;> simp [hx]

private lemma canonicalCascadeMeasure_real_singleton {q L : ℕ} {n : Fin L → ℕ}
    (hn : ∀ i : Fin L, 1 ≤ n i) (y : CanonicalCascadeSpace q n) :
    (canonicalCascadeMeasure q n).real {y} =
      ∏ i : Fin L, (canonicalSingleLevelMeasure q (n i)).real {y i} := by
  have _ : ∀ i : Fin L, IsProbabilityMeasure (canonicalSingleLevelMeasure q (n i)) :=
    fun i ↦ isProbabilityMeasure_canonicalSingleLevelMeasure q (hn i)
  have h1 : ({y} : Set (CanonicalCascadeSpace q n)) = Set.univ.pi (fun i ↦ {y i}) := by
    ext z; simp [funext_iff]
  rw [measureReal_def, canonicalCascadeMeasure_of_forall_one_le q hn, h1, Measure.pi_pi,
    ENNReal.toReal_prod]; rfl

private lemma canonicalCascade_chain_ge_aux {q : ℕ} (s : ℕ) :
    ∀ {L : ℕ} (n : Fin L → ℕ) (_hn : ∀ i : Fin L, 1 ≤ n i) (inv : ℕ → Finset (Fin q) → Prop)
      (good : (i : Fin L) → Finset (Fin q) → (Fin q → Fin (n i)) → Prop) (δ_vec : Fin L → ℝ)
      (_hδ : ∀ i : Fin L, 0 ≤ δ_vec i ∧ δ_vec i ≤ 1) (_h0 : inv 0 Finset.univ)
      (_hbad : ∀ (i : Fin L) (S : Finset (Fin q)), inv i.1 S →
        (canonicalSingleLevelMeasure q (n i)).real {x | ¬ good i S x} ≤ δ_vec i)
      (_hstep : ∀ (i : Fin L) (S : Finset (Fin q)) (x : Fin q → Fin (n i)),
        inv i.1 S → good i S x → inv (i.1 + 1) (stepCascadedKeys s (n i) S x)),
      ∏ i : Fin L, (1 - δ_vec i) ≤ (canonicalCascadeMeasure q n).real
        {y : CanonicalCascadeSpace q n |
          ∀ i : Fin L, good i (cascadeIncoming s n (fun i k z ↦ z i k) y i.1) (y i)}
  | 0, n, hn, _, _, _, _, _, _, _ => by
    have _ := isProbabilityMeasure_canonicalCascadeMeasure q hn; simp [measureReal_def]
  | m + 1, n, hn, inv, good, δ_vec, hδ, h0, hbad, hstep => by
    classical
    let n₀ : Fin m → ℕ := fun j ↦ n j.castSucc
    have hn₀ : ∀ j : Fin m, 1 ≤ n₀ j := fun j ↦ hn j.castSucc
    let good₀ : (j : Fin m) → Finset (Fin q) → (Fin q → Fin (n₀ j)) → Prop :=
      fun j S x ↦ good j.castSucc S x
    have ih := canonicalCascade_chain_ge_aux s n₀ hn₀ inv good₀ (fun j ↦ δ_vec j.castSucc)
      (fun j ↦ hδ j.castSucc) h0 (fun j S hS ↦ hbad j.castSucc S hS)
      (fun j S x hS hg ↦ hstep j.castSucc S x hS hg)
    let P₀ (y₀ : CanonicalCascadeSpace q n₀) : Prop :=
      ∀ j : Fin m, good₀ j (cascadeIncoming s n₀ (fun j k z ↦ z j k) y₀ j.1) (y₀ j)
    let P_all (y : CanonicalCascadeSpace q n) : Prop :=
      ∀ i : Fin (m + 1), good i (cascadeIncoming s n (fun i k z ↦ z i k) y i.1) (y i)
    have _ := isProbabilityMeasure_canonicalCascadeMeasure q hn
    have _ := isProbabilityMeasure_canonicalCascadeMeasure q hn₀
    have _ := isProbabilityMeasure_canonicalSingleLevelMeasure q (hn (Fin.last m))
    have hsnoc_mem : ∀ (x_last : Fin q → Fin (n (Fin.last m))) (y₀ : CanonicalCascadeSpace q n₀),
        P_all (Fin.snoc (α := fun i : Fin (m + 1) ↦ Fin q → Fin (n i)) y₀ x_last) ↔ P₀ y₀ ∧
          good (Fin.last m) (cascadeIncoming s n₀ (fun j k z ↦ z j k) y₀ m) x_last := fun x y₀ ↦ by
      simp only [P_all, P₀, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
      exact and_congr (forall_congr' fun j ↦ by
        rw [Fin.val_castSucc, ← cascadeIncoming_snoc_eq s n y₀ x j.1 (Nat.le_of_lt j.2)])
        (by rw [Fin.val_last, ← cascadeIncoming_snoc_eq s n y₀ x m (le_refl m)])
    change ∏ i : Fin (m + 1), (1 - δ_vec i) ≤ (canonicalCascadeMeasure q n).real {y | P_all y}
    rw [measureReal_fintype_setOf_eq_sum (canonicalCascadeMeasure q n) P_all,
      ← (Fin.snocEquiv (fun i : Fin (m + 1) ↦ Fin q → Fin (n i))).sum_comp,
      Fintype.sum_prod_type_right]
    have hrewrite :
        (∑ y₀ : CanonicalCascadeSpace q n₀, ∑ x_last : Fin q → Fin (n (Fin.last m)),
          if P_all (Fin.snocEquiv (fun i : Fin (m + 1) ↦ Fin q → Fin (n i)) (x_last, y₀)) then
            (canonicalCascadeMeasure q n).real
              {Fin.snocEquiv (fun i : Fin (m + 1) ↦ Fin q → Fin (n i)) (x_last, y₀)} else 0) =
        ∑ y₀ : CanonicalCascadeSpace q n₀, if P₀ y₀ then (canonicalCascadeMeasure q n₀).real {y₀} *
          (canonicalSingleLevelMeasure q (n (Fin.last m))).real
            {x_last | good (Fin.last m) (cascadeIncoming s n₀ (fun j k z ↦ z j k) y₀ m) x_last}
        else 0 := Finset.sum_congr rfl fun y₀ _ ↦ by
      simp only [Fin.snocEquiv_apply, hsnoc_mem]
      by_cases hy₀ : P₀ y₀
      · simp only [hy₀, true_and, ↓reduceIte]
        rw [measureReal_fintype_setOf_eq_sum (canonicalSingleLevelMeasure q (n (Fin.last m))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x_last _ ↦ ?_
        split_ifs with hg
        · rw [canonicalCascadeMeasure_real_singleton hn,
            canonicalCascadeMeasure_real_singleton hn₀, Fin.prod_univ_castSucc, Fin.snoc_last]
          congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp only [Fin.snoc_castSucc, n₀]
        · simp only [mul_zero]
      · simp [hy₀]
    rw [hrewrite, Fin.prod_univ_castSucc]
    calc (∏ i : Fin m, (1 - δ_vec i.castSucc)) * (1 - δ_vec (Fin.last m))
      _ ≤ (canonicalCascadeMeasure q n₀).real {y₀ | P₀ y₀} * (1 - δ_vec (Fin.last m)) :=
          mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hδ (Fin.last m)).2)
      _ = ∑ y₀ : CanonicalCascadeSpace q n₀,
            if P₀ y₀ then (canonicalCascadeMeasure q n₀).real {y₀} * (1 - δ_vec (Fin.last m))
            else 0 := by
          rw [measureReal_fintype_setOf_eq_sum (canonicalCascadeMeasure q n₀) P₀, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ ≤ _ := Finset.sum_le_sum fun y₀ _ ↦ by
          split_ifs with hy₀
          · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            let S := cascadeIncoming s n₀ (fun j k z ↦ z j k) y₀ m
            have hinv_m : inv m S := cascade_invariant_of_forall_good h0
              (fun j A x hA hg ↦ hstep j.castSucc A x hA hg) hy₀ m (le_refl m)
            have hcomp := probReal_finite_compl
              (canonicalSingleLevelMeasure q (n (Fin.last m))) (fun x ↦ good (Fin.last m) S x)
            have hc_eq : ({x : Fin q → Fin (n (Fin.last m)) | good (Fin.last m) S x}ᶜ) =
                {x | ¬ good (Fin.last m) S x} := rfl
            rw [hc_eq] at hcomp; linarith [hbad (Fin.last m) S hinv_m]
          · exact le_refl 0

/-- Measurability of the multi-level success event when each hash function $h_{i,k}$ is
measurable. -/
theorem measurableSet_cascade_forall_good {Ω : Type*} [MeasurableSpace Ω] {q L : ℕ}
    (s : ℕ) (n : Fin L → ℕ) {h : (i : Fin L) → Fin q → Ω → Fin (n i)}
    (hm : ∀ (i : Fin L) (k : Fin q), Measurable (h i k))
    (good : (i : Fin L) → Finset (Fin q) → (Fin q → Fin (n i)) → Prop) :
    MeasurableSet {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} := by
  have hpre : {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} =
      (fun ω i k ↦ h i k ω) ⁻¹' {y : CanonicalCascadeSpace q n |
        ∀ i : Fin L, good i (cascadeIncoming s n (fun i k z ↦ z i k) y i.1) (y i)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun i ↦ by rw [cascadeIncoming_eq_canonical]
  rw [hpre]; exact MeasurableSet.of_discrete.preimage
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ hm i k)

section CascadeChain

variable {Ω : Type*} [MeasurableSpace Ω] {q L s : ℕ} {n : Fin L → ℕ}
  {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {P : Measure Ω}

/-- **Multi-level invariant-guided conditional probability chain**: if an incoming-set invariant
`inv` holds at level `0`, is preserved whenever `good i` holds, and fails at level `i` with
single-level probability at most `δ_vec i` on any incoming set satisfying `inv i`, then under
`IsRandomOracleHash n h P` the joint good event propagates `inv` across all `0 ≤ idx ≤ L` and has
probability at least `∏ i : Fin L, (1 - δ_vec i)` (with complementary failure probability
`1 - P.real E`). -/
theorem IsRandomOracleHash.measureReal_cascade_chain_ge (hh : IsRandomOracleHash n h P)
    (inv : ℕ → Finset (Fin q) → Prop)
    (good : (i : Fin L) → Finset (Fin q) → (Fin q → Fin (n i)) → Prop)
    (δ_vec : Fin L → ℝ) (hδ : ∀ i : Fin L, 0 ≤ δ_vec i ∧ δ_vec i ≤ 1) (h0 : inv 0 Finset.univ)
    (hbad : ∀ (i : Fin L) (S : Finset (Fin q)), inv i.1 S →
      (canonicalSingleLevelMeasure q (n i)).real {x | ¬ good i S x} ≤ δ_vec i)
    (hstep : ∀ (i : Fin L) (S : Finset (Fin q)) (x : Fin q → Fin (n i)),
      inv i.1 S → good i S x → inv (i.1 + 1) (stepCascadedKeys s (n i) S x)) :
    (∀ ω ∈ {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)},
      ∀ idx ≤ L, inv idx (cascadeIncoming s n h ω idx)) ∧
    ∏ i : Fin L, (1 - δ_vec i) ≤
      P.real {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} ∧
    P.real ({ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)}ᶜ) =
      1 - P.real {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} := by
  let P_can (y : CanonicalCascadeSpace q n) : Prop :=
    ∀ i : Fin L, good i (cascadeIncoming s n (fun i k z ↦ z i k) y i.1) (y i)
  have hlaw := hh.hasLaw_canonical
  have _ := isProbabilityMeasure_canonicalCascadeMeasure q hh.one_le
  have hE : P.real {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} =
      (canonicalCascadeMeasure q n).real {y | P_can y} := by
    have hiff : ∀ ω, (∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)) ↔
        P_can (fun i k ↦ h i k ω) :=
      fun ω ↦ forall_congr' fun i ↦ by rw [cascadeIncoming_eq_canonical]
    simp_rw [hiff]; exact hlaw.measureReal_eq (p := P_can) MeasurableSet.of_discrete
  have hEc : P.real ({ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)}ᶜ) =
      (canonicalCascadeMeasure q n).real ({y | P_can y}ᶜ) := by
    have hiff : ({ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)}ᶜ) =
        {ω | (fun i k ↦ h i k ω) ∈ ({y | P_can y}ᶜ)} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact not_congr (forall_congr' fun i ↦ by rw [cascadeIncoming_eq_canonical])
    rw [hiff]; exact hlaw.measureReal_eq (p := (· ∈ ({y | P_can y}ᶜ))) MeasurableSet.of_discrete
  exact ⟨fun ω hω ↦ cascade_invariant_of_forall_good h0 hstep hω,
    hE ▸ canonicalCascade_chain_ge_aux s n hh.one_le inv good δ_vec hδ h0 hbad hstep,
    by rw [hE, hEc, probReal_finite_compl (canonicalCascadeMeasure q n) P_can]⟩

/-- Union-bound corollary of `IsRandomOracleHash.measureReal_cascade_chain_ge`: the complementary
failure event has probability at most `∑ i : Fin L, δ_vec i`. -/
theorem IsRandomOracleHash.measureReal_not_forall_good_le (hh : IsRandomOracleHash n h P)
    (inv : ℕ → Finset (Fin q) → Prop)
    (good : (i : Fin L) → Finset (Fin q) → (Fin q → Fin (n i)) → Prop)
    (δ_vec : Fin L → ℝ) (hδ : ∀ i : Fin L, 0 ≤ δ_vec i ∧ δ_vec i ≤ 1) (h0 : inv 0 Finset.univ)
    (hbad : ∀ (i : Fin L) (S : Finset (Fin q)), inv i.1 S →
      (canonicalSingleLevelMeasure q (n i)).real {x | ¬ good i S x} ≤ δ_vec i)
    (hstep : ∀ (i : Fin L) (S : Finset (Fin q)) (x : Fin q → Fin (n i)),
      inv i.1 S → good i S x → inv (i.1 + 1) (stepCascadedKeys s (n i) S x)) :
    P.real {ω | ¬ ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} ≤
      ∑ i : Fin L, δ_vec i := by
  have hchain := hh.measureReal_cascade_chain_ge inv good δ_vec hδ h0 hbad hstep
  have hweier := one_sub_sum_le_prod_one_sub Finset.univ δ_vec (fun i _ ↦ hδ i)
  have hcompl : {ω | ¬ ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} =
      {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)}ᶜ := rfl
  rw [hcompl, hchain.2.2]; linarith [hchain.2.1]

end CascadeChain

end Papers.arxiv_2609_39233

end
