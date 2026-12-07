module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_06265.Defs
public import PaperLib.Probability.Filtering.EnsembleFilter

/-!
# Heuristic Combinatorial Optimization Algorithms (`arXiv:2204.06265`)

Formalization of Section 2.4
of Aspeel, Gouverneur, Jungers, and Macq (`arXiv:2204.06265v1`): exhaustive search cardinality
$\binom{T+1}{N} = \frac{(T+1)!}{(T+1-N)!N!}$, `Finset`-based admissible schedule equivalence,
Random Trial (`randomTrialSelect`), Greedy Forward (`greedyForwardSearch`), Greedy Backward
(`greedyBackwardSearch`), Simulated Annealing (`saRun`), and Genetic Algorithm (`gaRun`) with
sigma scaling (`gaSigmaScaling`), stochastic universal sampling (`susIndices`), and count-preserving
crossover (`countPreservingCrossover`), together with concrete `T = 5, N = 2` witnesses.

## Main declarations

- **Search space & Random Trial**:
  `Papers.arxiv_2204_06265.exhaustiveSearchCount_eq_choose`,
  `exhaustiveSearchCount_factorial_nat`, `exhaustiveSearchCount_factorial`, `IsAdmissibleSet`,
  `isAdmissibleSet_iff`, `isAdmissibleSchedule_sort_iff`, `randomTrialSelect`,
  `randomTrialSelect_def`, `randomTrialSelect_mem`, `isAdmissibleSet_randomTrialSelect`,
  `randomTrialSelect_le`.
- **Greedy algorithms**: `greedyForwardStep`, `greedyForwardStep_def`,
  `greedyForwardStep_card_and_subset`, `greedyForwardStep_cost_le`, `greedyForwardSearch`,
  `greedyForwardSearch_zero`, `greedyForwardSearch_succ`, `isAdmissibleSet_greedyForwardSearch`,
  `greedyBackwardStep`, `greedyBackwardStep_def`, `greedyBackwardStep_card_and_subset`,
  `greedyBackwardStep_cost_le`, `greedyBackwardSearch`, `greedyBackwardSearch_def`,
  `isAdmissibleSet_greedyBackwardSearch`.
- **Simulated Annealing**: `saInitialTemp`, `saTempDecay`, `saMutationProb`, `saTemp`, `saTemp_def`,
  `saTemp_zero`, `saTemp_succ`, `saTemp_pos`, `saAcceptProb`, `saAcceptProb_def`,
  `saAcceptProb_of_le`, `saAcceptProb_pos`, `saAcceptProb_le_one`, `duplicateFreeReplace`,
  `duplicateFreeReplace_def`, `duplicateFreeReplace_of_valid`,
  `isAdmissibleSet_duplicateFreeReplace`, `saIndividualStep`, `saGenerationStep`,
  `saPopulationSeq`, `saRun`, `isAdmissibleSet_saGenerationStep`, `isAdmissibleSet_saRun`,
  `saRun_cost_le_lastGen`.
- **Genetic Algorithm**: `gaCrossoverProb`, `gaMutationProb`, `gaSigmaCoeff`, `gaSigmaScaling`,
  `isProbDist_gaSigmaScaling`, `susCumWeight`, `susIndexAt`, `susIndices`,
  `susIndices_pos_of_isProbDist`, `susIndices_uniform_zero`, `countPreservingCrossover`,
  `countPreservingCrossover_def`, `countPreservingCrossover_of_valid`,
  `isAdmissibleSet_countPreservingCrossover`, `gaCrossoverPop`, `gaGenerationStep`,
  `gaPopulationSeq`, `gaRun`, `isAdmissibleSet_gaGenerationStep`, `isAdmissibleSet_gaRun`,
  `gaRun_cost_le_lastGen`.
- **Concrete witnesses**: `witnessScoreNat`, `witnessCost`, `witness_exhaustiveSearchCount`,
  `witness_greedyForwardSearch`, `witness_greedyBackwardSearch`, `witness_saRun`, `witness_gaRun`.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 2.4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open ProbabilityTheory

/-! ### Combinatorial optimization algorithms -/

section OptimizationAlgorithms

/-- The exhaustive search space of admissible schedules has size $\binom{T + 1}{N}$. -/
theorem exhaustiveSearchCount_eq_choose (T N : ℕ) :
    (continuationsList T N []).length = Nat.choose (T + 1) N :=
  continuationsList_length_nil T N

/-- Natural-number cleared-product identity for exhaustive search complexity ($N \le T + 1$). -/
theorem exhaustiveSearchCount_factorial_nat {T N : ℕ} (hN : N ≤ T + 1) :
    (continuationsList T N []).length * (Nat.factorial (T + 1 - N) * Nat.factorial N) =
      Nat.factorial (T + 1) := by
  rw [exhaustiveSearchCount_eq_choose, mul_comm (Nat.factorial (T + 1 - N)), ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial hN

/-- Real division identity $\binom{T+1}{N} = \frac{(T+1)!}{(T+1-N)! N!}$ when $N \le T + 1$. -/
theorem exhaustiveSearchCount_factorial {T N : ℕ} (hN : N ≤ T + 1) :
    ((continuationsList T N []).length : ℝ) =
      (Nat.factorial (T + 1) : ℝ) /
        ((Nat.factorial (T + 1 - N) : ℝ) * (Nat.factorial N : ℝ)) := by
  have hden : ((Nat.factorial (T + 1 - N) : ℝ) * (Nat.factorial N : ℝ)) ≠ 0 := by
    positivity [Nat.factorial_pos (T + 1 - N), Nat.factorial_pos N]
  rw [eq_div_iff hden]; exact_mod_cast exhaustiveSearchCount_factorial_nat hN

/-- Admissible measurement schedule represented as a subset `s ⊆ {0, ..., T}` of size `N`. -/
def IsAdmissibleSet (T N : ℕ) (s : Finset ℕ) : Prop := s ⊆ Finset.range (T + 1) ∧ s.card = N

/-- Characterization of `IsAdmissibleSet`. -/
@[simp, grind =] lemma isAdmissibleSet_iff (T N : ℕ) (s : Finset ℕ) :
    IsAdmissibleSet T N s ↔ s ⊆ Finset.range (T + 1) ∧ s.card = N := Iff.rfl

/-- Sorting `s : Finset ℕ` in ascending order yields an `IsAdmissibleSchedule` iff
`IsAdmissibleSet T N s`. -/
theorem isAdmissibleSchedule_sort_iff (T N : ℕ) (s : Finset ℕ) :
    IsAdmissibleSchedule T N (s.sort (· ≤ ·)) ↔ IsAdmissibleSet T N s := by
  rw [isAdmissibleSchedule_iff, isAdmissibleSet_iff, Finset.length_sort]
  refine ⟨fun ⟨hlen, _, hle⟩ ↦ ⟨fun t ht ↦ ?_, hlen⟩, fun ⟨hsub, hcard⟩ ↦ ⟨hcard, ?_, ?_⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle t ((Finset.mem_sort (· ≤ ·)).mpr ht)))
  · exact (Finset.sortedLT_sort s).pairwise
  · intro t ht
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp ht)))

/-- Random Trial (RT): returns a minimum-cost schedule set from a nonempty candidate list. -/
noncomputable def randomTrialSelect (candidates : List (Finset ℕ)) (hc : candidates ≠ [])
    (cost : Finset ℕ → ℝ) : Finset ℕ := listArgmin candidates hc cost

/-- Definitional unfolding of `randomTrialSelect`. -/
lemma randomTrialSelect_def (candidates : List (Finset ℕ)) (hc : candidates ≠ [])
    (cost : Finset ℕ → ℝ) :
    randomTrialSelect candidates hc cost = listArgmin candidates hc cost := rfl

/-- The schedule returned by `randomTrialSelect` belongs to `candidates`. -/
theorem randomTrialSelect_mem (candidates : List (Finset ℕ)) (hc : candidates ≠ [])
    (cost : Finset ℕ → ℝ) : randomTrialSelect candidates hc cost ∈ candidates :=
  listArgmin_mem hc cost

/-- When all candidates are admissible, `randomTrialSelect` returns an admissible set. -/
theorem isAdmissibleSet_randomTrialSelect {T N : ℕ} {candidates : List (Finset ℕ)}
    (hc : candidates ≠ []) (hAdm : ∀ s ∈ candidates, IsAdmissibleSet T N s)
    (cost : Finset ℕ → ℝ) :
    IsAdmissibleSet T N (randomTrialSelect candidates hc cost) :=
  hAdm _ (randomTrialSelect_mem candidates hc cost)

/-- `randomTrialSelect` achieves the minimum cost among all tested candidate sets. -/
theorem randomTrialSelect_le {candidates : List (Finset ℕ)} (hc : candidates ≠ [])
    (cost : Finset ℕ → ℝ) {s : Finset ℕ} (hs : s ∈ candidates) :
    cost (randomTrialSelect candidates hc cost) ≤ cost s := listArgmin_le hc cost hs

private lemma sort_ne_nil_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) :
    s.sort (· ≤ ·) ≠ [] := by
  obtain ⟨x, hx⟩ := hs; intro hnil
  have hxsort : x ∈ s.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
  rw [hnil] at hxsort; simp at hxsort

private lemma greedyForward_sdiff_nonempty {T : ℕ} {s : Finset ℕ} (hlt : s.card < T + 1) :
    (Finset.range (T + 1) \ s).Nonempty := by
  rw [Finset.sdiff_nonempty]; intro hsub
  have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard; omega

/-- One step of Greedy Forward (GF): inserts `t ∈ {0, ..., T} \ s` minimizing
`cost (insert t s)`. -/
noncomputable def greedyForwardStep (T : ℕ) (cost : Finset ℕ → ℝ) (s : Finset ℕ) : Finset ℕ :=
  let cand := (Finset.range (T + 1) \ s).sort (· ≤ ·)
  if hc : cand = [] then s else insert (listArgmin cand hc fun t ↦ cost (insert t s)) s

/-- Definitional unfolding of `greedyForwardStep`. -/
lemma greedyForwardStep_def (T : ℕ) (cost : Finset ℕ → ℝ) (s : Finset ℕ) :
    greedyForwardStep T cost s =
      let cand := (Finset.range (T + 1) \ s).sort (· ≤ ·)
      if hc : cand = [] then s else insert (listArgmin cand hc fun t ↦ cost (insert t s)) s := rfl

/-- One GF step preserves `⊆ Finset.range (T + 1)` and increases cardinality by `1`. -/
theorem greedyForwardStep_card_and_subset {T : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range (T + 1)) (hlt : s.card < T + 1) (cost : Finset ℕ → ℝ) :
    greedyForwardStep T cost s ⊆ Finset.range (T + 1) ∧
      (greedyForwardStep T cost s).card = s.card + 1 := by
  have hc := sort_ne_nil_of_nonempty (greedyForward_sdiff_nonempty hlt)
  rw [greedyForwardStep_def, dite_eq_right hc]
  have hmem : listArgmin ((Finset.range (T + 1) \ s).sort (· ≤ ·)) hc
      (fun t ↦ cost (insert t s)) ∈ Finset.range (T + 1) \ s :=
    (Finset.mem_sort _).mp (listArgmin_mem hc _)
  rw [Finset.mem_sdiff] at hmem
  exact ⟨Finset.insert_subset hmem.1 hs, Finset.card_insert_of_notMem hmem.2⟩

/-- One-step optimality of `greedyForwardStep` over `t ∈ Finset.range (T + 1) \ s`. -/
theorem greedyForwardStep_cost_le {T : ℕ} {s : Finset ℕ} (hlt : s.card < T + 1)
    (cost : Finset ℕ → ℝ) {t : ℕ} (ht : t ∈ Finset.range (T + 1) \ s) :
    cost (greedyForwardStep T cost s) ≤ cost (insert t s) := by
  have hc := sort_ne_nil_of_nonempty (greedyForward_sdiff_nonempty hlt)
  rw [greedyForwardStep_def, dite_eq_right hc]
  exact listArgmin_le hc (fun u ↦ cost (insert u s)) ((Finset.mem_sort _).mpr ht)

/-- Greedy Forward (GF): starts from `∅` and runs `N` iterations of `greedyForwardStep`. -/
noncomputable def greedyForwardSearch (T N : ℕ) (cost : Finset ℕ → ℝ) : Finset ℕ :=
  Nat.rec ∅ (fun _ s ↦ greedyForwardStep T cost s) N

/-- Base step `N = 0` of `greedyForwardSearch`. -/
@[simp, grind =] lemma greedyForwardSearch_zero (T : ℕ) (cost : Finset ℕ → ℝ) :
    greedyForwardSearch T 0 cost = ∅ := rfl

/-- Inductive step `N + 1` of `greedyForwardSearch`. -/
@[simp, grind =] lemma greedyForwardSearch_succ (T N : ℕ) (cost : Finset ℕ → ℝ) :
    greedyForwardSearch T (N + 1) cost =
      greedyForwardStep T cost (greedyForwardSearch T N cost) := rfl

/-- Whenever `N ≤ T + 1`, `greedyForwardSearch T N cost` produces an `IsAdmissibleSet T N`. -/
theorem isAdmissibleSet_greedyForwardSearch {T N : ℕ} (hN : N ≤ T + 1) (cost : Finset ℕ → ℝ) :
    IsAdmissibleSet T N (greedyForwardSearch T N cost) := by
  induction N with
  | zero => simp [isAdmissibleSet_iff]
  | succ k ih =>
    have hih := ih (Nat.le_of_succ_le hN)
    rw [isAdmissibleSet_iff] at hih ⊢; rw [greedyForwardSearch_succ]
    have hstep := greedyForwardStep_card_and_subset hih.1 (by omega) cost
    rwa [hih.2] at hstep

/-- One step of Greedy Backward (GB): removes `t ∈ s` minimizing `cost (s.erase t)`. -/
noncomputable def greedyBackwardStep (cost : Finset ℕ → ℝ) (s : Finset ℕ) : Finset ℕ :=
  let cand := s.sort (· ≤ ·)
  if hc : cand = [] then s else s.erase (listArgmin cand hc fun t ↦ cost (s.erase t))

/-- Definitional unfolding of `greedyBackwardStep`. -/
lemma greedyBackwardStep_def (cost : Finset ℕ → ℝ) (s : Finset ℕ) :
    greedyBackwardStep cost s =
      let cand := s.sort (· ≤ ·)
      if hc : cand = [] then s else s.erase (listArgmin cand hc fun t ↦ cost (s.erase t)) := rfl

/-- One GB step preserves `⊆ Finset.range (T + 1)` and decreases cardinality by `1`. -/
theorem greedyBackwardStep_card_and_subset {T : ℕ} {s : Finset ℕ}
    (hsub : s ⊆ Finset.range (T + 1)) (hne : s.Nonempty) (cost : Finset ℕ → ℝ) :
    greedyBackwardStep cost s ⊆ Finset.range (T + 1) ∧
      (greedyBackwardStep cost s).card = s.card - 1 := by
  have hc := sort_ne_nil_of_nonempty hne; rw [greedyBackwardStep_def, dite_eq_right hc]
  have hmem : listArgmin (s.sort (· ≤ ·)) hc (fun t ↦ cost (s.erase t)) ∈ s :=
    (Finset.mem_sort _).mp (listArgmin_mem hc _)
  exact ⟨(Finset.erase_subset _ s).trans hsub, Finset.card_erase_of_mem hmem⟩

/-- One-step optimality of `greedyBackwardStep` over all elements `t ∈ s`. -/
theorem greedyBackwardStep_cost_le {s : Finset ℕ} (hne : s.Nonempty) (cost : Finset ℕ → ℝ)
    {t : ℕ} (ht : t ∈ s) : cost (greedyBackwardStep cost s) ≤ cost (s.erase t) := by
  have hc := sort_ne_nil_of_nonempty hne; rw [greedyBackwardStep_def, dite_eq_right hc]
  exact listArgmin_le hc (fun u ↦ cost (s.erase u)) ((Finset.mem_sort _).mpr ht)

/-- Greedy Backward (GB): starts from `{0, ..., T}` and runs `T + 1 - N` steps of GB. -/
noncomputable def greedyBackwardSearch (T N : ℕ) (cost : Finset ℕ → ℝ) : Finset ℕ :=
  (greedyBackwardStep cost)^[T + 1 - N] (Finset.range (T + 1))

/-- Definitional unfolding of `greedyBackwardSearch`. -/
lemma greedyBackwardSearch_def (T N : ℕ) (cost : Finset ℕ → ℝ) :
    greedyBackwardSearch T N cost =
      (greedyBackwardStep cost)^[T + 1 - N] (Finset.range (T + 1)) := rfl

private lemma greedyBackward_iterate_card_and_subset (T : ℕ) (cost : Finset ℕ → ℝ) :
    ∀ k ≤ T + 1, (greedyBackwardStep cost)^[k] (Finset.range (T + 1)) ⊆ Finset.range (T + 1) ∧
      ((greedyBackwardStep cost)^[k] (Finset.range (T + 1))).card = T + 1 - k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := greedyBackward_iterate_card_and_subset T cost k (Nat.le_of_succ_le hk)
    have hne : ((greedyBackwardStep cost)^[k] (Finset.range (T + 1))).Nonempty := by
      rw [← Finset.card_pos, ih.2]; omega
    simpa [Function.iterate_succ_apply', ih.2, Nat.sub_sub] using
      greedyBackwardStep_card_and_subset ih.1 hne cost

/-- Whenever `N ≤ T + 1`, `greedyBackwardSearch T N cost` produces an `IsAdmissibleSet T N`. -/
theorem isAdmissibleSet_greedyBackwardSearch {T N : ℕ} (hN : N ≤ T + 1) (cost : Finset ℕ → ℝ) :
    IsAdmissibleSet T N (greedyBackwardSearch T N cost) := by
  have haux := greedyBackward_iterate_card_and_subset T cost (T + 1 - N) (Nat.sub_le _ _)
  rw [isAdmissibleSet_iff, greedyBackwardSearch_def]; refine ⟨haux.1, ?_⟩; rw [haux.2]; omega

/-- Initial SA temperature parameter $T^\circ = 10$. -/
noncomputable def saInitialTemp : ℝ := 10
/-- Geometric SA temperature decay rate $0.9 = 9 / 10$. -/
noncomputable def saTempDecay : ℝ := 9 / 10
/-- SA per-measurement-time mutation probability $0.1 = 1 / 10$. -/
noncomputable def saMutationProb : ℝ := 1 / 10
/-- SA temperature at generation `g`: $T^\circ(g) = 10 \cdot (9/10)^g$. -/
noncomputable def saTemp (g : ℕ) : ℝ := saInitialTemp * saTempDecay ^ g
/-- Definitional unfolding of `saTemp`. -/
lemma saTemp_def (g : ℕ) : saTemp g = saInitialTemp * saTempDecay ^ g := rfl
/-- Initial SA temperature at generation `0` is `10`. -/
@[simp, grind =] lemma saTemp_zero : saTemp 0 = 10 := by simp [saTemp_def, saInitialTemp]
/-- Geometric recurrence $T^\circ(g + 1) = (9 / 10)\,T^\circ(g)$. -/
theorem saTemp_succ (g : ℕ) : saTemp (g + 1) = saTempDecay * saTemp g := by
  simp only [saTemp_def, pow_succ]; ring
/-- The SA temperature `saTemp g` is strictly positive for every generation `g`. -/
theorem saTemp_pos (g : ℕ) : 0 < saTemp g := by
  rw [saTemp_def, saInitialTemp, saTempDecay]; positivity

/-- SA acceptance probability (`1` if non-increasing, `exp(-(Δcost)/temp)` if `0 < temp`, else `0`).
-/
noncomputable def saAcceptProb (temp costCurr costMut : ℝ) : ℝ :=
  if costMut ≤ costCurr then 1 else if 0 < temp then Real.exp (-(costMut - costCurr) / temp) else 0

/-- Definitional unfolding of `saAcceptProb`. -/
lemma saAcceptProb_def (temp costCurr costMut : ℝ) : saAcceptProb temp costCurr costMut =
    if costMut ≤ costCurr then 1
    else if 0 < temp then Real.exp (-(costMut - costCurr) / temp) else 0 := rfl

/-- Non-increasing cost mutations are always accepted with probability `1`. -/
@[simp, grind =] theorem saAcceptProb_of_le (temp : ℝ) {costCurr costMut : ℝ}
    (hle : costMut ≤ costCurr) : saAcceptProb temp costCurr costMut = 1 :=
  ite_eq_left_of_eq_true _ _ (eq_true hle)

/-- For strictly positive temperature, `saAcceptProb` is strictly positive. -/
theorem saAcceptProb_pos {temp : ℝ} (ht : 0 < temp) (costCurr costMut : ℝ) :
    0 < saAcceptProb temp costCurr costMut := by
  rw [saAcceptProb_def]; split_ifs <;> [exact zero_lt_one; exact Real.exp_pos _]

/-- The SA acceptance probability never exceeds `1`. -/
theorem saAcceptProb_le_one (temp costCurr costMut : ℝ) :
    saAcceptProb temp costCurr costMut ≤ 1 := by
  rw [saAcceptProb_def]; split_ifs with hle ht
  · exact le_rfl
  · rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
  · exact zero_le_one

private lemma isAdmissibleSet_sdiff_union {T N : ℕ} {s drop add : Finset ℕ}
    (hs : IsAdmissibleSet T N s) (hdrop : drop ⊆ s) (hadd_sub : add ⊆ Finset.range (T + 1))
    (hadd_disj : Disjoint s add) (hcard : add.card = drop.card) :
    IsAdmissibleSet T N ((s \ drop) ∪ add) := by
  rw [isAdmissibleSet_iff] at hs ⊢
  refine ⟨Finset.union_subset ((Finset.sdiff_subset).trans hs.1) hadd_sub, ?_⟩
  rw [Finset.card_union_of_disjoint (hadd_disj.mono_left Finset.sdiff_subset),
    Finset.card_sdiff_of_subset hdrop, hs.2, hcard]
  have hle : drop.card ≤ N := hs.2 ▸ Finset.card_le_card hdrop; omega

/-- Duplicate-free mutation replacing `drop ⊆ s` with `add ⊆ Finset.range (T + 1) \ s` of equal
cardinality. -/
def duplicateFreeReplace (T : ℕ) (s drop add : Finset ℕ) : Finset ℕ :=
  if drop ⊆ s ∧ add ⊆ Finset.range (T + 1) \ s ∧ add.card = drop.card then (s \ drop) ∪ add
  else s

/-- Definitional unfolding of `duplicateFreeReplace`. -/
lemma duplicateFreeReplace_def (T : ℕ) (s drop add : Finset ℕ) :
    duplicateFreeReplace T s drop add =
      if drop ⊆ s ∧ add ⊆ Finset.range (T + 1) \ s ∧ add.card = drop.card then (s \ drop) ∪ add
      else s := rfl

/-- Evaluation of `duplicateFreeReplace` on a valid duplicate-free replacement `(drop, add)`. -/
@[simp, grind =] theorem duplicateFreeReplace_of_valid {T : ℕ} {s drop add : Finset ℕ}
    (hdrop : drop ⊆ s) (hadd : add ⊆ Finset.range (T + 1) \ s) (hcard : add.card = drop.card) :
    duplicateFreeReplace T s drop add = (s \ drop) ∪ add :=
  ite_eq_left_of_eq_true _ _ (eq_true ⟨hdrop, hadd, hcard⟩)

/-- Duplicate-free replacement preserves `IsAdmissibleSet T N`. -/
theorem isAdmissibleSet_duplicateFreeReplace {T N : ℕ} {s : Finset ℕ}
    (hs : IsAdmissibleSet T N s) (drop add : Finset ℕ) :
    IsAdmissibleSet T N (duplicateFreeReplace T s drop add) := by
  rw [duplicateFreeReplace_def]; split_ifs with h
  · rcases h with ⟨hdrop, hadd, hcard⟩
    exact isAdmissibleSet_sdiff_union hs hdrop (hadd.trans Finset.sdiff_subset)
      (Finset.disjoint_right.mpr fun _ hx hxs ↦ (Finset.mem_sdiff.mp (hadd hx)).2 hxs) hcard
  · exact hs

/-- Single-individual Metropolis SA transition at temperature `temp`. -/
noncomputable def saIndividualStep (T : ℕ) (cost : Finset ℕ → ℝ) (temp : ℝ)
    (drop add : Finset ℕ) (u : ℝ) (s : Finset ℕ) : Finset ℕ :=
  let cand := duplicateFreeReplace T s drop add
  if cost cand ≤ cost s ∨ u < saAcceptProb temp (cost s) (cost cand) then cand else s

/-- One SA generation step updating population `pop` at generation `g`. -/
noncomputable def saGenerationStep {P : ℕ} (T : ℕ) (cost : Finset ℕ → ℝ) (g : ℕ)
    (drop add : Fin P → Finset ℕ) (u : Fin P → ℝ) (pop : Fin P → Finset ℕ) :
    Fin P → Finset ℕ := fun i ↦ saIndividualStep T cost (saTemp g) (drop i) (add i) (u i) (pop i)

/-- SA population sequence over generations `g = 0, 1, ...` starting from `pop₀`. -/
noncomputable def saPopulationSeq {P : ℕ} (T : ℕ) (cost : Finset ℕ → ℝ)
    (drop add : ℕ → Fin P → Finset ℕ) (u : ℕ → Fin P → ℝ) (pop₀ : Fin P → Finset ℕ) :
    ℕ → Fin P → Finset ℕ
  | 0 => pop₀
  | g + 1 =>
    saGenerationStep T cost g (drop g) (add g) (u g) (saPopulationSeq T cost drop add u pop₀ g)

/-- Simulated Annealing (SA) returning the best individual of the last generation `G`. -/
noncomputable def saRun {P : ℕ} [NeZero P] (T G : ℕ) (cost : Finset ℕ → ℝ)
    (drop add : ℕ → Fin P → Finset ℕ) (u : ℕ → Fin P → ℝ) (pop₀ : Fin P → Finset ℕ) :
    Finset ℕ :=
  let popLast := saPopulationSeq T cost drop add u pop₀ G
  listArgmin ((List.finRange P).map popLast)
    (fun h ↦ NeZero.ne P (List.finRange_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))) cost

/-- `saGenerationStep` preserves `IsAdmissibleSet T N` for every population member. -/
theorem isAdmissibleSet_saGenerationStep {P T N : ℕ} (cost : Finset ℕ → ℝ) (g : ℕ)
    (drop add : Fin P → Finset ℕ) (u : Fin P → ℝ) {pop : Fin P → Finset ℕ}
    (hpop : ∀ i : Fin P, IsAdmissibleSet T N (pop i)) (i : Fin P) :
    IsAdmissibleSet T N (saGenerationStep T cost g drop add u pop i) := by
  dsimp only [saGenerationStep, saIndividualStep]; split_ifs
  · exact isAdmissibleSet_duplicateFreeReplace (hpop i) (drop i) (add i)
  · exact hpop i

/-- Whenever the initial SA population is admissible, `saRun` returns an `IsAdmissibleSet T N`. -/
theorem isAdmissibleSet_saRun {P : ℕ} [NeZero P] {T N : ℕ} (G : ℕ) (cost : Finset ℕ → ℝ)
    (drop add : ℕ → Fin P → Finset ℕ) (u : ℕ → Fin P → ℝ) {pop₀ : Fin P → Finset ℕ}
    (hpop₀ : ∀ i : Fin P, IsAdmissibleSet T N (pop₀ i)) :
    IsAdmissibleSet T N (saRun T G cost drop add u pop₀) := by
  have hseq : ∀ g i, IsAdmissibleSet T N (saPopulationSeq T cost drop add u pop₀ g i) := by
    intro g; induction g with
    | zero => exact hpop₀
    | succ g ih => exact isAdmissibleSet_saGenerationStep cost g (drop g) (add g) (u g) ih
  rw [saRun]
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (listArgmin_mem _ cost)
  rw [← hi]; exact hseq G i

/-- `saRun` minimizes `cost` across all individuals of the last generation `G`. -/
theorem saRun_cost_le_lastGen {P : ℕ} [NeZero P] (T G : ℕ) (cost : Finset ℕ → ℝ)
    (drop add : ℕ → Fin P → Finset ℕ) (u : ℕ → Fin P → ℝ) (pop₀ : Fin P → Finset ℕ)
    (i : Fin P) :
    cost (saRun T G cost drop add u pop₀) ≤ cost (saPopulationSeq T cost drop add u pop₀ G i) :=
  listArgmin_le _ cost (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- GA crossover probability (`1`). -/
noncomputable def gaCrossoverProb : ℝ := 1
/-- GA per-measurement-time mutation probability (`0.003 = 3 / 1000`). -/
noncomputable def gaMutationProb : ℝ := 3 / 1000
/-- GA unitary sigma scaling coefficient (`1`). -/
noncomputable def gaSigmaCoeff : ℝ := 1

/-- Sigma-scaled selection distribution with variance guard (`1/P` if `var ≤ 0`). -/
noncomputable def gaSigmaScaling {P : ℕ} (fit : Fin P → ℝ) : Fin P → ℝ :=
  let mean := (P : ℝ)⁻¹ * ∑ i : Fin P, fit i
  let var := (P : ℝ)⁻¹ * ∑ i : Fin P, (fit i - mean) ^ 2
  if var ≤ 0 then fun _ ↦ (P : ℝ)⁻¹
  else normalizeWeights fun i ↦ max 0 (fit i - (mean - gaSigmaCoeff * Real.sqrt var))

/-- `gaSigmaScaling` always outputs a finite probability distribution on `Fin P`. -/
theorem isProbDist_gaSigmaScaling {P : ℕ} [NeZero P] (fit : Fin P → ℝ) :
    IsProbDist (gaSigmaScaling fit) := by
  rw [gaSigmaScaling]; split_ifs with hvar
  · exact ⟨fun _ ↦ by positivity, by simp [NeZero.ne P]⟩
  · have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
    have hsqrt_pos :
        0 < Real.sqrt ((P : ℝ)⁻¹ * ∑ i : Fin P, (fit i - (P : ℝ)⁻¹ * ∑ j : Fin P, fit j) ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_not_ge hvar)
    have hsum_dev : ∑ i : Fin P, (fit i - (P : ℝ)⁻¹ * ∑ j : Fin P, fit j) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hPne, one_mul, sub_self]
    have hex : ∃ i₀ : Fin P, 0 ≤ fit i₀ - (P : ℝ)⁻¹ * ∑ j : Fin P, fit j := by
      by_contra hneg; push Not at hneg
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin P ↦ fit i - (P : ℝ)⁻¹ * ∑ j : Fin P, fit j) (Finset.mem_univ (0 : Fin P))
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin P),
          (fit i - (P : ℝ)⁻¹ * ∑ j : Fin P, fit j) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ (hneg i).le
      have h0 : fit 0 - (P : ℝ)⁻¹ * ∑ j : Fin P, fit j < 0 := hneg 0
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    exact isProbDist_normalizeWeights (fun _ ↦ le_max_left _ _)
      ⟨i₀, lt_max_of_lt_right (by rw [gaSigmaCoeff]; linarith)⟩

/-- Cumulative probability up to index `j : Fin P`. -/
def susCumWeight {P : ℕ} (w : Fin P → ℝ) (j : Fin P) : ℝ :=
  ∑ l : Fin P, if l ≤ j then w l else 0

/-- Single Stochastic Universal Sampling (SUS) pointer lookup on `Fin P`. -/
noncomputable def susIndexAt {P : ℕ} [NeZero P] (w : Fin P → ℝ) (p : ℝ) : Fin P :=
  let hits := Finset.univ.filter fun j : Fin P ↦ p < susCumWeight w j
  if h : hits.Nonempty then hits.min' h else 0

/-- Stochastic Universal Sampling (SUS) selecting `P` parent indices with offset `u ∈ [0, 1)`. -/
noncomputable def susIndices {P : ℕ} [NeZero P] (w : Fin P → ℝ) (u : ℝ) (m : Fin P) : Fin P :=
  susIndexAt w ((u + (m.1 : ℝ)) / (P : ℝ))

/-- Every parent selected by `susIndices` from an `IsProbDist` with `u ∈ [0, 1)` has positive
weight. -/
theorem susIndices_pos_of_isProbDist {P : ℕ} [NeZero P] {w : Fin P → ℝ} (hw : IsProbDist w)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : Fin P) : 0 < w (susIndices w u m) := by
  set p := (u + (m.1 : ℝ)) / (P : ℝ)
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hp0 : 0 ≤ p := div_nonneg (add_nonneg hu0 (Nat.cast_nonneg _)) hPpos.le
  let last : Fin P := ⟨P - 1, Nat.sub_lt (NeZero.pos P) zero_lt_one⟩
  have hcum_last : susCumWeight w last = 1 := by
    rw [susCumWeight]
    have hle : ∀ l : Fin P, l ≤ last := fun l ↦ Nat.le_pred_of_lt l.2
    simp only [hle, ite_true, hw.sum_eq_one]
  have hp1 : p < 1 := (div_lt_one hPpos).mpr (by
    have hm_le : (m.1 : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast m.2
    linarith)
  let hits := Finset.univ.filter fun j : Fin P ↦ p < susCumWeight w j
  have hhits : hits.Nonempty := ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  rw [show susIndices w u m = hits.min' hhits by rw [susIndices, susIndexAt, dite_eq_left hhits]]
  set j₀ := hits.min' hhits
  have hj₀_gt : p < susCumWeight w j₀ := (Finset.mem_filter.mp (Finset.min'_mem hits hhits)).2
  have hprev : ∑ l : Fin P, (if l < j₀ then w l else 0) ≤ p := by
    rcases Nat.eq_zero_or_pos j₀.1 with h0 | hpos
    · have hj0 : j₀ = 0 := Fin.ext h0
      rw [hj0]; simpa using hp0
    · let j₁ : Fin P := ⟨j₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₀.2⟩
      have hj₁_not : j₁ ∉ hits :=
        fun hm ↦ (Finset.min'_le hits j₁ hm).not_gt (Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one))
      have hj₁_le : susCumWeight w j₁ ≤ p := by simpa [hits, Finset.mem_filter] using hj₁_not
      have hiff : ∀ l : Fin P, (l < j₀ ↔ l ≤ j₁) := fun l ↦ by
        simp only [Fin.lt_def, Fin.le_def, j₁]; exact Nat.lt_iff_le_pred hpos
      simpa [susCumWeight, hiff] using hj₁_le
  have hsplit : susCumWeight w j₀ = w j₀ + ∑ l : Fin P, (if l < j₀ then w l else 0) := by
    rw [susCumWeight]
    have hterm : ∀ l : Fin P, (if l ≤ j₀ then w l else 0) =
        (if l = j₀ then w l else 0) + (if l < j₀ then w l else 0) := fun l ↦ by
      rcases lt_trichotomy l j₀ with hlt | rfl | hgt
      · simp [hlt.le, hlt.ne, hlt]
      · simp
      · simp [not_le_of_gt hgt, hgt.ne', not_lt_of_gt hgt]
    simp_rw [hterm, Finset.sum_add_distrib]; simp
  linarith

/-- On a uniform distribution `fun _ ↦ (P : ℝ)⁻¹` with `u = 0`, `susIndices` equals `id`. -/
theorem susIndices_uniform_zero {P : ℕ} [NeZero P] :
    susIndices (fun _ : Fin P ↦ (P : ℝ)⁻¹) 0 = id := by
  ext m
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hcum : ∀ j : Fin P, susCumWeight (fun _ : Fin P ↦ (P : ℝ)⁻¹) j =
      ((j.1 : ℝ) + 1) / (P : ℝ) := by
    intro j; rw [susCumWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hbij : (Finset.univ.filter fun l : Fin P ↦ l ≤ j) =
        (Finset.range (j.1 + 1)).attach.map
          ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) j.2⟩,
            fun x y hxy ↦ Subtype.ext (by simpa using congrArg Fin.val hxy)⟩ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.le_def]
      exact ⟨fun hl ↦ ⟨l.1, Nat.lt_succ_of_le hl, rfl⟩,
        fun ⟨k, hk, hkl⟩ ↦ hkl ▸ Nat.lt_succ_iff.mp hk⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv]
  let hits := Finset.univ.filter fun j : Fin P ↦
    ((0 + (m.1 : ℝ)) / (P : ℝ)) < susCumWeight (fun _ : Fin P ↦ (P : ℝ)⁻¹) j
  have hm_mem : m ∈ hits := by
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, hcum]
    exact div_lt_div_of_pos_right (by linarith) hPpos
  have hmin : hits.min' ⟨m, hm_mem⟩ = m := by
    refine le_antisymm (Finset.min'_le _ _ hm_mem) (Finset.le_min' _ _ _ fun j hj ↦ ?_)
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, hcum] at hj
    have hreal : (m.1 : ℝ) < (j.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hPpos).mp (by simpa using hj)
    have hnat : m.1 < j.1 + 1 := by exact_mod_cast hreal
    exact Nat.lt_succ_iff.mp hnat
  rw [susIndices, susIndexAt, dite_eq_left ⟨m, hm_mem⟩]; exact congrArg Fin.val hmin

/-- Count-preserving crossover: swaps `a ⊆ s₁ \ s₂` and `b ⊆ s₂ \ s₁` of equal cardinality. -/
def countPreservingCrossover (s₁ s₂ a b : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if a ⊆ s₁ \ s₂ ∧ b ⊆ s₂ \ s₁ ∧ a.card = b.card then ((s₁ \ a) ∪ b, (s₂ \ b) ∪ a) else (s₁, s₂)

/-- Definitional unfolding of `countPreservingCrossover`. -/
lemma countPreservingCrossover_def (s₁ s₂ a b : Finset ℕ) : countPreservingCrossover s₁ s₂ a b =
    if a ⊆ s₁ \ s₂ ∧ b ⊆ s₂ \ s₁ ∧ a.card = b.card then ((s₁ \ a) ∪ b, (s₂ \ b) ∪ a)
    else (s₁, s₂) := rfl

/-- Evaluation of `countPreservingCrossover` on valid disjoint swap subsets `a, b`. -/
@[simp, grind =] theorem countPreservingCrossover_of_valid {s₁ s₂ a b : Finset ℕ}
    (ha : a ⊆ s₁ \ s₂) (hb : b ⊆ s₂ \ s₁) (hcard : a.card = b.card) :
    countPreservingCrossover s₁ s₂ a b = ((s₁ \ a) ∪ b, (s₂ \ b) ∪ a) :=
  ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, hb, hcard⟩)

/-- Count-preserving crossover preserves `IsAdmissibleSet T N` for both offspring. -/
theorem isAdmissibleSet_countPreservingCrossover {T N : ℕ} {s₁ s₂ : Finset ℕ}
    (hs₁ : IsAdmissibleSet T N s₁) (hs₂ : IsAdmissibleSet T N s₂) (a b : Finset ℕ) :
    IsAdmissibleSet T N (countPreservingCrossover s₁ s₂ a b).1 ∧
      IsAdmissibleSet T N (countPreservingCrossover s₁ s₂ a b).2 := by
  rw [countPreservingCrossover_def]; split_ifs with h
  · rcases h with ⟨ha, hb, hcard⟩
    have ha_s₁ : a ⊆ s₁ := ha.trans Finset.sdiff_subset
    have hb_s₂ : b ⊆ s₂ := hb.trans Finset.sdiff_subset
    exact ⟨isAdmissibleSet_sdiff_union hs₁ ha_s₁ (hb_s₂.trans hs₂.1)
        (Finset.disjoint_right.mpr fun _ hx hxs₁ ↦ (Finset.mem_sdiff.mp (hb hx)).2 hxs₁)
        hcard.symm,
      isAdmissibleSet_sdiff_union hs₂ hb_s₂ (ha_s₁.trans hs₁.1)
        (Finset.disjoint_right.mpr fun _ hx hxs₂ ↦ (Finset.mem_sdiff.mp (ha hx)).2 hxs₂) hcard⟩
  · exact ⟨hs₁, hs₂⟩

/-- Pairwise count-preserving crossover applied across adjacent pairs of `sel`. -/
noncomputable def gaCrossoverPop {P : ℕ} (uCross : ℕ → ℝ) (crossA crossB : ℕ → Finset ℕ)
    (sel : Fin P → Finset ℕ) (i : Fin P) : Finset ℕ :=
  if _ : i.1 % 2 = 0 then
    if hPair : i.1 + 1 < P then
      (if uCross (i.1 / 2) ≤ gaCrossoverProb then
        countPreservingCrossover (sel i) (sel ⟨i.1 + 1, hPair⟩)
          (crossA (i.1 / 2)) (crossB (i.1 / 2))
      else (sel i, sel ⟨i.1 + 1, hPair⟩)).1
    else sel i
  else
    (if uCross (i.1 / 2) ≤ gaCrossoverProb then
      countPreservingCrossover (sel ⟨i.1 - 1, by omega⟩) (sel i)
        (crossA (i.1 / 2)) (crossB (i.1 / 2))
    else (sel ⟨i.1 - 1, by omega⟩, sel i)).2

/-- One GA generation step: sigma-scaled SUS selection, crossover, and duplicate-free mutation. -/
noncomputable def gaGenerationStep {P : ℕ} [NeZero P] (T : ℕ) (cost : Finset ℕ → ℝ)
    (uSus : ℝ) (uCross : ℕ → ℝ) (crossA crossB : ℕ → Finset ℕ)
    (mutDrop mutAdd : Fin P → Finset ℕ) (pop : Fin P → Finset ℕ) : Fin P → Finset ℕ :=
  let w := gaSigmaScaling (fun i ↦ -cost (pop i))
  let sel : Fin P → Finset ℕ := fun i ↦ pop (susIndices w uSus i)
  let crossed := gaCrossoverPop uCross crossA crossB sel
  fun i ↦ duplicateFreeReplace T (crossed i) (mutDrop i) (mutAdd i)

/-- GA population sequence over generations `g = 0, 1, ...` starting from `pop₀`. -/
noncomputable def gaPopulationSeq {P : ℕ} [NeZero P] (T : ℕ) (cost : Finset ℕ → ℝ)
    (uSus : ℕ → ℝ) (uCross : ℕ → ℕ → ℝ) (crossA crossB : ℕ → ℕ → Finset ℕ)
    (mutDrop mutAdd : ℕ → Fin P → Finset ℕ) (pop₀ : Fin P → Finset ℕ) :
    ℕ → Fin P → Finset ℕ
  | 0 => pop₀
  | g + 1 =>
    gaGenerationStep T cost (uSus g) (uCross g) (crossA g) (crossB g) (mutDrop g) (mutAdd g)
      (gaPopulationSeq T cost uSus uCross crossA crossB mutDrop mutAdd pop₀ g)

/-- Genetic Algorithm (GA) returning the best individual of the last generation `G`. -/
noncomputable def gaRun {P : ℕ} [NeZero P] (T G : ℕ) (cost : Finset ℕ → ℝ)
    (uSus : ℕ → ℝ) (uCross : ℕ → ℕ → ℝ) (crossA crossB : ℕ → ℕ → Finset ℕ)
    (mutDrop mutAdd : ℕ → Fin P → Finset ℕ) (pop₀ : Fin P → Finset ℕ) : Finset ℕ :=
  let popLast := gaPopulationSeq T cost uSus uCross crossA crossB mutDrop mutAdd pop₀ G
  listArgmin ((List.finRange P).map popLast)
    (fun h ↦ NeZero.ne P (List.finRange_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))) cost

/-- `gaGenerationStep` preserves `IsAdmissibleSet T N` for every population member. -/
theorem isAdmissibleSet_gaGenerationStep {P : ℕ} [NeZero P] {T N : ℕ} (cost : Finset ℕ → ℝ)
    (uSus : ℝ) (uCross : ℕ → ℝ) (crossA crossB : ℕ → Finset ℕ)
    (mutDrop mutAdd : Fin P → Finset ℕ) {pop : Fin P → Finset ℕ}
    (hpop : ∀ i : Fin P, IsAdmissibleSet T N (pop i)) (i : Fin P) :
    IsAdmissibleSet T N
      (gaGenerationStep T cost uSus uCross crossA crossB mutDrop mutAdd pop i) := by
  dsimp only [gaGenerationStep]
  refine isAdmissibleSet_duplicateFreeReplace ?_ (mutDrop i) (mutAdd i)
  have hsel : ∀ j : Fin P, IsAdmissibleSet T N
      (pop (susIndices (gaSigmaScaling fun k ↦ -cost (pop k)) uSus j)) := fun j ↦ hpop _
  dsimp only [gaCrossoverPop]; split_ifs
  · exact (isAdmissibleSet_countPreservingCrossover (hsel _) (hsel _) _ _).1
  · exact hsel _
  · exact hsel _
  · exact (isAdmissibleSet_countPreservingCrossover (hsel _) (hsel _) _ _).2
  · exact hsel _

/-- Whenever the initial GA population is admissible, `gaRun` returns an `IsAdmissibleSet T N`. -/
theorem isAdmissibleSet_gaRun {P : ℕ} [NeZero P] {T N : ℕ} (G : ℕ) (cost : Finset ℕ → ℝ)
    (uSus : ℕ → ℝ) (uCross : ℕ → ℕ → ℝ) (crossA crossB : ℕ → ℕ → Finset ℕ)
    (mutDrop mutAdd : ℕ → Fin P → Finset ℕ) {pop₀ : Fin P → Finset ℕ}
    (hpop₀ : ∀ i : Fin P, IsAdmissibleSet T N (pop₀ i)) :
    IsAdmissibleSet T N (gaRun T G cost uSus uCross crossA crossB mutDrop mutAdd pop₀) := by
  have hseq : ∀ g i, IsAdmissibleSet T N
      (gaPopulationSeq T cost uSus uCross crossA crossB mutDrop mutAdd pop₀ g i) := by
    intro g; induction g with
    | zero => exact hpop₀
    | succ g ih => exact isAdmissibleSet_gaGenerationStep cost _ _ _ _ _ _ ih
  rw [gaRun]
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (listArgmin_mem _ cost)
  rw [← hi]; exact hseq G i

/-- `gaRun` minimizes `cost` across all individuals of the last generation `G`. -/
theorem gaRun_cost_le_lastGen {P : ℕ} [NeZero P] (T G : ℕ) (cost : Finset ℕ → ℝ)
    (uSus : ℕ → ℝ) (uCross : ℕ → ℕ → ℝ) (crossA crossB : ℕ → ℕ → Finset ℕ)
    (mutDrop mutAdd : ℕ → Fin P → Finset ℕ) (pop₀ : Fin P → Finset ℕ) (i : Fin P) :
    cost (gaRun T G cost uSus uCross crossA crossB mutDrop mutAdd pop₀) ≤
      cost (gaPopulationSeq T cost uSus uCross crossA crossB mutDrop mutAdd pop₀ G i) :=
  listArgmin_le _ cost (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

end OptimizationAlgorithms

/-! ### Concrete `T = 5, N = 2` optimization witnesses -/

section Witnesses

/-- Per-time-step penalty score for the `T = 5, N = 2` concrete witness objective. -/
def witnessScoreNat (t : ℕ) : ℕ :=
  if t = 2 then 0 else if t = 1 then 10 else if t = 3 then 20
  else if t = 4 then 30 else if t = 5 then 50 else 60

/-- Additive schedule cost over `{0, ..., 5}` with unique minimizer `{1, 2}` of cost `10`. -/
noncomputable def witnessCost (s : Finset ℕ) : ℝ := ((∑ t ∈ s, witnessScoreNat t : ℕ) : ℝ)

private lemma witnessCost_insert {s : Finset ℕ} {t : ℕ} (ht : t ∉ s) :
    witnessCost (insert t s) = witnessCost s + (witnessScoreNat t : ℝ) := by
  simp [witnessCost, Finset.sum_insert ht, add_comm]

private lemma witnessCost_erase {s : Finset ℕ} {t : ℕ} (ht : t ∈ s) :
    witnessCost (s.erase t) = witnessCost s - (witnessScoreNat t : ℝ) := by
  have hnat : witnessScoreNat t + ∑ x ∈ s.erase t, witnessScoreNat x =
      ∑ x ∈ s, witnessScoreNat x := Finset.add_sum_erase s witnessScoreNat ht
  have hcast : (witnessScoreNat t : ℝ) + ((∑ x ∈ s.erase t, witnessScoreNat x : ℕ) : ℝ) =
      ((∑ x ∈ s, witnessScoreNat x : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [witnessCost, witnessCost]; linarith

private lemma greedyForwardStep_witness_eq {s : Finset ℕ} (hlt : s.card < 6) {tStar : ℕ}
    (htStar : tStar ∈ Finset.range 6 \ s)
    (hmin : ∀ y ∈ Finset.range 6 \ s, y ≠ tStar → witnessScoreNat tStar < witnessScoreNat y) :
    greedyForwardStep 5 witnessCost s = insert tStar s := by
  have hc := sort_ne_nil_of_nonempty (greedyForward_sdiff_nonempty hlt)
  rw [greedyForwardStep_def, dite_eq_right hc]; congr 1
  refine listArgmin_eq_of_lt hc _ ((Finset.mem_sort _).mpr htStar) fun y hy hne ↦ ?_
  have hy' : y ∈ Finset.range 6 \ s := (Finset.mem_sort _).mp hy
  rw [witnessCost_insert (Finset.mem_sdiff.mp htStar).2,
    witnessCost_insert (Finset.mem_sdiff.mp hy').2]
  linarith [Nat.cast_lt (α := ℝ).mpr (hmin y hy' hne)]

private lemma greedyBackwardStep_witness_eq {s : Finset ℕ} (hne : s.Nonempty) {tStar : ℕ}
    (htStar : tStar ∈ s)
    (hmax : ∀ y ∈ s, y ≠ tStar → witnessScoreNat y < witnessScoreNat tStar) :
    greedyBackwardStep witnessCost s = s.erase tStar := by
  have hc := sort_ne_nil_of_nonempty hne; rw [greedyBackwardStep_def, dite_eq_right hc]; congr 1
  refine listArgmin_eq_of_lt hc _ ((Finset.mem_sort _).mpr htStar) fun y hy hne' ↦ ?_
  have hy' : y ∈ s := (Finset.mem_sort _).mp hy
  rw [witnessCost_erase htStar, witnessCost_erase hy']
  exact sub_lt_sub_left (Nat.cast_lt (α := ℝ).mpr (hmax y hy' hne')) _

private lemma susIndices_eq_of {P : ℕ} [NeZero P] {w : Fin P → ℝ} {u : ℝ} {m j : Fin P}
    (hgt : (u + (m.1 : ℝ)) / (P : ℝ) < susCumWeight w j)
    (hle : ∀ k < j, ¬ (u + (m.1 : ℝ)) / (P : ℝ) < susCumWeight w k) :
    susIndices w u m = j := by
  rw [susIndices, susIndexAt]
  set hits := Finset.univ.filter fun k : Fin P ↦ (u + (m.1 : ℝ)) / (P : ℝ) < susCumWeight w k
  have hj : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
  rw [dite_eq_left ⟨j, hj⟩]
  refine le_antisymm (Finset.min'_le _ _ hj) (Finset.le_min' _ _ _ fun k hk ↦ ?_)
  by_contra! hkj; exact hle k hkj (Finset.mem_filter.mp hk).2

/-- Exhaustive search count witness for `T = 5, N = 2`: `Nat.choose 6 2 = 15 = 6! / (4! 2!)`. -/
theorem witness_exhaustiveSearchCount :
    (continuationsList 5 2 []).length = 15 ∧
      (Nat.factorial 6 : ℝ) / ((Nat.factorial 4 : ℝ) * (Nat.factorial 2 : ℝ)) = 15 := by
  have h1 : (continuationsList 5 2 []).length = 15 := by
    rw [exhaustiveSearchCount_eq_choose]; decide
  have h2 := exhaustiveSearchCount_factorial (T := 5) (N := 2) (by decide)
  rw [h1] at h2; exact ⟨h1, by rw [← h2]; norm_num⟩

/-- Greedy Forward witness for `T = 5, N = 2`: returns `{1, 2}` and is admissible. -/
theorem witness_greedyForwardSearch :
    greedyForwardSearch 5 2 witnessCost = {1, 2} ∧
      IsAdmissibleSet 5 2 (greedyForwardSearch 5 2 witnessCost) := by
  have h1 : greedyForwardSearch 5 1 witnessCost = {2} := by
    rw [greedyForwardSearch_succ, greedyForwardSearch_zero,
      greedyForwardStep_witness_eq (tStar := 2) (by decide) (by decide) (by decide)]; decide
  have h2 : greedyForwardSearch 5 2 witnessCost = {1, 2} := by
    rw [greedyForwardSearch_succ, h1,
      greedyForwardStep_witness_eq (tStar := 1) (by decide) (by decide) (by decide)]
  exact ⟨h2, isAdmissibleSet_greedyForwardSearch (T := 5) (N := 2) (by decide) witnessCost⟩

/-- Greedy Backward witness for `T = 5, N = 2`: removes `0, 5, 4, 3`, leaving `{1, 2}`. -/
theorem witness_greedyBackwardSearch :
    greedyBackwardSearch 5 2 witnessCost = {1, 2} ∧
      IsAdmissibleSet 5 2 (greedyBackwardSearch 5 2 witnessCost) := by
  have h1 : greedyBackwardStep witnessCost (Finset.range 6) = {1, 2, 3, 4, 5} := by
    rw [greedyBackwardStep_witness_eq (tStar := 0) (by decide) (by decide) (by decide)]; decide
  have h2 : greedyBackwardStep witnessCost {1, 2, 3, 4, 5} = {1, 2, 3, 4} := by
    rw [greedyBackwardStep_witness_eq (tStar := 5) (by decide) (by decide) (by decide)]; decide
  have h3 : greedyBackwardStep witnessCost {1, 2, 3, 4} = {1, 2, 3} := by
    rw [greedyBackwardStep_witness_eq (tStar := 4) (by decide) (by decide) (by decide)]; decide
  have h4 : greedyBackwardStep witnessCost {1, 2, 3} = {1, 2} := by
    rw [greedyBackwardStep_witness_eq (tStar := 3) (by decide) (by decide) (by decide)]; decide
  have hgb : greedyBackwardSearch 5 2 witnessCost = {1, 2} := by
    rw [greedyBackwardSearch_def]; change (greedyBackwardStep witnessCost)^[4] (Finset.range 6) = _
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4]
  exact ⟨hgb, isAdmissibleSet_greedyBackwardSearch (T := 5) (N := 2) (by decide) witnessCost⟩

/-- Simulated Annealing witness for `T = 5, N = 2` (`P = 2`, 1 generation). -/
theorem witness_saRun :
    let pop₀ : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {0, 5} else {3, 4}
    let drop : ℕ → Fin 2 → Finset ℕ := fun _ i ↦ if i = 0 then {0, 5} else ∅
    let add : ℕ → Fin 2 → Finset ℕ := fun _ i ↦ if i = 0 then {1, 2} else ∅
    let u : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
    saRun 5 1 witnessCost drop add u pop₀ = {1, 2} ∧
      IsAdmissibleSet 5 2 (saRun 5 1 witnessCost drop add u pop₀) := by
  intro pop₀ drop add u
  have hpop₀ : ∀ i : Fin 2, IsAdmissibleSet 5 2 (pop₀ i) := by
    intro i; fin_cases i
    · refine ⟨by decide, by decide⟩
    · refine ⟨by decide, by decide⟩
  have hrep0 : duplicateFreeReplace 5 (pop₀ 0) (drop 0 0) (add 0 0) = {1, 2} := by
    dsimp only [pop₀, drop, add]; simp only [↓reduceIte]
    rw [duplicateFreeReplace_of_valid (by decide) (by decide) (by decide)]; decide
  have hrep1 : duplicateFreeReplace 5 (pop₀ 1) (drop 0 1) (add 0 1) = {3, 4} := by
    dsimp only [pop₀, drop, add]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [duplicateFreeReplace_of_valid (by decide) (by decide) (by decide)]; decide
  have hc12 : witnessCost {1, 2} = 10 := by simp [witnessCost, witnessScoreNat]
  have hc05 : witnessCost (pop₀ 0) = 110 := by simp [pop₀, witnessCost, witnessScoreNat]
  have hc34 : witnessCost {3, 4} = 50 := by simp [witnessCost, witnessScoreNat]
  have hlast0 : saPopulationSeq 5 witnessCost drop add u pop₀ 1 0 = {1, 2} := by
    change saIndividualStep 5 witnessCost (saTemp 0) (drop 0 0) (add 0 0) (u 0 0) (pop₀ 0) = _
    dsimp only [saIndividualStep]; rw [hrep0]
    exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inl (by rw [hc12, hc05]; norm_num)))
  have hlast1 : saPopulationSeq 5 witnessCost drop add u pop₀ 1 1 = {3, 4} := by
    change saIndividualStep 5 witnessCost (saTemp 0) (drop 0 1) (add 0 1) (u 0 1) (pop₀ 1) = _
    dsimp only [saIndividualStep]; rw [hrep1]; simp [pop₀]
  have hres : saRun 5 1 witnessCost drop add u pop₀ = {1, 2} := by
    rw [saRun]
    refine listArgmin_eq_of_lt _ _
      (List.mem_map.mpr ⟨0, List.mem_finRange 0, hlast0⟩) fun s hs hne ↦ ?_
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hs; fin_cases i <;> dsimp at hi
    · exact absurd (hi.symm.trans hlast0) hne
    · rw [← hi, hlast1, hc12, hc34]; norm_num
  exact ⟨hres, isAdmissibleSet_saRun 1 witnessCost drop add u hpop₀⟩

/-- Genetic Algorithm witness for `T = 5, N = 2` (`P = 4`, 1 generation): sigma scaling, SUS,
and count-preserving crossover combine `{2, 5}` and `{1, 3}` to produce `{1, 2}`. -/
theorem witness_gaRun :
    let pop₀ : Fin 4 → Finset ℕ := fun i ↦
      if i = 0 then {0, 5} else if i = 1 then {3, 4} else if i = 2 then {2, 5} else {1, 3}
    let uSus : ℕ → ℝ := fun _ ↦ 0
    let uCross : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    let crossA : ℕ → ℕ → Finset ℕ := fun _ k ↦ if k = 1 then {5} else ∅
    let crossB : ℕ → ℕ → Finset ℕ := fun _ k ↦ if k = 1 then {1} else ∅
    let mutDrop : ℕ → Fin 4 → Finset ℕ := fun _ _ ↦ ∅
    let mutAdd : ℕ → Fin 4 → Finset ℕ := fun _ _ ↦ ∅
    gaRun 5 1 witnessCost uSus uCross crossA crossB mutDrop mutAdd pop₀ = {1, 2} ∧
      IsAdmissibleSet 5 2
        (gaRun 5 1 witnessCost uSus uCross crossA crossB mutDrop mutAdd pop₀) := by
  intro pop₀ uSus uCross crossA crossB mutDrop mutAdd
  have hpop₀ : ∀ i : Fin 4, IsAdmissibleSet 5 2 (pop₀ i) := by
    intro i; fin_cases i
    · refine ⟨by decide, by decide⟩
    · refine ⟨by decide, by decide⟩
    · refine ⟨by decide, by decide⟩
    · refine ⟨by decide, by decide⟩
  have hc0 : witnessCost (pop₀ 0) = 110 := by simp [pop₀, witnessCost, witnessScoreNat]
  have hc1 : witnessCost (pop₀ 1) = 50 := by simp [pop₀, witnessCost, witnessScoreNat]
  have hc2 : witnessCost (pop₀ 2) = 50 := by simp [pop₀, witnessCost, witnessScoreNat]
  have hc3 : witnessCost (pop₀ 3) = 30 := by simp [pop₀, witnessCost, witnessScoreNat]
  have hsqrt : Real.sqrt 900 = 30 := by
    rw [show (900 : ℝ) = (30 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw_eq : gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i)) = fun i : Fin 4 ↦
      if i = 0 then 0 else if i = 1 then 2 / 7 else if i = 2 then 2 / 7 else 3 / 7 := by
    have hmean : ((4 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 4, -witnessCost (pop₀ i) = -60 := by
      rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]; norm_num
    have hvar : ((4 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 4, (-witnessCost (pop₀ i) - -60) ^ 2 = 900 := by
      rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]; norm_num
    rw [gaSigmaScaling]
    rw [hmean, hvar, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), hsqrt, gaSigmaCoeff]
    ext i; rw [normalizeWeights_apply, Fin.sum_univ_four, hc0, hc1, hc2, hc3]
    fin_cases i <;> norm_num [hc0, hc1, hc2, hc3]
  have hcum0 : susCumWeight (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 0 = 0 := by
    rw [susCumWeight, hw_eq, Fin.sum_univ_four]; norm_num
  have hcum1 : susCumWeight (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 1 = 2 / 7 := by
    rw [susCumWeight, hw_eq, Fin.sum_univ_four]; norm_num
  have hcum2 : susCumWeight (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 2 = 4 / 7 := by
    rw [susCumWeight, hw_eq, Fin.sum_univ_four]; norm_num
  have hcum3 : susCumWeight (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 3 = 1 := by
    rw [susCumWeight, hw_eq, Fin.sum_univ_four]; norm_num
  have hsus0 : susIndices (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 0 0 = 1 :=
    susIndices_eq_of (by norm_num [hcum1]) fun k hk ↦ by
      fin_cases k <;> simp at hk ; norm_num [hcum0]
  have hsus1 : susIndices (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 0 1 = 1 :=
    susIndices_eq_of (by norm_num [hcum1]) fun k hk ↦ by
      fin_cases k <;> simp at hk ; norm_num [hcum0]
  have hsus2 : susIndices (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 0 2 = 2 :=
    susIndices_eq_of (by norm_num [hcum2]) fun k hk ↦ by
      fin_cases k <;> simp at hk <;> norm_num [hcum0, hcum1]
  have hsus3 : susIndices (gaSigmaScaling (fun i : Fin 4 ↦ -witnessCost (pop₀ i))) 0 3 = 3 :=
    susIndices_eq_of (by norm_num [hcum3]) fun k hk ↦ by
      fin_cases k <;> simp at hk <;> norm_num [hcum0, hcum1, hcum2]
  have hsel : (fun i : Fin 4 ↦
      pop₀ (susIndices (gaSigmaScaling fun i ↦ -witnessCost (pop₀ i)) (uSus 0) i)) =
      fun i : Fin 4 ↦ if i = 0 then {3, 4} else if i = 1 then {3, 4}
        else if i = 2 then {2, 5} else {1, 3} := by
    ext i x; fin_cases i <;> simp [uSus, hsus0, hsus1, hsus2, hsus3, pop₀]
  have hlast : ∀ i : Fin 4,
      gaPopulationSeq 5 witnessCost uSus uCross crossA crossB mutDrop mutAdd pop₀ 1 i =
        if i = 0 then {3, 4} else if i = 1 then {3, 4}
          else if i = 2 then {1, 2} else {3, 5} := by
    intro i; dsimp only [gaPopulationSeq, gaGenerationStep]; rw [hsel]
    fin_cases i
    · simp only [gaCrossoverPop, uCross, gaCrossoverProb, crossA, crossB, mutDrop, mutAdd,
        Fin.isValue, Nat.zero_mod, Nat.zero_div, ↓reduceDIte, ↓reduceIte, zero_le_one]
      rw [dite_eq_left (by decide : 0 + 1 < 4),
        countPreservingCrossover_of_valid (by decide) (by decide) (by decide),
        duplicateFreeReplace_of_valid (by decide) (by decide) (by decide)]; decide
    · simp only [gaCrossoverPop, uCross, gaCrossoverProb, crossA, crossB, mutDrop, mutAdd,
        Fin.isValue, Nat.one_mod, Nat.add_one_sub_one, ↓reduceIte, zero_le_one]
      have hdiv : (1 : ℕ) / 2 = 0 := rfl
      simp only [hdiv, zero_ne_one, ↓reduceIte]
      rw [countPreservingCrossover_of_valid (by decide) (by decide) (by decide),
        duplicateFreeReplace_of_valid (by decide) (by decide) (by decide)]; decide
    · simp only [gaCrossoverPop, uCross, gaCrossoverProb, crossA, crossB, mutDrop, mutAdd,
        Fin.isValue, Nat.mod_self, ↓reduceDIte, ↓reduceIte, zero_le_one]
      rw [dite_eq_left (by decide : 2 + 1 < 4),
        countPreservingCrossover_of_valid (by decide) (by decide) (by decide),
        duplicateFreeReplace_of_valid (by decide) (by decide) (by decide)]; decide
    · simp only [gaCrossoverPop, uCross, gaCrossoverProb, crossA, crossB, mutDrop, mutAdd,
        Fin.isValue, ↓reduceIte, zero_le_one]
      have hmod : (3 : ℕ) % 2 ≠ 0 := by decide
      rw [dite_eq_right hmod,
        countPreservingCrossover_of_valid (by decide) (by decide) (by decide),
        duplicateFreeReplace_of_valid (by decide) (by decide) (by decide)]; decide
  have hc12 : witnessCost {1, 2} = 10 := by simp [witnessCost, witnessScoreNat]
  have hc34 : witnessCost {3, 4} = 50 := by simp [witnessCost, witnessScoreNat]
  have hc35 : witnessCost {3, 5} = 70 := by simp [witnessCost, witnessScoreNat]
  have hres : gaRun 5 1 witnessCost uSus uCross crossA crossB mutDrop mutAdd pop₀ = {1, 2} := by
    rw [gaRun]
    refine listArgmin_eq_of_lt _ _
      (List.mem_map.mpr ⟨2, List.mem_finRange 2, by simp [hlast]⟩) fun s hs hne ↦ ?_
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hs; fin_cases i <;> dsimp at hi
    · rw [← hi, hlast 0]; simp [hc12, hc34]; norm_num
    · rw [← hi, hlast 1]; simp [hc12, hc34]; norm_num
    · exact absurd (hi.symm.trans (by simp [hlast])) hne
    · rw [← hi, hlast 3]; simp [hc12, hc35]; norm_num
  exact ⟨hres, isAdmissibleSet_gaRun 1 witnessCost uSus uCross crossA crossB mutDrop mutAdd hpop₀⟩

end Witnesses

end Papers.arxiv_2204_06265
