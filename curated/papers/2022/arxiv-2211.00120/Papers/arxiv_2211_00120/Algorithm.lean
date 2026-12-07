module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Wald, "GPU-friendly, Parallel, and
   (Almost-)In-Place Construction of Left-Balanced k-d Trees", arXiv:2211.00120,
   https://arxiv.org/abs/2211.00120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00120.SortOrder
import Mathlib.Tactic.Linarith

/-!
# Parallel In-Place k-d Tree Construction Algorithm and Correctness

This module formalizes Section 3.2 and the Section 7.1 optimizations of Ingo Wald,
*"GPU-friendly, Parallel, and (Almost-)In-Place Construction of Left-Balanced k-d Trees"*
(`arXiv:2211.00120`, Revision 3 / v4):

- The parallel tag-update kernel `updateTagAt` / `updateTags` (Section 3.2, `main.tex:396-410`),
  single iteration `parallelKDTreeStep`, full `L`-iteration builder `parallelKDTreeBuild`
  (`main.tex:417-425`), and Section 5 / 7.1 optimized variants (`parallelKDTreeBuildOpt`
  omitting the redundant final tag-update pass, and `parallelKDTreeBuildSkipPrefix` skipping
  the settled prefix).
- **Main Correctness Theorems** (`parallelKDTreeBuild_correct`,
  `parallelKDTreeBuildWithDim_correct`, `parallelKDTreeBuild_generic_correct`,
  `parallelKDTreeBuildOpt_eq`, `parallelKDTreeBuildSkipPrefix_correct`).
- **Formalization Note Counterexample** (`skipFl_sort_counterexample`): disproves omitting
  step `l`'s sort on `[0, F(l))` (as stated verbatim in `main.tex:859-861`) and establishes
  the sharp repair skipping `[0, F(l - 1))` during sorting and `[0, F(l))` during tag updating.
-/

public section

namespace Papers.arxiv_2211_00120

/-! ### Tag Update Kernel and Parallel Build Algorithm (Section 3.2, `main.tex:367-433`) -/

/-- Per-element parallel tag update rule (Section 3.2, `main.tex:396-410`):
leaves indices `< F(l)` fixed, and otherwise compares `arrayIdx` against
`pivotPos = sb(currentTag, l) + ss(lChild currentTag)` to assign `lChild`, `rChild`,
or keep `currentTag`. -/
@[expose]
def updateTagAt (N l arrayIdx currentTag : ℕ) : ℕ :=
  if arrayIdx < fullTreeSize l then
    currentTag
  else
    let pivotPos := sbFormula N currentTag l + ssFormula N (lChild currentTag)
    if arrayIdx < pivotPos then lChild currentTag
    else if pivotPos < arrayIdx then rChild currentTag
    else currentTag

/-- `updateTagAt` leaves indices in the settled prefix `[0, F(l))` unchanged. -/
theorem updateTagAt_of_lt {N l arrayIdx currentTag : ℕ} (h : arrayIdx < fullTreeSize l) :
    updateTagAt N l arrayIdx currentTag = currentTag := by
  simp only [updateTagAt, h, ↓reduceIte]

/-- `updateTagAt` sends entries strictly left of the pivot to `lChild currentTag`. -/
theorem updateTagAt_of_lt_pivot {N l arrayIdx currentTag : ℕ}
    (hF : fullTreeSize l ≤ arrayIdx)
    (hlt : arrayIdx < sbFormula N currentTag l + ssFormula N (lChild currentTag)) :
    updateTagAt N l arrayIdx currentTag = lChild currentTag := by
  simp only [updateTagAt, show ¬ arrayIdx < fullTreeSize l by omega, ↓reduceIte, hlt]

/-- `updateTagAt` sends entries strictly right of the pivot to `rChild currentTag`. -/
theorem updateTagAt_of_gt_pivot {N l arrayIdx currentTag : ℕ}
    (hF : fullTreeSize l ≤ arrayIdx)
    (hgt : sbFormula N currentTag l + ssFormula N (lChild currentTag) < arrayIdx) :
    updateTagAt N l arrayIdx currentTag = rChild currentTag := by
  simp only [updateTagAt, show ¬ arrayIdx < fullTreeSize l by omega,
    show ¬ arrayIdx < sbFormula N currentTag l + ssFormula N (lChild currentTag) by omega,
    ↓reduceIte, hgt]

/-- `updateTagAt` keeps the pivot entry at `currentTag`. -/
theorem updateTagAt_of_eq_pivot {N l arrayIdx currentTag : ℕ}
    (hF : fullTreeSize l ≤ arrayIdx)
    (heq : arrayIdx = sbFormula N currentTag l + ssFormula N (lChild currentTag)) :
    updateTagAt N l arrayIdx currentTag = currentTag := by
  simp only [updateTagAt, show ¬ arrayIdx < fullTreeSize l by omega,
    show ¬ arrayIdx < sbFormula N currentTag l + ssFormula N (lChild currentTag) by omega,
    show ¬ sbFormula N currentTag l + ssFormula N (lChild currentTag) < arrayIdx by omega,
    ↓reduceIte]

/-- Parallel tag update kernel applied to every `(tag, point)` entry in the array
(Section 3.2, `main.tex:396-410`). -/
@[expose]
def updateTags {β : Type*} (l : ℕ) (pairs : List (ℕ × β)) : List (ℕ × β) :=
  pairs.mapIdx (fun i p ↦ (updateTagAt pairs.length l i p.1, p.2))

/-- `updateTags` preserves list length. -/
@[simp]
theorem length_updateTags {β : Type*} (l : ℕ) (pairs : List (ℕ × β)) :
    (updateTags l pairs).length = pairs.length := by
  simp [updateTags]

/-- `updateTags` leaves all stored point payloads unchanged. -/
@[simp]
theorem map_snd_updateTags {β : Type*} (l : ℕ) (pairs : List (ℕ × β)) :
    (updateTags l pairs).map Prod.snd = pairs.map Prod.snd := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [updateTags]

/-- Elementwise specification of `updateTags`. -/
theorem getElem_updateTags {β : Type*} (l : ℕ) (pairs : List (ℕ × β))
    (i : ℕ) (hi : i < (updateTags l pairs).length) :
    (updateTags l pairs)[i]'hi =
      (updateTagAt pairs.length l i (pairs[i]'(by simpa using hi)).1,
        (pairs[i]'(by simpa using hi)).2) := by
  simp [updateTags]

/-- One iteration of the parallel k-d tree builder: sort by `(tag, coord[dim tag])`,
then run `updateTags` (Section 3.2, `main.tex:421-424`). -/
@[expose]
def parallelKDTreeStep {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (l : ℕ) (pairs : List (ℕ × (Fin k → α))) : List (ℕ × (Fin k → α)) :=
  updateTags l (sortTagged dim pairs)

/-- Run iterations `0, 1, …, steps - 1` of the parallel k-d tree builder. -/
@[expose]
def runParallelSteps {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) : ℕ → List (ℕ × (Fin k → α))
  | 0 => pairs
  | l + 1 => parallelKDTreeStep dim l (runParallelSteps dim pairs l)

/-- Zero steps of `runParallelSteps` returns the initial array unchanged. -/
theorem runParallelSteps_zero {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) :
    runParallelSteps dim pairs 0 = pairs := rfl

/-- Step recurrence for `runParallelSteps`: step `l` sorts then updates tags. -/
theorem runParallelSteps_succ {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) (l : ℕ) :
    runParallelSteps dim pairs (l + 1) =
      updateTags l (sortTagged dim (runParallelSteps dim pairs l)) := rfl

/-- Full parallel k-d tree builder for an arbitrary per-node splitting dimension function `dim`
(Section 3.2, `main.tex:417-425`). -/
@[expose]
def parallelKDTreeBuildWithDim {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pts : List (Fin k → α)) : List (Fin k → α) :=
  (runParallelSteps dim (pts.map (0, ·)) (numLevels pts.length)).map Prod.snd

/-- Round-robin parallel k-d tree builder (`dim s = level s % k`, Section 3.2,
`main.tex:417-425`). -/
@[expose]
def parallelKDTreeBuild {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) : List (Fin k → α) :=
  parallelKDTreeBuildWithDim (roundRobinDim hk) pts

/-- Section 5 / Section 7.1 optimized builder omitting the redundant lowest-level tag update:
runs `numLevels N - 1` sort-and-update steps followed by a final sort (`main.tex:641-715`,
`main.tex:861-864`). -/
@[expose]
def parallelKDTreeBuildOpt {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) : List (Fin k → α) :=
  if pts.length = 0 then []
  else
    let afterUpdates :=
      runParallelSteps (roundRobinDim hk) (pts.map (0, ·)) (numLevels pts.length - 1)
    (sortTagged (roundRobinDim hk) afterUpdates).map Prod.snd

/-- Number of leading elements already settled at their final indices before step `l`'s sort:
`0` at `l = 0`, and `F(l - 1)` for `l ≥ 1`. -/
@[expose]
def sortSkipCount : ℕ → ℕ
  | 0 => 0
  | l + 1 => fullTreeSize l

/-- Section 7.1 prefix-skipping iteration (repaired sharp version):
leaves `[0, sortSkipCount l)` untouched during sorting, sorts `[sortSkipCount l, N)`,
and skips `[0, F(l))` during tag updating (cf. `main.tex:859-861`). -/
@[expose]
def parallelKDTreeStepSkipPrefix {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (l : ℕ) (pairs : List (ℕ × (Fin k → α))) : List (ℕ × (Fin k → α)) :=
  let kSort := sortSkipCount l
  let sorted := pairs.take kSort ++ sortTagged dim (pairs.drop kSort)
  sorted.take (fullTreeSize l) ++
    (sorted.drop (fullTreeSize l)).mapIdx (fun r p ↦
      (updateTagAt pairs.length l (fullTreeSize l + r) p.1, p.2))

/-- Section 7.1 prefix-skipping parallel k-d tree iterations. -/
@[expose]
def runParallelStepsSkipPrefix {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) : ℕ → List (ℕ × (Fin k → α))
  | 0 => pairs
  | l + 1 => parallelKDTreeStepSkipPrefix dim l (runParallelStepsSkipPrefix dim pairs l)

/-- Round-robin builder with the Section 7.1 prefix-skipping optimization (skipping
`F(l - 1)` elements during step `l`'s sort and `F(l)` elements during step `l`'s tag update). -/
@[expose]
def parallelKDTreeBuildSkipPrefix {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) : List (Fin k → α) :=
  (runParallelStepsSkipPrefix (roundRobinDim hk) (pts.map (0, ·))
    (numLevels pts.length)).map Prod.snd

/-- Literal `F(l)`-prefix-skipping step for both sort and tag update, as stated verbatim in
Section 7.1 (`main.tex:859-861`), used in `skipFl_sort_counterexample`. -/
@[expose]
def parallelKDTreeStepSkipFl {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (l : ℕ) (pairs : List (ℕ × (Fin k → α))) : List (ℕ × (Fin k → α)) :=
  let pref := pairs.take (fullTreeSize l)
  let suff := sortTagged dim (pairs.drop (fullTreeSize l))
  pref ++ suff.mapIdx (fun r p ↦
    (updateTagAt pairs.length l (fullTreeSize l + r) p.1, p.2))

/-- Literal `F(l)`-prefix-skipping iterations corresponding to `main.tex:859-861`. -/
@[expose]
def runParallelStepsSkipFl {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) : ℕ → List (ℕ × (Fin k → α))
  | 0 => pairs
  | l + 1 => parallelKDTreeStepSkipFl dim l (runParallelStepsSkipFl dim pairs l)

/-- Literal `F(l)`-prefix-skipping builder corresponding to `main.tex:859-861`. -/
@[expose]
def parallelKDTreeBuildSkipFl {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) : List (Fin k → α) :=
  (runParallelStepsSkipFl (roundRobinDim hk) (pts.map (0, ·))
    (numLevels pts.length)).map Prod.snd

/-! ### Loop Invariant and Main Correctness Proof -/

/-- Loop invariant holding immediately before iteration `l` (`0 ≤ l ≤ numLevels N`):
1. The stored points are a permutation of `input`.
2. The tag multiset equals `(List.range N).map (lla l)`.
3. Every settled ancestor `a` (on level `< l`) satisfies the k-d tree ordering inequalities
   against every entry whose current tag lies in `lChild a` or `rChild a`. -/
def StepInv {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (input : List (Fin k → α)) (l : ℕ) (pairs : List (ℕ × (Fin k → α))) : Prop :=
  List.Perm (pairs.map Prod.snd) input ∧
  List.Perm (pairs.map Prod.fst) ((List.range input.length).map (lla l)) ∧
  ∀ (a : ℕ), level a < l →
    ∀ (i j : ℕ) (hi : i < pairs.length) (hj : j < pairs.length),
      (pairs[i]'hi).1 = a →
      (InSubtree (lChild a) (pairs[j]'hj).1 →
        (pairs[j]'hj).2 (dim a) ≤ (pairs[i]'hi).2 (dim a)) ∧
      (InSubtree (rChild a) (pairs[j]'hj).1 →
        (pairs[i]'hi).2 (dim a) ≤ (pairs[j]'hj).2 (dim a))

/-- Tag multiset projection from `StepInv`. -/
theorem stepInv_perm_tags {α : Type*} [LinearOrder α] {k : ℕ} {dim : ℕ → Fin k}
    {input : List (Fin k → α)} {l : ℕ} {pairs : List (ℕ × (Fin k → α))}
    (hinv : StepInv dim input l pairs) :
    List.Perm (pairs.map Prod.fst) ((List.range input.length).map (lla l)) :=
  hinv.2.1

/-- `StepInv` at level `l` depends on `dim a` only for settled ancestors `a` with `level a < l`. -/
theorem stepInv_congr_dim {α : Type*} [LinearOrder α] {k : ℕ} {dim₁ dim₂ : ℕ → Fin k}
    {input : List (Fin k → α)} {l : ℕ} {pairs : List (ℕ × (Fin k → α))}
    (hinv : StepInv dim₁ input l pairs)
    (hdim : ∀ a, level a < l → dim₁ a = dim₂ a) :
    StepInv dim₂ input l pairs := by
  refine ⟨hinv.1, hinv.2.1, ?_⟩
  intro a ha i j hi hj hia
  rw [← hdim a ha]
  exact hinv.2.2 a ha i j hi hj hia

/-- Initialization (`tags = 0`) satisfies `StepInv` at level `0`. -/
theorem stepInv_init {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (input : List (Fin k → α)) :
    StepInv dim input 0 (input.map (0, ·)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Function.comp_def]
  · have h1 : (input.map (0, ·)).map Prod.fst = List.replicate input.length 0 := by
      rw [List.map_map]
      simp [Function.comp_def]
    have h2 : (List.range input.length).map (lla 0) = List.replicate input.length 0 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [h1, h2]
  · intro a ha
    omega

/-- Any permutation of a valid state preserves `StepInv` (in particular, any sorting algorithm). -/
theorem stepInv_of_perm {α : Type*} [LinearOrder α] {k : ℕ} {dim : ℕ → Fin k}
    {input : List (Fin k → α)} {l : ℕ} {p₁ p₂ : List (ℕ × (Fin k → α))}
    (hinv : StepInv dim input l p₁) (hperm : List.Perm p₂ p₁) :
    StepInv dim input l p₂ := by
  rcases hinv with ⟨hpts, htags, hkd⟩
  refine ⟨(hperm.map Prod.snd).trans hpts, (hperm.map Prod.fst).trans htags, ?_⟩
  intro a ha i j hi hj hia
  have hmem_i : p₂[i]'hi ∈ p₁ := hperm.mem_iff.mp (List.getElem_mem hi)
  have hmem_j : p₂[j]'hj ∈ p₁ := hperm.mem_iff.mp (List.getElem_mem hj)
  rw [List.mem_iff_getElem] at hmem_i hmem_j
  rcases hmem_i with ⟨i', hi', hpi⟩
  rcases hmem_j with ⟨j', hj', hpj⟩
  have h := hkd a ha i' j' hi' hj' (by rw [hpi]; exact hia)
  rw [hpi, hpj] at h
  exact h

private theorem updateTags_count_eq {β : Type*} {N l : ℕ} (hl : l < numLevels N)
    {sorted : List (ℕ × β)}
    (hlen : sorted.length = N)
    (hpref : ∀ j < fullTreeSize l,
      ∃ hjA : j < sorted.length, (sorted[j]'hjA).1 = j)
    (hseg_iff : ∀ (s : ℕ), level s = l → ∀ (i : ℕ) (hi : i < sorted.length),
      (sorted[i]'hi).1 = s ↔
        sbFormula N s l ≤ i ∧ i < sbFormula N s l + subtreeSize N s)
    (hge_Fl : ∀ (i : ℕ) (hi : i < sorted.length), fullTreeSize l ≤ i →
      level (sorted[i]'hi).1 = l ∧ (sorted[i]'hi).1 < N ∧
        sbFormula N (sorted[i]'hi).1 l ≤ i ∧
        i < sbFormula N (sorted[i]'hi).1 l + subtreeSize N (sorted[i]'hi).1) :
    List.Perm ((updateTags l sorted).map Prod.fst) ((List.range N).map (lla (l + 1))) := by
  have hFl_lt : fullTreeSize l < N := fullTreeSize_lt_of_lt_numLevels hl
  rw [List.perm_iff_count]
  intro x
  have hupd_cnt : ((updateTags l sorted).map Prod.fst).count x =
      ((Finset.range N).filter (fun i ↦
        if hi : i < sorted.length then
          updateTagAt N l i (sorted[i]'hi).1 = x
        else False)).card := by
    have hmap : (updateTags l sorted).map Prod.fst =
        (List.range N).map (fun i ↦
          if hi : i < sorted.length then updateTagAt N l i (sorted[i]'hi).1 else 0) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hi : i < sorted.length := by
          simp only [List.length_map, length_updateTags] at hi1
          exact hi1
        have hiN : i < N := by omega
        simp only [List.getElem_map, List.getElem_range, getElem_updateTags, hlen, hiN,
          ↓reduceDIte]
    rw [hmap, count_map_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < sorted.length
    · simp [hi]
    · omega
  rw [hupd_cnt, count_map_range]
  have hlevel_upd_ge : ∀ (i : ℕ) (hi : i < sorted.length), fullTreeSize l ≤ i →
      l ≤ level (updateTagAt N l i (sorted[i]'hi).1) ∧
      level (updateTagAt N l i (sorted[i]'hi).1) ≤ l + 1 := by
    intro i hi hge
    have hgi := hge_Fl i hi hge
    simp only [updateTagAt, show ¬ i < fullTreeSize l by omega, ↓reduceIte]
    split_ifs
    · rw [level_lChild, hgi.1]; omega
    · rw [level_rChild, hgi.1]; omega
    · rw [hgi.1]; omega
  by_cases hlt : level x < l
  · have hxF : x < fullTreeSize l := lt_fullTreeSize_iff.mpr hlt
    have hxN : x < N := lt_trans hxF hFl_lt
    rw [card_filter_lla_eq_of_level_lt (by omega) hxN]
    have hset : (Finset.range N).filter (fun i ↦
        if hi : i < sorted.length then updateTagAt N l i (sorted[i]'hi).1 = x
        else False) = {x} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hiN, hupd⟩
        have hi : i < sorted.length := by omega
        simp only [hi, ↓reduceDIte] at hupd
        by_cases hiF : i < fullTreeSize l
        · simp only [updateTagAt, hiF, ↓reduceIte] at hupd
          rcases hpref i hiF with ⟨_, htag⟩
          omega
        · have hlev := (hlevel_upd_ge i hi (by omega)).1
          rw [hupd] at hlev
          omega
      · rintro rfl
        have hiS : i < sorted.length := by omega
        refine ⟨hxN, ?_⟩
        simp only [hiS, ↓reduceDIte, updateTagAt, hxF, ↓reduceIte]
        rcases hpref i hxF with ⟨_, htag⟩
        exact htag
    rw [hset, Finset.card_singleton]
  · by_cases heq : level x = l
    · by_cases hxN : x < N
      · rw [card_filter_lla_eq_of_level_lt (by omega) hxN]
        set p := sbFormula N x l + subtreeSize N (lChild x)
        have hbd := sbFormula_bounds hl heq
        have hdec := subtreeSize_eq_one_add_children hxN
        have hp_lt : p < N := by omega
        have hp_ge : fullTreeSize l ≤ p := by omega
        have hset : (Finset.range N).filter (fun i ↦
            if hi : i < sorted.length then updateTagAt N l i (sorted[i]'hi).1 = x
            else False) = {p} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · intro ⟨hiN, hupd⟩
            have hi : i < sorted.length := by omega
            simp only [hi, ↓reduceDIte] at hupd
            by_cases hiF : i < fullTreeSize l
            · simp only [updateTagAt, hiF, ↓reduceIte] at hupd
              rcases hpref i hiF with ⟨_, htag⟩
              have hli : level i < l := lt_fullTreeSize_iff.mp hiF
              rw [htag] at hupd
              have hlev := congrArg level hupd
              omega
            · have hgi := hge_Fl i hi (by omega)
              simp only [updateTagAt, hiF, ↓reduceIte, ssFormula_eq_subtreeSize] at hupd
              split_ifs at hupd with h1 h2
              · have hlev := congrArg level hupd
                rw [level_lChild, hgi.1] at hlev; omega
              · have hlev := congrArg level hupd
                rw [level_rChild, hgi.1] at hlev; omega
              · rw [hupd] at h1 h2
                omega
          · rintro rfl
            have hpS : p < sorted.length := by omega
            refine ⟨hp_lt, ?_⟩
            simp only [hpS, ↓reduceDIte, updateTagAt, show ¬ p < fullTreeSize l by omega,
              ↓reduceIte, ssFormula_eq_subtreeSize]
            have htag : (sorted[p]'hpS).1 = x := (hseg_iff x heq p hpS).mpr (by omega)
            rw [htag]
            simp [p]
        rw [hset, Finset.card_singleton]
      · have h0_rhs : ((Finset.range N).filter (fun n ↦ lla (l + 1) n = x)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro n hn
          rw [Finset.mem_range] at hn
          intro heqx
          have hle := lla_le (l + 1) n
          omega
        rw [h0_rhs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hiN
        rw [Finset.mem_range] at hiN
        have hi : i < sorted.length := by omega
        simp only [hi, ↓reduceDIte]
        intro hupd
        by_cases hiF : i < fullTreeSize l
        · simp only [updateTagAt, hiF, ↓reduceIte] at hupd
          rcases hpref i hiF with ⟨_, htag⟩
          omega
        · have hgi := hge_Fl i hi (by omega)
          simp only [updateTagAt, hiF, ↓reduceIte, ssFormula_eq_subtreeSize] at hupd
          split_ifs at hupd
          · have hlev := congrArg level hupd
            rw [level_lChild, hgi.1] at hlev; omega
          · have hlev := congrArg level hupd
            rw [level_rChild, hgi.1] at hlev; omega
          · omega
    · by_cases heq1 : level x = l + 1
      · rw [card_filter_lla_eq_of_level_eq heq1]
        have hxpos : 0 < x := by
          by_contra h0
          have h0' : x = 0 := by omega
          subst h0'
          simp at heq1
        set s := parent x
        have hslev : level s = l := by rw [level_parent hxpos, heq1]; omega
        have hbd := sbFormula_bounds hl hslev
        rcases lChild_or_rChild_of_pos hxpos with hlr | hlr
        · have hset : (Finset.range N).filter (fun i ↦
              if hi : i < sorted.length then updateTagAt N l i (sorted[i]'hi).1 = x
              else False) =
              Finset.Ico (sbFormula N s l) (sbFormula N s l + subtreeSize N (lChild s)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · intro ⟨hiN, hupd⟩
              have hi : i < sorted.length := by omega
              simp only [hi, ↓reduceDIte] at hupd
              by_cases hiF : i < fullTreeSize l
              · simp only [updateTagAt, hiF, ↓reduceIte] at hupd
                rcases hpref i hiF with ⟨_, htag⟩
                have hli : level i < l := lt_fullTreeSize_iff.mp hiF
                rw [htag] at hupd
                have hlev := congrArg level hupd
                omega
              · have hgi := hge_Fl i hi (by omega)
                simp only [updateTagAt, hiF, ↓reduceIte, ssFormula_eq_subtreeSize] at hupd
                split_ifs at hupd with h1 h2
                · have hseq : (sorted[i]'hi).1 = s := by
                    have := congrArg parent hupd
                    simp only [parent_lChild] at this
                    exact this
                  rw [hseq] at hgi h1
                  exact ⟨hgi.2.2.1, h1⟩
                · exfalso
                  rw [hlr] at hupd
                  exact lChild_ne_rChild s (sorted[i]'hi).1 hupd.symm
                · have hlev := congrArg level hupd
                  omega
            · intro ⟨hlo, hhi⟩
              have hsN : s < N := by
                have hpos : 0 < subtreeSize N (lChild s) := by omega
                have hltN : lChild s < N := subtreeSize_pos_iff.mp hpos
                have := lt_lChild s
                omega
              have hdec := subtreeSize_eq_one_add_children hsN
              have hiN : i < N := by omega
              have hi : i < sorted.length := by omega
              refine ⟨hiN, ?_⟩
              simp only [hi, ↓reduceDIte, updateTagAt, show ¬ i < fullTreeSize l by omega,
                ↓reduceIte, ssFormula_eq_subtreeSize]
              have htag : (sorted[i]'hi).1 = s := (hseg_iff s hslev i hi).mpr (by omega)
              rw [htag]
              simp only [hhi, ↓reduceIte]
              exact hlr.symm
          rw [hset, Nat.card_Ico, ← hlr]
          omega
        · have hset : (Finset.range N).filter (fun i ↦
              if hi : i < sorted.length then updateTagAt N l i (sorted[i]'hi).1 = x
              else False) =
              Finset.Ico (sbFormula N s l + subtreeSize N (lChild s) + 1)
                (sbFormula N s l + subtreeSize N s) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · intro ⟨hiN, hupd⟩
              have hi : i < sorted.length := by omega
              simp only [hi, ↓reduceDIte] at hupd
              by_cases hiF : i < fullTreeSize l
              · simp only [updateTagAt, hiF, ↓reduceIte] at hupd
                rcases hpref i hiF with ⟨_, htag⟩
                have hli : level i < l := lt_fullTreeSize_iff.mp hiF
                rw [htag] at hupd
                have hlev := congrArg level hupd
                omega
              · have hgi := hge_Fl i hi (by omega)
                simp only [updateTagAt, hiF, ↓reduceIte, ssFormula_eq_subtreeSize] at hupd
                split_ifs at hupd with h1 h2
                · exfalso
                  rw [hlr] at hupd
                  exact lChild_ne_rChild (sorted[i]'hi).1 s hupd
                · have hseq : (sorted[i]'hi).1 = s := by
                    have := congrArg parent hupd
                    simp only [parent_rChild] at this
                    exact this
                  rw [hseq] at hgi h2
                  exact ⟨by omega, hgi.2.2.2⟩
                · have hlev := congrArg level hupd
                  omega
            · intro ⟨hlo, hhi⟩
              have hiN : i < N := by omega
              have hi : i < sorted.length := by omega
              refine ⟨hiN, ?_⟩
              simp only [hi, ↓reduceDIte, updateTagAt, show ¬ i < fullTreeSize l by omega,
                ↓reduceIte, ssFormula_eq_subtreeSize]
              have htag : (sorted[i]'hi).1 = s := (hseg_iff s hslev i hi).mpr (by omega)
              rw [htag]
              have h1 : ¬ i < sbFormula N s l + subtreeSize N (lChild s) := by omega
              have h2 : sbFormula N s l + subtreeSize N (lChild s) < i := by omega
              simp only [h1, h2, ↓reduceIte]
              exact hlr.symm
          rw [hset, Nat.card_Ico]
          have hlr' : x = rChild s := hlr
          by_cases hsN : s < N
          · have hdec := subtreeSize_eq_one_add_children hsN
            rw [hlr']
            omega
          · have h0s : subtreeSize N s = 0 := subtreeSize_eq_zero_of_le (Nat.le_of_not_lt hsN)
            have h0x : subtreeSize N x = 0 := by
              apply subtreeSize_eq_zero_of_le
              have := lt_rChild s
              omega
            have h0lc : subtreeSize N (lChild s) = 0 := by
              apply subtreeSize_eq_zero_of_le
              have := lt_lChild s
              omega
            rw [h0s, h0x, h0lc]
            omega
      · have h0_rhs : ((Finset.range N).filter (fun n ↦ lla (l + 1) n = x)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro n _ heqx
          have hle := level_lla_le (l + 1) n
          rw [heqx] at hle
          omega
        rw [h0_rhs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hiN
        rw [Finset.mem_range] at hiN
        have hi : i < sorted.length := by omega
        simp only [hi, ↓reduceDIte]
        intro hupd
        by_cases hiF : i < fullTreeSize l
        · simp only [updateTagAt, hiF, ↓reduceIte] at hupd
          rcases hpref i hiF with ⟨_, htag⟩
          have hli : level i < l := lt_fullTreeSize_iff.mp hiF
          rw [htag] at hupd
          have hlev := congrArg level hupd
          omega
        · have hlev := (hlevel_upd_ge i hi (by omega)).2
          rw [hupd] at hlev
          omega

/-- **Inductive Step Theorem**: given any sorted permutation `sorted` satisfying `StepInv` at
level `l < numLevels N` and `sorted.Pairwise (kdLE dim)`, applying `updateTags l sorted`
establishes `StepInv` at level `l + 1`. -/
theorem stepInv_updateTags {α : Type*} [LinearOrder α] {k : ℕ} {dim : ℕ → Fin k}
    {input : List (Fin k → α)} {l : ℕ} (hl : l < numLevels input.length)
    {sorted : List (ℕ × (Fin k → α))}
    (hinv : StepInv dim input l sorted)
    (hsort : sorted.Pairwise (kdLE dim)) :
    StepInv dim input (l + 1) (updateTags l sorted) := by
  rcases hinv with ⟨hpts, htags, hkd⟩
  have hobs := observation_order dim hl htags hsort
  rcases hobs with ⟨hlen, hpref, hseg_iff, hge_Fl, _⟩
  have htags' := updateTags_count_eq hl hlen hpref hseg_iff hge_Fl
  refine ⟨by simpa using hpts, htags', ?_⟩
  intro a ha_lev i j hi hj hia
  have hiS : i < sorted.length := by simpa using hi
  have hjS : j < sorted.length := by simpa using hj
  simp only [getElem_updateTags] at hia ⊢
  have hlev_upd : ∀ (idx : ℕ) (hidx : idx < sorted.length),
      level (updateTagAt sorted.length l idx (sorted[idx]'hidx).1) ≤ l + 1 := by
    intro idx hidx
    by_cases hF : idx < fullTreeSize l
    · simp only [updateTagAt, hF, ↓reduceIte]
      rcases hpref idx hF with ⟨_, htag⟩
      have hli : level idx < l := lt_fullTreeSize_iff.mp hF
      rw [htag]
      omega
    · have hgi := hge_Fl idx hidx (by omega)
      simp only [updateTagAt, hF, ↓reduceIte]
      split_ifs
      · rw [level_lChild, hgi.1]
      · rw [level_rChild, hgi.1]
      · rw [hgi.1]; omega
  by_cases ha_lt : level a < l
  · have haF : a < fullTreeSize l := lt_fullTreeSize_iff.mpr ha_lt
    have hi_eq : i = a := by
      by_cases hiF : i < fullTreeSize l
      · simp only [updateTagAt, hiF, ↓reduceIte] at hia
        rcases hpref i hiF with ⟨_, htag⟩
        omega
      · have hgi := hge_Fl i hiS (by omega)
        simp only [updateTagAt, hiF, ↓reduceIte] at hia
        split_ifs at hia
        · have hlev := congrArg level hia
          rw [level_lChild, hgi.1] at hlev; omega
        · have hlev := congrArg level hia
          rw [level_rChild, hgi.1] at hlev; omega
        · have hlev := congrArg level hia
          rw [hgi.1] at hlev; omega
    have hsi : (sorted[i]'hiS).1 = a := by
      rcases hpref a haF with ⟨_, htag⟩
      simpa [hi_eq] using htag
    have hsub_lift : ∀ c, level c = level a + 1 →
        InSubtree c (updateTagAt sorted.length l j (sorted[j]'hjS).1) →
        InSubtree c (sorted[j]'hjS).1 := by
      intro c hlc hsub
      by_cases hjF : j < fullTreeSize l
      · simpa [updateTagAt, hjF] using hsub
      · have hgj := hge_Fl j hjS (by omega)
        simp only [updateTagAt, hjF, ↓reduceIte] at hsub
        split_ifs at hsub
        · have hne : c ≠ lChild (sorted[j]'hjS).1 := by
            intro heq
            have hlev := congrArg level heq
            rw [level_lChild, hgj.1] at hlev
            omega
          simpa [parent_lChild] using hsub.parent_mem hne
        · have hne : c ≠ rChild (sorted[j]'hjS).1 := by
            intro heq
            have hlev := congrArg level heq
            rw [level_rChild, hgj.1] at hlev
            omega
          simpa [parent_rChild] using hsub.parent_mem hne
        · exact hsub
    have hkd_ij := hkd a ha_lt i j hiS hjS hsi
    exact ⟨fun hl_sub ↦ hkd_ij.1 (hsub_lift (lChild a) (level_lChild a) hl_sub),
      fun hr_sub ↦ hkd_ij.2 (hsub_lift (rChild a) (level_rChild a) hr_sub)⟩
  · have ha_eq : level a = l := by omega
    have hi_ge : fullTreeSize l ≤ i := by
      by_contra hiF
      simp only [updateTagAt, show i < fullTreeSize l by omega, ↓reduceIte] at hia
      rcases hpref i (by omega) with ⟨_, htag⟩
      have hli : level i < l := lt_fullTreeSize_iff.mp (by omega)
      rw [htag] at hia
      have hlev := congrArg level hia
      omega
    have hgi := hge_Fl i hiS hi_ge
    have hi_pivot : (sorted[i]'hiS).1 = a ∧
        i = sbFormula input.length a l + subtreeSize input.length (lChild a) := by
      simp only [updateTagAt, show ¬ i < fullTreeSize l by omega, ↓reduceIte, hlen,
        ssFormula_eq_subtreeSize] at hia
      split_ifs at hia with h1 h2
      · have hlev := congrArg level hia
        rw [level_lChild, hgi.1] at hlev; omega
      · have hlev := congrArg level hia
        rw [level_rChild, hgi.1] at hlev; omega
      · rw [hia] at h1 h2
        exact ⟨hia, by omega⟩
    constructor
    · intro hl_sub
      have hlev_j := hlev_upd j hjS
      have hlev_lc : level (lChild a) = l + 1 := by rw [level_lChild, ha_eq]
      have hlev_ge := hl_sub.level_le
      have htag_j : updateTagAt sorted.length l j (sorted[j]'hjS).1 = lChild a :=
        hl_sub.eq_of_level_eq (by omega)
      have hj_ge : fullTreeSize l ≤ j := by
        by_contra hjF
        simp only [updateTagAt, show j < fullTreeSize l by omega, ↓reduceIte] at htag_j
        rcases hpref j (by omega) with ⟨_, htag⟩
        have hlj : level j < l := lt_fullTreeSize_iff.mp (by omega)
        rw [htag] at htag_j
        have hlev := congrArg level htag_j
        omega
      have hgj := hge_Fl j hjS hj_ge
      simp only [updateTagAt, show ¬ j < fullTreeSize l by omega, ↓reduceIte, hlen,
        ssFormula_eq_subtreeSize] at htag_j
      split_ifs at htag_j with h1 h2
      · have hsj : (sorted[j]'hjS).1 = a := by
          have := congrArg parent htag_j
          simpa using this
        have hji : j < i := by rw [hsj] at h1; omega
        have hle := (kdLE_iff dim _ _).mp (List.pairwise_iff_getElem.mp hsort j i hjS hiS hji)
        rcases hle with hlt | ⟨_, hcoord⟩
        · omega
        · rw [hsj, hi_pivot.1] at hcoord
          exact hcoord
      · exfalso
        exact lChild_ne_rChild a (sorted[j]'hjS).1 htag_j.symm
      · have hlev := congrArg level htag_j
        omega
    · intro hr_sub
      have hlev_j := hlev_upd j hjS
      have hlev_rc : level (rChild a) = l + 1 := by rw [level_rChild, ha_eq]
      have hlev_ge := hr_sub.level_le
      have htag_j : updateTagAt sorted.length l j (sorted[j]'hjS).1 = rChild a :=
        hr_sub.eq_of_level_eq (by omega)
      have hj_ge : fullTreeSize l ≤ j := by
        by_contra hjF
        simp only [updateTagAt, show j < fullTreeSize l by omega, ↓reduceIte] at htag_j
        rcases hpref j (by omega) with ⟨_, htag⟩
        have hlj : level j < l := lt_fullTreeSize_iff.mp (by omega)
        rw [htag] at htag_j
        have hlev := congrArg level htag_j
        omega
      have hgj := hge_Fl j hjS hj_ge
      simp only [updateTagAt, show ¬ j < fullTreeSize l by omega, ↓reduceIte, hlen,
        ssFormula_eq_subtreeSize] at htag_j
      split_ifs at htag_j with h1 h2
      · exfalso
        exact lChild_ne_rChild (sorted[j]'hjS).1 a htag_j
      · have hsj : (sorted[j]'hjS).1 = a := by
          have := congrArg parent htag_j
          simpa using this
        have hij : i < j := by rw [hsj] at h2; omega
        have hle := (kdLE_iff dim _ _).mp (List.pairwise_iff_getElem.mp hsort i j hiS hjS hij)
        rcases hle with hlt | ⟨_, hcoord⟩
        · omega
        · rw [hsj, hi_pivot.1] at hcoord
          exact hcoord
      · have hlev := congrArg level htag_j
        omega

/-- On the final level `l = numLevels N - 1`, after sorting a valid `StepInv` state,
every entry `i < N` already has tag `i`, `updateTags (numLevels N - 1)` is a no-op,
and the resulting point array is a valid k-d tree with splitting dimension `dim`. -/
theorem final_sort_valid {α : Type*} [LinearOrder α] {k : ℕ} {dim : ℕ → Fin k}
    {input : List (Fin k → α)} (hN : 0 < input.length)
    {final : List (ℕ × (Fin k → α))}
    (hinv : StepInv dim input (numLevels input.length - 1) final)
    (hsort : final.Pairwise (kdLE dim)) :
    (∀ (i : ℕ) (hi : i < final.length), (final[i]'hi).1 = i) ∧
    updateTags (numLevels input.length - 1) final = final ∧
    List.Perm (final.map Prod.snd) input ∧
    IsKDTree dim (final.map Prod.snd) := by
  have hl : numLevels input.length - 1 < numLevels input.length := by
    have := numLevels_pos hN; omega
  rcases hinv with ⟨hpts, htags, hkd⟩
  have hobs := observation_order dim hl htags hsort
  rcases hobs with ⟨hlen, hpref, hseg_iff, _, _⟩
  have hall_tags : ∀ (i : ℕ) (hi : i < final.length), (final[i]'hi).1 = i := by
    intro i hi
    by_cases hF : i < fullTreeSize (numLevels input.length - 1)
    · rcases hpref i hF with ⟨_, htag⟩
      exact htag
    · have hiN : i < input.length := by omega
      have hlev : level i = numLevels input.length - 1 := by
        have h1 : numLevels input.length - 1 ≤ level i :=
          fullTreeSize_le_iff.mp (Nat.le_of_not_lt hF)
        have h2 : level i < numLevels input.length := level_lt_numLevels hiN
        omega
      have hsb := sbFormula_last_level hiN hlev
      have hss_pos : 0 < subtreeSize input.length i := subtreeSize_pos_iff.mpr hiN
      exact (hseg_iff i hlev i hi).mpr (by omega)
  have hnoop : updateTags (numLevels input.length - 1) final = final := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [getElem_updateTags]
      have hti := hall_tags i h2
      apply Prod.ext
      · dsimp only
        rw [hti]
        by_cases hF : i < fullTreeSize (numLevels input.length - 1)
        · simp [updateTagAt, hF]
        · have hiN : i < input.length := by omega
          have hlev : level i = numLevels input.length - 1 := by
            have h1' : numLevels input.length - 1 ≤ level i :=
              fullTreeSize_le_iff.mp (Nat.le_of_not_lt hF)
            have h2' : level i < numLevels input.length := level_lt_numLevels hiN
            omega
          have hsb := sbFormula_last_level hiN hlev
          have hlc_ge : input.length ≤ lChild i := by
            have hlev_lc : level (lChild i) = numLevels input.length := by
              rw [level_lChild, hlev]
              have := numLevels_pos hN
              omega
            have h1' : fullTreeSize (numLevels input.length) ≤ lChild i :=
              fullTreeSize_le_iff.mpr (le_of_eq hlev_lc.symm)
            have h2' := le_fullTreeSize_numLevels input.length
            omega
          have hss0 : ssFormula input.length (lChild i) = 0 := by
            rw [ssFormula_eq_subtreeSize, subtreeSize_eq_zero_of_le hlc_ge]
          simp [updateTagAt, hF, hlen, hsb, hss0]
      · rfl
  refine ⟨hall_tags, hnoop, hpts, ?_⟩
  rw [isKDTree_iff]
  intro s u hs hu
  have hsF : s < final.length := by simpa using hs
  have huF : u < final.length := by simpa using hu
  simp only [List.getElem_map]
  constructor
  · intro hsub
    have hlev_s : level s < numLevels input.length - 1 := by
      have h1 : level s + 1 = level (lChild s) := (level_lChild s).symm
      have h2 : level (lChild s) ≤ level u := hsub.level_le
      have h3 : level u < numLevels input.length := level_lt_numLevels (by omega)
      omega
    have h := hkd s hlev_s s u hsF huF (hall_tags s hsF)
    rw [hall_tags u huF] at h
    exact h.1 hsub
  · intro hsub
    have hlev_s : level s < numLevels input.length - 1 := by
      have h1 : level s + 1 = level (rChild s) := (level_rChild s).symm
      have h2 : level (rChild s) ≤ level u := hsub.level_le
      have h3 : level u < numLevels input.length := level_lt_numLevels (by omega)
      omega
    have h := hkd s hlev_s s u hsF huF (hall_tags s hsF)
    rw [hall_tags u huF] at h
    exact h.2 hsub

/-- Loop invariant holds after `m` iterations of `runParallelSteps` for any `m ≤ numLevels N`. -/
theorem stepInv_runParallelSteps {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pts : List (Fin k → α)) :
    ∀ m, m ≤ numLevels pts.length →
      StepInv dim pts m (runParallelSteps dim (pts.map (0, ·)) m)
  | 0, _ => stepInv_init dim pts
  | m + 1, hm => by
    have hm_lt : m < numLevels pts.length := by omega
    have hprev := stepInv_runParallelSteps dim pts m (by omega)
    have hsorted_inv := stepInv_of_perm hprev (sortTagged_perm dim _)
    exact stepInv_updateTags hm_lt hsorted_inv (sortTagged_pairwise dim _)

/-- **Main Correctness Theorem (general dimension function)**:
`parallelKDTreeBuildWithDim dim pts` outputs a permutation of `pts` satisfying `IsKDTree dim`
and inducing a left-balanced complete `BinaryTree` of size `pts.length`. -/
theorem parallelKDTreeBuildWithDim_correct {α : Type*} [LinearOrder α] {k : ℕ}
    (dim : ℕ → Fin k) (pts : List (Fin k → α)) :
    List.Perm (parallelKDTreeBuildWithDim dim pts) pts ∧
    IsKDTree dim (parallelKDTreeBuildWithDim dim pts) ∧
    IsLeftBalancedAt pts.length 0 (toBinaryTree (parallelKDTreeBuildWithDim dim pts)) := by
  by_cases h0 : pts.length = 0
  · have hnil : pts = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    refine ⟨List.Perm.refl [], ?_, ?_⟩
    · rw [isKDTree_iff]
      intro s u hs; simp [parallelKDTreeBuildWithDim, runParallelSteps] at hs
    · have hnil_out : parallelKDTreeBuildWithDim dim ([] : List (Fin k → α)) = [] := by
        simp [parallelKDTreeBuildWithDim, runParallelSteps]
      rw [hnil_out]
      exact isLeftBalanced_toBinaryTree ([] : List (Fin k → α))
  · have hN : 0 < pts.length := Nat.pos_of_ne_zero h0
    have hL : numLevels pts.length = (numLevels pts.length - 1) + 1 := by
      have := numLevels_pos hN; omega
    have hprev := stepInv_runParallelSteps dim pts (numLevels pts.length - 1) (by omega)
    have hfinal_inv := stepInv_of_perm hprev (sortTagged_perm dim _)
    have hres := final_sort_valid hN hfinal_inv (sortTagged_pairwise dim _)
    have hbuild_eq :
        runParallelSteps dim (pts.map (0, ·)) (numLevels pts.length) =
          sortTagged dim (runParallelSteps dim (pts.map (0, ·)) (numLevels pts.length - 1)) := by
      conv_lhs => rw [hL]
      exact hres.2.1
    have hout_eq : parallelKDTreeBuildWithDim dim pts =
        (sortTagged dim (runParallelSteps dim (pts.map (0, ·))
          (numLevels pts.length - 1))).map Prod.snd := by
      simp only [parallelKDTreeBuildWithDim, hbuild_eq]
    rw [hout_eq]
    have hlen : ((sortTagged dim (runParallelSteps dim (pts.map (0, ·))
        (numLevels pts.length - 1))).map Prod.snd).length = pts.length := hres.2.2.1.length_eq
    refine ⟨hres.2.2.1, hres.2.2.2, ?_⟩
    have hbal := isLeftBalanced_toBinaryTree
      ((sortTagged dim (runParallelSteps dim (pts.map (0, ·))
        (numLevels pts.length - 1))).map Prod.snd)
    rw [hlen] at hbal
    exact hbal

/-- **Main Correctness Theorem (Round-Robin Algorithm, Section 3)**:
`parallelKDTreeBuild hk pts` outputs a permutation of `pts` that is a valid left-balanced
complete round-robin k-d tree. -/
theorem parallelKDTreeBuild_correct {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) :
    List.Perm (parallelKDTreeBuild hk pts) pts ∧
    IsRoundRobinKDTree hk (parallelKDTreeBuild hk pts) ∧
    IsLeftBalancedAt pts.length 0 (toBinaryTree (parallelKDTreeBuild hk pts)) := by
  have h := parallelKDTreeBuildWithDim_correct (roundRobinDim hk) pts
  exact ⟨h.1, (isRoundRobinKDTree_iff hk _).mpr h.2.1, h.2.2⟩

/-- **Sort-Algorithm-Agnostic Correctness Theorem (Sections 3 & 7)**:
replacing `List.mergeSort` with any valid sorting routine `sortStep` (such as parallel radix,
thrust, cub, or bitonic sort) that permutes the array into `kdLE`-sorted order at each level
produces a valid left-balanced k-d tree permuting `pts`. -/
theorem parallelKDTreeBuild_generic_correct {α : Type*} [LinearOrder α] {k : ℕ}
    (dim : ℕ → Fin k)
    (sortStep : ℕ → List (ℕ × (Fin k → α)) → List (ℕ × (Fin k → α)))
    (hsort_perm : ∀ l xs, List.Perm (sortStep l xs) xs)
    (hsort_ord : ∀ l xs, (sortStep l xs).Pairwise (kdLE dim))
    (pts : List (Fin k → α)) :
    let run : ℕ → List (ℕ × (Fin k → α)) :=
      Nat.rec (pts.map (0, ·)) (fun l prev ↦ updateTags l (sortStep l prev))
    List.Perm ((run (numLevels pts.length)).map Prod.snd) pts ∧
    IsKDTree dim ((run (numLevels pts.length)).map Prod.snd) := by
  dsimp only
  let run : ℕ → List (ℕ × (Fin k → α)) :=
    Nat.rec (pts.map (0, ·)) (fun l prev ↦ updateTags l (sortStep l prev))
  have hrun_inv : ∀ m ≤ numLevels pts.length, StepInv dim pts m (run m) := by
    intro m hm
    induction m with
    | zero => exact stepInv_init dim pts
    | succ m ih =>
      have hprev := ih (by omega)
      exact stepInv_updateTags (by omega)
        (stepInv_of_perm hprev (hsort_perm m _)) (hsort_ord m _)
  by_cases h0 : pts.length = 0
  · have hnil : pts = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    refine ⟨List.Perm.refl [], ?_⟩
    rw [isKDTree_iff]
    intro s u hs
    simp at hs
  · have hN : 0 < pts.length := Nat.pos_of_ne_zero h0
    have hL : numLevels pts.length = (numLevels pts.length - 1) + 1 := by
      have := numLevels_pos hN; omega
    have hprev := hrun_inv (numLevels pts.length - 1) (by omega)
    have hfinal := final_sort_valid hN
      (stepInv_of_perm hprev (hsort_perm (numLevels pts.length - 1) _))
      (hsort_ord (numLevels pts.length - 1) _)
    have heq : run (numLevels pts.length) =
        sortStep (numLevels pts.length - 1) (run (numLevels pts.length - 1)) := by
      conv_lhs => rw [hL]
      exact hfinal.2.1
    change List.Perm ((run (numLevels pts.length)).map Prod.snd) pts ∧
      IsKDTree dim ((run (numLevels pts.length)).map Prod.snd)
    rw [heq]
    exact ⟨hfinal.2.2.1, hfinal.2.2.2⟩

/-- Evaluation of `parallelKDTreeBuildOpt` on a non-empty list. -/
theorem parallelKDTreeBuildOpt_of_pos {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    {pts : List (Fin k → α)} (hN : 0 < pts.length) :
    parallelKDTreeBuildOpt hk pts =
      (sortTagged (roundRobinDim hk)
        (runParallelSteps (roundRobinDim hk) (pts.map (0, ·))
          (numLevels pts.length - 1))).map Prod.snd := by
  simp only [parallelKDTreeBuildOpt, show pts.length ≠ 0 by omega, ↓reduceIte]

/-- **Section 5 / Section 7.1 Lowest-Level Optimization Equivalence** (`main.tex:861-864`):
omitting the final tag-update pass on the lowest level produces the exact same array as
`parallelKDTreeBuild`. -/
theorem parallelKDTreeBuildOpt_eq {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) :
    parallelKDTreeBuildOpt hk pts = parallelKDTreeBuild hk pts := by
  by_cases h0 : pts.length = 0
  · have hnil : pts = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp [parallelKDTreeBuildOpt, parallelKDTreeBuild, parallelKDTreeBuildWithDim,
      runParallelSteps]
  · have hN : 0 < pts.length := Nat.pos_of_ne_zero h0
    have hL : numLevels pts.length = (numLevels pts.length - 1) + 1 := by
      have := numLevels_pos hN; omega
    have hprev := stepInv_runParallelSteps (roundRobinDim hk) pts
      (numLevels pts.length - 1) (by omega)
    have hfinal := final_sort_valid hN (stepInv_of_perm hprev (sortTagged_perm _ _))
      (sortTagged_pairwise _ _)
    simp only [parallelKDTreeBuildOpt, h0, ↓reduceIte, parallelKDTreeBuild,
      parallelKDTreeBuildWithDim]
    conv_rhs => rw [hL]
    change _ = (updateTags (numLevels pts.length - 1)
      (sortTagged (roundRobinDim hk)
        (runParallelSteps (roundRobinDim hk) (pts.map (0, ·))
          (numLevels pts.length - 1)))).map Prod.snd
    rw [hfinal.2.1]

/-! ### Section 7.1 Prefix-Skipping Optimization (Sharp Repair and Counterexample) -/

private theorem sortSkipCount_le_fullTreeSize (m : ℕ) : sortSkipCount m ≤ fullTreeSize m := by
  cases m with
  | zero => simp [sortSkipCount]
  | succ m => exact fullTreeSize_strictMono.monotone (by omega)

private theorem skipPrefix_step_properties {α : Type*} [LinearOrder α] {k : ℕ}
    {dim : ℕ → Fin k} {pts : List (Fin k → α)} {m : ℕ} (hm_lt : m < numLevels pts.length)
    {cur : List (ℕ × (Fin k → α))}
    (hprev_inv : StepInv dim pts m cur)
    (hprev_pref : ∀ (j : ℕ), j < sortSkipCount m →
      ∃ hjC : j < cur.length, (cur[j]'hjC).1 = j) :
    let sorted := cur.take (sortSkipCount m) ++ sortTagged dim (cur.drop (sortSkipCount m))
    StepInv dim pts m sorted ∧
    sorted.Pairwise (kdLE dim) ∧
    parallelKDTreeStepSkipPrefix dim m cur = updateTags m sorted := by
  have hlen_cur : cur.length = pts.length := by simpa using hprev_inv.1.length_eq
  have hFm_lt : fullTreeSize m < pts.length := fullTreeSize_lt_of_lt_numLevels hm_lt
  have hk_le : sortSkipCount m ≤ fullTreeSize m := sortSkipCount_le_fullTreeSize m
  let kSort := sortSkipCount m
  let pref := cur.take kSort
  let suff := sortTagged dim (cur.drop kSort)
  let sorted := pref ++ suff
  have hpref_len : pref.length = kSort := by simp only [pref, List.length_take, hlen_cur]; omega
  have hsuff_perm : List.Perm suff (cur.drop kSort) := sortTagged_perm dim _
  have hcomb_perm : List.Perm sorted cur :=
    (hsuff_perm.append_left pref).trans (List.Perm.of_eq (List.take_append_drop kSort cur))
  have hcomb_inv : StepInv dim pts m sorted := stepInv_of_perm hprev_inv hcomb_perm
  have hpref_tags : ∀ (j : ℕ) (hj : j < pref.length), (pref[j]'hj).1 = j := by
    intro j hj
    rcases hprev_pref j (by omega) with ⟨hjC, htag⟩
    simpa [pref] using htag
  have hsuff_ge : ∀ p ∈ suff, kSort ≤ p.1 := by
    intro p hp
    have hobs := observation_numllas hm_lt hprev_inv.2.1
    have hp_drop : p ∈ cur.drop kSort := hsuff_perm.mem_iff.mp hp
    by_contra hlt
    have hlt' : p.1 < kSort := by omega
    have hcnt_cur : (cur.map Prod.fst).count p.1 = 1 :=
      hobs.2.2.1 p.1 (lt_of_lt_of_le hlt' hk_le)
    have hcur_split : cur = pref ++ cur.drop kSort := (List.take_append_drop kSort cur).symm
    have hcnt_pref : 0 < (pref.map Prod.fst).count p.1 := by
      rw [List.count_pos_iff, List.mem_map]
      have hpF : p.1 < pref.length := by omega
      exact ⟨pref[p.1]'hpF, List.getElem_mem hpF, hpref_tags p.1 hpF⟩
    have hcnt_drop : 0 < ((cur.drop kSort).map Prod.fst).count p.1 := by
      rw [List.count_pos_iff, List.mem_map]
      exact ⟨p, hp_drop, rfl⟩
    have hadd : (cur.map Prod.fst).count p.1 =
        (pref.map Prod.fst).count p.1 + ((cur.drop kSort).map Prod.fst).count p.1 := by
      conv_lhs => rw [hcur_split, List.map_append, List.count_append]
    omega
  have hcomb_sort : sorted.Pairwise (kdLE dim) := by
    rw [List.pairwise_append]
    refine ⟨?_, sortTagged_pairwise dim _, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact (kdLE_iff dim _ _).mpr (Or.inl (by rw [hpref_tags i hi, hpref_tags j hj]; exact hij))
    · intro a ha b hb
      rw [List.mem_iff_getElem] at ha
      rcases ha with ⟨i, hi, rfl⟩
      have hbi := hsuff_ge b hb
      exact (kdLE_iff dim _ _).mpr (Or.inl (by rw [hpref_tags i hi]; omega))
  have hlen_sorted : sorted.length = cur.length := hcomb_perm.length_eq
  have hstep_eq : parallelKDTreeStepSkipPrefix dim m cur = updateTags m sorted := by
    dsimp only [parallelKDTreeStepSkipPrefix]
    change sorted.take (fullTreeSize m) ++ (sorted.drop (fullTreeSize m)).mapIdx
      (fun r p ↦ (updateTagAt cur.length m (fullTreeSize m + r) p.1, p.2)) = updateTags m sorted
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_mapIdx, List.length_drop,
        length_updateTags]
      omega
    · intro i h1 h2
      rw [getElem_updateTags]
      have hiS : i < sorted.length := by simpa using h2
      by_cases hiF : i < fullTreeSize m
      · have hiT : i < (sorted.take (fullTreeSize m)).length := by rw [List.length_take]; omega
        simp only [updateTagAt, hiF, ↓reduceIte]
        rw [List.getElem_append_left hiT, List.getElem_take]
      · have htake_len : (sorted.take (fullTreeSize m)).length = fullTreeSize m := by
          rw [List.length_take]; omega
        have hidx_eq : fullTreeSize m + (i - fullTreeSize m) = i := by omega
        rw [List.getElem_append_right (by omega : (sorted.take (fullTreeSize m)).length ≤ i),
          List.getElem_mapIdx]
        simp only [List.getElem_drop, htake_len, hidx_eq, hlen_sorted]
  exact ⟨hcomb_inv, hcomb_sort, hstep_eq⟩

/-- **Section 7.1 Prefix-Skipping Optimization Correctness (Sharp Repair)** (`main.tex:859-861`):
in step `l`, skipping the first `sortSkipCount l` (`0` for `l = 0`, `F(l - 1)` for `l ≥ 1`)
elements during sorting and skipping the first `F(l)` elements during tag updating preserves
the settled prefix in place and yields a valid left-balanced round-robin k-d tree permuting
`pts`. -/
theorem parallelKDTreeBuildSkipPrefix_correct {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) :
    List.Perm (parallelKDTreeBuildSkipPrefix hk pts) pts ∧
    IsRoundRobinKDTree hk (parallelKDTreeBuildSkipPrefix hk pts) := by
  let dim := roundRobinDim hk
  have hinv_all : ∀ m ≤ numLevels pts.length,
      StepInv dim pts m (runParallelStepsSkipPrefix dim (pts.map (0, ·)) m) ∧
      ∀ (j : ℕ), j < sortSkipCount m →
        ∃ hj' : j < (runParallelStepsSkipPrefix dim (pts.map (0, ·)) m).length,
          ((runParallelStepsSkipPrefix dim (pts.map (0, ·)) m)[j]'hj').1 = j := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨stepInv_init dim pts, ?_⟩
      intro j hj; simp [sortSkipCount] at hj
    | succ m ih =>
      have hm_lt : m < numLevels pts.length := by omega
      rcases ih (by omega) with ⟨hprev_inv, hprev_pref⟩
      have hprop := skipPrefix_step_properties hm_lt hprev_inv hprev_pref
      rcases hprop with ⟨hcomb_inv, hcomb_sort, hstep_eq⟩
      have hnext_inv : StepInv dim pts (m + 1)
          (runParallelStepsSkipPrefix dim (pts.map (0, ·)) (m + 1)) := by
        change StepInv dim pts (m + 1) (parallelKDTreeStepSkipPrefix dim m _)
        rw [hstep_eq]
        exact stepInv_updateTags hm_lt hcomb_inv hcomb_sort
      refine ⟨hnext_inv, ?_⟩
      intro j hjF
      have hj_len : j < (runParallelStepsSkipPrefix dim (pts.map (0, ·)) (m + 1)).length := by
        have := hnext_inv.1.length_eq
        simp only [List.length_map] at this
        have hFm_lt := fullTreeSize_lt_of_lt_numLevels hm_lt
        have hj' : j < fullTreeSize m := hjF
        omega
      refine ⟨hj_len, ?_⟩
      let sorted :=
        (runParallelStepsSkipPrefix dim (pts.map (0, ·)) m).take (sortSkipCount m) ++
        sortTagged dim
          ((runParallelStepsSkipPrefix dim (pts.map (0, ·)) m).drop (sortSkipCount m))
      have hj_upd : j < (updateTags m sorted).length := by
        simpa only [runParallelStepsSkipPrefix, hstep_eq] using hj_len
      have hget : ((runParallelStepsSkipPrefix dim (pts.map (0, ·)) (m + 1))[j]'hj_len).1 =
          ((updateTags m sorted)[j]'hj_upd).1 := by
        simp only [runParallelStepsSkipPrefix, hstep_eq, sorted]
      rw [hget, getElem_updateTags]
      have hj' : j < fullTreeSize m := hjF
      simp only [updateTagAt, hj', ↓reduceIte]
      have hobs := observation_order dim hm_lt hcomb_inv.2.1 hcomb_sort
      rcases hobs.2.1 j hj' with ⟨_, htag⟩
      exact htag
  by_cases h0 : pts.length = 0
  · have hnil : pts = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    refine ⟨List.Perm.refl [], ?_⟩
    rw [isRoundRobinKDTree_iff, isKDTree_iff]
    intro s u hs
    simp [parallelKDTreeBuildSkipPrefix, runParallelStepsSkipPrefix] at hs
  · have hN : 0 < pts.length := Nat.pos_of_ne_zero h0
    have hL : numLevels pts.length = (numLevels pts.length - 1) + 1 := by
      have := numLevels_pos hN; omega
    have hm_lt : numLevels pts.length - 1 < numLevels pts.length := by omega
    rcases hinv_all (numLevels pts.length - 1) (by omega) with ⟨hprev_inv, hprev_pref⟩
    have hprop := skipPrefix_step_properties hm_lt hprev_inv hprev_pref
    rcases hprop with ⟨hcomb_inv, hcomb_sort, hstep_eq⟩
    have hfinal := final_sort_valid hN hcomb_inv hcomb_sort
    have hout : runParallelStepsSkipPrefix (roundRobinDim hk) (pts.map (0, ·))
          (numLevels pts.length) =
        (runParallelStepsSkipPrefix dim (pts.map (0, ·)) (numLevels pts.length - 1)).take
          (sortSkipCount (numLevels pts.length - 1)) ++
        sortTagged dim
          ((runParallelStepsSkipPrefix dim (pts.map (0, ·)) (numLevels pts.length - 1)).drop
            (sortSkipCount (numLevels pts.length - 1))) := by
      conv_lhs => rw [hL]
      change parallelKDTreeStepSkipPrefix dim (numLevels pts.length - 1) _ = _
      rw [hstep_eq, hfinal.2.1]
    simp only [parallelKDTreeBuildSkipPrefix, hout]
    exact ⟨hfinal.2.2.1, (isRoundRobinKDTree_iff hk _).mpr hfinal.2.2.2⟩

/-- **Formalization Note Counterexample (Section 7.1, `main.tex:859-861`)**:
omitting the sort on the first `F(l)` elements during step `l` (rather than `F(l - 1)` for
`l ≥ 1`) violates the k-d tree invariant already on the two 1D points `[10, 5]`: after step `0`,
the root point `10` (tagged `0`) sits at index `1` and the left-child point `5` (tagged `1`)
sits at index `0`, so skipping index `0` during step `1`'s sort leaves `[5, 10]` with left
child `10 > 5`. -/
theorem skipFl_sort_counterexample :
    ∃ (pts : List (Fin 1 → ℤ)),
      pts.length = 2 ∧
      ¬ IsRoundRobinKDTree (by norm_num : 0 < 1)
        (parallelKDTreeBuildSkipFl (by norm_num : 0 < 1) pts) := by
  let p0 : Fin 1 → ℤ := fun _ ↦ 10
  let p1 : Fin 1 → ℤ := fun _ ↦ 5
  have hlog2 : Nat.log 2 2 = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)))
      (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
  have hL2 : numLevels 2 = 2 := by
    rw [numLevels_eq_log_succ (by omega), hlog2]
  have hss1 : ssFormula 2 1 = 1 := by
    rw [ssFormula_eq_subtreeSize, subtreeSize_eq_one_add_children (by omega)]
    have hl1 : lChild 1 = 3 := rfl
    have hr1 : rChild 1 = 4 := rfl
    rw [hl1, hr1, subtreeSize_eq_zero_of_le (by omega), subtreeSize_eq_zero_of_le (by omega)]
  have hstep0 :
      parallelKDTreeStepSkipFl (roundRobinDim (by norm_num : 0 < 1)) 0 [(0, p0), (0, p1)] =
        [(1, p1), (0, p0)] := by
    have hsort :
        sortTagged (roundRobinDim (by norm_num : 0 < 1)) [(0, p0), (0, p1)] =
          [(0, p1), (0, p0)] := by
      set xs := sortTagged (roundRobinDim (by norm_num : 0 < 1)) [(0, p0), (0, p1)]
      have hperm : List.Perm xs [(0, p0), (0, p1)] := sortTagged_perm _ _
      have hord : xs.Pairwise (kdLE (roundRobinDim (by norm_num : 0 < 1))) :=
        sortTagged_pairwise _ _
      have hlen := hperm.length_eq
      rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · simp at hlen
      · simp at hlen
      · have ha : a ∈ [(0, p0), (0, p1)] := hperm.mem_iff.mp (by simp)
        have hb : b ∈ [(0, p0), (0, p1)] := hperm.mem_iff.mp (by simp)
        have hne : p0 ≠ p1 := fun h ↦ by
          have := congrFun h 0
          simp [p0, p1] at this
        have hcnt := hperm.count_eq (0, p0)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp [hne] at hcnt
        · exfalso
          have hle := (kdLE_iff _ _ _).mp ((List.pairwise_cons.mp hord).1 (0, p1) (by simp))
          rcases hle with hlt | ⟨_, hcoord⟩
          · omega
          · simp [p0, p1] at hcoord
        · rfl
        · simp [hne.symm] at hcnt
      · simp at hlen
    have hsb : sbFormula 2 0 0 = 0 := by rw [sbFormula_of_le 2 0 0 (by omega), fullTreeSize_zero]
    simp only [parallelKDTreeStepSkipFl, fullTreeSize_zero, List.take_zero, List.drop_zero,
      List.nil_append, hsort, List.length_cons, List.length_nil, Nat.reduceAdd, List.mapIdx_cons,
      List.mapIdx_nil, Nat.zero_add]
    rw [updateTagAt_of_lt_pivot (by rw [fullTreeSize_zero]) (by rw [hsb, lChild_zero, hss1]; omega),
      updateTagAt_of_eq_pivot (by rw [fullTreeSize_zero]; omega)
        (by rw [hsb, lChild_zero, hss1]),
      lChild_zero]
  have hstep1 :
      parallelKDTreeStepSkipFl (roundRobinDim (by norm_num : 0 < 1)) 1 [(1, p1), (0, p0)] =
        [(1, p1), (1, p0)] := by
    have hsb : sbFormula 2 0 1 = 1 := by
      rw [sbFormula_of_le 2 0 1 (by rw [fullTreeSize_one]; omega), fullTreeSize_one]
    have hsort1 :
        sortTagged (roundRobinDim (by norm_num : 0 < 1)) [(0, p0)] = [(0, p0)] :=
      List.perm_singleton.mp (sortTagged_perm _ _)
    simp only [parallelKDTreeStepSkipFl, fullTreeSize_one, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, hsort1, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.mapIdx_cons, List.mapIdx_nil,
      Nat.add_zero]
    rw [updateTagAt_of_lt_pivot (by rw [fullTreeSize_one]) (by rw [hsb, lChild_zero, hss1]; omega),
      lChild_zero]
  have hout : parallelKDTreeBuildSkipFl (by norm_num : 0 < 1) [p0, p1] = [p1, p0] := by
    have hL : numLevels ([p0, p1]).length = 2 := hL2
    simp only [parallelKDTreeBuildSkipFl, hL, runParallelStepsSkipFl, List.map_cons,
      List.map_nil, hstep0, hstep1]
  refine ⟨[p0, p1], rfl, ?_⟩
  rw [hout, isRoundRobinKDTree_iff, isKDTree_iff]
  intro hkd
  have h := (hkd 0 1 (by simp) (by simp)).1 InSubtree.refl
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, p0, p1] at h
  omega

end Papers.arxiv_2211_00120
