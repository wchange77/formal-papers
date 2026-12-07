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

public import Papers.arxiv_2512_18238.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy & Expectation Approximations, Lemma 1, Propositions 2 and 3 (`arXiv:2512.18238`)

Formalization of Section 5 (`main.tex:273-332`) and Appendix A.2–A.4 (`main.tex:735-765`) of
*"Sync Without Guesswork: Incomplete Time Series Alignment"* (`arXiv:2512.18238`).

## Main definitions

- `cliqueMaxIndex`: maximum row index `max_{i ∈ [1, m], r' ∈ G} r'[i]` across a clique `G`
  (`lemma 1`, `main.tex:325`).
- `takeClique`: sequential maximal-clique prefix extraction on a candidate list (`main.tex:282`).
- `greedyCompose`: Greedy-based time series composing strategy (`main.tex:280-309`).
- `expectationFutureFull`, `expectationFutureConf`, `expectationScoreFull`, `expectationScore`,
  `expectationCompose`: Expectation-based composing strategy (`main.tex:319-328`).

## Main results

- `lemma_1_conflict_index_bound` and `lemma_1_not_conflicts_of_gt_max_add_beta`: Lemma 1
  (`lemma 1`, `main.tex:324-326, 753-754`).
- `greedyCompose_isMaximalPacking` and `proposition_2_greedy_ratio`: Proposition 2
  (`main.tex:313-316, 735-751`), together with `proposition_2_greedy_ratio_theoretical`.
- `expectationScoreFull_eq_expectationScore_add_const`: proof that restricting future tuples to
  those conflicting with `G` shifts every score in `G` by a constant (`main.tex:323`).
- `expectationCompose_isMaximalPacking` and `proposition_3_expectation_ratio`: Proposition 3
  (`main.tex:330-332, 755-765`), together with `proposition_3_expectation_ratio_theoretical`.
-/

public section

namespace Papers.arxiv_2512_18238

section LemmaOne

variable {n m : ℕ}

/-- Maximum row index `max_{i ∈ [1, m], r' ∈ G} r'[i]` appearing in a tuple set `G`
(`lemma 1`, `main.tex:325`). -/
@[nolint defsWithUnderscore]
def cliqueMaxIndex (G : Finset (AlignedTuple n m)) : ℕ :=
  G.sup fun g ↦ (Finset.univ : Finset (Fin m)).sup fun i ↦ (g i).1

/-- Every coordinate `(g i).1` of every `g ∈ G` is bounded above by `cliqueMaxIndex G`. -/
theorem coord_le_cliqueMaxIndex {G : Finset (AlignedTuple n m)} {g : AlignedTuple n m}
    (hg : g ∈ G) (i : Fin m) : (g i).1 ≤ cliqueMaxIndex G := by
  unfold cliqueMaxIndex
  calc (g i).1
      ≤ (Finset.univ : Finset (Fin m)).sup (fun j ↦ (g j).1) :=
        Finset.le_sup (f := fun j : Fin m ↦ (g j).1) (Finset.mem_univ i)
    _ ≤ G.sup (fun g' ↦ (Finset.univ : Finset (Fin m)).sup fun j ↦ (g' j).1) :=
        Finset.le_sup (f := fun g' ↦ (Finset.univ : Finset (Fin m)).sup fun j ↦ (g' j).1) hg

/-- **Lemma 1 (`lemma 1`, `main.tex:324-326, 753-754`)**: If a tuple `r` satisfying the position
constraint `Φ(r) ≤ β` conflicts with at least one tuple in `G`, then every column index of `r`
satisfies `r[i] ≤ cliqueMaxIndex G + β`. -/
theorem lemma_1_conflict_index_bound {β : ℕ}
    {G : Finset (AlignedTuple n m)} {r : AlignedTuple n m}
    (hr : SatisfiesPositionConstraint β r)
    (hconf : ∃ g ∈ G, Conflicts r g) :
    ∀ i : Fin m, (r i).1 ≤ cliqueMaxIndex G + β := by
  intro i
  obtain ⟨g, hg, hrg⟩ := hconf
  obtain ⟨k, hk⟩ := (conflicts_iff r g).1 hrg
  have hgk : (g k).1 ≤ cliqueMaxIndex G := coord_le_cliqueMaxIndex hg k
  have hdist : Nat.dist (r i).1 (r k).1 ≤ β :=
    natDist_le_of_satisfiesPositionConstraint hr i k
  have hrk : (r k).1 = (g k).1 := congrArg Fin.val hk
  rw [hrk] at hdist
  unfold Nat.dist at hdist
  omega

/-- Contrapositive form of **Lemma 1** (`main.tex:754`): if `r` satisfies the position constraint
`Φ(r) ≤ β` and has some coordinate `r[i] > cliqueMaxIndex G + β`, then `r` does not conflict
with any tuple in `G`. -/
theorem lemma_1_not_conflicts_of_gt_max_add_beta {β : ℕ}
    {G : Finset (AlignedTuple n m)} {r : AlignedTuple n m}
    (hr : SatisfiesPositionConstraint β r)
    (hgt : ∃ i : Fin m, cliqueMaxIndex G + β < (r i).1) :
    ∀ g ∈ G, ¬ Conflicts r g := by
  intro g hg hconf
  obtain ⟨i, hi⟩ := hgt
  have hle := lemma_1_conflict_index_bound hr ⟨g, hg, hconf⟩ i
  omega

end LemmaOne

section CliqueScan

variable {n m : ℕ}

/-- Greedily extends a pairwise-conflicting clique `G` with the maximal prefix of `rest` whose
elements conflict with every element currently in `G`, stopping right before the first
non-conflicting tuple (without dropping it; `main.tex:282`). -/
@[nolint defsWithUnderscore]
def takeClique (G : List (AlignedTuple n m)) :
    List (AlignedTuple n m) → List (AlignedTuple n m) × List (AlignedTuple n m)
  | [] => (G, [])
  | r :: xs =>
    if ∀ g ∈ G, Conflicts g r then
      takeClique (r :: G) xs
    else
      (G, r :: xs)

/-- `takeClique` on an empty remaining list returns `(G, [])`. -/
@[simp]
theorem takeClique_nil (G : List (AlignedTuple n m)) :
    takeClique G [] = (G, []) := by
  rfl

/-- `takeClique` absorbs a head tuple that conflicts with every element of `G`. -/
theorem takeClique_cons_of_forall (G : List (AlignedTuple n m))
    (r : AlignedTuple n m) (xs : List (AlignedTuple n m))
    (h : ∀ g ∈ G, Conflicts g r) :
    takeClique G (r :: xs) = takeClique (r :: G) xs := by
  rw [takeClique]
  split_ifs
  rfl

/-- `takeClique` stops before a head tuple that fails to conflict with some element of `G`. -/
theorem takeClique_cons_of_not_forall (G : List (AlignedTuple n m))
    (r : AlignedTuple n m) (xs : List (AlignedTuple n m))
    (h : ¬ ∀ g ∈ G, Conflicts g r) :
    takeClique G (r :: xs) = (G, r :: xs) := by
  rw [takeClique]
  split_ifs
  rfl

private theorem takeClique_length_sum (G rest : List (AlignedTuple n m)) :
    (takeClique G rest).1.length + (takeClique G rest).2.length = G.length + rest.length := by
  induction rest generalizing G with
  | nil => simp [takeClique]
  | cons r xs ih =>
    unfold takeClique
    split_ifs with h
    · have := ih (r :: G)
      simp only [List.length_cons] at this ⊢
      omega
    · simp

private theorem takeClique_subset_left (G rest : List (AlignedTuple n m)) :
    ∀ g ∈ G, g ∈ (takeClique G rest).1 := by
  induction rest generalizing G with
  | nil => intro g hg; simpa [takeClique] using hg
  | cons r xs ih =>
    intro g hg
    unfold takeClique
    split_ifs with h
    · exact ih (r :: G) g (List.mem_cons_of_mem r hg)
    · exact hg

private theorem takeClique_mem_iff (G rest : List (AlignedTuple n m)) (x : AlignedTuple n m) :
    x ∈ (takeClique G rest).1 ∨ x ∈ (takeClique G rest).2 ↔ x ∈ G ∨ x ∈ rest := by
  induction rest generalizing G with
  | nil => simp [takeClique]
  | cons r xs ih =>
    unfold takeClique
    split_ifs with h
    · rw [ih (r :: G)]
      simp only [List.mem_cons]
      tauto
    · rfl

private theorem takeClique_isClique (hm : 1 ≤ m) (G rest : List (AlignedTuple n m))
    (hG : ∀ g₁ ∈ G, ∀ g₂ ∈ G, Conflicts g₁ g₂) :
    ∀ g₁ ∈ (takeClique G rest).1, ∀ g₂ ∈ (takeClique G rest).1, Conflicts g₁ g₂ := by
  induction rest generalizing G with
  | nil => simpa [takeClique] using hG
  | cons r xs ih =>
    unfold takeClique
    split_ifs with h
    · refine ih (r :: G) ?_
      intro g₁ hg₁ g₂ hg₂
      rcases List.mem_cons.1 hg₁ with rfl | hg₁' <;>
        rcases List.mem_cons.1 hg₂ with rfl | hg₂'
      · exact conflicts_refl hm _
      · exact conflicts_symm (h g₂ hg₂')
      · exact h g₁ hg₁'
      · exact hG g₁ hg₁' g₂ hg₂'
    · exact hG

private theorem takeClique_tail_head_not_conflict (G rest : List (AlignedTuple n m))
    {f : AlignedTuple n m} {tail' : List (AlignedTuple n m)}
    (htail : (takeClique G rest).2 = f :: tail') :
    ∃ g ∈ (takeClique G rest).1, ¬ Conflicts g f := by
  induction rest generalizing G with
  | nil =>
    simp [takeClique] at htail
  | cons r xs ih =>
    unfold takeClique at htail ⊢
    split_ifs at htail ⊢ with h
    · exact ih (r :: G) htail
    · simp only [List.cons.injEq] at htail
      rcases htail with ⟨rfl, _⟩
      push Not at h
      exact h

private theorem takeClique_tail_length_lt (r₀ : AlignedTuple n m)
    (rest : List (AlignedTuple n m)) :
    (takeClique [r₀] rest).2.length < (r₀ :: rest).length := by
  have hsum := takeClique_length_sum [r₀] rest
  have hne : 1 ≤ (takeClique [r₀] rest).1.length := by
    have hmem : r₀ ∈ (takeClique [r₀] rest).1 := takeClique_subset_left [r₀] rest r₀ (by simp)
    exact List.length_pos_of_mem hmem
  simp only [List.length_cons, List.length_nil] at hsum ⊢
  omega

private theorem takeClique_filter_step (hm : 1 ≤ m) {k : ℕ}
    {rem : List (AlignedTuple n m)} {R_m : Finset (AlignedTuple n m)}
    {r₀ : AlignedTuple n m} {rest : List (AlignedTuple n m)}
    (hlen : rem.length ≤ k + 1)
    (hfeas : rem.filter (fun r ↦ decide (∀ y ∈ R_m, ¬ Conflicts r y)) = r₀ :: rest) :
    let res := takeClique [r₀] rest
    (∀ x, x ∈ res.1 ∨ x ∈ res.2 →
      x ∈ rem.filter (fun r ↦ decide (∀ y ∈ R_m, ¬ Conflicts r y))) ∧
    res.2.length ≤ k ∧
    (∀ g₁ ∈ res.1, ∀ g₂ ∈ res.1, Conflicts g₁ g₂) ∧
    (∀ r ∈ rem, (∀ y ∈ R_m, ¬ Conflicts r y) → r ∈ res.1 ∨ r ∈ res.2) := by
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun r hr hfree ↦ ?_⟩
  · rw [hfeas]
    have := (takeClique_mem_iff [r₀] rest x).1 hx
    simpa [List.mem_cons] using this
  · have h1 : (takeClique [r₀] rest).2.length < (r₀ :: rest).length :=
      takeClique_tail_length_lt r₀ rest
    have h2 : (r₀ :: rest).length ≤ rem.length := by
      rw [← hfeas]
      exact List.length_filter_le _ _
    omega
  · exact takeClique_isClique hm [r₀] rest (fun g₁ hg₁ g₂ hg₂ ↦ by
      simp only [List.mem_singleton] at hg₁ hg₂
      subst hg₁; subst hg₂
      exact conflicts_refl hm _)
  · have hr_feas : r ∈ rem.filter (fun r ↦ decide (∀ y ∈ R_m, ¬ Conflicts r y)) := by
      rw [List.mem_filter]
      exact ⟨hr, decide_eq_true hfree⟩
    rw [takeClique_mem_iff]
    rw [hfeas] at hr_feas
    simpa [List.mem_cons] using hr_feas

end CliqueScan

section GreedyStrategy

variable {n m : ℕ}

/-- Recursive clique-scanning Greedy composition (`main.tex:280-309`): iteratively extracts a
maximal pairwise-conflicting clique `G` of currently feasible candidates and adds a
maximum-weight tuple from `G` to `R_m`. -/
@[nolint defsWithUnderscore]
noncomputable def greedyComposeAux (W : AlignedTuple n m → ℝ)
    (R_m : Finset (AlignedTuple n m)) (rem : List (AlignedTuple n m)) :
    Finset (AlignedTuple n m) :=
  let feas := rem.filter fun r ↦ decide (∀ x ∈ R_m, ¬ Conflicts r x)
  match hfeas : feas with
  | [] => R_m
  | r₀ :: rest =>
    let res := takeClique [r₀] rest
    have hr₀ : r₀ ∈ res.1.toFinset :=
      List.mem_toFinset.2 (takeClique_subset_left [r₀] rest r₀ (by simp))
    let gStar := (Finset.exists_max_image res.1.toFinset W ⟨r₀, hr₀⟩).choose
    have _hdec : res.2.length < rem.length := by
      have h1 : res.2.length < (r₀ :: rest).length := takeClique_tail_length_lt r₀ rest
      have h2 : (r₀ :: rest).length ≤ rem.length := by
        rw [← hfeas]
        exact List.length_filter_le _ _
      omega
    greedyComposeAux W (insert gStar R_m) res.2
termination_by rem.length

/-- Greedy-based time series composing algorithm (`main.tex:280-309`) starting from `R_m = ∅`. -/
@[nolint defsWithUnderscore]
noncomputable def greedyCompose (W : AlignedTuple n m → ℝ)
    (rc : List (AlignedTuple n m)) : Finset (AlignedTuple n m) :=
  greedyComposeAux W ∅ rc

/-- `greedyComposeAux` terminates immediately when every remaining tuple conflicts with `R_m`. -/
theorem greedyComposeAux_eq_self_of_all_conflict (W : AlignedTuple n m → ℝ)
    (R_m : Finset (AlignedTuple n m)) (rem : List (AlignedTuple n m))
    (hall : ∀ r ∈ rem, ∃ x ∈ R_m, Conflicts r x) :
    greedyComposeAux W R_m rem = R_m := by
  have hnil : rem.filter (fun r ↦ decide (∀ x ∈ R_m, ¬ Conflicts r x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr hdec
    obtain ⟨x, hx, hconf⟩ := hall r hr
    exact of_decide_eq_true hdec x hx hconf
  conv_lhs => unfold greedyComposeAux
  dsimp only
  split
  · rfl
  next r₀ rest hcons =>
    rw [hnil] at hcons
    cases hcons

/-- Deterministic step equation for `greedyComposeAux` when the extracted clique has a strictly
unique weight maximizer `gStar`. -/
theorem greedyComposeAux_step_of_unique_max (W : AlignedTuple n m → ℝ)
    (R_m : Finset (AlignedTuple n m)) (rem : List (AlignedTuple n m))
    {r₀ gStar : AlignedTuple n m} {rest : List (AlignedTuple n m)}
    (hfeas : rem.filter (fun r ↦ decide (∀ x ∈ R_m, ¬ Conflicts r x)) = r₀ :: rest)
    (hgStar_mem : gStar ∈ (takeClique [r₀] rest).1)
    (huniq : ∀ g ∈ (takeClique [r₀] rest).1, g ≠ gStar → W g < W gStar) :
    greedyComposeAux W R_m rem =
      greedyComposeAux W (insert gStar R_m) (takeClique [r₀] rest).2 := by
  conv_lhs => unfold greedyComposeAux
  dsimp only
  split
  next hnil =>
    rw [hfeas] at hnil
    cases hnil
  next r₀' rest' hcons =>
    rw [hfeas] at hcons
    simp only [List.cons.injEq] at hcons
    rcases hcons with ⟨rfl, rfl⟩
    have hr₀ : r₀ ∈ (takeClique [r₀] rest).1.toFinset :=
      List.mem_toFinset.2 (takeClique_subset_left [r₀] rest r₀ (by simp))
    have hch_eq :
        (Finset.exists_max_image (takeClique [r₀] rest).1.toFinset W ⟨r₀, hr₀⟩).choose = gStar := by
      have hspec :=
        (Finset.exists_max_image (takeClique [r₀] rest).1.toFinset W ⟨r₀, hr₀⟩).choose_spec
      by_contra hne
      have hlt := huniq _ (List.mem_toFinset.1 hspec.1) hne
      have hge := hspec.2 gStar (List.mem_toFinset.2 hgStar_mem)
      linarith
    simp only [hch_eq]

/-- Deterministic first-step equation for `greedyCompose` on a nonempty candidate list whose
leading clique has a strictly unique weight maximizer `gStar`. -/
theorem greedyCompose_cons_of_unique_max (W : AlignedTuple n m → ℝ)
    (r₀ : AlignedTuple n m) (rest : List (AlignedTuple n m))
    {gStar : AlignedTuple n m}
    (hgStar_mem : gStar ∈ (takeClique [r₀] rest).1)
    (huniq : ∀ g ∈ (takeClique [r₀] rest).1, g ≠ gStar → W g < W gStar) :
    greedyCompose W (r₀ :: rest) =
      greedyComposeAux W {gStar} (takeClique [r₀] rest).2 := by
  unfold greedyCompose
  have hfeas : (r₀ :: rest).filter (fun r ↦ decide (∀ x ∈ (∅ : Finset (AlignedTuple n m)),
      ¬ Conflicts r x)) = r₀ :: rest := by
    simp
  simpa using greedyComposeAux_step_of_unique_max W ∅ (r₀ :: rest) hfeas hgStar_mem huniq

private theorem greedyComposeAux_spec (hm : 1 ≤ m) (W : AlignedTuple n m → ℝ) :
    ∀ k (rem : List (AlignedTuple n m)) (R_m : Finset (AlignedTuple n m)),
      rem.length ≤ k → PairwiseNonConflicting R_m →
      let R_out := greedyComposeAux W R_m rem
      R_m ⊆ R_out ∧
      R_out ⊆ R_m ∪ rem.toFinset ∧
      PairwiseNonConflicting R_out ∧
      (∀ r ∈ rem, ∃ x ∈ R_out, Conflicts x r) := by
  intro k
  induction k with
  | zero =>
    intro rem R_m hlen hnc
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hrem
    simp only [greedyComposeAux, List.filter_nil, List.toFinset_nil, Finset.union_empty]
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, hnc, fun _ h ↦ absurd h List.not_mem_nil⟩
  | succ k ih =>
    intro rem R_m hlen hnc
    dsimp only
    unfold greedyComposeAux
    dsimp only
    split
    next hfeas =>
      refine ⟨Finset.Subset.refl _, Finset.subset_union_left, hnc, fun r hr ↦ ?_⟩
      by_contra hnone
      push Not at hnone
      have hmem : r ∈ rem.filter (fun r ↦ decide (∀ x ∈ R_m, ¬ Conflicts r x)) := by
        rw [List.mem_filter]
        exact ⟨hr, decide_eq_true fun x hx hrx ↦ hnone x hx (conflicts_symm hrx)⟩
      rw [hfeas] at hmem
      exact List.not_mem_nil hmem
    next r₀ rest hfeas =>
      set res := takeClique [r₀] rest
      have hr₀ : r₀ ∈ res.1.toFinset :=
        List.mem_toFinset.2 (takeClique_subset_left [r₀] rest r₀ (by simp))
      set gStar := (Finset.exists_max_image res.1.toFinset W ⟨r₀, hr₀⟩).choose
      have hgStar_mem : gStar ∈ res.1 :=
        List.mem_toFinset.1 (Finset.exists_max_image res.1.toFinset W ⟨r₀, hr₀⟩).choose_spec.1
      obtain ⟨hres_sub_feas, hlen_tail, hclique, hpart⟩ := takeClique_filter_step hm hlen hfeas
      have hgStar_filt : gStar ∈ rem ∧ decide (∀ y ∈ R_m, ¬ Conflicts gStar y) = true :=
        List.mem_filter.1 (hres_sub_feas gStar (Or.inl hgStar_mem))
      have hgStar_rem : gStar ∈ rem := hgStar_filt.1
      have hgStar_free : ∀ x ∈ R_m, ¬ Conflicts gStar x := of_decide_eq_true hgStar_filt.2
      have hih := ih res.2 (insert gStar R_m) hlen_tail (hnc.insert hgStar_free)
      refine ⟨Finset.Subset.trans (Finset.subset_insert gStar R_m) hih.1, ?_, hih.2.2.1, ?_⟩
      · intro x hx
        have hx' := hih.2.1 hx
        rcases Finset.mem_union.1 hx' with hx_ins | hx_tail
        · rcases Finset.mem_insert.1 hx_ins with rfl | hx_Rm
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 hgStar_rem)
          · exact Finset.mem_union_left _ hx_Rm
        · have hxf := List.mem_filter.1 (hres_sub_feas x (Or.inr (List.mem_toFinset.1 hx_tail)))
          exact Finset.mem_union_right _ (List.mem_toFinset.2 hxf.1)
      · intro r hr
        by_cases hfree : ∀ x ∈ R_m, ¬ Conflicts r x
        · rcases hpart r hr hfree with hr_G | hr_tail
          · exact ⟨gStar, hih.1 (Finset.mem_insert_self gStar R_m),
              hclique gStar hgStar_mem r hr_G⟩
          · exact hih.2.2.2 r hr_tail
        · push Not at hfree
          obtain ⟨x, hxRm, hconf⟩ := hfree
          exact ⟨x, hih.1 (Finset.mem_insert_of_mem hxRm), conflicts_symm hconf⟩

/-- `greedyCompose W rc` produces a maximal pairwise non-conflicting packing in `rc.toFinset`
(`main.tex:736`). -/
theorem greedyCompose_isMaximalPacking (hm : 1 ≤ m) (W : AlignedTuple n m → ℝ)
    (rc : List (AlignedTuple n m)) :
    IsMaximalPacking rc.toFinset (greedyCompose W rc) := by
  have h := greedyComposeAux_spec hm W rc.length rc ∅ (le_refl _) pairwiseNonConflicting_empty
  rw [isMaximalPacking_iff]
  refine ⟨?_, h.2.2.1, fun r hr ↦ h.2.2.2 r (List.mem_toFinset.1 hr)⟩
  simpa [greedyCompose] using h.2.1

/-- **Proposition 2 (`main.tex:313-316, 735-751`)**: Given input time series data `D`, prediction
model `M`, weight parameters `wp`, fixed constraints `θ`, `β`, `δ`, and a candidate list `rc`
enumerating `R_c = candidateSet D θ β`, if `R_opt` is a nonempty exact alignment of size
`N = R_opt.card`, `wMin` and `wMax` bound the candidate tuple weights (`0 < wMin ≤ W(r) ≤ wMax`),
and the greedy alignment `R_m = greedyCompose (tupleWeight D wp) rc` satisfies the model
constraint `Δ(R_m, M) ≤ δ`, then `R_m` is feasible and its approximation ratio `ξ = W_G / W_O`
satisfies `⌈N / m⌉ · wMin / (N · wMax) ≤ W_G / W_O ≤ 1`. -/
theorem proposition_2_greedy_ratio
    (hm : 1 ≤ m)
    (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ)
    {rc : List (AlignedTuple n m)} (hrc : rc.toFinset = candidateSet D θ β)
    {R_opt : Finset (AlignedTuple n m)}
    (hopt : IsOptimalAlignment D M wp θ δ β R_opt)
    (hopt_ne : R_opt.Nonempty)
    {wMin wMax : ℝ} (hwMin_pos : 0 < wMin)
    (hwBounds : ∀ r ∈ candidateSet D θ β,
      wMin ≤ tupleWeight D wp r ∧ tupleWeight D wp r ≤ wMax)
    (hmodel : SatisfiesModelConstraint D M δ (greedyCompose (tupleWeight D wp) rc)) :
    IsFeasibleAlignment D M θ δ β (greedyCompose (tupleWeight D wp) rc) ∧
      ((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * wMin) / ((R_opt.card : ℝ) * wMax) ≤
        totalWeight D wp (greedyCompose (tupleWeight D wp) rc) /
          totalWeight D wp R_opt ∧
      totalWeight D wp (greedyCompose (tupleWeight D wp) rc) /
        totalWeight D wp R_opt ≤ 1 := by
  set R_m := greedyCompose (tupleWeight D wp) rc
  have hmax : IsMaximalPacking (candidateSet D θ β) R_m := by
    rw [← hrc]
    exact greedyCompose_isMaximalPacking hm (tupleWeight D wp) rc
  have hmax' := (isMaximalPacking_iff (candidateSet D θ β) R_m).1 hmax
  have hRm_feas : IsFeasibleAlignment D M θ δ β R_m := by
    rw [isFeasibleAlignment_iff]
    refine ⟨hmax'.2.1, fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hmax'.1 hr)).1,
      fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hmax'.1 hr)).2, hmodel⟩
  have hcard : ⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ ≤ R_m.card :=
    ceil_div_le_card_of_maximal_packing hm hmax
      hopt.feasible.subset_candidateSet hopt.feasible.pairwiseNonConflicting
  have hWG_lb : (⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * wMin ≤ totalWeight D wp R_m := by
    have h1 : (R_m.card : ℝ) * wMin ≤ totalWeight D wp R_m :=
      card_mul_le_totalWeight D wp fun r hr ↦ (hwBounds r (hmax'.1 hr)).1
    have h2 : (⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) ≤ (R_m.card : ℝ) := Nat.cast_le.2 hcard
    nlinarith
  have hWO_ub : totalWeight D wp R_opt ≤ (R_opt.card : ℝ) * wMax :=
    totalWeight_le_card_mul D wp fun r hr ↦ (hwBounds r (hopt.feasible.subset_candidateSet hr)).2
  have hWO_pos : 0 < totalWeight D wp R_opt := totalWeight_pos_of_nonempty D wp hopt_ne
  have hN_pos : (0 : ℝ) < (R_opt.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hopt_ne)
  have hwMax_pos : 0 < wMax := by
    obtain ⟨r₀, hr₀⟩ := hopt_ne
    have hb := hwBounds r₀ (hopt.feasible.subset_candidateSet hr₀)
    linarith
  have hden_pos : 0 < (R_opt.card : ℝ) * wMax := mul_pos hN_pos hwMax_pos
  refine ⟨hRm_feas, ?_, (div_le_one hWO_pos).2 (hopt.weight_le hRm_feas)⟩
  rw [div_le_div_iff₀ hden_pos hWO_pos]
  have hceil_nonneg : (0 : ℝ) ≤ (⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * wMin := by positivity
  calc ((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * wMin) * totalWeight D wp R_opt
      ≤ ((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * wMin) * ((R_opt.card : ℝ) * wMax) :=
        mul_le_mul_of_nonneg_left hWO_ub hceil_nonneg
    _ ≤ totalWeight D wp R_m * ((R_opt.card : ℝ) * wMax) :=
        mul_le_mul_of_nonneg_right hWG_lb (le_of_lt hden_pos)

/-- Specialization of **Proposition 2** to the theoretical weight bounds
`theoreticalMinWeight wp m β` and `theoreticalMaxWeight wp m` (`main.tex:315, 739-747`). -/
theorem proposition_2_greedy_ratio_theoretical
    (hm : 1 ≤ m)
    (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ)
    {rc : List (AlignedTuple n m)} (hrc : rc.toFinset = candidateSet D θ β)
    {R_opt : Finset (AlignedTuple n m)}
    (hopt : IsOptimalAlignment D M wp θ δ β R_opt)
    (hopt_ne : R_opt.Nonempty)
    (hmodel : SatisfiesModelConstraint D M δ (greedyCompose (tupleWeight D wp) rc)) :
    IsFeasibleAlignment D M θ δ β (greedyCompose (tupleWeight D wp) rc) ∧
      ((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * theoreticalMinWeight wp m β) /
          ((R_opt.card : ℝ) * theoreticalMaxWeight wp m) ≤
        totalWeight D wp (greedyCompose (tupleWeight D wp) rc) /
          totalWeight D wp R_opt ∧
      totalWeight D wp (greedyCompose (tupleWeight D wp) rc) /
        totalWeight D wp R_opt ≤ 1 :=
  proposition_2_greedy_ratio hm D M wp θ δ β hrc hopt hopt_ne
    (theoreticalMinWeight_pos wp m β)
    (fun r hr ↦ ⟨theoreticalMinWeight_le_tupleWeight D wp ((mem_candidateSet_iff D θ β r).1 hr).2,
      tupleWeight_le_theoreticalMaxWeight D wp r⟩)
    hmodel

end GreedyStrategy

section ExpectationStrategy

variable {n m : ℕ}

/-- Full future non-conflicting candidate list `E(g) = {r ∈ tail | r ≭ g}` (`main.tex:321`). -/
@[nolint defsWithUnderscore]
def expectationFutureFull (tail : List (AlignedTuple n m))
    (g : AlignedTuple n m) : List (AlignedTuple n m) :=
  tail.filter fun r ↦ decide (¬ Conflicts r g)

/-- Conflict-pruned future list `{r ∈ tail | r ≭ g ∧ ∃ g' ∈ G, r ≍ g'}` (`main.tex:323`). -/
@[nolint defsWithUnderscore]
def expectationFutureConf (G tail : List (AlignedTuple n m))
    (g : AlignedTuple n m) : List (AlignedTuple n m) :=
  tail.filter fun r ↦ decide (¬ Conflicts r g ∧ ∃ g' ∈ G, Conflicts r g')

/-- Full expectation score `W(g) + ∑_{r ∈ E(g)} W(r)` (`main.tex:321, 328`). -/
@[nolint defsWithUnderscore]
def expectationScoreFull (W : AlignedTuple n m → ℝ)
    (tail : List (AlignedTuple n m)) (g : AlignedTuple n m) : ℝ :=
  W g + ((expectationFutureFull tail g).map W).sum

/-- Pruned expectation score restricting `E(g)` to tuples conflicting with at least one
element of `G` (`main.tex:323, 328`). -/
@[nolint defsWithUnderscore]
def expectationScore (W : AlignedTuple n m → ℝ)
    (G tail : List (AlignedTuple n m)) (g : AlignedTuple n m) : ℝ :=
  W g + ((expectationFutureConf G tail g).map W).sum

/-- With no future candidates, `expectationScoreFull` reduces to `W g`. -/
@[simp]
theorem expectationScoreFull_nil (W : AlignedTuple n m → ℝ) (g : AlignedTuple n m) :
    expectationScoreFull W [] g = W g := by
  simp [expectationScoreFull, expectationFutureFull]

/-- With no future candidates, `expectationScore` reduces to `W g`. -/
@[simp]
theorem expectationScore_nil (W : AlignedTuple n m → ℝ)
    (G : List (AlignedTuple n m)) (g : AlignedTuple n m) :
    expectationScore W G [] g = W g := by
  simp [expectationScore, expectationFutureConf]

/-- A conflicting future tuple `r` adds `0` to `expectationScoreFull W [r] g`. -/
theorem expectationScoreFull_singleton_of_conflicts (W : AlignedTuple n m → ℝ)
    {r g : AlignedTuple n m} (h : Conflicts r g) :
    expectationScoreFull W [r] g = W g := by
  unfold expectationScoreFull expectationFutureFull
  simp [h]

/-- A non-conflicting future tuple `r` adds `W r` to `expectationScoreFull W [r] g`. -/
theorem expectationScoreFull_singleton_of_not_conflicts (W : AlignedTuple n m → ℝ)
    {r g : AlignedTuple n m} (h : ¬ Conflicts r g) :
    expectationScoreFull W [r] g = W g + W r := by
  unfold expectationScoreFull expectationFutureFull
  simp [h]

/-- Equivalence of full and `G`-conflict-pruned expectation scores (`main.tex:323`): tuples in
`tail` that conflict with no tuple in `G` contribute the exact same constant shift to every
`g ∈ G`, hence do not affect `argmax_{g ∈ G}`. -/
theorem expectationScoreFull_eq_expectationScore_add_const
    (W : AlignedTuple n m → ℝ) (G tail : List (AlignedTuple n m))
    {g : AlignedTuple n m} (hg : g ∈ G) :
    expectationScoreFull W tail g =
      expectationScore W G tail g +
        ((tail.filter fun r ↦ decide (∀ g' ∈ G, ¬ Conflicts r g')).map W).sum := by
  unfold expectationScoreFull expectationScore expectationFutureFull expectationFutureConf
  suffices h :
      ((tail.filter fun r ↦ decide (¬ Conflicts r g)).map W).sum =
        ((tail.filter fun r ↦ decide (¬ Conflicts r g ∧ ∃ g' ∈ G, Conflicts r g')).map W).sum +
        ((tail.filter fun r ↦ decide (∀ g' ∈ G, ¬ Conflicts r g')).map W).sum by
    linarith
  induction tail with
  | nil => simp
  | cons r xs ih =>
    simp only [List.filter_cons]
    by_cases hrg : Conflicts r g
    · have h1 : decide (¬ Conflicts r g) = false := decide_eq_false (not_not.2 hrg)
      have h2 : decide (¬ Conflicts r g ∧ ∃ g' ∈ G, Conflicts r g') = false :=
        decide_eq_false fun h ↦ h.1 hrg
      have h3 : decide (∀ g' ∈ G, ¬ Conflicts r g') = false :=
        decide_eq_false fun h ↦ h g hg hrg
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have h1 : decide (¬ Conflicts r g) = true := decide_eq_true hrg
      by_cases hex : ∃ g' ∈ G, Conflicts r g'
      · have h2 : decide (¬ Conflicts r g ∧ ∃ g' ∈ G, Conflicts r g') = true :=
          decide_eq_true ⟨hrg, hex⟩
        have h3 : decide (∀ g' ∈ G, ¬ Conflicts r g') = false := by
          refine decide_eq_false fun hall ↦ ?_
          obtain ⟨g', hg', hconf⟩ := hex
          exact hall g' hg' hconf
        simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
        linarith
      · have h2 : decide (¬ Conflicts r g ∧ ∃ g' ∈ G, Conflicts r g') = false :=
          decide_eq_false fun h ↦ hex h.2
        have h3 : decide (∀ g' ∈ G, ¬ Conflicts r g') = true := by
          refine decide_eq_true fun g' hg' hconf ↦ hex ⟨g', hg', hconf⟩
        simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
        linarith

/-- Comparing pruned `expectationScore` on `G` is identical to comparing `expectationScoreFull`
(`main.tex:323`). -/
theorem expectationScore_le_iff_full (W : AlignedTuple n m → ℝ)
    (G tail : List (AlignedTuple n m)) {g₁ g₂ : AlignedTuple n m}
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    expectationScore W G tail g₁ ≤ expectationScore W G tail g₂ ↔
      expectationScoreFull W tail g₁ ≤ expectationScoreFull W tail g₂ := by
  rw [expectationScoreFull_eq_expectationScore_add_const W G tail hg₁,
    expectationScoreFull_eq_expectationScore_add_const W G tail hg₂]
  constructor <;> intro h <;> linarith

/-- Recursive clique-scanning Expectation composition (`main.tex:319-328`): at each feasible
clique `G`, selects `g* ∈ G` maximizing `expectationScore W G tail`. -/
@[nolint defsWithUnderscore]
noncomputable def expectationComposeAux (W : AlignedTuple n m → ℝ)
    (R_m : Finset (AlignedTuple n m)) (rem : List (AlignedTuple n m)) :
    Finset (AlignedTuple n m) :=
  let feas := rem.filter fun r ↦ decide (∀ x ∈ R_m, ¬ Conflicts r x)
  match hfeas : feas with
  | [] => R_m
  | r₀ :: rest =>
    let res := takeClique [r₀] rest
    have hr₀ : r₀ ∈ res.1.toFinset :=
      List.mem_toFinset.2 (takeClique_subset_left [r₀] rest r₀ (by simp))
    let gStar :=
      (Finset.exists_max_image res.1.toFinset (expectationScore W res.1 res.2) ⟨r₀, hr₀⟩).choose
    have _hdec : res.2.length < rem.length := by
      have h1 : res.2.length < (r₀ :: rest).length := takeClique_tail_length_lt r₀ rest
      have h2 : (r₀ :: rest).length ≤ rem.length := by
        rw [← hfeas]
        exact List.length_filter_le _ _
      omega
    expectationComposeAux W (insert gStar R_m) res.2
termination_by rem.length

/-- Expectation-based time series composing algorithm (`main.tex:319-328`) starting from `∅`. -/
@[nolint defsWithUnderscore]
noncomputable def expectationCompose (W : AlignedTuple n m → ℝ)
    (rc : List (AlignedTuple n m)) : Finset (AlignedTuple n m) :=
  expectationComposeAux W ∅ rc

private theorem expectationComposeAux_spec (hm : 1 ≤ m) (W : AlignedTuple n m → ℝ) :
    ∀ k (rem : List (AlignedTuple n m)) (R_m : Finset (AlignedTuple n m)),
      rem.length ≤ k → PairwiseNonConflicting R_m →
      let R_out := expectationComposeAux W R_m rem
      R_m ⊆ R_out ∧
      R_out ⊆ R_m ∪ rem.toFinset ∧
      PairwiseNonConflicting R_out ∧
      (∀ r ∈ rem, ∃ x ∈ R_out, Conflicts x r) := by
  intro k
  induction k with
  | zero =>
    intro rem R_m hlen hnc
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hrem
    simp only [expectationComposeAux, List.filter_nil, List.toFinset_nil, Finset.union_empty]
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, hnc, fun _ h ↦ absurd h List.not_mem_nil⟩
  | succ k ih =>
    intro rem R_m hlen hnc
    dsimp only
    unfold expectationComposeAux
    dsimp only
    split
    next hfeas =>
      refine ⟨Finset.Subset.refl _, Finset.subset_union_left, hnc, fun r hr ↦ ?_⟩
      by_contra hnone
      push Not at hnone
      have hmem : r ∈ rem.filter (fun r ↦ decide (∀ x ∈ R_m, ¬ Conflicts r x)) := by
        rw [List.mem_filter]
        exact ⟨hr, decide_eq_true fun x hx hrx ↦ hnone x hx (conflicts_symm hrx)⟩
      rw [hfeas] at hmem
      exact List.not_mem_nil hmem
    next r₀ rest hfeas =>
      set res := takeClique [r₀] rest
      have hr₀ : r₀ ∈ res.1.toFinset :=
        List.mem_toFinset.2 (takeClique_subset_left [r₀] rest r₀ (by simp))
      set gStar :=
        (Finset.exists_max_image res.1.toFinset (expectationScore W res.1 res.2) ⟨r₀, hr₀⟩).choose
      have hgStar_mem : gStar ∈ res.1 :=
        List.mem_toFinset.1
          (Finset.exists_max_image res.1.toFinset
            (expectationScore W res.1 res.2) ⟨r₀, hr₀⟩).choose_spec.1
      obtain ⟨hres_sub_feas, hlen_tail, hclique, hpart⟩ := takeClique_filter_step hm hlen hfeas
      have hgStar_filt : gStar ∈ rem ∧ decide (∀ y ∈ R_m, ¬ Conflicts gStar y) = true :=
        List.mem_filter.1 (hres_sub_feas gStar (Or.inl hgStar_mem))
      have hgStar_rem : gStar ∈ rem := hgStar_filt.1
      have hgStar_free : ∀ x ∈ R_m, ¬ Conflicts gStar x := of_decide_eq_true hgStar_filt.2
      have hih := ih res.2 (insert gStar R_m) hlen_tail (hnc.insert hgStar_free)
      refine ⟨Finset.Subset.trans (Finset.subset_insert gStar R_m) hih.1, ?_, hih.2.2.1, ?_⟩
      · intro x hx
        have hx' := hih.2.1 hx
        rcases Finset.mem_union.1 hx' with hx_ins | hx_tail
        · rcases Finset.mem_insert.1 hx_ins with rfl | hx_Rm
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 hgStar_rem)
          · exact Finset.mem_union_left _ hx_Rm
        · have hxf := List.mem_filter.1 (hres_sub_feas x (Or.inr (List.mem_toFinset.1 hx_tail)))
          exact Finset.mem_union_right _ (List.mem_toFinset.2 hxf.1)
      · intro r hr
        by_cases hfree : ∀ x ∈ R_m, ¬ Conflicts r x
        · rcases hpart r hr hfree with hr_G | hr_tail
          · exact ⟨gStar, hih.1 (Finset.mem_insert_self gStar R_m),
              hclique gStar hgStar_mem r hr_G⟩
          · exact hih.2.2.2 r hr_tail
        · push Not at hfree
          obtain ⟨x, hxRm, hconf⟩ := hfree
          exact ⟨x, hih.1 (Finset.mem_insert_of_mem hxRm), conflicts_symm hconf⟩

/-- `expectationCompose W rc` produces a maximal pairwise non-conflicting packing in
`rc.toFinset` (`main.tex:756`). -/
theorem expectationCompose_isMaximalPacking (hm : 1 ≤ m) (W : AlignedTuple n m → ℝ)
    (rc : List (AlignedTuple n m)) :
    IsMaximalPacking rc.toFinset (expectationCompose W rc) := by
  have h := expectationComposeAux_spec hm W rc.length rc ∅ (le_refl _) pairwiseNonConflicting_empty
  rw [isMaximalPacking_iff]
  refine ⟨?_, h.2.2.1, fun r hr ↦ h.2.2.2 r (List.mem_toFinset.1 hr)⟩
  simpa [expectationCompose] using h.2.1

/-- Decomposition of the last selection round of `expectationComposeAux` (`main.tex:756-764`). -/
private theorem expectationComposeAux_last_round (hm : 1 ≤ m) (W : AlignedTuple n m → ℝ) :
    ∀ k (rem : List (AlignedTuple n m)) (R_m : Finset (AlignedTuple n m)),
      rem.length ≤ k → PairwiseNonConflicting R_m →
      R_m.card < (expectationComposeAux W R_m rem).card →
      ∃ (R_prev : Finset (AlignedTuple n m)) (G tail : List (AlignedTuple n m))
        (eLast : AlignedTuple n m),
        R_m ⊆ R_prev ∧
        PairwiseNonConflicting R_prev ∧
        expectationComposeAux W R_m rem = insert eLast R_prev ∧
        eLast ∉ R_prev ∧
        eLast ∈ G ∧
        (∀ r ∈ rem, (∀ x ∈ R_prev, ¬ Conflicts r x) → r ∈ G ∨ r ∈ tail) ∧
        (∀ r ∈ tail, r ∈ rem ∧ Conflicts r eLast) ∧
        (∀ f tail', tail = f :: tail' → ∃ g₀ ∈ G, ¬ Conflicts g₀ f) ∧
        (∀ g ∈ G, g ∈ rem ∧
          expectationScore W G tail g ≤ expectationScore W G tail eLast) := by
  intro k
  induction k with
  | zero =>
    intro rem R_m hlen _ hlt
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hrem
    simp [expectationComposeAux] at hlt
  | succ k ih =>
    intro rem R_m hlen hnc hlt
    generalize hdef : expectationComposeAux W R_m rem = R_out at hlt ⊢
    unfold expectationComposeAux at hdef
    dsimp only at hdef
    split at hdef
    · subst hdef
      exact absurd hlt (lt_irrefl _)
    next r₀ rest hfeas =>
      subst hdef
      set res := takeClique [r₀] rest
      have hr₀ : r₀ ∈ res.1.toFinset :=
        List.mem_toFinset.2 (takeClique_subset_left [r₀] rest r₀ (by simp))
      set gStar :=
        (Finset.exists_max_image res.1.toFinset (expectationScore W res.1 res.2) ⟨r₀, hr₀⟩).choose
      have hgStar_spec :=
        (Finset.exists_max_image res.1.toFinset
          (expectationScore W res.1 res.2) ⟨r₀, hr₀⟩).choose_spec
      have hgStar_mem : gStar ∈ res.1 := List.mem_toFinset.1 hgStar_spec.1
      obtain ⟨hres_sub_feas, hlen_tail, hclique, hpart⟩ := takeClique_filter_step hm hlen hfeas
      have hgStar_filt : gStar ∈ rem ∧ decide (∀ y ∈ R_m, ¬ Conflicts gStar y) = true :=
        List.mem_filter.1 (hres_sub_feas gStar (Or.inl hgStar_mem))
      have hgStar_free : ∀ x ∈ R_m, ¬ Conflicts gStar x := of_decide_eq_true hgStar_filt.2
      have hgStar_not_Rm : gStar ∉ R_m := fun h ↦ hgStar_free gStar h (conflicts_refl hm gStar)
      set R_next := insert gStar R_m
      have hnext_nc : PairwiseNonConflicting R_next := hnc.insert hgStar_free
      have hnext_spec := expectationComposeAux_spec hm W res.2.length res.2 R_next
        (le_refl _) hnext_nc
      by_cases hmore : R_next.card < (expectationComposeAux W R_next res.2).card
      · obtain ⟨R_prev, G, tail, eLast, hsub_prev, hprev_nc, hout_eq, heLast_not, heLast_G,
            hrem_cov, htail_conf, htail_head, hG_max⟩ :=
          ih res.2 R_next hlen_tail hnext_nc hmore
        refine ⟨R_prev, G, tail, eLast,
          Finset.Subset.trans (Finset.subset_insert gStar R_m) hsub_prev,
          hprev_nc, hout_eq, heLast_not, heLast_G, ?_, ?_, htail_head, ?_⟩
        · intro r hr hfree_prev
          have hfree_Rm : ∀ x ∈ R_m, ¬ Conflicts r x :=
            fun x hx ↦ hfree_prev x (hsub_prev (Finset.mem_insert_of_mem hx))
          rcases hpart r hr hfree_Rm with hr_G | hr_tail
          · have hconf : Conflicts r gStar := hclique r hr_G gStar hgStar_mem
            exact absurd hconf (hfree_prev gStar (hsub_prev (Finset.mem_insert_self gStar R_m)))
          · exact hrem_cov r hr_tail hfree_prev
        · intro r hr
          obtain ⟨hr_tail, hconf⟩ := htail_conf r hr
          exact ⟨(List.mem_filter.1 (hres_sub_feas r (Or.inr hr_tail))).1, hconf⟩
        · intro g hg
          obtain ⟨hg_tail, hsc⟩ := hG_max g hg
          exact ⟨(List.mem_filter.1 (hres_sub_feas g (Or.inr hg_tail))).1, hsc⟩
      · have hcard_eq : (expectationComposeAux W R_next res.2).card = R_next.card :=
          le_antisymm (not_lt.1 hmore) (Finset.card_le_card hnext_spec.1)
        have hout_eq : expectationComposeAux W R_next res.2 = R_next :=
          (Finset.eq_of_subset_of_card_le hnext_spec.1 (le_of_eq hcard_eq)).symm
        refine ⟨R_m, res.1, res.2, gStar, Finset.Subset.refl _, hnc, hout_eq,
          hgStar_not_Rm, hgStar_mem, ?_, ?_, ?_, ?_⟩
        · intro r hr hfree_Rm
          exact hpart r hr hfree_Rm
        · intro r hr_tail
          have hr_filt : r ∈ rem ∧ decide (∀ y ∈ R_m, ¬ Conflicts r y) = true :=
            List.mem_filter.1 (hres_sub_feas r (Or.inr hr_tail))
          have hr_rem : r ∈ rem := hr_filt.1
          have hr_free_Rm : ∀ x ∈ R_m, ¬ Conflicts r x := of_decide_eq_true hr_filt.2
          obtain ⟨x, hx_out, hxr⟩ := hnext_spec.2.2.2 r hr_tail
          rw [hout_eq] at hx_out
          rcases Finset.mem_insert.1 hx_out with rfl | hx_Rm
          · exact ⟨hr_rem, conflicts_symm hxr⟩
          · exact absurd (conflicts_symm hxr) (hr_free_Rm x hx_Rm)
        · intro f tail' htail
          exact takeClique_tail_head_not_conflict [r₀] rest htail
        · intro g hg
          have hg_feas := hres_sub_feas g (Or.inl hg)
          exact ⟨(List.mem_filter.1 hg_feas).1,
            hgStar_spec.2 g (List.mem_toFinset.2 hg)⟩

/-- Helper lemma: if `f ∈ l` and `0 ≤ W x` for all `x ∈ l`, then `W f ≤ (l.map W).sum`. -/
private theorem le_list_map_sum_of_mem {α : Type*} (W : α → ℝ)
    {l : List α} {f : α} (hf : f ∈ l) (hW : ∀ x ∈ l, 0 ≤ W x) :
    W f ≤ (l.map W).sum := by
  induction l with
  | nil => exact absurd hf List.not_mem_nil
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hf with rfl | hfx
    · have hxs : 0 ≤ (xs.map W).sum :=
        List.sum_nonneg fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact hW x (List.mem_cons_of_mem f hx)
      linarith
    · have ha : 0 ≤ W a := hW a (List.mem_cons_self ..)
      have hle := ih hfx fun x hx ↦ hW x (List.mem_cons_of_mem a hx)
      linarith

/-- **Proposition 3 (`main.tex:330-332, 755-765`)**: Given input time series data `D`, prediction
model `M`, weight parameters `wp`, fixed constraints `θ`, `β`, `δ`, and a candidate list `rc`
enumerating `R_c = candidateSet D θ β`, if `R_opt` is a nonempty exact alignment of size
`N = R_opt.card`, `wMin` and `wMax` bound the candidate tuple weights (`0 < wMin ≤ W(r) ≤ wMax`),
and the expectation alignment `R_m = expectationCompose (tupleWeight D wp) rc` satisfies the
model constraint `Δ(R_m, M) ≤ δ`, then `R_m` is feasible and its approximation ratio
`ξ = W_E / W_O` satisfies
`min(((⌈N/m⌉ + 1) · wMin) / (N · wMax), (⌈N/m⌉ · wMin) / ((N - 1) · wMax + wMin)) ≤ W_E / W_O`
and `W_E / W_O ≤ 1`. -/
theorem proposition_3_expectation_ratio
    (hm : 1 ≤ m)
    (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ)
    {rc : List (AlignedTuple n m)} (hrc : rc.toFinset = candidateSet D θ β)
    {R_opt : Finset (AlignedTuple n m)}
    (hopt : IsOptimalAlignment D M wp θ δ β R_opt)
    (hopt_ne : R_opt.Nonempty)
    {wMin wMax : ℝ} (hwMin_pos : 0 < wMin)
    (hwBounds : ∀ r ∈ candidateSet D θ β,
      wMin ≤ tupleWeight D wp r ∧ tupleWeight D wp r ≤ wMax)
    (hmodel : SatisfiesModelConstraint D M δ (expectationCompose (tupleWeight D wp) rc)) :
    IsFeasibleAlignment D M θ δ β (expectationCompose (tupleWeight D wp) rc) ∧
      min ((((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) + 1) * wMin) / ((R_opt.card : ℝ) * wMax))
          (((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * wMin) /
            (((R_opt.card : ℝ) - 1) * wMax + wMin)) ≤
        totalWeight D wp (expectationCompose (tupleWeight D wp) rc) /
          totalWeight D wp R_opt ∧
      totalWeight D wp (expectationCompose (tupleWeight D wp) rc) /
        totalWeight D wp R_opt ≤ 1 := by
  set W := tupleWeight D wp
  set R_m := expectationCompose W rc
  set N := R_opt.card
  set q := ⌈(N : ℝ) / (m : ℝ)⌉₊
  have hmax : IsMaximalPacking (candidateSet D θ β) R_m := by
    rw [← hrc]
    exact expectationCompose_isMaximalPacking hm W rc
  have hmax' := (isMaximalPacking_iff (candidateSet D θ β) R_m).1 hmax
  have hRm_feas : IsFeasibleAlignment D M θ δ β R_m := by
    rw [isFeasibleAlignment_iff]
    refine ⟨hmax'.2.1, fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hmax'.1 hr)).1,
      fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hmax'.1 hr)).2, hmodel⟩
  have hcard : q ≤ R_m.card :=
    ceil_div_le_card_of_maximal_packing hm hmax
      hopt.feasible.subset_candidateSet hopt.feasible.pairwiseNonConflicting
  have hWO_pos : 0 < totalWeight D wp R_opt := totalWeight_pos_of_nonempty D wp hopt_ne
  have hN_pos_nat : 1 ≤ N := Finset.card_pos.2 hopt_ne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hq_pos_nat : 1 ≤ q := by
    have hdiv_pos : (0 : ℝ) < (N : ℝ) / (m : ℝ) := div_pos hN_pos hm_pos
    exact Nat.ceil_pos.2 hdiv_pos
  have hq_le_N : q ≤ N := by
    rw [Nat.ceil_le]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_self (le_of_lt hN_pos) hm1
  have hwMin_le_wMax : wMin ≤ wMax := by
    obtain ⟨r₀, hr₀⟩ := hopt_ne
    have hb := hwBounds r₀ (hopt.feasible.subset_candidateSet hr₀)
    linarith
  have hwMax_pos : 0 < wMax := lt_of_lt_of_le hwMin_pos hwMin_le_wMax
  have hWO_ub : totalWeight D wp R_opt ≤ (N : ℝ) * wMax :=
    totalWeight_le_card_mul D wp fun r hr ↦ (hwBounds r (hopt.feasible.subset_candidateSet hr)).2
  have hden1_pos : 0 < (N : ℝ) * wMax := mul_pos hN_pos hwMax_pos
  refine ⟨hRm_feas, ?_, (div_le_one hWO_pos).2 (hopt.weight_le hRm_feas)⟩
  -- Split into `q + 1 ≤ R_m.card` vs `R_m.card = q`.
  by_cases hgt : q + 1 ≤ R_m.card
  · refine le_trans (min_le_left _ _) ?_
    have hWE_lb : ((q : ℝ) + 1) * wMin ≤ totalWeight D wp R_m := by
      have h1 : (R_m.card : ℝ) * wMin ≤ totalWeight D wp R_m :=
        card_mul_le_totalWeight D wp fun r hr ↦ (hwBounds r (hmax'.1 hr)).1
      have h2 : (q : ℝ) + 1 ≤ (R_m.card : ℝ) := by exact_mod_cast hgt
      nlinarith
    rw [div_le_div_iff₀ hden1_pos hWO_pos]
    have hnum_nonneg : 0 ≤ ((q : ℝ) + 1) * wMin := by positivity
    calc (((q : ℝ) + 1) * wMin) * totalWeight D wp R_opt
        ≤ (((q : ℝ) + 1) * wMin) * ((N : ℝ) * wMax) :=
          mul_le_mul_of_nonneg_left hWO_ub hnum_nonneg
      _ ≤ totalWeight D wp R_m * ((N : ℝ) * wMax) :=
          mul_le_mul_of_nonneg_right hWE_lb (le_of_lt hden1_pos)
  · have hRm_eq_q : R_m.card = q := by omega
    have hRm_pos : 0 < R_m.card := by omega
    -- Extract the last round of `expectationCompose W rc`.
    obtain ⟨R_prev, G, tail, eLast, _, hprev_nc, hRm_ins, heLast_not, heLast_G,
        hrem_cov, htail_conf, htail_head, hG_max⟩ :=
      expectationComposeAux_last_round hm W rc.length rc ∅ (le_refl _)
        pairwiseNonConflicting_empty (by simpa [R_m, expectationCompose] using hRm_pos)
    have hRm_eq : R_m = insert eLast R_prev := hRm_ins
    have hprev_card : R_prev.card = q - 1 := by
      have hc := Finset.card_insert_of_notMem heLast_not
      rw [← hRm_eq, hRm_eq_q] at hc
      omega
    have hprev_sub : R_prev ⊆ candidateSet D θ β :=
      Finset.Subset.trans (hRm_eq ▸ Finset.subset_insert eLast R_prev) hmax'.1
    have hprev_lb : ((q - 1 : ℕ) : ℝ) * wMin ≤ totalWeight D wp R_prev := by
      rw [← hprev_card]
      exact card_mul_le_totalWeight D wp fun r hr ↦ (hwBounds r (hprev_sub hr)).1
    have heLast_rc : eLast ∈ candidateSet D θ β :=
      hmax'.1 (hRm_eq ▸ Finset.mem_insert_self eLast R_prev)
    have hWE_eq : totalWeight D wp R_m = tupleWeight D wp eLast + totalWeight D wp R_prev := by
      rw [hRm_eq, totalWeight_insert D wp heLast_not]
    -- Since every `r ∈ tail` conflicts with `eLast`, `expectationFutureConf G tail eLast = []`.
    have heLast_future_empty : expectationFutureConf G tail eLast = [] := by
      unfold expectationFutureConf
      rw [List.filter_eq_nil_iff]
      intro r hr
      simp [(htail_conf r hr).2]
    have heLast_score : expectationScore W G tail eLast = W eLast := by
      simp [expectationScore, heLast_future_empty]
    cases htail_eq : tail with
    | nil =>
      -- Case 1 (`main.tex:758-760`): `eLast` is in the last `G` (`tail = []`).
      refine le_trans (min_le_right _ _) ?_
      -- Show `∃ s* ∈ R_opt` not conflicting with `R_prev` (since `(q - 1) * m < N`).
      have hqm_lt : R_prev.card * m < R_opt.card := by
        rw [hprev_card]
        have hlt_real : ((q - 1 : ℕ) : ℝ) < (N : ℝ) / (m : ℝ) := by
          have hq_pred : q - 1 < q := Nat.sub_lt hq_pos_nat Nat.zero_lt_one
          exact (Nat.lt_ceil).1 hq_pred
        have hlt_mul : ((q - 1 : ℕ) : ℝ) * (m : ℝ) < (N : ℝ) := (lt_div_iff₀ hm_pos).1 hlt_real
        exact_mod_cast hlt_mul
      have hrem_opt : ∃ sStar ∈ R_opt, ∀ x ∈ R_prev, ¬ Conflicts sStar x := by
        by_contra hnone
        push Not at hnone
        have hcover : R_opt ⊆ R_prev.biUnion (fun x ↦ R_opt.filter fun t ↦ Conflicts x t) := by
          intro t ht
          obtain ⟨x, hx, htx⟩ := hnone t ht
          exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨ht, conflicts_symm htx⟩⟩
        have hle : R_opt.card ≤ R_prev.card * m := by
          calc R_opt.card
              ≤ (R_prev.biUnion (fun x ↦ R_opt.filter fun t ↦ Conflicts x t)).card :=
                Finset.card_le_card hcover
            _ ≤ ∑ x ∈ R_prev, (R_opt.filter fun t ↦ Conflicts x t).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ R_prev, m := Finset.sum_le_sum fun x _ ↦
                card_conflicting_le_of_pairwiseNonConflicting hopt.feasible.pairwiseNonConflicting x
            _ = R_prev.card * m := by simp
        omega
      obtain ⟨sStar, hsStar_opt, hsStar_free⟩ := hrem_opt
      have hsStar_rc : sStar ∈ rc :=
        List.mem_toFinset.1 (hrc.symm ▸ hopt.feasible.subset_candidateSet hsStar_opt)
      have hsStar_G : sStar ∈ G := by
        have h := hrem_cov sStar hsStar_rc hsStar_free
        rw [htail_eq] at h
        exact h.resolve_right List.not_mem_nil
      have hsStar_le_eLast : W sStar ≤ W eLast := by
        have hsc := (hG_max sStar hsStar_G).2
        rw [heLast_score, htail_eq] at hsc
        simpa [expectationScore, expectationFutureConf] using hsc
      have hWO_sStar_ub : totalWeight D wp R_opt ≤ ((N - 1 : ℕ) : ℝ) * wMax + W eLast := by
        have hsplit : totalWeight D wp R_opt = W sStar + totalWeight D wp (R_opt.erase sStar) := by
          rw [totalWeight_eq_sum, totalWeight_eq_sum, Finset.add_sum_erase _ _ hsStar_opt]
        have herase_card : (R_opt.erase sStar).card = N - 1 := Finset.card_erase_of_mem hsStar_opt
        have herase_ub : totalWeight D wp (R_opt.erase sStar) ≤ ((N - 1 : ℕ) : ℝ) * wMax := by
          rw [← herase_card]
          exact totalWeight_le_card_mul D wp fun r hr ↦
            (hwBounds r (hopt.feasible.subset_candidateSet (Finset.mem_of_mem_erase hr))).2
        linarith
      have hWE_eLast_lb : ((q - 1 : ℕ) : ℝ) * wMin + W eLast ≤ totalWeight D wp R_m := by
        linarith
      have heLast_ge_wMin : wMin ≤ W eLast := (hwBounds eLast heLast_rc).1
      have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq_pos_nat, Nat.cast_one]
      have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN_pos_nat, Nat.cast_one]
      have hden2_pos : 0 < ((N : ℝ) - 1) * wMax + wMin := by
        have hN1_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
          linarith
        nlinarith
      have hq_le_N_real : (q : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hq_le_N
      rw [div_le_div_iff₀ hden2_pos hWO_pos]
      have hcross :
          ((q : ℝ) * wMin) * (((N : ℝ) - 1) * wMax + W eLast) ≤
            (((q : ℝ) - 1) * wMin + W eLast) * (((N : ℝ) - 1) * wMax + wMin) := by
        have hdiff_nonneg :
            0 ≤ (W eLast - wMin) * (((N : ℝ) - 1) * wMax - ((q : ℝ) - 1) * wMin) := by
          refine mul_nonneg (by linarith) ?_
          have h1 : (q : ℝ) - 1 ≤ (N : ℝ) - 1 := by linarith
          have h2 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos_nat
            linarith
          nlinarith
        linarith
      have hq_wMin_nonneg : 0 ≤ (q : ℝ) * wMin := by positivity
      calc ((q : ℝ) * wMin) * totalWeight D wp R_opt
          ≤ ((q : ℝ) * wMin) * (((N : ℝ) - 1) * wMax + W eLast) := by
            rw [hN1_cast] at hWO_sStar_ub
            exact mul_le_mul_of_nonneg_left hWO_sStar_ub hq_wMin_nonneg
        _ ≤ (((q : ℝ) - 1) * wMin + W eLast) * (((N : ℝ) - 1) * wMax + wMin) := hcross
        _ ≤ totalWeight D wp R_m * (((N : ℝ) - 1) * wMax + wMin) := by
            rw [hq1_cast] at hWE_eLast_lb
            exact mul_le_mul_of_nonneg_right hWE_eLast_lb (le_of_lt hden2_pos)
    | cons f tail' =>
      -- Case 2 (`main.tex:762-764`): `eLast` is not in the last `G` (`tail = f :: tail'`).
      refine le_trans (min_le_left _ _) ?_
      obtain ⟨g₀, hg₀_G, hg₀_not_f⟩ := htail_head f tail' htail_eq
      have hf_in_tail : f ∈ tail := by rw [htail_eq]; exact List.mem_cons_self ..
      have hf_conf_eLast : Conflicts f eLast := (htail_conf f hf_in_tail).2
      have hf_rc : f ∈ candidateSet D θ β :=
        hrc ▸ List.mem_toFinset.2 (htail_conf f hf_in_tail).1
      have hg₀_rc : g₀ ∈ candidateSet D θ β :=
        hrc ▸ List.mem_toFinset.2 (hG_max g₀ hg₀_G).1
      have hf_in_future : f ∈ expectationFutureConf G tail g₀ := by
        unfold expectationFutureConf
        rw [List.mem_filter]
        refine ⟨hf_in_tail, decide_eq_true ⟨fun hc ↦ hg₀_not_f (conflicts_symm hc),
          eLast, heLast_G, hf_conf_eLast⟩⟩
      have hWf_le_sum : W f ≤ ((expectationFutureConf G tail g₀).map W).sum :=
        le_list_map_sum_of_mem W hf_in_future fun x _ ↦ tupleWeight_nonneg D wp x
      have heLast_ge_2wMin : 2 * wMin ≤ W eLast := by
        have hsc := (hG_max g₀ hg₀_G).2
        rw [heLast_score] at hsc
        have hWg₀ : wMin ≤ W g₀ := (hwBounds g₀ hg₀_rc).1
        have hWf : wMin ≤ W f := (hwBounds f hf_rc).1
        unfold expectationScore at hsc
        linarith
      have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq_pos_nat, Nat.cast_one]
      have hWE_lb : ((q : ℝ) + 1) * wMin ≤ totalWeight D wp R_m := by
        rw [hq1_cast] at hprev_lb
        linarith
      rw [div_le_div_iff₀ hden1_pos hWO_pos]
      have hnum_nonneg : 0 ≤ ((q : ℝ) + 1) * wMin := by positivity
      calc (((q : ℝ) + 1) * wMin) * totalWeight D wp R_opt
          ≤ (((q : ℝ) + 1) * wMin) * ((N : ℝ) * wMax) :=
            mul_le_mul_of_nonneg_left hWO_ub hnum_nonneg
        _ ≤ totalWeight D wp R_m * ((N : ℝ) * wMax) :=
            mul_le_mul_of_nonneg_right hWE_lb (le_of_lt hden1_pos)

/-- Specialization of **Proposition 3** to the theoretical weight bounds
`theoreticalMinWeight wp m β` and `theoreticalMaxWeight wp m` (`main.tex:330-332`). -/
theorem proposition_3_expectation_ratio_theoretical
    (hm : 1 ≤ m)
    (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ)
    {rc : List (AlignedTuple n m)} (hrc : rc.toFinset = candidateSet D θ β)
    {R_opt : Finset (AlignedTuple n m)}
    (hopt : IsOptimalAlignment D M wp θ δ β R_opt)
    (hopt_ne : R_opt.Nonempty)
    (hmodel : SatisfiesModelConstraint D M δ (expectationCompose (tupleWeight D wp) rc)) :
    IsFeasibleAlignment D M θ δ β (expectationCompose (tupleWeight D wp) rc) ∧
      min ((((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) + 1) * theoreticalMinWeight wp m β) /
            ((R_opt.card : ℝ) * theoreticalMaxWeight wp m))
          (((⌈(R_opt.card : ℝ) / (m : ℝ)⌉₊ : ℝ) * theoreticalMinWeight wp m β) /
            (((R_opt.card : ℝ) - 1) * theoreticalMaxWeight wp m +
              theoreticalMinWeight wp m β)) ≤
        totalWeight D wp (expectationCompose (tupleWeight D wp) rc) /
          totalWeight D wp R_opt ∧
      totalWeight D wp (expectationCompose (tupleWeight D wp) rc) /
        totalWeight D wp R_opt ≤ 1 :=
  proposition_3_expectation_ratio hm D M wp θ δ β hrc hopt hopt_ne
    (theoreticalMinWeight_pos wp m β)
    (fun r hr ↦ ⟨theoreticalMinWeight_le_tupleWeight D wp ((mem_candidateSet_iff D θ β r).1 hr).2,
      tupleWeight_le_theoreticalMaxWeight D wp r⟩)
    hmodel

end ExpectationStrategy

end Papers.arxiv_2512_18238

end
