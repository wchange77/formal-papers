module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Finite Time Privacy Preserving Quantized Average Consensus
   with Transmission Stopping", arXiv:2207.08244 (v1), https://arxiv.org/abs/2207.08244.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08244.Defs
public import Papers.arxiv_2207_08244.Invariants

/-!
# Lemma 2: Counterexample at `k₀ = 0` and Sharp Repair for `k₀ ≥ Dmax + 1`

This module formalizes Lemma 2 (`\label{second_lemma}`, `main.tex:640-644`) of `arXiv:2207.08244v1`:

1. **Counterexample at `k₀ = 0`** (`second_lemma_counterexample_at_zero`): on the 2-vertex
   bidirectional cycle `Fin 2` (`maxOutDegree = 1`), every vertex with nonzero `zPost` at `k₀ = 0`
   holds a leading mass, yet privacy substate injections for `k ≤ D.maxOutDegree` force further
   mass transmissions and trigger `etc2Cond` at `k = 1`, violating silence at
   `k = 1 ≥ Fintype.card (Fin 2) - 1`.
2. **Sharp repaired Lemma 2** (`second_lemma_repaired`): once all substate injections have finished
   (`Dmax + 1 ≤ k₀`), if every node with nonzero `zPost` at step `k₀` holds a leading mass
   `(z*, y*)`, then:
   - no mass transmissions (`mTrFlag`) occur for any `k ≥ k₀`, and `(zPost, yPost)` remains fixed;
   - `etc2Cond` never holds for any `k ≥ k₀ + 1`;
   - within `Fintype.card V` broadcast steps (for all `k ≥ k₀ + Fintype.card V`), every node
     satisfies `(zs j, ys j) = (z*, y*)`, reaches `HasReachedConsensus`, and satisfies `IsSilent`.
3. **Sharp denominator-factor identity** (`eq_alpha_z_y_relation_of_all_leading`): expresses
   `c * z* = n * (Dmax + 2)` and `c * y* = (Dmax + 2) * ∑ yInit` where `c` is the number of nodes
   holding nonzero mass at `k₀`.

## Main declarations

- `Papers.arxiv_2207_08244.second_lemma_counterexample_at_zero`
- `Papers.arxiv_2207_08244.eq_alpha_z_y_relation_of_all_leading`
- `Papers.arxiv_2207_08244.second_lemma_repaired`

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Lemma 2 (`\label{second_lemma}`, lines 640-644):
    `second_lemma_counterexample_at_zero`, `second_lemma_repaired`

## Formalization Notes

See `README.md#formalization-notes` for the `k₀ ≥ D.maxOutDegree + 1` hypothesis needed in Lemma 2
and the exact
`k ≥ k₀ + 1` / `k₀ + Fintype.card V` bounds (vs. `k ≥ k₀` and `n - 1` steps in `main.tex:642-643`).
-/

public section

namespace Papers.arxiv_2207_08244

section CounterexampleAtZero

private def finTwoCycle : Digraph (Fin 2) :=
  Digraph.ofArcSet {(0, 1), (1, 0)}

private lemma finTwoCycle_adj (u v : Fin 2) : finTwoCycle.Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [finTwoCycle]

private lemma finTwoCycle_outDegree (u : Fin 2) : finTwoCycle.outDegree u = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  fin_cases u <;> dsimp
  · have h : Finset.univ.filter (fun w : Fin 2 ↦ finTwoCycle.Adj 0 w) = {1} := by
      ext w; fin_cases w <;> simp [finTwoCycle_adj]
    rw [h, Finset.card_singleton]
  · have h : Finset.univ.filter (fun w : Fin 2 ↦ finTwoCycle.Adj 1 w) = {0} := by
      ext w; fin_cases w <;> simp [finTwoCycle_adj]
    rw [h, Finset.card_singleton]

private lemma finTwoCycle_maxOutDegree : finTwoCycle.maxOutDegree = 1 := by
  rw [Digraph.maxOutDegree_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun u _ ↦ ?_
    rw [finTwoCycle_outDegree u]
  · calc
      1 = finTwoCycle.outDegree 0 := (finTwoCycle_outDegree 0).symm
      _ ≤ Finset.univ.sup finTwoCycle.outDegree := Finset.le_sup (Finset.mem_univ (0 : Fin 2))

private lemma finTwoCycle_rrNext_zero (outOrder : OutOrder finTwoCycle) (r : ℕ) :
    rrNext finTwoCycle outOrder 0 r = 1 := by
  have hpos : 0 < finTwoCycle.outDegree 0 := by rw [finTwoCycle_outDegree]; omega
  have hadj := rrNext_adj outOrder hpos r
  rw [finTwoCycle_adj] at hadj
  have hlt : (rrNext finTwoCycle outOrder 0 r).val < 2 := (rrNext finTwoCycle outOrder 0 r).isLt
  have hne : (rrNext finTwoCycle outOrder 0 r).val ≠ 0 := fun h ↦
    hadj (Fin.ext h).symm
  ext; dsimp; omega

private lemma finTwoCycle_rrNext_one (outOrder : OutOrder finTwoCycle) (r : ℕ) :
    rrNext finTwoCycle outOrder 1 r = 0 := by
  have hpos : 0 < finTwoCycle.outDegree 1 := by rw [finTwoCycle_outDegree]; omega
  have hadj := rrNext_adj outOrder hpos r
  rw [finTwoCycle_adj] at hadj
  have hlt : (rrNext finTwoCycle outOrder 1 r).val < 2 := (rrNext finTwoCycle outOrder 1 r).isLt
  have hne : (rrNext finTwoCycle outOrder 1 r).val ≠ 1 := fun h ↦
    hadj (Fin.ext h).symm
  ext; dsimp; omega

private def ceUy : Fin 2 → ℕ → ℤ
  | 0, 0 => -3
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, _ + 3 => 0
  | 1, s => nonPrivateUy 1 (-3) s

private def ceUz : Fin 2 → ℕ → ℕ :=
  fun _ ↦ canonicalUz 1

private lemma ceUy_0_zero : ceUy 0 0 = -3 := rfl
private lemma ceUy_0_one : ceUy 0 1 = 1 := rfl
private lemma ceUy_1_zero : ceUy 1 0 = -3 := nonPrivateUy_of_le (by omega)
private lemma ceUy_1_one : ceUy 1 1 = -3 := nonPrivateUy_of_le (by omega)
private lemma ceUz_eq_one (i : Fin 2) (s : ℕ) (hs : s ≤ 2) : ceUz i s = 1 :=
  canonicalUz_of_le hs

private lemma ceValidPrivateZero : IsValidPrivateSubstates 1 0 (ceUy 0) (ceUz 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    match s with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | _ + 3 => rfl
  · intro s hs; exact canonicalUz_of_le hs
  · intro s hs; exact canonicalUz_of_gt hs
  · decide
  · intro s s' hs hs' hne
    interval_cases s <;> interval_cases s' <;> simp_all [ceUy]
  · intro s hs
    interval_cases s <;> simp [ceUy]

/-- Counterexample showing that Lemma 2 (`\label{second_lemma}`, `main.tex:640-644`) fails at
`k₀ = 0`: on `Fin 2` (`maxOutDegree = 1`), all nonzero masses at `k₀ = 0` are leading masses,
yet `etc2Cond` triggers at `k = 1` and `k = 2`, and transmissions do not stop by `k = 2` (or
`k = n - 1 = 1`). -/
theorem second_lemma_counterexample_at_zero :
    ∃ (D : Digraph (Fin 2)) (outOrder : OutOrder D) (Vp Vc : Set (Fin 2))
      (yInit : Fin 2 → ℤ) (uy : Fin 2 → ℕ → ℤ) (uz : Fin 2 → ℕ → ℕ),
      2 ≤ Fintype.card (Fin 2) ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
        Disjoint Vp Vc ∧ Vp.Nonempty ∧ Vc.Nonempty ∧
        IsValidAssignment D.maxOutDegree Vp yInit uy uz ∧
        (∀ j : Fin 2, 0 < zPost D (algoExec D outOrder uy uz 0) j →
          IsLeadingMass D (algoExec D outOrder uy uz 0) j) ∧
        (∃ k ≥ 0, ∃ j : Fin 2, etc2Cond D (algoExec D outOrder uy uz k) j) ∧
        (∃ k ≥ 0 + (Fintype.card (Fin 2) - 1),
          ¬ IsSilent D uz (algoExec D outOrder uy uz k)) := by
  classical
  have hLoopless : finTwoCycle.IsLoopless := fun u hu ↦
    (finTwoCycle_adj u u).mp hu rfl
  have hSC : finTwoCycle.IsStronglyConnected := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ((finTwoCycle_adj 0 1).mpr (by decide))
    · exact .single ((finTwoCycle_adj 1 0).mpr (by decide))
    · exact .refl
  have outOrder : OutOrder finTwoCycle := fun j ↦ by
    have hdeg : Fintype.card (finTwoCycle.outNeighborSet j) = finTwoCycle.outDegree j := by
      rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
      simp
    exact (Fintype.equivFinOfCardEq hdeg).symm
  let Vp : Set (Fin 2) := {0}
  let Vc : Set (Fin 2) := {1}
  have hDisj : Disjoint Vp Vc := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    simp only [Vp, Vc, Set.mem_singleton_iff] at hx1 hx2
    omega
  let yInit : Fin 2 → ℤ := ![0, -3]
  have hAssign : IsValidAssignment finTwoCycle.maxOutDegree Vp yInit ceUy ceUz := by
    rw [isValidAssignment_def, finTwoCycle_maxOutDegree]
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : j = 0 := by simpa [Vp] using hj
      exact ceValidPrivateZero
    · have hi1 : i = 1 := by fin_cases i <;> simp_all [Vp]
      subst hi1
      exact isValidSubstates_nonPrivate 1 (-3)
  let st0 := algoExec finTwoCycle outOrder ceUy ceUz 0
  have hst0_eq : st0 = initState finTwoCycle ceUy ceUz := algoExec_zero _ _ _ _
  have hst0_yPost0 : yPost finTwoCycle st0 0 = -3 := by
    rw [yPost_eq_sum]; simp [hst0_eq, ceUy_0_zero]
  have hst0_yPost1 : yPost finTwoCycle st0 1 = -3 := by
    rw [yPost_eq_sum]; simp [hst0_eq, ceUy_1_zero]
  have hst0_zPost0 : zPost finTwoCycle st0 0 = 1 := by
    rw [zPost_eq_sum]; simp [hst0_eq, ceUz_eq_one 0 0 (by omega)]
  have hst0_zPost1 : zPost finTwoCycle st0 1 = 1 := by
    rw [zPost_eq_sum]; simp [hst0_eq, ceUz_eq_one 1 0 (by omega)]
  have hst0_yPost : ∀ v : Fin 2, yPost finTwoCycle st0 v = -3 := by
    intro v; fin_cases v <;> [exact hst0_yPost0; exact hst0_yPost1]
  have hst0_zPost : ∀ v : Fin 2, zPost finTwoCycle st0 v = 1 := by
    intro v; fin_cases v <;> [exact hst0_zPost0; exact hst0_zPost1]
  have hLead0 : ∀ j : Fin 2, 0 < zPost finTwoCycle st0 j →
      IsLeadingMass finTwoCycle st0 j := by
    intro j _
    rw [isLeadingMass_def]
    exact ⟨fun i ↦ by rw [hst0_zPost i, hst0_zPost j],
      fun l _ ↦ by rw [hst0_yPost l, hst0_yPost j]⟩
  have hm0_0 : mTrFlag finTwoCycle ceUz st0 0 := by
    rw [mTrFlag_def]; exact Or.inr (by simp [hst0_eq, ceUz_eq_one 0 1 (by omega)])
  have hm0_1 : mTrFlag finTwoCycle ceUz st0 1 := by
    rw [mTrFlag_def]; exact Or.inr (by simp [hst0_eq, ceUz_eq_one 1 1 (by omega)])
  have hinS0_10 : st0.inState 1 0 = some (-3, 1) := by
    rw [hst0_eq, initState_inState_of_adj ((finTwoCycle_adj 1 0).mpr (by decide)),
      ceUy_1_zero, ceUz_eq_one 1 0 (by omega)]
  have hinS0_01 : st0.inState 0 1 = some (-3, 1) := by
    rw [hst0_eq, initState_inState_of_adj ((finTwoCycle_adj 0 1).mpr (by decide)),
      ceUy_0_zero, ceUz_eq_one 0 0 (by omega)]
  have h0_zs0 : st0.zs 0 = 1 := by rw [hst0_eq, initState_zs, ceUz_eq_one 0 0 (by omega)]
  have h0_ys0 : st0.ys 0 = -3 := by rw [hst0_eq, initState_ys, ceUy_0_zero]
  have h0_zs1 : st0.zs 1 = 1 := by rw [hst0_eq, initState_zs, ceUz_eq_one 1 0 (by omega)]
  have h0_ys1 : st0.ys 1 = -3 := by rw [hst0_eq, initState_ys, ceUy_1_zero]
  have ht0_0 : triggerCond finTwoCycle st0 0 := by
    rw [triggerCond_def]
    refine ⟨1, (finTwoCycle_adj 1 0).mpr (by decide), Or.inr ?_⟩
    rw [rxState_some hinS0_10]; decide
  have ht0_1 : triggerCond finTwoCycle st0 1 := by
    rw [triggerCond_def]
    refine ⟨0, (finTwoCycle_adj 0 1).mpr (by decide), Or.inr ?_⟩
    rw [rxState_some hinS0_01]; decide
  have hnot_etc1_0 : ¬ etc1Cond finTwoCycle st0 0 := by
    rw [etc1Cond_def]; rintro ⟨i, hij, hlt⟩
    have hi1 : i = 1 := by fin_cases i <;> simp_all [finTwoCycle_adj]
    subst hi1
    rw [rxState_some hinS0_10, h0_zs0, h0_ys0, lexLt_def] at hlt
    omega
  have hnot_etc1_1 : ¬ etc1Cond finTwoCycle st0 1 := by
    rw [etc1Cond_def]; rintro ⟨i, hij, hlt⟩
    have hi0 : i = 0 := by fin_cases i <;> simp_all [finTwoCycle_adj]
    subst hi0
    rw [rxState_some hinS0_01, h0_zs1, h0_ys1, lexLt_def] at hlt
    omega
  have hnot_etc2_0 : ¬ etc2Cond finTwoCycle st0 0 := by
    rw [etc2Cond_def, etc1Pair_eq_self_of_not finTwoCycle st0 0 hnot_etc1_0,
      hst0_zPost0, hst0_yPost0, h0_zs0, h0_ys0, lexLt_def]
    omega
  have hnot_etc2_1 : ¬ etc2Cond finTwoCycle st0 1 := by
    rw [etc2Cond_def, etc1Pair_eq_self_of_not finTwoCycle st0 1 hnot_etc1_1,
      hst0_zPost1, hst0_yPost1, h0_zs1, h0_ys1, lexLt_def]
    omega
  have hns0_0 : nextStatePair finTwoCycle st0 0 = (1, -3) := by
    rw [nextStatePair_of_not_etc2 ht0_0 hnot_etc2_0,
      etc1Pair_eq_self_of_not finTwoCycle st0 0 hnot_etc1_0, h0_zs0, h0_ys0]
  have hns0_1 : nextStatePair finTwoCycle st0 1 = (1, -3) := by
    rw [nextStatePair_of_not_etc2 ht0_1 hnot_etc2_1,
      etc1Pair_eq_self_of_not finTwoCycle st0 1 hnot_etc1_1, h0_zs1, h0_ys1]
  have hnot_sbr0_0 : ¬ sBrFlag finTwoCycle st0 0 := by
    rw [sBrFlag_def]; exact fun h ↦ h.2.elim hnot_etc1_0 hnot_etc2_0
  have hnot_sbr0_1 : ¬ sBrFlag finTwoCycle st0 1 := by
    rw [sBrFlag_def]; exact fun h ↦ h.2.elim hnot_etc1_1 hnot_etc2_1
  let st1 := algoExec finTwoCycle outOrder ceUy ceUz 1
  have hst1_eq : st1 = algoStep finTwoCycle outOrder ceUy ceUz st0 := algoExec_succ _ _ _ _ 0
  have h1_inM_10 : st1.inMass 1 0 = some (-6, 2) := by
    have hr : rrNext finTwoCycle outOrder 1 (st0.rrPtr 1) = 0 :=
      finTwoCycle_rrNext_one outOrder _
    rw [hst1_eq, algoStep_inMass_pos hm0_1 hr, hst0_yPost1, hst0_zPost1,
      hst0_eq, initState_subCnt, ceUy_1_one, ceUz_eq_one 1 1 (by omega)]
    rfl
  have h1_inM_01 : st1.inMass 0 1 = some (-2, 2) := by
    have hr : rrNext finTwoCycle outOrder 0 (st0.rrPtr 0) = 1 :=
      finTwoCycle_rrNext_zero outOrder _
    rw [hst1_eq, algoStep_inMass_pos hm0_0 hr, hst0_yPost0, hst0_zPost0,
      hst0_eq, initState_subCnt, ceUy_0_one, ceUz_eq_one 0 1 (by omega)]
    rfl
  have h1_yBuf0 : st1.yBuf 0 = 0 := by rw [hst1_eq]; exact algoStep_yBuf_pos hm0_0
  have h1_zBuf0 : st1.zBuf 0 = 0 := by rw [hst1_eq]; exact algoStep_zBuf_pos hm0_0
  have h1_yBuf1 : st1.yBuf 1 = 0 := by rw [hst1_eq]; exact algoStep_yBuf_pos hm0_1
  have h1_zBuf1 : st1.zBuf 1 = 0 := by rw [hst1_eq]; exact algoStep_zBuf_pos hm0_1
  have h1_yPost0 : yPost finTwoCycle st1 0 = -6 := by
    rw [yPost_eq_sum, h1_yBuf0, Fin.sum_univ_two]
    simp [finTwoCycle_adj, h1_inM_10]
  have h1_zPost0 : zPost finTwoCycle st1 0 = 2 := by
    rw [zPost_eq_sum, h1_zBuf0, Fin.sum_univ_two]
    simp [finTwoCycle_adj, h1_inM_10]
  have h1_yPost1 : yPost finTwoCycle st1 1 = -2 := by
    rw [yPost_eq_sum, h1_yBuf1, Fin.sum_univ_two]
    simp [finTwoCycle_adj, h1_inM_01]
  have h1_zPost1 : zPost finTwoCycle st1 1 = 2 := by
    rw [zPost_eq_sum, h1_zBuf1, Fin.sum_univ_two]
    simp [finTwoCycle_adj, h1_inM_01]
  have h1_inS_01 : st1.inState 0 1 = none := by
    rw [hst1_eq]; exact algoStep_inState_neg fun h ↦ hnot_sbr0_0 h.1
  have h1_zs_1 : st1.zs 1 = 1 := by rw [hst1_eq, algoStep_zs, hns0_1]
  have h1_ys_1 : st1.ys 1 = -3 := by rw [hst1_eq, algoStep_ys, hns0_1]
  have h1_not_etc1_1 : ¬ etc1Cond finTwoCycle st1 1 := by
    rw [etc1Cond_def]; rintro ⟨i, hij, hlt⟩
    have hi0 : i = 0 := by fin_cases i <;> simp_all [finTwoCycle_adj]
    subst hi0
    rw [rxState_none h1_inS_01, h1_zs_1, lexLt_def] at hlt
    omega
  have h1_etc2_1 : etc2Cond finTwoCycle st1 1 := by
    rw [etc2Cond_def, etc1Pair_eq_self_of_not finTwoCycle st1 1 h1_not_etc1_1,
      h1_zs_1, h1_ys_1, h1_zPost1, h1_yPost1, lexLt_def]
    left; omega
  have hm1_1 : mTrFlag finTwoCycle ceUz st1 1 := by
    rw [mTrFlag_def]
    right
    have hsub1 : st1.subCnt 1 = 2 := by
      rw [hst1_eq, algoStep_subCnt_pos hm0_1, hst0_eq, initState_subCnt]
    rw [hsub1, ceUz_eq_one 1 2 (by omega)]
  refine ⟨finTwoCycle, outOrder, Vp, Vc, yInit, ceUy, ceUz, by decide, hLoopless, hSC, hDisj,
    ⟨0, by simp [Vp]⟩, ⟨1, by simp [Vc]⟩, hAssign, hLead0, ?_, ?_⟩
  · exact ⟨1, by omega, 1, h1_etc2_1⟩
  · refine ⟨1, by decide, ?_⟩
    rw [isSilent_def]
    intro hsil
    exact (hsil 1).1 hm1_1

end CounterexampleAtZero

section RepairedLemmaTwo

variable {V : Type*} [Fintype V]

private lemma zBuf_eq_zPost_of_not_trigger {D : Digraph V} {st : AlgoState V} {j : V}
    (ht : ¬ triggerCond D st j) : st.zBuf j = zPost D st j ∧ st.yBuf j = yPost D st j := by
  classical
  have hnoMass : ∀ i, D.Adj i j → st.inMass i j = none := fun i hij ↦ by
    by_contra hsome
    apply ht; rw [triggerCond_def]
    exact ⟨i, hij, Or.inl (Option.ne_none_iff_isSome.mp hsome)⟩
  constructor
  · rw [zPost_eq_sum, Finset.sum_eq_zero, add_zero]
    intro i _
    by_cases hij : D.Adj i j
    · simp only [hij, ↓reduceIte, hnoMass i hij]
    · simp only [hij, ↓reduceIte]
  · rw [yPost_eq_sum, Finset.sum_eq_zero, add_zero]
    intro i _
    by_cases hij : D.Adj i j
    · simp only [hij, ↓reduceIte, hnoMass i hij]
    · simp only [hij, ↓reduceIte]

private lemma lexLe_etc1Pair_of_bound {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {k : ℕ} {zStar : ℕ} {yStar : ℤ}
    (hzPos : 0 < zStar)
    (hBound : ∀ i : V, lexLe ((algoExec D outOrder uy uz k).zs i)
      ((algoExec D outOrder uy uz k).ys i) zStar yStar) (j : V) :
    lexLe (etc1Pair D (algoExec D outOrder uy uz k) j).1
      (etc1Pair D (algoExec D outOrder uy uz k) j).2 zStar yStar := by
  set st := algoExec D outOrder uy uz k
  by_cases h1 : etc1Cond D st j
  · obtain ⟨_, nbr, _, heq⟩ := etc1Pair_of_cond h1
    rw [heq]
    rcases rxState_eq_ys_zs_or_zero k j nbr with h0 | ⟨_, hrx⟩
    · rw [h0, lexLe_def]; exact Or.inl hzPos
    · rw [hrx]; exact hBound nbr
  · rw [etc1Pair_eq_self_of_not D st j h1]
    exact hBound j

private lemma all_leading_step_invariant {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀)
    (hAllLead : ∀ j : V, 0 < zPost D (algoExec D outOrder uy uz k₀) j →
      IsLeadingMass D (algoExec D outOrder uy uz k₀) j) :
    ∃ (zStar : ℕ) (yStar : ℤ), 0 < zStar ∧
      (∃ v₀ : V, 0 < zPost D (algoExec D outOrder uy uz k₀) v₀) ∧
      ∀ t : ℕ,
        (∀ j : V,
          (zPost D (algoExec D outOrder uy uz (k₀ + t)) j = 0 ∧
            yPost D (algoExec D outOrder uy uz (k₀ + t)) j = 0) ∨
          (zPost D (algoExec D outOrder uy uz (k₀ + t)) j = zStar ∧
            yPost D (algoExec D outOrder uy uz (k₀ + t)) j = yStar)) ∧
        (∀ j : V, lexLe ((algoExec D outOrder uy uz (k₀ + t)).zs j)
          ((algoExec D outOrder uy uz (k₀ + t)).ys j) zStar yStar) := by
  classical
  have hPos : ∀ v, 0 < D.outDegree v := outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC
  have huz0 : ∀ j, 1 ≤ uz j 0 := fun j ↦ ((hSub j).uz_one_le 0 (Nat.zero_le _)).symm.le
  obtain ⟨v₀, hv₀, hz₀⟩ := exists_isLeadingMass hNontriv hPos outOrder hSub k₀
  let zStar := zPost D (algoExec D outOrder uy uz k₀) v₀
  let yStar := yPost D (algoExec D outOrder uy uz k₀) v₀
  refine ⟨zStar, yStar, hz₀, ⟨v₀, hz₀⟩, fun t ↦ ?_⟩
  induction t with
  | zero =>
    rw [Nat.add_zero]
    constructor
    · intro j
      by_cases hzj : 0 < zPost D (algoExec D outOrder uy uz k₀) j
      · right
        have hj := hAllLead j hzj
        have hle1 := isLeadingMass_iff_lexLe.mp hj v₀
        have hle2 := isLeadingMass_iff_lexLe.mp hv₀ j
        rw [lexLe_iff_toLex] at hle1 hle2
        have heq := congrArg ofLex (le_antisymm hle2 hle1)
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · left
        have hz0' : zPost D (algoExec D outOrder uy uz k₀) j = 0 := Nat.le_zero.mp (not_lt.mp hzj)
        exact ⟨hz0', zPost_eq_zero_imp_yPost huz0 k₀ j hz0'⟩
    · obtain ⟨v, hv, hdom⟩ := before_second_lemma_sharp hNontriv hLoopless hSC outOrder hSub k₀
      have hle1 := isLeadingMass_iff_lexLe.mp hv v₀
      have hle2 := isLeadingMass_iff_lexLe.mp hv₀ v
      rw [lexLe_iff_toLex] at hle1 hle2
      have hv_eq := Prod.mk.inj (toLex.injective (le_antisymm hle2 hle1))
      intro j
      have hj := hdom j
      rwa [hv_eq.1, hv_eq.2] at hj
  | succ t ih =>
    rcases ih with ⟨hPost, hState⟩
    have hstep : ∀ j : V, ¬ mTrFlag D uz (algoExec D outOrder uy uz (k₀ + t)) j ∧
        (0 < zPost D (algoExec D outOrder uy uz (k₀ + t)) j →
          nextStatePair D (algoExec D outOrder uy uz (k₀ + t)) j = (zStar, yStar)) := by
      intro j
      set st := algoExec D outOrder uy uz (k₀ + t)
      have hm_iff := mTrFlag_iff_of_ge (D := D) (outOrder := outOrder) hSub
        (by omega : Dmax + 1 ≤ k₀ + t) j
      rcases hPost j with ⟨hzj0, hyj0⟩ | ⟨hzj, hyj⟩
      · refine ⟨fun hm ↦ ?_, fun hpos ↦ by omega⟩
        have h3 := (hm_iff.mp hm).2
        have hz_pos : 1 ≤ st.zs j :=
          zs_pos (D := D) (outOrder := outOrder) (uy := uy) huz0 (k₀ + t) j
        have hle := lexLe_self_nextStatePair D st j
        rw [lexLe_def] at hle
        have hns1 : 1 ≤ (nextStatePair D st j).1 := by
          rcases hle with hlt | ⟨heq, _⟩ <;> omega
        dsimp only [st] at hns1
        rw [etc3Cond_def, hzj0, hyj0] at h3
        omega
      · by_cases ht : triggerCond D st j
        · have hns : nextStatePair D st j = (zStar, yStar) := by
            by_cases h2 : etc2Cond D st j
            · rw [nextStatePair_of_etc2 ht h2, hzj, hyj]
            · rw [nextStatePair_of_not_etc2 ht h2]
              have hle1 := lexLe_etc1Pair_of_bound (D := D) (outOrder := outOrder) hz₀ hState j
              have hle2 : lexLe zStar yStar (etc1Pair D st j).1 (etc1Pair D st j).2 := by
                rw [etc2Cond_def] at h2
                rw [← hzj, ← hyj, ← not_lexLt_iff_lexLe]
                exact h2
              rw [lexLe_iff_toLex] at hle1 hle2
              have heq := congrArg ofLex (le_antisymm hle1 hle2)
              exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
          refine ⟨fun hm ↦ ?_, fun _ ↦ hns⟩
          have h3 := (hm_iff.mp hm).2
          dsimp only [st] at hns
          rw [etc3Cond_def, hns, hzj, hyj] at h3
          omega
        · refine ⟨fun hm ↦ ht (hm_iff.mp hm).1, fun _ ↦ ?_⟩
          obtain ⟨hzb, hyb⟩ := zBuf_eq_zPost_of_not_trigger ht
          have hpos_buf : 0 < st.zBuf j := by rw [hzb, hzj]; exact hz₀
          obtain ⟨hz_eq, hy_eq⟩ := zBuf_pos_eq_zs_ys (k₀ + t) j hpos_buf
          rw [nextStatePair_of_not_trigger ht, ← hz_eq, ← hy_eq, hzb, hyb, hzj, hyj]
    have hm_all : ∀ j : V, ¬ mTrFlag D uz (algoExec D outOrder uy uz (k₀ + t)) j :=
      fun j ↦ (hstep j).1
    have hsucc_eq : k₀ + (t + 1) = (k₀ + t) + 1 := by omega
    rw [hsucc_eq]
    constructor
    · intro j
      have hzb : (algoExec D outOrder uy uz ((k₀ + t) + 1)).zBuf j =
          zPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [algoExec_succ]; exact algoStep_zBuf_neg (hm_all j)
      have hyb : (algoExec D outOrder uy uz ((k₀ + t) + 1)).yBuf j =
          yPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [algoExec_succ]; exact algoStep_yBuf_neg (hm_all j)
      have hin0 : ∀ i : V, (algoExec D outOrder uy uz ((k₀ + t) + 1)).inMass i j = none :=
        fun i ↦ by
          rw [algoExec_succ]
          exact algoStep_inMass_neg fun h ↦ hm_all i h.1
      have hz_eq : zPost D (algoExec D outOrder uy uz ((k₀ + t) + 1)) j =
          zPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [zPost_eq_sum, hzb, Finset.sum_eq_zero, add_zero]
        intro i _
        by_cases hadj : D.Adj i j
        · simp only [hadj, ↓reduceIte, hin0 i]
        · simp only [hadj, ↓reduceIte]
      have hy_eq : yPost D (algoExec D outOrder uy uz ((k₀ + t) + 1)) j =
          yPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [yPost_eq_sum, hyb, Finset.sum_eq_zero, add_zero]
        intro i _
        by_cases hadj : D.Adj i j
        · simp only [hadj, ↓reduceIte, hin0 i]
        · simp only [hadj, ↓reduceIte]
      rw [hz_eq, hy_eq]; exact hPost j
    · intro j
      rw [algoExec_succ, algoStep_zs, algoStep_ys]
      set st := algoExec D outOrder uy uz (k₀ + t)
      by_cases ht : triggerCond D st j
      · by_cases h2 : etc2Cond D st j
        · rw [nextStatePair_of_etc2 ht h2]
          rcases hPost j with ⟨hz0', hy0'⟩ | ⟨hzj, hyj⟩
          · rw [hz0', hy0', lexLe_def]; exact Or.inl hz₀
          · rw [hzj, hyj]; exact lexLe_refl _ _
        · rw [nextStatePair_of_not_etc2 ht h2]
          exact lexLe_etc1Pair_of_bound (D := D) (outOrder := outOrder) hz₀ hState j
      · rw [nextStatePair_of_not_trigger ht]; exact hState j

private lemma all_leading_step_props {D : Digraph V} (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀)
    {zStar : ℕ} {yStar : ℤ} (hzPos : 0 < zStar)
    (hPost : ∀ t : ℕ, ∀ j : V,
      (zPost D (algoExec D outOrder uy uz (k₀ + t)) j = 0 ∧
        yPost D (algoExec D outOrder uy uz (k₀ + t)) j = 0) ∨
      (zPost D (algoExec D outOrder uy uz (k₀ + t)) j = zStar ∧
        yPost D (algoExec D outOrder uy uz (k₀ + t)) j = yStar))
    (hState : ∀ t : ℕ, ∀ j : V, lexLe ((algoExec D outOrder uy uz (k₀ + t)).zs j)
      ((algoExec D outOrder uy uz (k₀ + t)).ys j) zStar yStar) :
    (∀ k ≥ k₀, ∀ j : V, ¬ mTrFlag D uz (algoExec D outOrder uy uz k) j ∧
      (zPost D (algoExec D outOrder uy uz k) j = zPost D (algoExec D outOrder uy uz k₀) j ∧
        yPost D (algoExec D outOrder uy uz k) j = yPost D (algoExec D outOrder uy uz k₀) j)) ∧
    (∀ k ≥ k₀ + 1, ∀ j : V, ¬ etc2Cond D (algoExec D outOrder uy uz k) j) ∧
    (∀ k ≥ k₀ + 1, ∀ j : V, 0 < zPost D (algoExec D outOrder uy uz k) j →
      (algoExec D outOrder uy uz k).zs j = zStar ∧
        (algoExec D outOrder uy uz k).ys j = yStar) := by
  classical
  have huz0 : ∀ j, 1 ≤ uz j 0 := fun j ↦ ((hSub j).uz_one_le 0 (Nat.zero_le _)).symm.le
  have hm_all : ∀ t : ℕ, ∀ j : V, ¬ mTrFlag D uz (algoExec D outOrder uy uz (k₀ + t)) j := by
    intro t j
    set st := algoExec D outOrder uy uz (k₀ + t)
    have hm_iff := mTrFlag_iff_of_ge (D := D) (outOrder := outOrder) hSub
      (by omega : Dmax + 1 ≤ k₀ + t) j
    rcases hPost t j with ⟨hz0', hy0'⟩ | ⟨hzj, hyj⟩
    · intro hm
      have h3 := (hm_iff.mp hm).2
      have hzs : 1 ≤ st.zs j := zs_pos (D := D) (outOrder := outOrder) (uy := uy) huz0 (k₀ + t) j
      have hle := lexLe_self_nextStatePair D st j
      rw [lexLe_def] at hle
      have hns1 : 1 ≤ (nextStatePair D st j).1 := by
        rcases hle with hlt | ⟨heq, _⟩ <;> omega
      dsimp only [st] at hns1
      rw [etc3Cond_def, hz0', hy0'] at h3; omega
    · by_cases ht : triggerCond D st j
      · have hns : nextStatePair D st j = (zStar, yStar) := by
          by_cases h2 : etc2Cond D st j
          · rw [nextStatePair_of_etc2 ht h2, hzj, hyj]
          · rw [nextStatePair_of_not_etc2 ht h2]
            have hle1 := lexLe_etc1Pair_of_bound (D := D) (outOrder := outOrder) hzPos (hState t) j
            have hle2 : lexLe zStar yStar (etc1Pair D st j).1 (etc1Pair D st j).2 := by
              rw [etc2Cond_def] at h2
              rw [← hzj, ← hyj, ← not_lexLt_iff_lexLe]; exact h2
            rw [lexLe_iff_toLex] at hle1 hle2
            have heq := congrArg ofLex (le_antisymm hle1 hle2)
            exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
        intro hm
        have h3 := (hm_iff.mp hm).2
        dsimp only [st] at hns
        rw [etc3Cond_def, hns, hzj, hyj] at h3; omega
      · exact fun hm ↦ ht (hm_iff.mp hm).1
  have hpost_const : ∀ t : ℕ, ∀ j : V,
      zPost D (algoExec D outOrder uy uz (k₀ + t)) j = zPost D (algoExec D outOrder uy uz k₀) j ∧
        yPost D (algoExec D outOrder uy uz (k₀ + t)) j =
          yPost D (algoExec D outOrder uy uz k₀) j := by
    intro t j
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      have hsucc : k₀ + (t + 1) = (k₀ + t) + 1 := by omega
      rw [hsucc]
      have hzb : (algoExec D outOrder uy uz ((k₀ + t) + 1)).zBuf j =
          zPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [algoExec_succ]; exact algoStep_zBuf_neg (hm_all t j)
      have hyb : (algoExec D outOrder uy uz ((k₀ + t) + 1)).yBuf j =
          yPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [algoExec_succ]; exact algoStep_yBuf_neg (hm_all t j)
      have hin0 : ∀ i : V, (algoExec D outOrder uy uz ((k₀ + t) + 1)).inMass i j = none :=
        fun i ↦ by rw [algoExec_succ]; exact algoStep_inMass_neg fun h ↦ hm_all t i h.1
      have hz' : zPost D (algoExec D outOrder uy uz ((k₀ + t) + 1)) j =
          zPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [zPost_eq_sum, hzb, Finset.sum_eq_zero, add_zero]
        intro i _; by_cases hadj : D.Adj i j
        · simp only [hadj, ↓reduceIte, hin0 i]
        · simp only [hadj, ↓reduceIte]
      have hy' : yPost D (algoExec D outOrder uy uz ((k₀ + t) + 1)) j =
          yPost D (algoExec D outOrder uy uz (k₀ + t)) j := by
        rw [yPost_eq_sum, hyb, Finset.sum_eq_zero, add_zero]
        intro i _; by_cases hadj : D.Adj i j
        · simp only [hadj, ↓reduceIte, hin0 i]
        · simp only [hadj, ↓reduceIte]
      exact ⟨hz'.trans ih.1, hy'.trans ih.2⟩
  have hknow_nz : ∀ k ≥ k₀ + 1, ∀ j : V, 0 < zPost D (algoExec D outOrder uy uz k) j →
      (algoExec D outOrder uy uz k).zs j = zStar ∧
        (algoExec D outOrder uy uz k).ys j = yStar := by
    intro k hk j hzpos
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hzp0 : 0 < zPost D (algoExec D outOrder uy uz k₀) j := by
      have hpc := (hpost_const (1 + t) j).1
      rw [show k₀ + (1 + t) = k₀ + 1 + t from by omega] at hpc
      omega
    rcases hPost 0 j with ⟨hz0', _⟩ | ⟨hzj0, hyj0⟩
    · rw [Nat.add_zero] at hz0'; omega
    · rw [Nat.add_zero] at hzj0 hyj0
      have hk1_eq : (algoExec D outOrder uy uz (k₀ + 1)).zs j = zStar ∧
          (algoExec D outOrder uy uz (k₀ + 1)).ys j = yStar := by
        rw [algoExec_succ, algoStep_zs, algoStep_ys]
        set st := algoExec D outOrder uy uz k₀
        by_cases ht : triggerCond D st j
        · by_cases h2 : etc2Cond D st j
          · rw [nextStatePair_of_etc2 ht h2, hzj0, hyj0]; exact ⟨rfl, rfl⟩
          · rw [nextStatePair_of_not_etc2 ht h2]
            have hle1 := lexLe_etc1Pair_of_bound (D := D) (outOrder := outOrder) hzPos (hState 0) j
            have hle2 : lexLe zStar yStar (etc1Pair D st j).1 (etc1Pair D st j).2 := by
              rw [etc2Cond_def] at h2
              rw [← hzj0, ← hyj0, ← not_lexLt_iff_lexLe]; exact h2
            rw [lexLe_iff_toLex] at hle1 hle2
            have heq := congrArg ofLex (le_antisymm hle1 hle2)
            exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        · obtain ⟨hzb, hyb⟩ := zBuf_eq_zPost_of_not_trigger ht
          have hpos_buf : 0 < st.zBuf j := by rw [hzb, hzj0]; exact hzPos
          obtain ⟨hz_eq, hy_eq⟩ := zBuf_pos_eq_zs_ys k₀ j hpos_buf
          rw [nextStatePair_of_not_trigger ht, ← hz_eq, ← hy_eq, hzb, hyb, hzj0, hyj0]
          exact ⟨rfl, rfl⟩
      have hle_m := lexLe_zs_ys_of_le (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
        (show k₀ + 1 ≤ k₀ + 1 + t by omega) j
      rw [hk1_eq.1, hk1_eq.2] at hle_m
      have hbd := hState (1 + t) j
      rw [show k₀ + (1 + t) = k₀ + 1 + t from by omega] at hbd
      rw [lexLe_iff_toLex] at hle_m hbd
      have heq := congrArg ofLex (le_antisymm hbd hle_m)
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  refine ⟨fun k hk j ↦ ?_, fun k hk j ↦ ?_, hknow_nz⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨hm_all t j, hpost_const t j⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hps := hPost (1 + s) j
    rw [show k₀ + (1 + s) = k₀ + 1 + s from by omega] at hps
    rw [etc2Cond_def, not_lexLt_iff_lexLe]
    rcases hps with ⟨hz0', hy0'⟩ | ⟨hzs, hys⟩
    · rw [hz0', hy0']
      have hzs := zs_pos (D := D) (outOrder := outOrder) (uy := uy) huz0 (k₀ + 1 + s) j
      have hetc := lexLe_etc1Pair_self D (algoExec D outOrder uy uz (k₀ + 1 + s)) j
      rw [lexLe_def] at hetc ⊢
      exact Or.inl (by rcases hetc with h | ⟨heq, _⟩ <;> omega)
    · have hk_know := hknow_nz (k₀ + 1 + s) (by omega) j (hzs ▸ hzPos)
      rw [hzs, hys, ← hk_know.1, ← hk_know.2]
      exact lexLe_etc1Pair_self D (algoExec D outOrder uy uz (k₀ + 1 + s)) j

private lemma factor_rel_of_dichotomy {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v)
    (outOrder : OutOrder D) {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀) {zStar : ℕ} {yStar : ℤ} (hzPos : 0 < zStar)
    (hPost0 : ∀ j : V,
      (zPost D (algoExec D outOrder uy uz k₀) j = 0 ∧
        yPost D (algoExec D outOrder uy uz k₀) j = 0) ∨
      (zPost D (algoExec D outOrder uy uz k₀) j = zStar ∧
        yPost D (algoExec D outOrder uy uz k₀) j = yStar))
    {v₀ : V} (hv₀ : 0 < zPost D (algoExec D outOrder uy uz k₀) v₀) :
    let c := {j : V | 0 < zPost D (algoExec D outOrder uy uz k₀) j}.ncard
    1 ≤ c ∧
      c * zStar = Fintype.card V * (Dmax + 2) ∧
      (c : ℤ) * yStar = (Dmax + 2 : ℤ) * ∑ l : V, yInit l := by
  classical
  let S : Finset V := Finset.univ.filter fun j : V ↦ 0 < zPost D (algoExec D outOrder uy uz k₀) j
  have hncard : {j : V | 0 < zPost D (algoExec D outOrder uy uz k₀) j}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext j; simp [S]
  rw [hncard]
  refine ⟨Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩, ?_, ?_⟩
  · have hsum_z := sum_zPost_eq hPos outOrder hSub hk₀
    have hz_split : ∑ j : V, zPost D (algoExec D outOrder uy uz k₀) j = S.card * zStar := by
      calc
        ∑ j : V, zPost D (algoExec D outOrder uy uz k₀) j
            = ∑ j : V, if j ∈ S then zStar else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rcases hPost0 j with ⟨hz0', _⟩ | ⟨hzj, _⟩
              · have hnm : j ∉ S := by simp [S, hz0']
                simp [hnm, hz0']
              · have hm : j ∈ S := by simp [S, hzj, hzPos]
                simp [hm, hzj]
        _ = ∑ _j ∈ S, zStar := by simp [Finset.sum_ite_mem]
        _ = S.card * zStar := by simp
    exact hz_split.symm.trans hsum_z
  · have hsum_y := sum_yPost_eq hPos outOrder hSub hk₀
    have hy_split : ∑ j : V, yPost D (algoExec D outOrder uy uz k₀) j = (S.card : ℤ) * yStar := by
      calc
        ∑ j : V, yPost D (algoExec D outOrder uy uz k₀) j
            = ∑ j : V, if j ∈ S then yStar else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rcases hPost0 j with ⟨hz0', hy0'⟩ | ⟨hzj, hyj⟩
              · have hnm : j ∉ S := by simp [S, hz0']
                simp [hnm, hy0']
              · have hm : j ∈ S := by simp [S, hzj, hzPos]
                simp [hm, hyj]
        _ = ∑ _j ∈ S, yStar := by simp [Finset.sum_ite_mem]
        _ = (S.card : ℤ) * yStar := by simp
    exact hy_split.symm.trans hsum_y

/-- Exact conservation identity when all nonzero masses at step `k₀ ≥ Dmax + 1` are leading masses
`(zStar, yStar)`: letting `c` be the number of nodes holding nonzero `zPost`,
`c * zStar = n * (Dmax + 2)` and `c * yStar = (Dmax + 2) * ∑ yInit`. -/
theorem eq_alpha_z_y_relation_of_all_leading {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀)
    (hAllLead : ∀ j : V, 0 < zPost D (algoExec D outOrder uy uz k₀) j →
      IsLeadingMass D (algoExec D outOrder uy uz k₀) j) :
    ∃ (zStar : ℕ) (yStar : ℤ), 0 < zStar ∧
      let c := {j : V | 0 < zPost D (algoExec D outOrder uy uz k₀) j}.ncard
      1 ≤ c ∧
        c * zStar = Fintype.card V * (Dmax + 2) ∧
        (c : ℤ) * yStar = (Dmax + 2 : ℤ) * ∑ l : V, yInit l := by
  have hPos : ∀ v, 0 < D.outDegree v := outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC
  obtain ⟨zStar, yStar, hzPos, ⟨v₀, hv₀⟩, hInv⟩ :=
    all_leading_step_invariant hNontriv hLoopless hSC outOrder hSub hk₀ hAllLead
  have hP0 := (hInv 0).1
  simp only [Nat.add_zero] at hP0
  exact ⟨zStar, yStar, hzPos,
    factor_rel_of_dichotomy hPos outOrder hSub hk₀ hzPos hP0 hv₀⟩

/-- **Repaired Lemma 2 (`\label{second_lemma}`, `main.tex:640-644`)**: assuming `Dmax + 1 ≤ k₀`
(in particular `D.maxOutDegree + 1 ≤ k₀`), if every node holding nonzero `zPost` at step `k₀` is a
leading mass `(z*, y*)`, then:
1. No mass transmissions occur for `k ≥ k₀`, and every nonzero mass stays `(z*, y*)`.
2. Event Trigger Conditions 2 (`etc2Cond`) never hold for `k ≥ k₀ + 1`.
3. For all `k ≥ k₀ + Fintype.card V`, every node holds `(zs j, ys j) = (z*, y*)`, reaches
   `HasReachedConsensus`, and `IsSilent` holds. -/
theorem second_lemma_repaired {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k₀ : ℕ} (hk₀ : Dmax + 1 ≤ k₀)
    (hAllLead : ∀ j : V, 0 < zPost D (algoExec D outOrder uy uz k₀) j →
      IsLeadingMass D (algoExec D outOrder uy uz k₀) j) :
    ∃ (zStar : ℕ) (yStar : ℤ), 0 < zStar ∧
      (∀ k ≥ k₀, ∀ j : V, ¬ mTrFlag D uz (algoExec D outOrder uy uz k) j ∧
        (0 < zPost D (algoExec D outOrder uy uz k) j →
          IsLeadingMass D (algoExec D outOrder uy uz k) j ∧
            zPost D (algoExec D outOrder uy uz k) j = zStar ∧
            yPost D (algoExec D outOrder uy uz k) j = yStar)) ∧
      (∀ k ≥ k₀ + 1, ∀ j : V, ¬ etc2Cond D (algoExec D outOrder uy uz k) j) ∧
      (∀ k ≥ k₀ + Fintype.card V,
        (∀ j : V, (algoExec D outOrder uy uz k).zs j = zStar ∧
          (algoExec D outOrder uy uz k).ys j = yStar) ∧
        HasReachedConsensus (algoExec D outOrder uy uz k) yInit ∧
        IsSilent D uz (algoExec D outOrder uy uz k)) := by
  classical
  have hPos : ∀ v, 0 < D.outDegree v := outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC
  obtain ⟨zStar, yStar, hzPos, ⟨v₀, hv₀⟩, hInv⟩ :=
    all_leading_step_invariant hNontriv hLoopless hSC outOrder hSub hk₀ hAllLead
  obtain ⟨hM_post, hNotEtc2, hKnowNZ⟩ := all_leading_step_props outOrder
    hSub hk₀ hzPos (fun t ↦ (hInv t).1) (fun t ↦ (hInv t).2)
  have hcons_rel : (Fintype.card V : ℤ) * yStar = (zStar : ℤ) * ∑ l : V, yInit l := by
    have hP0 := (hInv 0).1
    simp only [Nat.add_zero] at hP0
    obtain ⟨hc1, hcz, hcy⟩ :=
      factor_rel_of_dichotomy hPos outOrder hSub hk₀ hzPos hP0 hv₀
    set c := {j : V | 0 < zPost D (algoExec D outOrder uy uz k₀) j}.ncard
    have hcz' : (c : ℤ) * (zStar : ℤ) = (Fintype.card V : ℤ) * (Dmax + 2 : ℤ) := by
      exact_mod_cast hcz
    have hne : (c : ℤ) * (Dmax + 2 : ℤ) ≠ 0 := by positivity
    apply Int.eq_of_mul_eq_mul_left hne
    calc
      ((c : ℤ) * (Dmax + 2 : ℤ)) * ((Fintype.card V : ℤ) * yStar)
          = (Dmax + 2 : ℤ) * (Fintype.card V : ℤ) * ((c : ℤ) * yStar) := by ring
      _ = (Dmax + 2 : ℤ) * (Fintype.card V : ℤ) * ((Dmax + 2 : ℤ) * ∑ l : V, yInit l) := by
            rw [hcy]
      _ = (Dmax + 2 : ℤ) * ((Fintype.card V : ℤ) * (Dmax + 2 : ℤ)) * ∑ l : V, yInit l := by ring
      _ = (Dmax + 2 : ℤ) * ((c : ℤ) * (zStar : ℤ)) * ∑ l : V, yInit l := by rw [← hcz']
      _ = ((c : ℤ) * (Dmax + 2 : ℤ)) * ((zStar : ℤ) * ∑ l : V, yInit l) := by ring
  refine ⟨zStar, yStar, hzPos, ?_, hNotEtc2, ?_⟩
  · intro k hk j
    refine ⟨(hM_post k hk j).1, fun hzp ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hp := (hInv t).1 j |>.resolve_left fun h ↦ by omega
    refine ⟨?_, hp.1, hp.2⟩
    rw [isLeadingMass_iff_lexLe]; intro i
    rcases (hInv t).1 i with ⟨hz0', hy0'⟩ | ⟨hzi, hyi⟩
    · rw [hp.1, hp.2, hz0', hy0', lexLe_def]; exact Or.inl hzPos
    · rw [hp.1, hp.2, hzi, hyi]; exact lexLe_refl _ _
  · intro k hk
    have hknow_univ : ∀ j : V, (algoExec D outOrder uy uz k).zs j = zStar ∧
        (algoExec D outOrder uy uz k).ys j = yStar := by
      let f : ℕ → Finset V := fun t ↦ Finset.univ.filter fun u : V ↦
        (algoExec D outOrder uy uz (k₀ + 1 + t)).zs u = zStar ∧
          (algoExec D outOrder uy uz (k₀ + 1 + t)).ys u = yStar
      have hv0_mem : v₀ ∈ f 0 := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ v₀, ?_⟩
        have hzp1 : 0 < zPost D (algoExec D outOrder uy uz (k₀ + 1 + 0)) v₀ := by
          rw [Nat.add_zero, (hM_post (k₀ + 1) (by omega) v₀).2.1]; exact hv₀
        exact hKnowNZ (k₀ + 1) (by omega) v₀ (by simpa using hzp1)
      have hcard_base : 1 ≤ (f 0).card := Finset.card_pos.mpr ⟨v₀, hv0_mem⟩
      have hmono : ∀ t : ℕ, f t ⊆ f (t + 1) := by
        intro t u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ u, ?_⟩
        have hle1 := lexLe_zs_ys_succ (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
          (k₀ + 1 + t) u
        rw [hu.2.1, hu.2.2] at hle1
        have hbd := (hInv (1 + t + 1)).2 u
        rw [show k₀ + (1 + t + 1) = (k₀ + 1 + t) + 1 from by omega] at hbd
        rw [lexLe_iff_toLex] at hle1 hbd
        have heq := congrArg ofLex (le_antisymm hbd hle1)
        rw [show k₀ + 1 + (t + 1) = (k₀ + 1 + t) + 1 from by omega]
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      have hgrow : ∀ t : ℕ, (f t).card < Fintype.card V → (f t).card + 1 ≤ (f (t + 1)).card := by
        intro t hlt
        have hne : (f t : Set V).Nonempty := by
          have : 0 < (f t).card := by
            have h0 : (f 0).card ≤ (f t).card := by
              clear hlt; induction t with
              | zero => exact le_rfl
              | succ s ihs => exact ihs.trans (Finset.card_le_card (hmono s))
            omega
          exact Finset.card_pos.mp this
        have hnu : (f t : Set V) ≠ Set.univ := by
          intro heq
          have : (f t).card = Fintype.card V := by
            rw [← Finset.card_univ]; congr 1
            rw [← Finset.coe_univ] at heq; exact Finset.coe_injective heq
          omega
        obtain ⟨u, hu, w, hw, hadj⟩ := hSC.exists_adj_mem_notMem hne hnu
        rw [Finset.mem_coe, Finset.mem_filter] at hu hw
        have hbd : ∀ x : V, lexLe ((algoExec D outOrder uy uz ((k₀ + 1 + t) + 1)).zs x)
            ((algoExec D outOrder uy uz ((k₀ + 1 + t) + 1)).ys x) zStar yStar := by
          intro x
          have h := (hInv (1 + t + 1)).2 x
          rwa [show k₀ + (1 + t + 1) = (k₀ + 1 + t) + 1 from by omega] at h
        have hw_next := know_adj_succ_from_zero hzPos (k₀ + 1 + t) hbd hu.2 hadj
        have hw_mem : w ∈ f (t + 1) := by
          rw [Finset.mem_filter, show k₀ + 1 + (t + 1) = (k₀ + 1 + t) + 1 from by omega]
          exact ⟨Finset.mem_univ w, hw_next⟩
        have hw_not : w ∉ f t := fun hmem ↦ hw (Finset.mem_filter.mp hmem)
        have hss : f t ⊂ f (t + 1) := Finset.ssubset_iff_subset_ne.mpr
          ⟨hmono t, fun heq ↦ hw_not (heq ▸ hw_mem)⟩
        exact Finset.card_lt_card hss
      have hmin : ∀ t : ℕ, min (1 + t) (Fintype.card V) ≤ (f t).card := by
        intro t
        induction t with
        | zero => exact le_trans (min_le_left _ _) hcard_base
        | succ t iht =>
          by_cases hlt : (f t).card < Fintype.card V
          · have hg := hgrow t hlt
            have hle : min (1 + (t + 1)) (Fintype.card V) ≤ (f t).card + 1 := by omega
            exact le_trans hle hg
          · have hge : Fintype.card V ≤ (f t).card := not_lt.mp hlt
            exact le_trans (min_le_right _ _) (hge.trans (Finset.card_le_card (hmono t)))
      have hfull : (f (Fintype.card V - 1)).card = Fintype.card V := by
        refine le_antisymm (Finset.card_le_univ _) ?_
        have hm := hmin (Fintype.card V - 1)
        have h1 : 1 + (Fintype.card V - 1) = Fintype.card V := by omega
        rw [h1, min_self] at hm; exact hm
      have huniv : f (Fintype.card V - 1) = Finset.univ :=
        Finset.eq_univ_of_card _ hfull
      intro j
      have hj0 : (algoExec D outOrder uy uz (k₀ + Fintype.card V)).zs j = zStar ∧
          (algoExec D outOrder uy uz (k₀ + Fintype.card V)).ys j = yStar := by
        have hmem : j ∈ f (Fintype.card V - 1) := huniv ▸ Finset.mem_univ j
        rw [Finset.mem_filter, show k₀ + 1 + (Fintype.card V - 1) = k₀ + Fintype.card V
          from by omega] at hmem
        exact hmem.2
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hle := lexLe_zs_ys_of_le (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
        (show k₀ + Fintype.card V ≤ k₀ + Fintype.card V + s by omega) j
      rw [hj0.1, hj0.2] at hle
      have hbd := (hInv (Fintype.card V + s)).2 j
      rw [show k₀ + (Fintype.card V + s) = k₀ + Fintype.card V + s from by omega] at hbd
      rw [lexLe_iff_toLex] at hle hbd
      have heq := congrArg ofLex (le_antisymm hbd hle)
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    refine ⟨hknow_univ, ?_, ?_⟩
    · rw [hasReachedConsensus_def]
      intro j
      rw [AlgoState.qs_def, (hknow_univ j).1, (hknow_univ j).2]
      have hz_ne : (zStar : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hzPos.ne'
      have hn_ne : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_div_iff hz_ne hn_ne]
      have hq : ((Fintype.card V : ℤ) : ℚ) * (yStar : ℚ) =
          (zStar : ℚ) * ((∑ l : V, yInit l : ℤ) : ℚ) := by exact_mod_cast hcons_rel
      simpa [mul_comm] using hq
    · rw [isSilent_def]
      intro j
      refine ⟨(hM_post k (by omega) j).1, ?_⟩
      rw [sBrFlag_def]
      rintro ⟨_, h1 | h2⟩
      · rw [etc1Cond_def] at h1
        obtain ⟨i, _, hlt⟩ := h1
        rw [(hknow_univ j).1, (hknow_univ j).2] at hlt
        rcases rxState_eq_ys_zs_or_zero k j i with h0 | ⟨_, hrx⟩
        · rw [h0, lexLt_def] at hlt; omega
        · rw [hrx, (hknow_univ i).1, (hknow_univ i).2, lexLt_def] at hlt
          rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
      · exact hNotEtc2 k (by omega) j h2

end RepairedLemmaTwo

end Papers.arxiv_2207_08244
