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
import Papers.arxiv_2207_08244.Convergence

/-!
# Disproofs of Proposition 1 Topological Privacy Conditions

This module proves counterexamples refuting Proposition 1 (`\label{prop:1}`, `main.tex:776-780`)
of `arXiv:2207.08244v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08244.prop_one_counterexample_in_neighbor`: a 4-vertex strongly
  connected directed cycle (`Vp = {0, 1}`, `Vc = {2}`, `Vn = {3}` all nonempty) where node `1 ∈ Vp`
  has an in-neighbor `0 ∈ Vp`, yet curious node `2 ∈ Vc` uniquely determines `yInit 1` by
  step `k = 2`.
- `Papers.arxiv_2207_08244.prop_one_counterexample_out_neighbor`: a 3-vertex strongly connected
  directed cycle (`Vp = {0, 1}`, `Vc = {2}`) where `0 ∈ Vp` has out-neighbor `1 ∈ Vp` and `1 ∈ Vp`
  has in-neighbor `0 ∈ Vp`, yet neither node `0` nor node `1` preserves privacy under Definition 1.

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Proposition 1 (`\label{prop:1}`, lines 776-780):
    `prop_one_counterexample_in_neighbor`, `prop_one_counterexample_out_neighbor`

## Formalization Notes

See `README.md#formalization-notes` for details of why the topological condition in Proposition 1 is
neither necessary
nor sufficient for privacy under Definition 1.
-/

public section

namespace Papers.arxiv_2207_08244

section CuriousSimulation

variable {V : Type*} [Fintype V]

private lemma yPost_congr_inMass {D : Digraph V} {st₁ st₂ : AlgoState V} {c : V}
    (hyb : st₁.yBuf c = st₂.yBuf c) (hm : ∀ i : V, st₁.inMass i c = st₂.inMass i c) :
    yPost D st₁ c = yPost D st₂ c := by
  classical
  rw [yPost_eq_sum, yPost_eq_sum, hyb]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i]

private lemma zPost_congr_inMass {D : Digraph V} {st₁ st₂ : AlgoState V} {c : V}
    (hzb : st₁.zBuf c = st₂.zBuf c) (hm : ∀ i : V, st₁.inMass i c = st₂.inMass i c) :
    zPost D st₁ c = zPost D st₂ c := by
  classical
  rw [zPost_eq_sum, zPost_eq_sum, hzb]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i]

omit [Fintype V] in
private lemma rxState_congr_inState {st₁ st₂ : AlgoState V} {c i : V}
    (hs : st₁.inState i c = st₂.inState i c) :
    rxState st₁ c i = rxState st₂ c i := by
  rw [rxState_def, rxState_def, hs]

private lemma curious_local_state_eq {D : Digraph V} {outOrder : OutOrder D} {Vc : Set V}
    {yInit₁ yInit₂ : V → ℤ} {uy₁ uy₂ : V → ℕ → ℤ} {uz₁ uz₂ : V → ℕ → ℕ}
    (hInd : CuriousIndistinguishable D outOrder Vc yInit₁ uy₁ uz₁ yInit₂ uy₂ uz₂)
    {c : V} (hc : c ∈ Vc) (k : ℕ) :
    let st₁ := algoExec D outOrder uy₁ uz₁ k
    let st₂ := algoExec D outOrder uy₂ uz₂ k
    st₁.yBuf c = st₂.yBuf c ∧ st₁.zBuf c = st₂.zBuf c ∧
      st₁.ys c = st₂.ys c ∧ st₁.zs c = st₂.zs c ∧
      st₁.subCnt c = st₂.subCnt c ∧ st₁.rrPtr c = st₂.rrPtr c := by
  rw [curiousIndistinguishable_def] at hInd
  obtain ⟨hData, hObs⟩ := hInd
  obtain ⟨_, huy, huz⟩ := hData c hc
  induction k with
  | zero =>
    simp only [algoExec_zero, initState_yBuf, initState_zBuf, initState_ys, initState_zs,
      initState_subCnt, initState_rrPtr, huy, huz, and_self]
  | succ k ih =>
    obtain ⟨hyb, hzb, hys, hzs, hsc, hrr⟩ := ih
    set st₁ := algoExec D outOrder uy₁ uz₁ k
    set st₂ := algoExec D outOrder uy₂ uz₂ k
    have hm : ∀ i : V, st₁.inMass i c = st₂.inMass i c := fun i ↦ (hObs k i c hc).1
    have hs : ∀ i : V, st₁.inState i c = st₂.inState i c := fun i ↦ (hObs k i c hc).2
    have hyp : yPost D st₁ c = yPost D st₂ c := yPost_congr_inMass hyb hm
    have hzp : zPost D st₁ c = zPost D st₂ c := zPost_congr_inMass hzb hm
    have hrx : ∀ i : V, rxState st₁ c i = rxState st₂ c i := fun i ↦ rxState_congr_inState (hs i)
    have htrig : triggerCond D st₁ c ↔ triggerCond D st₂ c := by
      simp only [triggerCond_def, hm, hrx]
    have hetc1 : etc1Cond D st₁ c ↔ etc1Cond D st₂ c := by
      simp only [etc1Cond_def, hzs, hys, hrx]
    have he1p : etc1Pair D st₁ c = etc1Pair D st₂ c := by
      classical
      simp only [etc1Pair_def, hzs, hys]
      congr 2; ext x; simp [hrx]
    have hetc2 : etc2Cond D st₁ c ↔ etc2Cond D st₂ c := by
      simp only [etc2Cond_def, he1p, hzp, hyp]
    have hns : nextStatePair D st₁ c = nextStatePair D st₂ c := by
      classical
      simp only [nextStatePair_def]
      by_cases ht : triggerCond D st₁ c
      · have ht₂ : triggerCond D st₂ c := htrig.mp ht
        by_cases h2 : etc2Cond D st₁ c
        · have h2₂ : etc2Cond D st₂ c := hetc2.mp h2
          simp [ht, ht₂, h2, h2₂, hzp, hyp]
        · have h2₂ : ¬ etc2Cond D st₂ c := fun h ↦ h2 (hetc2.mpr h)
          simp [ht, ht₂, h2, h2₂, he1p]
      · have ht₂ : ¬ triggerCond D st₂ c := fun h ↦ ht (htrig.mpr h)
        simp [ht, ht₂, hzs, hys]
    have hetc3 : etc3Cond D st₁ c ↔ etc3Cond D st₂ c := by
      simp only [etc3Cond_def, hzp, hyp, hns]
    have hmtr : mTrFlag D uz₁ st₁ c ↔ mTrFlag D uz₂ st₂ c := by
      simp only [mTrFlag_def, htrig, hetc3, huz, hsc]
    simp only [algoExec_succ, algoStep_yBuf, algoStep_zBuf, algoStep_ys, algoStep_zs,
      algoStep_subCnt, algoStep_rrPtr]
    by_cases h1 : mTrFlag D uz₁ (algoExec D outOrder uy₁ uz₁ k) c <;>
    by_cases h2 : mTrFlag D uz₂ (algoExec D outOrder uy₂ uz₂ k) c
    · refine ⟨by simp [h1, h2], by simp [h1, h2], congrArg Prod.snd hns, congrArg Prod.fst hns,
        ?_, ?_⟩
      · simp only [h1, h2, ↓reduceIte]; exact congrArg (· + 1) hsc
      · simp only [h1, h2, ↓reduceIte]; exact congrArg (fun x ↦ (x + 1) % D.outDegree c) hrr
    · exact absurd (hmtr.mp h1) h2
    · exact absurd (hmtr.mpr h2) h1
    · refine ⟨?_, ?_, congrArg Prod.snd hns, congrArg Prod.fst hns, ?_, ?_⟩
      · simp only [h1, h2, ↓reduceIte]; exact hyp
      · simp only [h1, h2, ↓reduceIte]; exact hzp
      · simp only [h1, h2, ↓reduceIte]; exact hsc
      · simp only [h1, h2, ↓reduceIte]; exact hrr

private lemma curious_qs_eq {D : Digraph V} {outOrder : OutOrder D} {Vc : Set V}
    {yInit₁ yInit₂ : V → ℤ} {uy₁ uy₂ : V → ℕ → ℤ} {uz₁ uz₂ : V → ℕ → ℕ}
    (hInd : CuriousIndistinguishable D outOrder Vc yInit₁ uy₁ uz₁ yInit₂ uy₂ uz₂)
    {c : V} (hc : c ∈ Vc) (k : ℕ) :
    (algoExec D outOrder uy₁ uz₁ k).qs c = (algoExec D outOrder uy₂ uz₂ k).qs c := by
  have h := curious_local_state_eq hInd hc k
  rw [AlgoState.qs_def, AlgoState.qs_def, h.2.2.1, h.2.2.2.1]

end CuriousSimulation

section CycleExtraction

private lemma cycle_two_step_leak {N : ℕ} (hN : 3 ≤ N) (D : Digraph (Fin N))
    (hAdj : ∀ i j : Fin N, D.Adj i j ↔ j.1 = (i.1 + 1) % N)
    (outOrder : OutOrder D) {uy : Fin N → ℕ → ℤ} {uz : Fin N → ℕ → ℕ}
    (huz0 : ∀ j : Fin N, uz j 0 = 1) (huz1 : ∀ j : Fin N, uz j 1 = 1)
    (huz2 : ∀ j : Fin N, uz j 2 = 1) :
    let e := algoExec D outOrder uy uz
    (e 0).inState ⟨1, by omega⟩ ⟨2, by omega⟩ = some (uy ⟨1, by omega⟩ 0, 1) ∧
    (e 1).inMass ⟨1, by omega⟩ ⟨2, by omega⟩ =
      some (uy ⟨1, by omega⟩ 0 + uy ⟨1, by omega⟩ 1, 2) ∧
    (e 2).inState ⟨1, by omega⟩ ⟨2, by omega⟩ =
      some (uy ⟨0, by omega⟩ 0 + uy ⟨0, by omega⟩ 1, 2) ∧
    (e 2).inMass ⟨1, by omega⟩ ⟨2, by omega⟩ =
      some ((uy ⟨0, by omega⟩ 0 + uy ⟨0, by omega⟩ 1) + uy ⟨1, by omega⟩ 2, 3) := by
  classical
  let v0 : Fin N := ⟨0, by omega⟩
  let v1 : Fin N := ⟨1, by omega⟩
  let v2 : Fin N := ⟨2, by omega⟩
  have hadj01 : D.Adj v0 v1 :=
    (hAdj v0 v1).mpr (by simp [v0, v1, Nat.mod_eq_of_lt (by omega : 1 < N)])
  have hadj12 : D.Adj v1 v2 :=
    (hAdj v1 v2).mpr (by simp [v1, v2, Nat.mod_eq_of_lt (by omega : 2 < N)])
  have hdeg : ∀ j : Fin N, D.outDegree j = 1 := fun j ↦ by
    rw [Digraph.outDegree_eq_card_filter]
    let nxt : Fin N := ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
    have hfilt : Finset.univ.filter (fun w : Fin N ↦ D.Adj j w) = {nxt} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hAdj j w,
        Fin.ext_iff, nxt]
    rw [hfilt, Finset.card_singleton]
  have hrr : ∀ j : Fin N, ∀ r : ℕ,
      rrNext D outOrder j r = ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := fun j r ↦ by
    have hpos : 0 < D.outDegree j := by rw [hdeg j]; omega
    have hadj_rr := (hAdj j _).mp (rrNext_adj outOrder hpos r)
    exact Fin.ext hadj_rr
  have hrr1 : ∀ r : ℕ, rrNext D outOrder v1 r = v2 := fun r ↦ by
    apply Fin.ext
    simpa [v1, v2, Nat.mod_eq_of_lt (by omega : 2 < N)] using congrArg Fin.val (hrr v1 r)
  have hrr0 : ∀ r : ℕ, rrNext D outOrder v0 r = v1 := fun r ↦ by
    apply Fin.ext
    simpa [v0, v1, Nat.mod_eq_of_lt (by omega : 1 < N)] using congrArg Fin.val (hrr v0 r)
  have hm0 : ∀ j : Fin N, mTrFlag D uz (algoExec D outOrder uy uz 0) j := fun j ↦ by
    rw [mTrFlag_def]; exact Or.inr (by simp [huz1 j])
  have hstep0 : ∀ j : Fin N,
      (algoExec D outOrder uy uz 1).yBuf j = 0 ∧
      (algoExec D outOrder uy uz 1).zBuf j = 0 ∧
      (algoExec D outOrder uy uz 1).zs j = 1 ∧
      (algoExec D outOrder uy uz 1).subCnt j = 2 := fun j ↦ by
    have hy0 : yPost D (algoExec D outOrder uy uz 0) j = uy j 0 := by rw [yPost_eq_sum]; simp
    have hz0 : zPost D (algoExec D outOrder uy uz 0) j = 1 := by
      rw [zPost_eq_sum]; simp [huz0 j]
    let p : Fin N := ⟨(j.1 + (N - 1)) % N, Nat.mod_lt _ (by omega)⟩
    have hadj_pj : D.Adj p j := (hAdj p j).mpr (by
      have hj : j.1 < N := j.isLt
      simp only [p]
      rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
      · have hmod0 : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h0, zero_add, hmod0, show N - 1 + 1 = N by omega, Nat.mod_self]
      · have hmod : (j.1 + (N - 1)) % N = j.1 - 1 := by
          have : j.1 + (N - 1) = N + (j.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj])
    have hinS_pj : (algoExec D outOrder uy uz 0).inState p j = some (uy p 0, 1) := by
      rw [algoExec_zero, initState_inState_of_adj hadj_pj, huz0 p]
    have htrig0 : triggerCond D (algoExec D outOrder uy uz 0) j := by
      rw [triggerCond_def]
      exact ⟨p, hadj_pj, Or.inr (by rw [rxState_some hinS_pj]; simp)⟩
    have hnot_etc2_0 : ¬ etc2Cond D (algoExec D outOrder uy uz 0) j := by
      rw [etc2Cond_def, not_lexLt_iff_lexLe, hz0, hy0]
      have hself := lexLe_etc1Pair_self D (algoExec D outOrder uy uz 0) j
      rw [algoExec_zero, initState_zs, initState_ys, huz0 j] at hself
      simpa using hself
    have he1p_z : (etc1Pair D (algoExec D outOrder uy uz 0) j).1 = 1 := by
      by_cases h1 : etc1Cond D (algoExec D outOrder uy uz 0) j
      · obtain ⟨_, nbr, hnbr, heq⟩ := etc1Pair_of_cond h1
        rw [heq]
        have hinS_nbr : (algoExec D outOrder uy uz 0).inState nbr j = some (uy nbr 0, 1) := by
          rw [algoExec_zero, initState_inState_of_adj hnbr, huz0 nbr]
        rw [rxState_some hinS_nbr]
      · rw [etc1Pair_eq_self_of_not _ _ _ h1, algoExec_zero, initState_zs, huz0 j]
    have hns_z : (nextStatePair D (algoExec D outOrder uy uz 0) j).1 = 1 := by
      rw [nextStatePair_of_not_etc2 htrig0 hnot_etc2_0, he1p_z]
    rw [algoExec_succ]
    refine ⟨algoStep_yBuf_pos (hm0 j), algoStep_zBuf_pos (hm0 j), ?_, ?_⟩
    · rw [algoStep_zs, hns_z]
    · rw [algoStep_subCnt_pos (hm0 j), algoExec_zero, initState_subCnt]
  have h1_inM_01 : (algoExec D outOrder uy uz 1).inMass v0 v1 =
      some (uy v0 0 + uy v0 1, 2) := by
    have hyp0 : yPost D (algoExec D outOrder uy uz 0) v0 = uy v0 0 := by rw [yPost_eq_sum]; simp
    have hzp0 : zPost D (algoExec D outOrder uy uz 0) v0 = 1 := by
      rw [zPost_eq_sum]; simp [huz0 v0]
    rw [algoExec_succ, algoStep_inMass_pos (hm0 v0) (hrr0 _), hyp0, hzp0,
      algoExec_zero, initState_subCnt, huz1 v0]
  have h1_inM_12 : (algoExec D outOrder uy uz 1).inMass v1 v2 =
      some (uy v1 0 + uy v1 1, 2) := by
    have hyp1 : yPost D (algoExec D outOrder uy uz 0) v1 = uy v1 0 := by rw [yPost_eq_sum]; simp
    have hzp1 : zPost D (algoExec D outOrder uy uz 0) v1 = 1 := by
      rw [zPost_eq_sum]; simp [huz0 v1]
    rw [algoExec_succ, algoStep_inMass_pos (hm0 v1) (hrr1 _), hyp1, hzp1,
      algoExec_zero, initState_subCnt, huz1 v1]
  have h1_inM_other : ∀ i : Fin N, i ≠ v0 → (algoExec D outOrder uy uz 1).inMass i v1 = none := by
    intro i hne
    rw [algoExec_succ]
    refine algoStep_inMass_neg fun h ↦ ?_
    have hrr_i := hrr i ((algoExec D outOrder uy uz 0).rrPtr i)
    rw [h.2] at hrr_i
    have hmod : (1 : ℕ) = (i.1 + 1) % N := congrArg Fin.val hrr_i
    have hi : i.1 < N := i.isLt
    have h0 : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    rcases Nat.lt_or_ge (i.1 + 1) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have : i.1 + 1 = N := by omega
      rw [this, Nat.mod_self] at hmod; omega
  have h1_yp1 : yPost D (algoExec D outOrder uy uz 1) v1 = uy v0 0 + uy v0 1 := by
    rw [yPost_eq_sum, (hstep0 v1).1, zero_add, Finset.sum_eq_single v0]
    · simp only [hadj01, ↓reduceIte, h1_inM_01]
    · intro i _ hne
      by_cases hadj : D.Adj i v1
      · simp only [hadj, ↓reduceIte, h1_inM_other i hne]
      · simp only [hadj, ↓reduceIte]
    · intro hm; exact (hm (Finset.mem_univ v0)).elim
  have h1_zp1 : zPost D (algoExec D outOrder uy uz 1) v1 = 2 := by
    rw [zPost_eq_sum, (hstep0 v1).2.1, zero_add, Finset.sum_eq_single v0]
    · simp only [hadj01, ↓reduceIte, h1_inM_01]
    · intro i _ hne
      by_cases hadj : D.Adj i v1
      · simp only [hadj, ↓reduceIte, h1_inM_other i hne]
      · simp only [hadj, ↓reduceIte]
    · intro hm; exact (hm (Finset.mem_univ v0)).elim
  have h1_trig1 : triggerCond D (algoExec D outOrder uy uz 1) v1 := by
    rw [triggerCond_def]
    refine ⟨v0, hadj01, Or.inl ?_⟩
    rw [h1_inM_01]; rfl
  have h1_e1p_z : (etc1Pair D (algoExec D outOrder uy uz 1) v1).1 = 1 := by
    by_cases h1 : etc1Cond D (algoExec D outOrder uy uz 1) v1
    · obtain ⟨_, nbr, _, heq⟩ := etc1Pair_of_cond h1
      rw [heq]
      cases hrx : (algoExec D outOrder uy uz 1).inState nbr v1 with
      | none =>
        rw [rxState_none hrx]
        exfalso
        have hlt := (etc1Pair_of_cond h1).1
        rw [heq, rxState_none hrx, (hstep0 v1).2.2.1, lexLt_def] at hlt
        omega
      | some p =>
        have hin := (inState_eq_ys_zs 1 hrx).2
        rw [rxState_some hrx, hin, (hstep0 nbr).2.2.1]
    · rw [etc1Pair_eq_self_of_not _ _ _ h1, (hstep0 v1).2.2.1]
  have h1_etc2_1 : etc2Cond D (algoExec D outOrder uy uz 1) v1 := by
    rw [etc2Cond_def, h1_e1p_z, h1_zp1, lexLt_def]; exact Or.inl (by omega)
  have h1_sbr1 : sBrFlag D (algoExec D outOrder uy uz 1) v1 := by
    rw [sBrFlag_def]; exact ⟨h1_trig1, Or.inr h1_etc2_1⟩
  have h1_ns1 : nextStatePair D (algoExec D outOrder uy uz 1) v1 = (2, uy v0 0 + uy v0 1) := by
    rw [nextStatePair_of_etc2 h1_trig1 h1_etc2_1, h1_zp1, h1_yp1]
  have h1_mtr1 : mTrFlag D uz (algoExec D outOrder uy uz 1) v1 := by
    rw [mTrFlag_def]; exact Or.inr (by rw [(hstep0 v1).2.2.2, huz2 v1])
  refine ⟨?_, h1_inM_12, ?_, ?_⟩
  · rw [algoExec_zero, initState_inState_of_adj hadj12, huz0 v1]
  · rw [algoExec_succ, algoStep_inState_pos h1_sbr1 hadj12, h1_ns1]
  · rw [algoExec_succ, algoStep_inMass_pos h1_mtr1 (hrr1 _), h1_yp1, h1_zp1,
      (hstep0 v1).2.2.2, huz2 v1]

private lemma yInit_one_determined {N : ℕ} (hN : 3 ≤ N) (D : Digraph (Fin N))
    (hAdj : ∀ i j : Fin N, D.Adj i j ↔ j.1 = (i.1 + 1) % N)
    (outOrder : OutOrder D) {Vp Vc : Set (Fin N)}
    (hc2 : (⟨2, by omega⟩ : Fin N) ∈ Vc)
    {yInit yInit' : Fin N → ℤ} {uy uy' : Fin N → ℕ → ℤ} {uz uz' : Fin N → ℕ → ℕ}
    (hAss : IsValidAssignment 1 Vp yInit uy uz)
    (hAss' : IsValidAssignment 1 Vp yInit' uy' uz')
    (hInd : CuriousIndistinguishable D outOrder Vc yInit uy uz yInit' uy' uz') :
    yInit' ⟨1, by omega⟩ = yInit ⟨1, by omega⟩ := by
  classical
  rw [isValidAssignment_def] at hAss hAss'
  have huz : ∀ s ≤ 2, ∀ j : Fin N, uz j s = 1 := fun s hs j ↦ by
    by_cases hj : j ∈ Vp
    · exact ((hAss.1 j hj).toIsValidSubstates).uz_one_le s hs
    · exact (hAss.2 j hj).uz_one_le s hs
  have huz' : ∀ s ≤ 2, ∀ j : Fin N, uz' j s = 1 := fun s hs j ↦ by
    by_cases hj : j ∈ Vp
    · exact ((hAss'.1 j hj).toIsValidSubstates).uz_one_le s hs
    · exact (hAss'.2 j hj).uz_one_le s hs
  obtain ⟨h0, h1, h2s, h2m⟩ := cycle_two_step_leak hN D hAdj outOrder
    (huz 0 (by omega)) (huz 1 (by omega)) (huz 2 (by omega))
  obtain ⟨h0', h1', h2s', h2m'⟩ := cycle_two_step_leak hN D hAdj outOrder
    (huz' 0 (by omega)) (huz' 1 (by omega)) (huz' 2 (by omega))
  rw [curiousIndistinguishable_def] at hInd
  have e0 : uy ⟨1, by omega⟩ 0 = uy' ⟨1, by omega⟩ 0 := by
    have heq := (hInd.2 0 ⟨1, by omega⟩ ⟨2, by omega⟩ hc2).2
    rw [h0, h0'] at heq
    exact (Prod.mk.inj (Option.some.inj heq)).1
  have e1 : uy ⟨1, by omega⟩ 0 + uy ⟨1, by omega⟩ 1 =
      uy' ⟨1, by omega⟩ 0 + uy' ⟨1, by omega⟩ 1 := by
    have heq := (hInd.2 1 ⟨1, by omega⟩ ⟨2, by omega⟩ hc2).1
    rw [h1, h1'] at heq
    exact (Prod.mk.inj (Option.some.inj heq)).1
  have e2s : uy ⟨0, by omega⟩ 0 + uy ⟨0, by omega⟩ 1 =
      uy' ⟨0, by omega⟩ 0 + uy' ⟨0, by omega⟩ 1 := by
    have heq := (hInd.2 2 ⟨1, by omega⟩ ⟨2, by omega⟩ hc2).2
    rw [h2s, h2s'] at heq
    exact (Prod.mk.inj (Option.some.inj heq)).1
  have e2m : (uy ⟨0, by omega⟩ 0 + uy ⟨0, by omega⟩ 1) + uy ⟨1, by omega⟩ 2 =
      (uy' ⟨0, by omega⟩ 0 + uy' ⟨0, by omega⟩ 1) + uy' ⟨1, by omega⟩ 2 := by
    have heq := (hInd.2 2 ⟨1, by omega⟩ ⟨2, by omega⟩ hc2).1
    rw [h2m, h2m'] at heq
    exact (Prod.mk.inj (Option.some.inj heq)).1
  have hsum1 : ∑ s ∈ Finset.range 3, uy ⟨1, by omega⟩ s = (3 : ℤ) * yInit ⟨1, by omega⟩ := by
    by_cases h1p : (⟨1, by omega⟩ : Fin N) ∈ Vp
    · simpa using ((hAss.1 _ h1p).toIsValidSubstates).uy_sum
    · simpa using (hAss.2 _ h1p).uy_sum
  have hsum1' : ∑ s ∈ Finset.range 3, uy' ⟨1, by omega⟩ s = (3 : ℤ) * yInit' ⟨1, by omega⟩ := by
    by_cases h1p : (⟨1, by omega⟩ : Fin N) ∈ Vp
    · simpa using ((hAss'.1 _ h1p).toIsValidSubstates).uy_sum
    · simpa using (hAss'.2 _ h1p).uy_sum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum1 hsum1'
  omega

end CycleExtraction

section Counterexamples

private def privUyZero : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -3
  | _ + 3 => 0

private lemma privUyZero_valid : IsValidPrivateSubstates 1 0 privUyZero (canonicalUz 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    match s with
    | 0 | 1 | 2 => omega
    | _ + 3 => rfl
  · intro s hs; exact canonicalUz_of_le hs
  · intro s hs; exact canonicalUz_of_gt hs
  · decide
  · intro s s' hs hs' hne
    interval_cases s <;> interval_cases s' <;> simp_all [privUyZero]
  · intro s hs
    interval_cases s <;> simp [privUyZero]

private def cycleDigraph (N : ℕ) : Digraph (Fin N) :=
  ⟨fun i j ↦ j.1 = (i.1 + 1) % N⟩

private lemma cycleDigraph_isLoopless {N : ℕ} (hN : 2 ≤ N) : (cycleDigraph N).IsLoopless := by
  intro v hv
  change v.1 = (v.1 + 1) % N at hv
  have := v.isLt
  rcases Nat.lt_or_ge (v.1 + 1) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : v.1 + 1 = N := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma cycleDigraph_isStronglyConnected {N : ℕ} (hN : 0 < N) :
    (cycleDigraph N).IsStronglyConnected := by
  intro u v
  have hstep : ∀ d : ℕ, Relation.ReflTransGen (cycleDigraph N).Adj u
      ⟨(u.1 + d) % N, Nat.mod_lt _ hN⟩ := fun d ↦ by
    induction d with
    | zero =>
      simp only [Nat.add_zero, Nat.mod_eq_of_lt u.isLt]
      exact .refl
    | succ d ih =>
      refine ih.trans (.single ?_)
      change (u.1 + (d + 1)) % N = ((u.1 + d) % N + 1) % N
      rw [← Nat.add_assoc]
      exact (Nat.mod_add_mod (u.1 + d) N 1).symm
  let d := (v.1 + N - u.1) % N
  have hmod : (u.1 + d) % N = v.1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : u.1 + (v.1 + N - u.1) = v.1 + N := by have := u.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hfin : (⟨(u.1 + d) % N, Nat.mod_lt _ hN⟩ : Fin N) = v := Fin.ext hmod
  exact hfin ▸ hstep d

private lemma cycleDigraph_maxOutDegree {N : ℕ} (hN : 0 < N) :
    (cycleDigraph N).maxOutDegree = 1 := by
  classical
  have hdeg : ∀ u : Fin N, (cycleDigraph N).outDegree u = 1 := fun u ↦ by
    rw [Digraph.outDegree_eq_card_filter]
    let nxt : Fin N := ⟨(u.1 + 1) % N, Nat.mod_lt _ hN⟩
    have hfilt : Finset.univ.filter (fun w : Fin N ↦ (cycleDigraph N).Adj u w) = {nxt} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, nxt]; rfl
    rw [hfilt, Finset.card_singleton]
  rw [Digraph.maxOutDegree_def]
  refine le_antisymm (Finset.sup_le fun u _ ↦ (hdeg u).le) ?_
  let v0 : Fin N := ⟨0, hN⟩
  exact (hdeg v0).symm ▸ Finset.le_sup (Finset.mem_univ v0)

private noncomputable def cycleOutOrder (N : ℕ) : OutOrder (cycleDigraph N) :=
  fun j ↦ by
    classical
    have hdeg : Fintype.card ((cycleDigraph N).outNeighborSet j) =
        (cycleDigraph N).outDegree j := by
      rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']; simp
    exact (Fintype.equivFinOfCardEq hdeg).symm

/-- **Counterexample refuting Proposition 1 (`\label{prop:1}`, `main.tex:776-780`) with nonempty
neutral set**: on the strongly connected 4-node directed cycle `0 → 1 → 2 → 3 → 0` (`Vp = {0, 1}`,
`Vc = {2}`, `Vn = {3}`), node `1 ∈ Vp` has in-neighbor `0 ∈ Vp`, yet curious node `2 ∈ Vc`
uniquely determines `yInit 1` at `k = 2`, violating `PreservesPrivacy`. -/
theorem prop_one_counterexample_in_neighbor :
    ∃ (D : Digraph (Fin 4)) (outOrder : OutOrder D) (Vp Vc : Set (Fin 4))
      (yInit : Fin 4 → ℤ) (uy : Fin 4 → ℕ → ℤ) (uz : Fin 4 → ℕ → ℕ),
      2 ≤ Fintype.card (Fin 4) ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
        Disjoint Vp Vc ∧ Vp.Nonempty ∧ Vc.Nonempty ∧ (Set.univ \ (Vp ∪ Vc)).Nonempty ∧
        IsValidAssignment D.maxOutDegree Vp yInit uy uz ∧
        (∀ i, i ∉ Vp → uy i = nonPrivateUy D.maxOutDegree (yInit i)) ∧
        (1 : Fin 4) ∈ Vp ∧ (∃ vℓ ∈ Vp, D.Adj vℓ 1) ∧
        ¬ PreservesPrivacy D outOrder Vp Vc yInit uy uz 1 := by
  let D := cycleDigraph 4
  let outOrder := cycleOutOrder 4
  let Vp : Set (Fin 4) := {0, 1}
  let Vc : Set (Fin 4) := {2}
  let yInit : Fin 4 → ℤ := fun _ ↦ 0
  let uy : Fin 4 → ℕ → ℤ := fun j s ↦ if j ∈ Vp then privUyZero s else nonPrivateUy 1 0 s
  let uz : Fin 4 → ℕ → ℕ := fun _ ↦ canonicalUz 1
  have hDmax : D.maxOutDegree = 1 := cycleDigraph_maxOutDegree (N := 4) (by decide)
  have hAss : IsValidAssignment D.maxOutDegree Vp yInit uy uz := by
    rw [hDmax, isValidAssignment_def]
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · have : uy j = privUyZero := funext fun s ↦ by simp [uy, hj]
      rw [this]; exact privUyZero_valid
    · have : uy i = nonPrivateUy 1 0 := funext fun s ↦ by simp [uy, hi]
      rw [this]; exact isValidSubstates_nonPrivate 1 0
  have hDisj : Disjoint Vp Vc := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    simp only [Vp, Vc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    omega
  refine ⟨D, outOrder, Vp, Vc, yInit, uy, uz, by decide,
    cycleDigraph_isLoopless (by decide), cycleDigraph_isStronglyConnected (by decide),
    hDisj, ⟨0, by simp [Vp]⟩, ⟨2, by simp [Vc]⟩, ⟨3, by simp [Vp, Vc]⟩,
    hAss, fun i hi ↦ by rw [hDmax]; funext s; simp [uy, yInit, hi],
    by simp [Vp], ⟨0, by simp [Vp], show (1 : Fin 4).1 = ((0 : Fin 4).1 + 1) % 4 by decide⟩, ?_⟩
  intro hPriv
  rw [preservesPrivacy_def] at hPriv
  obtain ⟨yInit', uy', uz', hAss', hInd, hOut⟩ := hPriv (-1) 1 (by norm_num)
  rw [hDmax] at hAss hAss'
  have heq := yInit_one_determined (N := 4) (by omega) D (fun _ _ ↦ Iff.rfl) outOrder
    (by simp [Vc]) hAss hAss' hInd
  have h0' : yInit' 1 = 0 := heq
  rw [h0'] at hOut
  norm_num at hOut

/-- **Counterexample refuting Proposition 1 (`\label{prop:1}`, `main.tex:776-780`) for both in-
and out-neighbors**: on the strongly connected 3-node directed cycle `0 → 1 → 2 → 0`
(`Vp = {0, 1}`, `Vc = {2}`), node `0 ∈ Vp` has out-neighbor `1 ∈ Vp` and node `1 ∈ Vp` has
in-neighbor `0 ∈ Vp`, yet neither node `0` nor node `1` preserves privacy under Definition 1. -/
theorem prop_one_counterexample_out_neighbor :
    ∃ (D : Digraph (Fin 3)) (outOrder : OutOrder D) (Vp Vc : Set (Fin 3))
      (yInit : Fin 3 → ℤ) (uy : Fin 3 → ℕ → ℤ) (uz : Fin 3 → ℕ → ℕ),
      2 ≤ Fintype.card (Fin 3) ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
        Disjoint Vp Vc ∧ Vp.Nonempty ∧ Vc.Nonempty ∧
        IsValidAssignment D.maxOutDegree Vp yInit uy uz ∧
        (∀ i, i ∉ Vp → uy i = nonPrivateUy D.maxOutDegree (yInit i)) ∧
        (0 : Fin 3) ∈ Vp ∧ (∃ vℓ ∈ Vp, D.Adj 0 vℓ) ∧
        (1 : Fin 3) ∈ Vp ∧ (∃ vℓ ∈ Vp, D.Adj vℓ 1) ∧
        ¬ PreservesPrivacy D outOrder Vp Vc yInit uy uz 0 ∧
        ¬ PreservesPrivacy D outOrder Vp Vc yInit uy uz 1 := by
  let D := cycleDigraph 3
  let outOrder := cycleOutOrder 3
  let Vp : Set (Fin 3) := {0, 1}
  let Vc : Set (Fin 3) := {2}
  let yInit : Fin 3 → ℤ := fun _ ↦ 0
  let uy : Fin 3 → ℕ → ℤ := fun j s ↦ if j ∈ Vp then privUyZero s else nonPrivateUy 1 0 s
  let uz : Fin 3 → ℕ → ℕ := fun _ ↦ canonicalUz 1
  have hDmax : D.maxOutDegree = 1 := cycleDigraph_maxOutDegree (N := 3) (by decide)
  have hLoopless : D.IsLoopless := cycleDigraph_isLoopless (by decide)
  have hSC : D.IsStronglyConnected := cycleDigraph_isStronglyConnected (by decide)
  have hAss : IsValidAssignment D.maxOutDegree Vp yInit uy uz := by
    rw [hDmax, isValidAssignment_def]
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · have : uy j = privUyZero := funext fun s ↦ by simp [uy, hj]
      rw [this]; exact privUyZero_valid
    · have : uy i = nonPrivateUy 1 0 := funext fun s ↦ by simp [uy, hi]
      rw [this]; exact isValidSubstates_nonPrivate 1 0
  have hDisj : Disjoint Vp Vc := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    simp only [Vp, Vc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    omega
  refine ⟨D, outOrder, Vp, Vc, yInit, uy, uz, by decide, hLoopless, hSC, hDisj,
    ⟨0, by simp [Vp]⟩, ⟨2, by simp [Vc]⟩, hAss,
    fun i hi ↦ by rw [hDmax]; funext s; simp [uy, yInit, hi],
    by simp [Vp], ⟨1, by simp [Vp], show (1 : Fin 3).1 = ((0 : Fin 3).1 + 1) % 3 by decide⟩,
    by simp [Vp], ⟨0, by simp [Vp], show (1 : Fin 3).1 = ((0 : Fin 3).1 + 1) % 3 by decide⟩,
    ?_, ?_⟩
  · intro hPriv
    rw [preservesPrivacy_def] at hPriv
    obtain ⟨yInit', uy', uz', hAss', hInd, hOut⟩ := hPriv (-1) 1 (by norm_num)
    have hAss1 : IsValidAssignment 1 Vp yInit uy uz := hDmax ▸ hAss
    have hAss1' : IsValidAssignment 1 Vp yInit' uy' uz' := hDmax ▸ hAss'
    have h1 := yInit_one_determined (N := 3) (by omega) D (fun _ _ ↦ Iff.rfl) outOrder
      (by simp [Vc]) hAss1 hAss1' hInd
    have h2 : yInit' 2 = yInit 2 := by
      rw [curiousIndistinguishable_def] at hInd
      exact (hInd.1 2 (by simp [Vc])).1.symm
    obtain ⟨K, _, hK⟩ := algo_converges_and_stops (by decide : 2 ≤ Fintype.card (Fin 3))
      hLoopless hSC outOrder hAss
    obtain ⟨K', _, hK'⟩ := algo_converges_and_stops (by decide : 2 ≤ Fintype.card (Fin 3))
      hLoopless hSC outOrder hAss'
    let k := max K K'
    have hReach := (hK k (le_max_left _ _)).1
    have hReach' := (hK' k (le_max_right _ _)).1
    rw [hasReachedConsensus_def] at hReach hReach'
    have hq := hReach 2
    have hq' := hReach' 2
    have hq_eq : (algoExec D outOrder uy uz k).qs 2 =
        (algoExec D outOrder uy' uz' k).qs 2 := curious_qs_eq hInd (by simp [Vc]) k
    rw [hq, hq'] at hq_eq
    have hsum : (∑ l : Fin 3, (yInit l : ℚ)) = ∑ l : Fin 3, (yInit' l : ℚ) := by
      have hne : ((Fintype.card (Fin 3) : ℕ) : ℚ) ≠ 0 := by norm_num
      exact div_left_inj₀ hne |>.mp hq_eq
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    have hsum_int : yInit 0 + yInit 1 + yInit 2 = yInit' 0 + yInit' 1 + yInit' 2 := by
      exact_mod_cast hsum
    have h0' : yInit' 0 = 0 := by
      have hy0 : yInit 0 = 0 := rfl
      have hy1 : yInit 1 = 0 := rfl
      have hy2 : yInit 2 = 0 := rfl
      have h1' : yInit' 1 = 0 := h1
      have h2' : yInit' 2 = 0 := h2
      omega
    rw [h0'] at hOut
    norm_num at hOut
  · intro hPriv
    rw [preservesPrivacy_def] at hPriv
    obtain ⟨yInit', uy', uz', hAss', hInd, hOut⟩ := hPriv (-1) 1 (by norm_num)
    rw [hDmax] at hAss hAss'
    have h1 := yInit_one_determined (N := 3) (by omega) D (fun _ _ ↦ Iff.rfl) outOrder
      (by simp [Vc]) hAss hAss' hInd
    have h1' : yInit' 1 = 0 := h1
    rw [h1'] at hOut
    norm_num at hOut

end Counterexamples

end Papers.arxiv_2207_08244
