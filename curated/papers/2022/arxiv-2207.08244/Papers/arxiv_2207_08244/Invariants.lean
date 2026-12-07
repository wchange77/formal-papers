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

/-!
# Step Invariants, Conservation Laws, and Lemma 1 for Algorithm 1

This module establishes the step invariants, mass-conservation laws, broadcast-frontier
propagation, and Lemma 1 (`before_second_lemma`, `before_second_lemma_sharp`) for
`arXiv:2207.08244v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08244.inMass_adj`, `Papers.arxiv_2207_08244.inMass_unique_target`,
  `Papers.arxiv_2207_08244.inState_eq_ys_zs`, `Papers.arxiv_2207_08244.zs_pos`,
  `Papers.arxiv_2207_08244.zBuf_eq_zero_imp_yBuf`,
  `Papers.arxiv_2207_08244.zPost_eq_zero_imp_yPost`
- `Papers.arxiv_2207_08244.zBuf_pos_eq_zs_ys`,
  `Papers.arxiv_2207_08244.triggerCond_of_lexLt_zs_ys`,
  `Papers.arxiv_2207_08244.mTrFlag_of_lexLt_zs_ys`
- `Papers.arxiv_2207_08244.totalPostY_add_rem_eq`,
  `Papers.arxiv_2207_08244.totalPostZ_add_rem_eq`,
  `Papers.arxiv_2207_08244.sum_yPost_eq`, `Papers.arxiv_2207_08244.sum_zPost_eq`
- `Papers.arxiv_2207_08244.exists_isLeadingMass`,
  `Papers.arxiv_2207_08244.before_second_lemma_sharp`,
  `Papers.arxiv_2207_08244.before_second_lemma`,
  `Papers.arxiv_2207_08244.broadcast_frontier_from_zero`,
  `Papers.arxiv_2207_08244.know_adj_succ_from_zero`

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Lemma 1 (`\label{before_second_lemma}`, lines 606-615):
    `before_second_lemma_sharp`, `before_second_lemma`

## Formalization Notes

None in this module (see `LemmaTwo.lean` and `README.md#formalization-notes` for Lemma 2).
-/

public section

namespace Papers.arxiv_2207_08244

section BasicInvariants

variable {V : Type*} [Fintype V]

/-- Every non-`none` state broadcast in `algoExec` lies along an arc of `D` and carries the
sender's current `(ys, zs)` pair. -/
theorem inState_eq_ys_zs {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (k : ℕ) {i l : V} {p : ℤ × ℕ}
    (h : (algoExec D outOrder uy uz k).inState i l = some p) :
    D.Adj i l ∧ p = ((algoExec D outOrder uy uz k).ys i, (algoExec D outOrder uy uz k).zs i) := by
  classical
  cases k with
  | zero =>
    rw [algoExec_zero, initState_inState] at h
    by_cases hadj : D.Adj i l <;> simp [hadj] at h
    exact ⟨hadj, by rw [algoExec_zero, initState_ys, initState_zs]; exact h.symm⟩
  | succ k =>
    rw [algoExec_succ, algoStep_inState] at h
    by_cases hs : sBrFlag D (algoExec D outOrder uy uz k) i ∧ D.Adj i l <;> simp [hs] at h
    exact ⟨hs.2, by rw [algoExec_succ, algoStep_ys, algoStep_zs]; exact h.symm⟩

/-- Received state from an in-neighbor `i` is either `(0, 0)` or `((exec k).ys i, (exec k).zs i)`.
-/
theorem rxState_eq_ys_zs_or_zero {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (k : ℕ) (j i : V) :
    rxState (algoExec D outOrder uy uz k) j i = (0, 0) ∨
      (D.Adj i j ∧
        rxState (algoExec D outOrder uy uz k) j i =
          ((algoExec D outOrder uy uz k).ys i, (algoExec D outOrder uy uz k).zs i)) := by
  cases h : (algoExec D outOrder uy uz k).inState i j with
  | none => exact Or.inl (rxState_none h)
  | some p =>
    obtain ⟨hadj, hp⟩ := inState_eq_ys_zs k h
    exact Or.inr ⟨hadj, by rw [rxState_some h, hp]⟩

/-- Every non-`none` mass packet in `algoExec` travels from `i` to an out-neighbor `l` whenever
every vertex has positive out-degree. -/
theorem inMass_adj {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v) {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (k : ℕ) {i l : V} {p : ℤ × ℕ}
    (h : (algoExec D outOrder uy uz k).inMass i l = some p) : D.Adj i l := by
  classical
  cases k with
  | zero => simp at h
  | succ k =>
    rw [algoExec_succ, algoStep_inMass] at h
    by_cases hm : mTrFlag D uz (algoExec D outOrder uy uz k) i ∧
        rrNext D outOrder i ((algoExec D outOrder uy uz k).rrPtr i) = l <;>
      simp [hm] at h
    rw [← hm.2]; exact rrNext_adj outOrder (hPos i) _

/-- Each sender transmits mass to at most one destination node at any step `k`. -/
theorem inMass_unique_target {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (k : ℕ) {i l₁ l₂ : V}
    (h₁ : ((algoExec D outOrder uy uz k).inMass i l₁).isSome)
    (h₂ : ((algoExec D outOrder uy uz k).inMass i l₂).isSome) : l₁ = l₂ := by
  classical
  cases k with
  | zero => simp at h₁
  | succ k =>
    rw [algoExec_succ, algoStep_inMass] at h₁ h₂
    split_ifs at h₁ with hm₁ <;> simp at h₁
    split_ifs at h₂ with hm₂ <;> simp at h₂
    exact hm₁.2.symm.trans hm₂.2

/-- Round-robin pointer stays strictly below `D.outDegree j` whenever `0 < D.outDegree j`. -/
theorem rrPtr_lt_outDegree {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (k : ℕ) {j : V} (hpos : 0 < D.outDegree j) :
    (algoExec D outOrder uy uz k).rrPtr j < D.outDegree j := by
  classical
  induction k with
  | zero => simpa using hpos
  | succ k ih =>
    rw [algoExec_succ, algoStep_rrPtr]
    split_ifs
    · exact Nat.mod_lt _ hpos
    · exact ih

/-- `(zs j, ys j)` is lexicographically non-decreasing in one step. -/
theorem lexLe_zs_ys_succ {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (k : ℕ) (j : V) :
    lexLe ((algoExec D outOrder uy uz k).zs j) ((algoExec D outOrder uy uz k).ys j)
      ((algoExec D outOrder uy uz (k + 1)).zs j) ((algoExec D outOrder uy uz (k + 1)).ys j) := by
  rw [algoExec_succ, algoStep_zs, algoStep_ys]
  exact lexLe_self_nextStatePair D _ j

/-- `(zs j, ys j)` is lexicographically non-decreasing across arbitrary steps `k₁ ≤ k₂`. -/
theorem lexLe_zs_ys_of_le {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (j : V) :
    lexLe ((algoExec D outOrder uy uz k₁).zs j) ((algoExec D outOrder uy uz k₁).ys j)
      ((algoExec D outOrder uy uz k₂).zs j) ((algoExec D outOrder uy uz k₂).ys j) := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp hle
    exact lexLe_refl _ _
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hle with h | rfl
    · exact lexLe_trans (ih h) (lexLe_zs_ys_succ k j)
    · exact lexLe_refl _ _

/-- Positive state denominator `1 ≤ (exec k).zs j` holds for all `k` and `j` when `uz j 0 ≥ 1`. -/
theorem zs_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (huz0 : ∀ j, 1 ≤ uz j 0) (k : ℕ) (j : V) :
    1 ≤ (algoExec D outOrder uy uz k).zs j := by
  have hle := lexLe_zs_ys_of_le (D := D) (outOrder := outOrder) (uy := uy) (uz := uz)
    (Nat.zero_le k) j
  rw [algoExec_zero, initState_zs, lexLe_def] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact le_trans (huz0 j) hlt.le
  · exact heq ▸ huz0 j

private lemma zPost_eq_zBuf_of_not_trigger {D : Digraph V} (st : AlgoState V) (j : V)
    (ht : ¬ triggerCond D st j) : zPost D st j = st.zBuf j ∧ yPost D st j = st.yBuf j := by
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

/-- Positive `zBuf` implies `(zBuf, yBuf) = (zs, ys)` at every node and step. -/
theorem zBuf_pos_eq_zs_ys {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (k : ℕ) (j : V)
    (hz : 0 < (algoExec D outOrder uy uz k).zBuf j) :
    (algoExec D outOrder uy uz k).zBuf j = (algoExec D outOrder uy uz k).zs j ∧
      (algoExec D outOrder uy uz k).yBuf j = (algoExec D outOrder uy uz k).ys j := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    set st := algoExec D outOrder uy uz k
    rw [algoExec_succ] at hz ⊢
    by_cases hm : mTrFlag D uz st j
    · rw [algoStep_zBuf_pos hm] at hz; omega
    · rw [algoStep_zBuf_neg hm] at hz
      rw [algoStep_zBuf_neg hm, algoStep_yBuf_neg hm, algoStep_zs, algoStep_ys]
      by_cases ht : triggerCond D st j
      · have hne3 : ¬ etc3Cond D st j := fun h3 ↦ hm (by rw [mTrFlag_def]; exact Or.inl ⟨ht, h3⟩)
        have hle1 : lexLe (nextStatePair D st j).1 (nextStatePair D st j).2
            (zPost D st j) (yPost D st j) := by
          rw [← not_lexLt_iff_lexLe]
          intro hlt
          apply hne3
          rw [etc3Cond_def]; rw [lexLt_def] at hlt
          rcases hlt with h1 | ⟨h1, h2⟩
          · exact Or.inl ⟨hz, h1⟩
          · exact Or.inr ⟨h1, h2⟩
        have hle2 : lexLe (zPost D st j) (yPost D st j)
            (nextStatePair D st j).1 (nextStatePair D st j).2 := by
          by_cases h2 : etc2Cond D st j
          · rw [nextStatePair_of_etc2 ht h2]; exact lexLe_refl _ _
          · rw [nextStatePair_of_not_etc2 ht h2]
            rw [etc2Cond_def, not_lexLt_iff_lexLe] at h2; exact h2
        rw [lexLe_iff_toLex] at hle1 hle2
        have heq := congrArg ofLex (le_antisymm hle1 hle2)
        exact ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
      · obtain ⟨hz_eq, hy_eq⟩ := zPost_eq_zBuf_of_not_trigger st j ht
        have hprev := ih (hz_eq ▸ hz)
        rw [nextStatePair_of_not_trigger ht, hz_eq, hy_eq]
        exact hprev

/-- Any follower mass `(zPost, yPost)` strictly below the node's own `(zs, ys)` triggers
`triggerCond`. -/
theorem triggerCond_of_lexLt_zs_ys {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {k : ℕ} {j : V}
    (hz : 0 < zPost D (algoExec D outOrder uy uz k) j)
    (hlt : lexLt (zPost D (algoExec D outOrder uy uz k) j)
      (yPost D (algoExec D outOrder uy uz k) j)
      ((algoExec D outOrder uy uz k).zs j) ((algoExec D outOrder uy uz k).ys j)) :
    triggerCond D (algoExec D outOrder uy uz k) j := by
  set st := algoExec D outOrder uy uz k
  by_contra ht
  obtain ⟨hz_eq, hy_eq⟩ := zPost_eq_zBuf_of_not_trigger st j ht
  have hprev := zBuf_pos_eq_zs_ys k j (hz_eq ▸ hz)
  rw [hz_eq, hy_eq, hprev.1, hprev.2, lexLt_def] at hlt
  rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

/-- Any follower mass `(zPost, yPost)` strictly below the node's own `(zs, ys)` triggers
`mTrFlag`. -/
theorem mTrFlag_of_lexLt_zs_ys {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {k : ℕ} {j : V}
    (hz : 0 < zPost D (algoExec D outOrder uy uz k) j)
    (hlt : lexLt (zPost D (algoExec D outOrder uy uz k) j)
      (yPost D (algoExec D outOrder uy uz k) j)
      ((algoExec D outOrder uy uz k).zs j) ((algoExec D outOrder uy uz k).ys j)) :
    mTrFlag D uz (algoExec D outOrder uy uz k) j := by
  have ht := triggerCond_of_lexLt_zs_ys hz hlt
  have hlt_ns := lexLt_of_lexLt_of_lexLe hlt (lexLe_self_nextStatePair D _ j)
  rw [mTrFlag_def]
  refine Or.inl ⟨ht, ?_⟩
  rw [etc3Cond_def]; rw [lexLt_def] at hlt_ns
  rcases hlt_ns with h1 | ⟨h1, h2⟩
  · exact Or.inl ⟨hz, h1⟩
  · exact Or.inr ⟨h1, h2⟩

/-- Every in-flight `inMass` packet carries a strictly positive denominator whenever `uz j 0 ≥ 1`.
-/
theorem inMass_z_pos {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (huz0 : ∀ j, 1 ≤ uz j 0)
    (k : ℕ) {i l : V} {ym : ℤ} {zm : ℕ}
    (h : (algoExec D outOrder uy uz k).inMass i l = some (ym, zm)) : 1 ≤ zm := by
  classical
  cases k with
  | zero => simp at h
  | succ k =>
    by_cases hm : mTrFlag D uz (algoExec D outOrder uy uz k) i ∧
        rrNext D outOrder i ((algoExec D outOrder uy uz k).rrPtr i) = l
    · rw [algoExec_succ, algoStep_inMass_pos hm.1 hm.2] at h
      have hzm : zm = zPost D (algoExec D outOrder uy uz k) i +
          uz i ((algoExec D outOrder uy uz k).subCnt i) :=
        (Prod.mk.inj (Option.some.inj h)).2.symm
      rw [hzm]
      have hm1 := hm.1
      rw [mTrFlag_def] at hm1
      rcases hm1 with ⟨_, h3⟩ | huz1
      · rw [etc3Cond_def] at h3
        rcases h3 with ⟨hz, _⟩ | ⟨heq, _⟩
        · omega
        · have hzs := zs_pos (D := D) (outOrder := outOrder) (uy := uy) huz0 k i
          have hle := lexLe_self_nextStatePair D (algoExec D outOrder uy uz k) i
          rw [lexLe_def] at hle
          have hns : 1 ≤ (nextStatePair D (algoExec D outOrder uy uz k) i).1 := by
            rcases hle with hlt | ⟨heq', _⟩ <;> omega
          omega
      · omega
    · rw [algoExec_succ, algoStep_inMass_neg hm] at h
      cases h

private lemma zero_buf_and_post_aux {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (huz0 : ∀ j, 1 ≤ uz j 0) (k : ℕ) :
    (∀ j, (algoExec D outOrder uy uz k).zBuf j = 0 →
      (algoExec D outOrder uy uz k).yBuf j = 0) ∧
    (∀ j, zPost D (algoExec D outOrder uy uz k) j = 0 →
      yPost D (algoExec D outOrder uy uz k) j = 0) := by
  classical
  induction k with
  | zero =>
    have hzb : ∀ j, (algoExec D outOrder uy uz 0).zBuf j = 0 →
        (algoExec D outOrder uy uz 0).yBuf j = 0 := fun j h ↦ by
      have := huz0 j; rw [algoExec_zero, initState_zBuf] at h; omega
    refine ⟨hzb, fun j h ↦ ?_⟩
    have := huz0 j
    have hzle := zBuf_le_zPost D (algoExec D outOrder uy uz 0) j
    rw [h, algoExec_zero, initState_zBuf] at hzle; omega
  | succ k ih =>
    have hbuf : ∀ j, (algoExec D outOrder uy uz (k + 1)).zBuf j = 0 →
        (algoExec D outOrder uy uz (k + 1)).yBuf j = 0 := fun j hz ↦ by
      by_cases hm : mTrFlag D uz (algoExec D outOrder uy uz k) j
      · rw [algoExec_succ, algoStep_yBuf_pos hm]
      · rw [algoExec_succ, algoStep_zBuf_neg hm] at hz
        rw [algoExec_succ, algoStep_yBuf_neg hm]
        exact ih.2 j hz
    refine ⟨hbuf, fun j hz ↦ ?_⟩
    have hzb0 : (algoExec D outOrder uy uz (k + 1)).zBuf j = 0 :=
      Nat.le_zero.mp (hz ▸ zBuf_le_zPost D _ j)
    have hyb0 := hbuf j hzb0
    have hin0 : ∀ i, D.Adj i j → (algoExec D outOrder uy uz (k + 1)).inMass i j = none := by
      intro i hadj
      by_contra hne
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
      have hzpos := inMass_z_pos huz0 (k + 1) hp
      let g : V → ℕ := fun x ↦ if D.Adj x j then
        match (algoExec D outOrder uy uz (k + 1)).inMass x j with
        | some (_, zm) => zm | none => 0 else 0
      have hgt : g i = p.2 := by simp only [g, hadj, ↓reduceIte, hp]
      have hterm : p.2 ≤ ∑ x : V, g x := by
        rw [← hgt]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hz' := hz
      rw [zPost_eq_sum] at hz'
      change (algoExec D outOrder uy uz (k + 1)).zBuf j + ∑ x : V, g x = 0 at hz'
      omega
    rw [yPost_eq_sum, hyb0, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hadj : D.Adj i j
    · simp only [hadj, ↓reduceIte, hin0 i hadj]
    · simp only [hadj, ↓reduceIte]

/-- Zero `zBuf` forces zero `yBuf` at every node and step when `uz j 0 ≥ 1`. -/
theorem zBuf_eq_zero_imp_yBuf {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (huz0 : ∀ j, 1 ≤ uz j 0) (k : ℕ) (j : V)
    (hz : (algoExec D outOrder uy uz k).zBuf j = 0) :
    (algoExec D outOrder uy uz k).yBuf j = 0 :=
  (zero_buf_and_post_aux huz0 k).1 j hz

/-- Zero `zPost` forces zero `yPost` at every node and step when `uz j 0 ≥ 1`. -/
theorem zPost_eq_zero_imp_yPost {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} (huz0 : ∀ j, 1 ≤ uz j 0) (k : ℕ) (j : V)
    (hz : zPost D (algoExec D outOrder uy uz k) j = 0) :
    yPost D (algoExec D outOrder uy uz k) j = 0 :=
  (zero_buf_and_post_aux huz0 k).2 j hz

end BasicInvariants

section SubstateScheduleAndConservation

variable {V : Type*} [Fintype V]

/-- Total post-reception `y`-mass at step `k`. -/
noncomputable def totalPostY (D : Digraph V) (st : AlgoState V) : ℤ :=
  ∑ j : V, yPost D st j

/-- Total post-reception `z`-mass at step `k`. -/
noncomputable def totalPostZ (D : Digraph V) (st : AlgoState V) : ℕ :=
  ∑ j : V, zPost D st j

/-- Remaining uninjected `y`-substates across the network. -/
def totalRemY (Dmax : ℕ) (uy : V → ℕ → ℤ) (st : AlgoState V) : ℤ :=
  ∑ j : V, ∑ s ∈ Finset.Ico (st.subCnt j) (Dmax + 2), uy j s

/-- Remaining uninjected `z`-substates across the network. -/
def totalRemZ (Dmax : ℕ) (uz : V → ℕ → ℕ) (st : AlgoState V) : ℕ :=
  ∑ j : V, ∑ s ∈ Finset.Ico (st.subCnt j) (Dmax + 2), uz j s

private lemma sum_Ico_succ_eq_sub_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (a b : ℕ) (h0 : ∀ s, b ≤ s → f s = 0) :
    f a + ∑ s ∈ Finset.Ico (a + 1) b, f s = ∑ s ∈ Finset.Ico a b, f s := by
  by_cases hab : a < b
  · rw [← Finset.sum_eq_sum_Ico_succ_bot hab]
  · have hge : b ≤ a := not_lt.mp hab
    rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le hge,
      Finset.sum_empty, add_zero, h0 a hge]

/-- Total `y`-mass plus uninjected `y`-substates is invariant along `algoExec`. -/
theorem totalPostY_add_rem_eq {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v)
    (outOrder : OutOrder D) {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) (k : ℕ) :
    totalPostY D (algoExec D outOrder uy uz k) +
        totalRemY Dmax uy (algoExec D outOrder uy uz k) =
      (Dmax + 2 : ℤ) * ∑ v : V, yInit v := by
  classical
  induction k with
  | zero =>
    have hp : totalPostY D (algoExec D outOrder uy uz 0) = ∑ j : V, uy j 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [yPost_eq_sum]; simp
    rw [hp]
    simp only [totalRemY, algoExec_zero, initState_subCnt, ← Finset.sum_add_distrib]
    have hsum : ∀ j : V, uy j 0 + ∑ s ∈ Finset.Ico 1 (Dmax + 2), uy j s =
        (Dmax + 2 : ℤ) * yInit j := fun j ↦ by
      rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < Dmax + 2), ← Finset.range_eq_Ico]
      exact (hSub j).uy_sum
    simp_rw [hsum, ← Finset.mul_sum]
  | succ k ih =>
    set st := algoExec D outOrder uy uz k
    have hp : totalPostY D (algoStep D outOrder uy uz st) =
        ∑ j : V, (yPost D st j + if mTrFlag D uz st j then uy j (st.subCnt j) else 0) := by
      rw [totalPostY]
      conv_lhs => arg 2; ext j; rw [yPost_eq_sum]
      rw [Finset.sum_add_distrib]
      trans ((∑ j : V, (algoStep D outOrder uy uz st).yBuf j) +
          ∑ i : V, (if mTrFlag D uz st i then yPost D st i + uy i (st.subCnt i) else 0))
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hm : mTrFlag D uz st i
        · have hradj : D.Adj i (rrNext D outOrder i (st.rrPtr i)) := rrNext_adj outOrder (hPos i) _
          simp only [hm, ↓reduceIte]
          rw [Finset.sum_eq_single (rrNext D outOrder i (st.rrPtr i))]
          · simp only [hradj, ↓reduceIte, algoStep_inMass_pos hm rfl]
          · intro l _ hne
            by_cases hadj : D.Adj i l
            · simp only [hadj, ↓reduceIte, algoStep_inMass_neg (fun h ↦ hne h.2.symm)]
            · simp only [hadj, ↓reduceIte]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hadj : D.Adj i l
          · simp only [hadj, ↓reduceIte, algoStep_inMass_neg (fun h ↦ hm h.1)]
          · simp only [hadj, ↓reduceIte]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hm : mTrFlag D uz st j
        · simp only [hm, ↓reduceIte, algoStep_yBuf_pos hm, zero_add]
        · simp only [hm, ↓reduceIte, algoStep_yBuf_neg hm]
    rw [algoExec_succ, hp]
    have hrem : totalRemY Dmax uy (algoStep D outOrder uy uz st) =
        ∑ j : V, ∑ s ∈ Finset.Ico (if mTrFlag D uz st j then st.subCnt j + 1 else st.subCnt j)
          (Dmax + 2), uy j s :=
      Finset.sum_congr rfl fun j _ ↦ by rw [algoStep_subCnt]
    rw [hrem, ← Finset.sum_add_distrib, ← ih, totalPostY, totalRemY, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hm : mTrFlag D uz st j
    · simp only [hm, ↓reduceIte, add_assoc]
      congr 1
      exact sum_Ico_succ_eq_sub_zero (uy j) (st.subCnt j) (Dmax + 2)
        fun s hs ↦ (hSub j).uy_zero_after s (by omega)
    · simp only [hm, ↓reduceIte, add_zero]

/-- Total `z`-mass plus uninjected `z`-substates is invariant along `algoExec`. -/
theorem totalPostZ_add_rem_eq {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v)
    (outOrder : OutOrder D) {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) (k : ℕ) :
    totalPostZ D (algoExec D outOrder uy uz k) +
        totalRemZ Dmax uz (algoExec D outOrder uy uz k) =
      Fintype.card V * (Dmax + 2) := by
  classical
  induction k with
  | zero =>
    have hp : totalPostZ D (algoExec D outOrder uy uz 0) = ∑ j : V, uz j 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [zPost_eq_sum]; simp
    rw [hp]
    simp only [totalRemZ, algoExec_zero, initState_subCnt, ← Finset.sum_add_distrib]
    have hsum : ∀ j : V, uz j 0 + ∑ s ∈ Finset.Ico 1 (Dmax + 2), uz j s = Dmax + 2 := fun j ↦ by
      rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < Dmax + 2)]
      have hcongr : ∑ s ∈ Finset.Ico 0 (Dmax + 2), uz j s =
          ∑ _ ∈ Finset.Ico 0 (Dmax + 2), 1 :=
        Finset.sum_congr rfl fun s hs ↦
          (hSub j).uz_one_le s (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2)
      rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one, Nat.sub_zero]
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  | succ k ih =>
    set st := algoExec D outOrder uy uz k
    have hp : totalPostZ D (algoStep D outOrder uy uz st) =
        ∑ j : V, (zPost D st j + if mTrFlag D uz st j then uz j (st.subCnt j) else 0) := by
      rw [totalPostZ]
      conv_lhs => arg 2; ext j; rw [zPost_eq_sum]
      rw [Finset.sum_add_distrib]
      trans ((∑ j : V, (algoStep D outOrder uy uz st).zBuf j) +
          ∑ i : V, (if mTrFlag D uz st i then zPost D st i + uz i (st.subCnt i) else 0))
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hm : mTrFlag D uz st i
        · have hradj : D.Adj i (rrNext D outOrder i (st.rrPtr i)) := rrNext_adj outOrder (hPos i) _
          simp only [hm, ↓reduceIte]
          rw [Finset.sum_eq_single (rrNext D outOrder i (st.rrPtr i))]
          · simp only [hradj, ↓reduceIte, algoStep_inMass_pos hm rfl]
          · intro l _ hne
            by_cases hadj : D.Adj i l
            · simp only [hadj, ↓reduceIte, algoStep_inMass_neg (fun h ↦ hne h.2.symm)]
            · simp only [hadj, ↓reduceIte]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hadj : D.Adj i l
          · simp only [hadj, ↓reduceIte, algoStep_inMass_neg (fun h ↦ hm h.1)]
          · simp only [hadj, ↓reduceIte]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hm : mTrFlag D uz st j
        · simp only [hm, ↓reduceIte, algoStep_zBuf_pos hm, zero_add]
        · simp only [hm, ↓reduceIte, algoStep_zBuf_neg hm]
    rw [algoExec_succ, hp]
    have hrem : totalRemZ Dmax uz (algoStep D outOrder uy uz st) =
        ∑ j : V, ∑ s ∈ Finset.Ico (if mTrFlag D uz st j then st.subCnt j + 1 else st.subCnt j)
          (Dmax + 2), uz j s :=
      Finset.sum_congr rfl fun j _ ↦ by rw [algoStep_subCnt]
    rw [hrem, ← Finset.sum_add_distrib, ← ih, totalPostZ, totalRemZ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hm : mTrFlag D uz st j
    · simp only [hm, ↓reduceIte, add_assoc]
      congr 1
      exact sum_Ico_succ_eq_sub_zero (uz j) (st.subCnt j) (Dmax + 2)
        fun s hs ↦ (hSub j).uz_zero_after s (by omega)
    · simp only [hm, ↓reduceIte, add_zero]

/-- For `k ≤ Dmax + 1`, every node has injected `k` extra substates and has `subCnt = k + 1`. -/
theorem subCnt_eq_add_one_of_le {D : Digraph V} {outOrder : OutOrder D}
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k : ℕ} (hk : k ≤ Dmax + 1) (j : V) :
    (algoExec D outOrder uy uz k).subCnt j = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (Nat.le_of_succ_le hk)
    have hm : mTrFlag D uz (algoExec D outOrder uy uz k) j := by
      rw [mTrFlag_def]
      exact Or.inr (by rw [hih]; exact (hSub j).uz_one_le (k + 1) hk)
    rw [algoExec_succ, algoStep_subCnt_pos hm, hih]

/-- For `k ≥ Dmax + 1`, `subCnt` stays at least `Dmax + 2`. -/
theorem subCnt_ge_of_ge {D : Digraph V} {outOrder : OutOrder D}
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k : ℕ} (hk : Dmax + 1 ≤ k) (j : V) :
    Dmax + 2 ≤ (algoExec D outOrder uy uz k).subCnt j := by
  classical
  induction k, hk using Nat.le_induction with
  | base => rw [subCnt_eq_add_one_of_le hSub le_rfl j]
  | succ m _ ih => rw [algoExec_succ, algoStep_subCnt]; split_ifs <;> omega

/-- For `k ≥ Dmax + 1`, no further nonzero substates are injected (`uy = 0, uz = 0`). -/
theorem uy_uz_subCnt_eq_zero {D : Digraph V} {outOrder : OutOrder D}
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k : ℕ} (hk : Dmax + 1 ≤ k) (j : V) :
    uy j ((algoExec D outOrder uy uz k).subCnt j) = 0 ∧
      uz j ((algoExec D outOrder uy uz k).subCnt j) = 0 := by
  have hge := subCnt_ge_of_ge (D := D) (outOrder := outOrder) hSub hk j
  exact ⟨(hSub j).uy_zero_after _ (by omega), (hSub j).uz_zero_after _ (by omega)⟩

/-- For `k ≥ Dmax + 1`, `mTrFlag` reduces purely to `triggerCond ∧ etc3Cond`. -/
theorem mTrFlag_iff_of_ge {D : Digraph V} {outOrder : OutOrder D}
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k : ℕ} (hk : Dmax + 1 ≤ k) (j : V) :
    mTrFlag D uz (algoExec D outOrder uy uz k) j ↔
      triggerCond D (algoExec D outOrder uy uz k) j ∧
        etc3Cond D (algoExec D outOrder uy uz k) j := by
  have huz0 := (uy_uz_subCnt_eq_zero (D := D) (outOrder := outOrder) hSub hk j).2
  rw [mTrFlag_def, huz0]; simp

/-- For `k ≥ Dmax + 1`, total `yPost` equals `(Dmax + 2) * ∑ yInit`. -/
theorem sum_yPost_eq {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v)
    (outOrder : OutOrder D) {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k : ℕ} (hk : Dmax + 1 ≤ k) :
    ∑ j : V, yPost D (algoExec D outOrder uy uz k) j = (Dmax + 2 : ℤ) * ∑ v : V, yInit v := by
  have hrem : totalRemY Dmax uy (algoExec D outOrder uy uz k) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.Ico_eq_empty_of_le (subCnt_ge_of_ge (D := D) (outOrder := outOrder) hSub hk j),
        Finset.sum_empty]
  have hcons := totalPostY_add_rem_eq hPos outOrder hSub k
  rw [hrem, add_zero] at hcons; exact hcons

/-- For `k ≥ Dmax + 1`, total `zPost` equals `Fintype.card V * (Dmax + 2)`. -/
theorem sum_zPost_eq {D : Digraph V} (hPos : ∀ v, 0 < D.outDegree v)
    (outOrder : OutOrder D) {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k : ℕ} (hk : Dmax + 1 ≤ k) :
    ∑ j : V, zPost D (algoExec D outOrder uy uz k) j = Fintype.card V * (Dmax + 2) := by
  have hrem : totalRemZ Dmax uz (algoExec D outOrder uy uz k) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.Ico_eq_empty_of_le (subCnt_ge_of_ge (D := D) (outOrder := outOrder) hSub hk j),
        Finset.sum_empty]
  have hcons := totalPostZ_add_rem_eq hPos outOrder hSub k
  rw [hrem, add_zero] at hcons; exact hcons

end SubstateScheduleAndConservation

section LeadingMassAndBroadcast

variable {V : Type*} [Fintype V]

/-- Every step admits at least one node holding a leading mass with `0 < zPost`. -/
theorem exists_isLeadingMass {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hPos : ∀ v, 0 < D.outDegree v) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) (k : ℕ) :
    ∃ v : V, IsLeadingMass D (algoExec D outOrder uy uz k) v ∧
      0 < zPost D (algoExec D outOrder uy uz k) v := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  let S := (Finset.univ : Finset V).image
    fun u ↦ toLex (zPost D (algoExec D outOrder uy uz k) u, yPost D (algoExec D outOrder uy uz k) u)
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (S.max'_mem (hne.image _))
  have hlead : IsLeadingMass D (algoExec D outOrder uy uz k) v := by
    rw [isLeadingMass_iff_lexLe]; intro i; rw [lexLe_iff_toLex, hv]
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  refine ⟨v, hlead, ?_⟩
  have hsum : 0 < totalPostZ D (algoExec D outOrder uy uz k) := by
    by_cases hk : k ≤ Dmax + 1
    · have hcons := totalPostZ_add_rem_eq hPos outOrder hSub k
      have hcard : 0 < Fintype.card V := by omega
      have hrem : totalRemZ Dmax uz (algoExec D outOrder uy uz k) =
          Fintype.card V * (Dmax + 1 - k) := by
        simp only [totalRemZ]
        have h1 : ∀ j : V, ∑ s ∈ Finset.Ico ((algoExec D outOrder uy uz k).subCnt j) (Dmax + 2),
            uz j s = Dmax + 1 - k := fun j ↦ by
          rw [subCnt_eq_add_one_of_le hSub hk j]
          have hcongr : ∑ s ∈ Finset.Ico (k + 1) (Dmax + 2), uz j s =
              ∑ _ ∈ Finset.Ico (k + 1) (Dmax + 2), 1 :=
            Finset.sum_congr rfl fun s hs ↦
              (hSub j).uz_one_le s (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2)
          rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
        simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hlt : totalRemZ Dmax uz (algoExec D outOrder uy uz k) < Fintype.card V * (Dmax + 2) := by
        rw [hrem]; exact Nat.mul_lt_mul_of_pos_left (by omega) hcard
      omega
    · rw [totalPostZ, sum_zPost_eq hPos outOrder hSub (by omega)]; positivity
  by_contra hz0
  rw [isLeadingMass_def] at hlead
  have hzero : totalPostZ D (algoExec D outOrder uy uz k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      Nat.le_zero.mp (le_trans (hlead.1 i) (Nat.le_of_not_lt hz0))
  omega

/-- Master joint invariant for Lemma 1 (`before_second_lemma_sharp`): at every step `k`, all
`(zs i, ys i)` pairs are lexicographically `≤` any leading mass `(zPost j, yPost j)`. -/
theorem before_second_lemma_sharp {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v)) (k : ℕ) :
    ∃ v : V, IsLeadingMass D (algoExec D outOrder uy uz k) v ∧
      ∀ i : V, lexLe ((algoExec D outOrder uy uz k).zs i) ((algoExec D outOrder uy uz k).ys i)
        (zPost D (algoExec D outOrder uy uz k) v) (yPost D (algoExec D outOrder uy uz k) v) := by
  classical
  have hPos : ∀ v, 0 < D.outDegree v := outDegree_pos_of_stronglyConnected hNontriv hLoopless hSC
  have huz0 : ∀ j, 1 ≤ uz j 0 := fun j ↦ ((hSub j).uz_one_le 0 (Nat.zero_le _)).symm.le
  induction k with
  | zero =>
    obtain ⟨v, hv, _⟩ := exists_isLeadingMass hNontriv hPos outOrder hSub 0
    refine ⟨v, hv, fun i ↦ ?_⟩
    have hz : zPost D (algoExec D outOrder uy uz 0) i = uz i 0 := by rw [zPost_eq_sum]; simp
    have hy : yPost D (algoExec D outOrder uy uz 0) i = uy i 0 := by rw [yPost_eq_sum]; simp
    have hle := isLeadingMass_iff_lexLe.mp hv i
    rw [hz, hy] at hle
    simpa using hle
  | succ k ih =>
    obtain ⟨v, hv, hdom⟩ := ih
    obtain ⟨w, hw, _⟩ := exists_isLeadingMass hNontriv hPos outOrder hSub (k + 1)
    set st := algoExec D outOrder uy uz k
    have hdest : ∃ u : V, lexLe (zPost D st v) (yPost D st v)
        (zPost D (algoExec D outOrder uy uz (k + 1)) u)
        (yPost D (algoExec D outOrder uy uz (k + 1)) u) := by
      by_cases hm : mTrFlag D uz st v
      · let u := rrNext D outOrder v (st.rrPtr v)
        refine ⟨u, ?_⟩
        have hadj : D.Adj v u := rrNext_adj outOrder (hPos v) _
        have hin : (algoExec D outOrder uy uz (k + 1)).inMass v u =
            some (yPost D st v + uy v (st.subCnt v), zPost D st v + uz v (st.subCnt v)) := by
          rw [algoExec_succ, algoStep_inMass_pos hm rfl]
        let fz : V → ℕ := fun x ↦ if D.Adj x u then
          match (algoExec D outOrder uy uz (k + 1)).inMass x u with
          | some (_, zm) => zm | none => 0 else 0
        have hz_eq_u : zPost D (algoExec D outOrder uy uz (k + 1)) u =
            (algoExec D outOrder uy uz (k + 1)).zBuf u + ∑ i : V, fz i :=
          zPost_eq_sum D _ u
        have hfv : fz v = zPost D st v + uz v (st.subCnt v) := by
          simp only [fz, hadj, ↓reduceIte, hin]
        have hle_sum : fz v ≤ ∑ i : V, fz i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        have hle_z : zPost D st v + uz v (st.subCnt v) ≤
            zPost D (algoExec D outOrder uy uz (k + 1)) u := by omega
        by_cases hsub : st.subCnt v ≤ Dmax + 1
        · have huz1 : uz v (st.subCnt v) = 1 := (hSub v).uz_one_le _ hsub
          rw [lexLe_def]; exact Or.inl (by omega)
        · have hgt : Dmax + 1 < st.subCnt v := Nat.lt_of_not_le hsub
          have huy0 : uy v (st.subCnt v) = 0 := (hSub v).uy_zero_after _ hgt
          have huz0' : uz v (st.subCnt v) = 0 := (hSub v).uz_zero_after _ hgt
          rw [huz0', add_zero] at hle_z hin hfv
          rcases lt_or_eq_of_le hle_z with hlt | heq
          · rw [lexLe_def]; exact Or.inl hlt
          · rw [lexLe_def]; refine Or.inr ⟨heq, ?_⟩
            have hzbuf0 : (algoExec D outOrder uy uz (k + 1)).zBuf u = 0 := by omega
            have hybuf0 := zBuf_eq_zero_imp_yBuf huz0 (k + 1) u hzbuf0
            have hrest0 : ∀ i : V, i ≠ v →
                (algoExec D outOrder uy uz (k + 1)).inMass i u = none := fun i hne ↦ by
              by_contra hne_none
              obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne_none
              have hzpos := inMass_z_pos huz0 (k + 1) hp
              have hadj_i : D.Adj i u := inMass_adj hPos (k + 1) hp
              have hfi : fz i = p.2 := by simp only [fz, hadj_i, ↓reduceIte, hp]
              have hdisj := Finset.add_le_sum (s := (Finset.univ : Finset V)) (f := fz)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v) (Finset.mem_univ i) hne.symm
              omega
            have hy_eq_u : yPost D (algoExec D outOrder uy uz (k + 1)) u =
                (algoExec D outOrder uy uz (k + 1)).yBuf u + ∑ i : V, (if D.Adj i u then
                  match (algoExec D outOrder uy uz (k + 1)).inMass i u with
                  | some (ym, _) => ym | none => 0 else 0) :=
              yPost_eq_sum D _ u
            rw [hy_eq_u, hybuf0, zero_add, Finset.sum_eq_single v]
            · simp only [hadj, ↓reduceIte, hin, huy0, add_zero]; exact le_rfl
            · intro i _ hne
              by_cases hadji : D.Adj i u
              · simp only [hadji, ↓reduceIte, hrest0 i hne]
              · simp only [hadji, ↓reduceIte]
            · intro hmem; exact (hmem (Finset.mem_univ v)).elim
      · refine ⟨v, ?_⟩
        have hzb : (algoExec D outOrder uy uz (k + 1)).zBuf v = zPost D st v := by
          rw [algoExec_succ]; exact algoStep_zBuf_neg hm
        have hz_le : zPost D st v ≤ zPost D (algoExec D outOrder uy uz (k + 1)) v := by
          have h := zBuf_le_zPost D (algoExec D outOrder uy uz (k + 1)) v
          rwa [hzb] at h
        rcases lt_or_eq_of_le hz_le with hlt | heq
        · rw [lexLe_def]; exact Or.inl hlt
        · rw [lexLe_def]; refine Or.inr ⟨heq, ?_⟩
          let fz : V → ℕ := fun x ↦ if D.Adj x v then
            match (algoExec D outOrder uy uz (k + 1)).inMass x v with
            | some (_, zm) => zm | none => 0 else 0
          have hz_eq_v : zPost D (algoExec D outOrder uy uz (k + 1)) v =
              (algoExec D outOrder uy uz (k + 1)).zBuf v + ∑ i : V, fz i :=
            zPost_eq_sum D _ v
          have hin0 : ∀ i, D.Adj i v →
              (algoExec D outOrder uy uz (k + 1)).inMass i v = none := fun i hadj ↦ by
            by_contra hne
            obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
            have hzpos := inMass_z_pos huz0 (k + 1) hp
            have hfi : fz i = p.2 := by simp only [fz, hadj, ↓reduceIte, hp]
            have hle := Finset.single_le_sum (f := fz) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)
            omega
          have hyb : (algoExec D outOrder uy uz (k + 1)).yBuf v = yPost D st v := by
            rw [algoExec_succ]; exact algoStep_yBuf_neg hm
          have hy_eq_v : yPost D (algoExec D outOrder uy uz (k + 1)) v =
              (algoExec D outOrder uy uz (k + 1)).yBuf v + ∑ i : V, (if D.Adj i v then
                match (algoExec D outOrder uy uz (k + 1)).inMass i v with
                | some (ym, _) => ym | none => 0 else 0) :=
            yPost_eq_sum D _ v
          have hsum0 : ∑ i : V, (if D.Adj i v then
              match (algoExec D outOrder uy uz (k + 1)).inMass i v with
              | some (ym, _) => ym | none => 0 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              by_cases hadj : D.Adj i v
              · simp only [hadj, ↓reduceIte, hin0 i hadj]
              · simp only [hadj, ↓reduceIte]
          rw [hy_eq_v, hyb, hsum0, add_zero]
    have hgrow : lexLe (zPost D st v) (yPost D st v)
        (zPost D (algoExec D outOrder uy uz (k + 1)) w)
        (yPost D (algoExec D outOrder uy uz (k + 1)) w) :=
      let ⟨u, hu⟩ := hdest; lexLe_trans hu (isLeadingMass_iff_lexLe.mp hw u)
    refine ⟨w, hw, fun i ↦ lexLe_trans ?_ hgrow⟩
    rw [algoExec_succ, algoStep_zs, algoStep_ys]
    by_cases ht : triggerCond D st i
    · by_cases h2 : etc2Cond D st i
      · rw [nextStatePair_of_etc2 ht h2]; exact isLeadingMass_iff_lexLe.mp hv i
      · rw [nextStatePair_of_not_etc2 ht h2]
        by_cases h1 : etc1Cond D st i
        · obtain ⟨_, nbr, _, heq⟩ := etc1Pair_of_cond h1
          rw [heq]
          rcases rxState_eq_ys_zs_or_zero k i nbr with h0 | ⟨_, hrx⟩
          · rw [h0]
            have hz_pos : 1 ≤ st.zs nbr :=
              zs_pos (D := D) (outOrder := outOrder) (uy := uy) huz0 k nbr
            have hdn := hdom nbr
            rw [lexLe_def] at hdn ⊢
            exact Or.inl (by rcases hdn with hlt | ⟨heq0, _⟩ <;> omega)
          · rw [hrx]; exact hdom nbr
        · rw [etc1Pair_eq_self_of_not D st i h1]; exact hdom i
    · rw [nextStatePair_of_not_trigger ht]; exact hdom i

/-- **Lemma 1 (`\label{before_second_lemma}`, `main.tex:606-615`)**: If `j` holds a leading mass
at step `k₀`, then every node `i` satisfies `z_i^s[k₀] ≤ z_j[k₀]` or
`(z_i^s[k₀] = z_j[k₀] ∧ y_i^s[k₀] ≤ y_j[k₀])`. -/
theorem before_second_lemma {D : Digraph V} (hNontriv : 2 ≤ Fintype.card V)
    (hLoopless : D.IsLoopless) (hSC : D.IsStronglyConnected) (outOrder : OutOrder D)
    {Dmax : ℕ} {yInit : V → ℤ} {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ}
    (hSub : ∀ v, IsValidSubstates Dmax (yInit v) (uy v) (uz v))
    {k₀ : ℕ} {j : V} (hLead : IsLeadingMass D (algoExec D outOrder uy uz k₀) j) :
    ∀ i : V, (algoExec D outOrder uy uz k₀).zs i ≤ zPost D (algoExec D outOrder uy uz k₀) j ∨
      ((algoExec D outOrder uy uz k₀).zs i = zPost D (algoExec D outOrder uy uz k₀) j ∧
        (algoExec D outOrder uy uz k₀).ys i ≤ yPost D (algoExec D outOrder uy uz k₀) j) := by
  obtain ⟨v, hv, hdom⟩ := before_second_lemma_sharp hNontriv hLoopless hSC outOrder hSub k₀
  rw [isLeadingMass_def] at hLead hv
  have hzv : zPost D (algoExec D outOrder uy uz k₀) v = zPost D (algoExec D outOrder uy uz k₀) j :=
    le_antisymm (hLead.1 v) (hv.1 j)
  have hyv : yPost D (algoExec D outOrder uy uz k₀) v = yPost D (algoExec D outOrder uy uz k₀) j :=
    le_antisymm (hLead.2 v hzv) (hv.2 j hzv.symm)
  intro i
  have hdi := hdom i
  rw [lexLe_def] at hdi
  rcases hdi with hlt | ⟨heq, hle⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

/-- General broadcast frontier invariant propagated from `k = 0`: whenever `(z*, y*)` (`0 < z*`)
upper-bounds `(zs, ys)` at step `k + 1` (hence at all `t ≤ k + 1`), every node knowing `(z*, y*)`
at `k` ensures all its out-neighbors either already know `(z*, y*)` or hold `inState u w =
some (y*, z*)` at step `k`. -/
theorem broadcast_frontier_from_zero {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {zStar : ℕ} {yStar : ℤ} (hzPos : 0 < zStar) (k : ℕ)
    (hBound : ∀ u : V, lexLe ((algoExec D outOrder uy uz (k + 1)).zs u)
      ((algoExec D outOrder uy uz (k + 1)).ys u) zStar yStar) :
    ∀ u : V,
      ((algoExec D outOrder uy uz k).zs u = zStar ∧ (algoExec D outOrder uy uz k).ys u = yStar) →
      ∀ w : V, D.Adj u w →
        ((algoExec D outOrder uy uz k).inState u w = some (yStar, zStar) ∨
          ((algoExec D outOrder uy uz k).zs w = zStar ∧
            (algoExec D outOrder uy uz k).ys w = yStar)) := by
  induction k with
  | zero =>
    intro u ⟨hzu, hyu⟩ w hadj
    left
    rw [algoExec_zero, initState_inState_of_adj hadj]
    rw [algoExec_zero, initState_zs] at hzu
    rw [algoExec_zero, initState_ys] at hyu
    rw [hzu, hyu]
  | succ m ih =>
    have hBoundM : ∀ u : V, lexLe ((algoExec D outOrder uy uz (m + 1)).zs u)
        ((algoExec D outOrder uy uz (m + 1)).ys u) zStar yStar := fun u ↦
      lexLe_trans (lexLe_zs_ys_succ (m + 1) u) (hBound u)
    have ih' := ih hBoundM
    intro u ⟨hzu, hyu⟩ w hadj
    by_cases hprev : (algoExec D outOrder uy uz m).zs u = zStar ∧
        (algoExec D outOrder uy uz m).ys u = yStar
    · right
      rcases ih' u hprev w hadj with hin | ⟨hzw, hyw⟩
      · have htr : triggerCond D (algoExec D outOrder uy uz m) w := by
          rw [triggerCond_def]
          exact ⟨u, hadj, Or.inr (by rw [rxState_some hin]; exact hzPos.ne')⟩
        have hle1 : lexLe zStar yStar ((algoExec D outOrder uy uz (m + 1)).zs w)
            ((algoExec D outOrder uy uz (m + 1)).ys w) := by
          rw [algoExec_succ, algoStep_zs, algoStep_ys]
          by_cases h2 : etc2Cond D (algoExec D outOrder uy uz m) w
          · rw [nextStatePair_of_etc2 htr h2]
            have hnbr := lexLe_etc1Pair_neighbor (D := D) (st := algoExec D outOrder uy uz m) hadj
            rw [rxState_some hin] at hnbr
            rw [etc2Cond_def] at h2
            have hlt' := lexLt_of_lexLe_of_lexLt hnbr h2
            rw [lexLt_def] at hlt'; rw [lexLe_def]
            exact hlt'.elim Or.inl fun ⟨h1, h2'⟩ ↦ Or.inr ⟨h1, h2'.le⟩
          · rw [nextStatePair_of_not_etc2 htr h2]
            have hnbr := lexLe_etc1Pair_neighbor (D := D) (st := algoExec D outOrder uy uz m) hadj
            rwa [rxState_some hin] at hnbr
        rw [lexLe_iff_toLex] at hle1
        have hle2 := lexLe_iff_toLex.mp (hBoundM w)
        have heq := congrArg ofLex (le_antisymm hle2 hle1)
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · have hle1 := lexLe_zs_ys_succ (D := D) (outOrder := outOrder) (uy := uy) (uz := uz) m w
        rw [hzw, hyw] at hle1
        rw [lexLe_iff_toLex] at hle1
        have hle2 := lexLe_iff_toLex.mp (hBoundM w)
        have heq := congrArg ofLex (le_antisymm hle2 hle1)
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · left
      have hsbr : sBrFlag D (algoExec D outOrder uy uz m) u := by
        set st := algoExec D outOrder uy uz m
        have hne : nextStatePair D st u ≠ (st.zs u, st.ys u) := by
          intro heq; apply hprev
          rw [algoExec_succ, algoStep_zs] at hzu
          rw [algoExec_succ, algoStep_ys] at hyu
          rw [heq] at hzu hyu; exact ⟨hzu, hyu⟩
        have ht : triggerCond D st u := by
          by_contra hnt; exact hne (nextStatePair_of_not_trigger hnt)
        rw [sBrFlag_def]
        refine ⟨ht, ?_⟩
        by_cases h2 : etc2Cond D st u
        · exact Or.inr h2
        · refine Or.inl ?_; by_contra h1
          have heq := nextStatePair_of_not_etc2 ht h2
          rw [etc1Pair_eq_self_of_not D st u h1] at heq; exact hne heq
      rw [algoExec_succ, algoStep_inState_pos hsbr hadj]
      rw [algoExec_succ, algoStep_zs] at hzu
      rw [algoExec_succ, algoStep_ys] at hyu
      rw [hzu, hyu]

/-- If `(z*, y*)` (`0 < z*`) upper-bounds `(zs, ys)` at step `k + 1`, then any node knowing
`(z*, y*)` at step `k` propagates `(z*, y*)` to every out-neighbor `w` at step `k + 1`. -/
theorem know_adj_succ_from_zero {D : Digraph V} {outOrder : OutOrder D}
    {uy : V → ℕ → ℤ} {uz : V → ℕ → ℕ} {zStar : ℕ} {yStar : ℤ} (hzPos : 0 < zStar) (k : ℕ)
    (hBound : ∀ u : V, lexLe ((algoExec D outOrder uy uz (k + 1)).zs u)
      ((algoExec D outOrder uy uz (k + 1)).ys u) zStar yStar)
    {u w : V} (hu : (algoExec D outOrder uy uz k).zs u = zStar ∧
      (algoExec D outOrder uy uz k).ys u = yStar) (hadj : D.Adj u w) :
    (algoExec D outOrder uy uz (k + 1)).zs w = zStar ∧
      (algoExec D outOrder uy uz (k + 1)).ys w = yStar := by
  rcases broadcast_frontier_from_zero hzPos k hBound u hu w hadj with hin | ⟨hzw, hyw⟩
  · have htr : triggerCond D (algoExec D outOrder uy uz k) w := by
      rw [triggerCond_def]
      exact ⟨u, hadj, Or.inr (by rw [rxState_some hin]; exact hzPos.ne')⟩
    have hle1 : lexLe zStar yStar ((algoExec D outOrder uy uz (k + 1)).zs w)
        ((algoExec D outOrder uy uz (k + 1)).ys w) := by
      rw [algoExec_succ, algoStep_zs, algoStep_ys]
      by_cases h2 : etc2Cond D (algoExec D outOrder uy uz k) w
      · rw [nextStatePair_of_etc2 htr h2]
        have hnbr := lexLe_etc1Pair_neighbor (D := D) (st := algoExec D outOrder uy uz k) hadj
        rw [rxState_some hin] at hnbr
        rw [etc2Cond_def] at h2
        have hlt' := lexLt_of_lexLe_of_lexLt hnbr h2
        rw [lexLt_def] at hlt'; rw [lexLe_def]
        exact hlt'.elim Or.inl fun ⟨h1, h2'⟩ ↦ Or.inr ⟨h1, h2'.le⟩
      · rw [nextStatePair_of_not_etc2 htr h2]
        have hnbr := lexLe_etc1Pair_neighbor (D := D) (st := algoExec D outOrder uy uz k) hadj
        rwa [rxState_some hin] at hnbr
    rw [lexLe_iff_toLex] at hle1
    have heq := congrArg ofLex (le_antisymm (lexLe_iff_toLex.mp (hBound w)) hle1)
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · have hle1 := lexLe_zs_ys_succ (D := D) (outOrder := outOrder) (uy := uy) (uz := uz) k w
    rw [hzw, hyw] at hle1
    rw [lexLe_iff_toLex] at hle1
    have heq := congrArg ofLex (le_antisymm (lexLe_iff_toLex.mp (hBound w)) hle1)
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

end LeadingMassAndBroadcast

end Papers.arxiv_2207_08244
