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
public import Papers.arxiv_2207_08244.BoundTrace

/-!
# Simulation Equivalence for the Theorem 1 Bound Counterexample

Proves `toAlgoState_fastExec`, showing that the computable `FastState` transition evaluator
(`BoundTrace.lean`) matches `algoExec` on `counterDigraph` at every time step `k : ℕ`, together
with exact fold accumulator characterizations (`foldStep_yP`, `foldStep_zP`, `foldStep_trig`,
`foldStep_e1`).

## Main declarations

- `Papers.arxiv_2207_08244.toAlgoState`
- `Papers.arxiv_2207_08244.toAlgoState_fastExec`

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Supporting simulation bridge for Theorem 1 (lines 663-667)

## Formalization notes

See `Disproofs.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08244

/-- Convert a computable `FastState` into an `AlgoState (Fin 35)`. -/
@[expose] def toAlgoState (st : FastState) : AlgoState (Fin 35) where
  yBuf j := (fastGet st j.1).yBuf
  zBuf j := (fastGet st j.1).zBuf
  ys j := (fastGet st j.1).ys
  zs j := (fastGet st j.1).zs
  subCnt j := (fastGet st j.1).subCnt
  rrPtr j := (fastGet st j.1).rrPtr
  inMass i l := match (fastGet st i.1).outMass with
    | some (t, ym, zm) => if t = l.1 then some (ym, zm) else none
    | none => none
  inState i l :=
    let ni := fastGet st i.1
    if ni.bcast && counterAdj i l then some (ni.ys, ni.zs) else none

private lemma counterUyNat_eq (j : Fin 35) (s : ℕ) : counterUyNat j.1 s = counterUy j s := by
  rcases s with _ | _ | _ | _ | _
  · simp [counterUyNat_def, counterUy_def]
  · simp [counterUyNat_def, counterUy_def]
  · simp [counterUyNat_def, counterUy_def]
  · simp only [counterUyNat_def, counterUy_def, counterYInit_def, Nat.blt_eq, Nat.beq_eq]
    split_ifs <;> rfl
  · simp [counterUyNat_def, counterUy_def]

private lemma toAlgoState_fastInit :
    toAlgoState fastInit = initState counterDigraph counterUy counterUz := by
  apply AlgoState.ext
  · funext j; simp [toAlgoState, fastGet_fastInit _ j.2, counterUyNat_eq]
  · funext j; simp [toAlgoState, fastGet_fastInit _ j.2, counterUz_def]
  · funext j; simp [toAlgoState, fastGet_fastInit _ j.2, counterUyNat_eq]
  · funext j; simp [toAlgoState, fastGet_fastInit _ j.2, counterUz_def]
  · funext j; simp [toAlgoState, fastGet_fastInit _ j.2]
  · funext j; simp [toAlgoState, fastGet_fastInit _ j.2]
  · funext i l; simp [toAlgoState, fastGet_fastInit _ i.2]
  · funext i l
    simp only [toAlgoState, fastGet_fastInit _ i.2, initState_inState,
      counterUyNat_eq, counterUz_def]
    by_cases hadj : counterAdj i l = true
    · have h' : counterDigraph.Adj i l := hadj
      simp [hadj, h']
    · have h' : ¬ counterDigraph.Adj i l := hadj
      simp [hadj, h']

private lemma list_sum_eq_fin_sum {M : Type*} [AddCommMonoid M] (L : List ℕ) (hnd : L.Nodup)
    (hlt : ∀ x ∈ L, x < 35) (g : ℕ → M) :
    (L.map g).sum = ∑ i : Fin 35, if i.1 ∈ L then g i.1 else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    have ha : a < 35 := hlt a (by simp)
    have hlt' : ∀ x ∈ L, x < 35 := fun x hx ↦ hlt x (by simp [hx])
    rw [List.map_cons, List.sum_cons, ih hnd.2 hlt']
    have h1 := Finset.add_sum_erase Finset.univ
      (fun i : Fin 35 ↦ if i.1 ∈ a :: L then g i.1 else 0)
      (Finset.mem_univ (⟨a, ha⟩ : Fin 35))
    have h2 := Finset.add_sum_erase Finset.univ
      (fun i : Fin 35 ↦ if i.1 ∈ L then g i.1 else 0)
      (Finset.mem_univ (⟨a, ha⟩ : Fin 35))
    simp only [List.mem_cons, true_or, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnd.1), zero_add] at h1 h2
    simp only [List.mem_cons]
    rw [← h1, ← h2]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ a := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [hne]

/-- Indicator whether neighbor `i` sends mass to `j` in `st`. -/
@[expose] def nHasM (st : FastState) (j i : ℕ) : Bool :=
  match (fastGet st i).outMass with | some (t, _, _) => Nat.beq t j | none => false

/-- Definitional unfolding of `nHasM`. -/
lemma nHasM_def (st : FastState) (j i : ℕ) :
    nHasM st j i =
      match (fastGet st i).outMass with
      | some (t, _, _) => Nat.beq t j
      | none => false := rfl

/-- Mass `y` sent from neighbor `i` to `j` in `st`. -/
@[expose] def nYm (st : FastState) (j i : ℕ) : ℤ :=
  match (fastGet st i).outMass with
  | some (t, ym, _) => if Nat.beq t j then ym else 0
  | none => 0

/-- Definitional unfolding of `nYm`. -/
lemma nYm_def (st : FastState) (j i : ℕ) :
    nYm st j i =
      match (fastGet st i).outMass with
      | some (t, ym, _) => if Nat.beq t j then ym else 0
      | none => 0 := rfl

/-- Mass `z` sent from neighbor `i` to `j` in `st`. -/
@[expose] def nZm (st : FastState) (j i : ℕ) : ℕ :=
  match (fastGet st i).outMass with
  | some (t, _, zm) => if Nat.beq t j then zm else 0
  | none => 0

/-- Definitional unfolding of `nZm`. -/
lemma nZm_def (st : FastState) (j i : ℕ) :
    nZm st j i =
      match (fastGet st i).outMass with
      | some (t, _, zm) => if Nat.beq t j then zm else 0
      | none => 0 := rfl

/-- Broadcast `z^s` visible from node `i` in `st`. -/
@[expose] def nRxZ (st : FastState) (i : ℕ) : ℕ :=
  if (fastGet st i).bcast then (fastGet st i).zs else 0

/-- Definitional unfolding of `nRxZ`. -/
lemma nRxZ_def (st : FastState) (i : ℕ) :
    nRxZ st i = if (fastGet st i).bcast then (fastGet st i).zs else 0 := rfl

/-- Broadcast `y^s` visible from node `i` in `st`. -/
@[expose] def nRxY (st : FastState) (i : ℕ) : ℤ :=
  if (fastGet st i).bcast then (fastGet st i).ys else 0

/-- Definitional unfolding of `nRxY`. -/
lemma nRxY_def (st : FastState) (i : ℕ) :
    nRxY st i = if (fastGet st i).bcast then (fastGet st i).ys else 0 := rfl

/-- Exact sum characterization of `(L.foldl (foldStep st j) a).yP`. -/
lemma foldStep_yP (st : FastState) (j : ℕ) (L : List ℕ) (a : FoldAcc) :
    (L.foldl (foldStep st j) a).yP = a.yP + (L.map (nYm st j)).sum := by
  induction L generalizing a with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    have h : (foldStep st j a i).yP = a.yP + nYm st j i := by
      simp only [foldStep_def, nYm]
      rcases (fastGet st i).outMass with _ | ⟨t, ym, zm⟩ <;> simp; split_ifs <;> rfl
    rw [h, add_assoc]

/-- Exact sum characterization of `(L.foldl (foldStep st j) a).zP`. -/
lemma foldStep_zP (st : FastState) (j : ℕ) (L : List ℕ) (a : FoldAcc) :
    (L.foldl (foldStep st j) a).zP = a.zP + (L.map (nZm st j)).sum := by
  induction L generalizing a with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    have h : (foldStep st j a i).zP = a.zP + nZm st j i := by
      simp only [foldStep_def, nZm]
      rcases (fastGet st i).outMass with _ | ⟨t, ym, zm⟩ <;> simp; split_ifs <;> rfl
    rw [h, add_assoc]

/-- Trigger-condition characterization for `foldStep`. -/
lemma foldStep_trig (st : FastState) (j : ℕ) (L : List ℕ) (a : FoldAcc) :
    ((L.foldl (foldStep st j) a).trig = true) ↔
      (a.trig = true ∨ ∃ i ∈ L, nHasM st j i = true ∨ nRxZ st i ≠ 0) := by
  have hbeq : ∀ n : ℕ, (Nat.beq n 0 = false) ↔ n ≠ 0 := fun n ↦ by
    rw [← Bool.not_eq_true, Nat.beq_eq]
  induction L generalizing a with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    have hstep : ((foldStep st j a i).trig = true) ↔
        (a.trig = true ∨ nHasM st j i = true ∨ nRxZ st i ≠ 0) := by
      simp only [foldStep_def, nHasM, nRxZ, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, hbeq]
      rcases (fastGet st i).outMass with _ | ⟨t, ym, zm⟩
      · by_cases hb : (fastGet st i).bcast = true <;>
          by_cases hz : (fastGet st i).zs = 0 <;>
          simp [hb, hz]
      · by_cases hb : (fastGet st i).bcast = true <;>
          by_cases hz : (fastGet st i).zs = 0 <;>
          by_cases htj : t = j <;>
          simp [hb, hz, htj]
    rw [hstep]
    constructor
    · rintro ((ha | hi) | ⟨x, hx, h⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨i, Or.inl rfl, hi⟩
      · exact Or.inr ⟨x, Or.inr hx, h⟩
    · rintro (ha | ⟨x, rfl | hx, h⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨x, hx, h⟩

/-- Extremality characterization of `(L.foldl (foldStep st j) a).(e1Z, e1Y)`. -/
lemma foldStep_e1 (st : FastState) (j : ℕ) (L : List ℕ) (a : FoldAcc) :
    let r := L.foldl (foldStep st j) a
    toLex (a.e1Z, a.e1Y) ≤ toLex (r.e1Z, r.e1Y) ∧
      (∀ i ∈ L, toLex (nRxZ st i, nRxY st i) ≤ toLex (r.e1Z, r.e1Y)) ∧
      (toLex (r.e1Z, r.e1Y) = toLex (a.e1Z, a.e1Y) ∨
        ∃ i ∈ L, toLex (r.e1Z, r.e1Y) = toLex (nRxZ st i, nRxY st i)) := by
  induction L generalizing a with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | cons i L ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (foldStep st j a i)
    have hstep : toLex (a.e1Z, a.e1Y) ≤
        toLex ((foldStep st j a i).e1Z, (foldStep st j a i).e1Y) ∧
        toLex (nRxZ st i, nRxY st i) ≤
        toLex ((foldStep st j a i).e1Z, (foldStep st j a i).e1Y) ∧
        (toLex ((foldStep st j a i).e1Z, (foldStep st j a i).e1Y) = toLex (a.e1Z, a.e1Y) ∨
          toLex ((foldStep st j a i).e1Z, (foldStep st j a i).e1Y) =
            toLex (nRxZ st i, nRxY st i)) := by
      by_cases hb : fastLexLt a.e1Z a.e1Y (nRxZ st i) (nRxY st i) = true
      · have hlt : toLex (a.e1Z, a.e1Y) < toLex (nRxZ st i, nRxY st i) :=
          lexLt_iff_toLex.mp ((fastLexLt_eq _ _ _ _).mp hb)
        have heq : (foldStep st j a i).e1Z = nRxZ st i ∧
            (foldStep st j a i).e1Y = nRxY st i := by
          change (if fastLexLt a.e1Z a.e1Y (nRxZ st i) (nRxY st i) then nRxZ st i else a.e1Z) = _ ∧
            (if fastLexLt a.e1Z a.e1Y (nRxZ st i) (nRxY st i) then nRxY st i else a.e1Y) = _
          simp [hb]
        rw [heq.1, heq.2]; exact ⟨hlt.le, le_rfl, Or.inr rfl⟩
      · have hle : toLex (nRxZ st i, nRxY st i) ≤ toLex (a.e1Z, a.e1Y) :=
          lexLe_iff_toLex.mp (not_lexLt_iff_lexLe.mp (fun h ↦ hb ((fastLexLt_eq _ _ _ _).mpr h)))
        have heq : (foldStep st j a i).e1Z = a.e1Z ∧ (foldStep st j a i).e1Y = a.e1Y := by
          change (if fastLexLt a.e1Z a.e1Y (nRxZ st i) (nRxY st i) then nRxZ st i else a.e1Z) = _ ∧
            (if fastLexLt a.e1Z a.e1Y (nRxZ st i) (nRxY st i) then nRxY st i else a.e1Y) = _
          simp [Bool.eq_false_iff.mpr hb]
        rw [heq.1, heq.2]; exact ⟨le_rfl, hle, Or.inl rfl⟩
    refine ⟨hstep.1.trans h1, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hstep.2.1.trans h1
      · exact h2 x hx
    · rcases h3 with heq | ⟨x, hx, heq⟩
      · rcases hstep.2.2 with hs | hs
        · exact Or.inl (heq.trans hs)
        · exact Or.inr ⟨i, List.mem_cons_self, heq.trans hs⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, heq⟩

private lemma fastStep_acc (st : FastState) (j : Fin 35) :
    let nj := fastGet st j.1
    let acc := (inNbrs j.1).foldl (foldStep st j.1) ⟨false, nj.yBuf, nj.zBuf, nj.zs, nj.ys⟩
    acc.yP = yPost counterDigraph (toAlgoState st) j ∧
    acc.zP = zPost counterDigraph (toAlgoState st) j ∧
    (acc.trig = true ↔ triggerCond counterDigraph (toAlgoState st) j) ∧
    (acc.e1Z, acc.e1Y) = etc1Pair counterDigraph (toAlgoState st) j := by
  intro nj acc
  classical
  obtain ⟨hnd, hlt, hmem⟩ := inNbrs_spec j
  have hm_y (i : Fin 35) :
      nYm st j.1 i.1 =
        match (toAlgoState st).inMass i j with | some (ym, _) => ym | none => 0 := by
    simp only [nYm, toAlgoState]
    rcases (fastGet st i.1).outMass with _ | ⟨t, ym, zm⟩
    · rfl
    · simp only [Nat.beq_eq]; split_ifs <;> rfl
  have hm_z (i : Fin 35) :
      nZm st j.1 i.1 =
        match (toAlgoState st).inMass i j with | some (_, zm) => zm | none => 0 := by
    simp only [nZm, toAlgoState]
    rcases (fastGet st i.1).outMass with _ | ⟨t, ym, zm⟩
    · rfl
    · simp only [Nat.beq_eq]; split_ifs <;> rfl
  have hrx (i : Fin 35) (hij : counterDigraph.Adj i j) :
      (nRxZ st i.1, nRxY st i.1) =
        ((rxState (toAlgoState st) j i).2, (rxState (toAlgoState st) j i).1) := by
    have hc : counterAdj i j = true := hij
    simp only [nRxZ, nRxY, rxState_def, toAlgoState, hc, Bool.and_true]
    cases (fastGet st i.1).bcast <;> rfl
  have hy : acc.yP = yPost counterDigraph (toAlgoState st) j := by
    rw [foldStep_yP, list_sum_eq_fin_sum (inNbrs j.1) hnd hlt (nYm st j.1), yPost_eq_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hadj : counterDigraph.Adj i j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hmem i).mpr hadj) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hm_y i]; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hmem i).mp h) hadj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)]
  have hz : acc.zP = zPost counterDigraph (toAlgoState st) j := by
    rw [foldStep_zP, list_sum_eq_fin_sum (inNbrs j.1) hnd hlt (nZm st j.1), zPost_eq_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hadj : counterDigraph.Adj i j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hmem i).mpr hadj) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hm_z i]; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hmem i).mp h) hadj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)]
  have ht : acc.trig = true ↔ triggerCond counterDigraph (toAlgoState st) j := by
    rw [foldStep_trig, triggerCond_def]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨i, hi, h⟩
      let i' : Fin 35 := ⟨i, hlt i hi⟩
      have hadj : counterDigraph.Adj i' j := (hmem i').mp hi
      refine ⟨i', hadj, ?_⟩
      rcases h with hm | hrz
      · left; simp only [nHasM] at hm
        rcases h0 : (fastGet st i).outMass with _ | ⟨t, ym, zm⟩
        · simp [h0] at hm
        · simp only [h0, Nat.beq_eq] at hm; simp [toAlgoState, i', h0, hm]
      · right
        have hf : nRxZ st i'.1 = (rxState (toAlgoState st) j i').2 :=
          congrArg Prod.fst (hrx i' hadj)
        exact hf ▸ hrz
    · rintro ⟨i', hadj, h⟩
      refine ⟨i'.1, (hmem i').mpr hadj, ?_⟩
      rcases h with hm | hrxz
      · left; simp only [nHasM]; simp only [toAlgoState] at hm
        rcases h0 : (fastGet st i'.1).outMass with _ | ⟨t, ym, zm⟩
        · simp [h0] at hm
        · simp only [h0] at hm; split_ifs at hm with htl
          · simp [htl]
          · simp at hm
      · right
        have hf : (rxState (toAlgoState st) j i').2 = nRxZ st i'.1 :=
          (congrArg Prod.fst (hrx i' hadj)).symm
        exact hf ▸ hrxz
  have he1 : (acc.e1Z, acc.e1Y) = etc1Pair counterDigraph (toAlgoState st) j := by
    obtain ⟨hself, hnbr, hcases⟩ :=
      foldStep_e1 st j.1 (inNbrs j.1) ⟨false, nj.yBuf, nj.zBuf, nj.zs, nj.ys⟩
    have hle1 : toLex (acc.e1Z, acc.e1Y) ≤
        toLex (etc1Pair counterDigraph (toAlgoState st) j) := by
      rcases hcases with h0 | ⟨i, hi, h0⟩
      · rw [h0]; exact lexLe_iff_toLex.mp (lexLe_etc1Pair_self counterDigraph (toAlgoState st) j)
      · rw [h0]
        let i' : Fin 35 := ⟨i, hlt i hi⟩
        have hadj : counterDigraph.Adj i' j := (hmem i').mp hi
        have hpair := hrx i' hadj
        change toLex (nRxZ st i'.1, nRxY st i'.1) ≤ _
        rw [hpair]
        exact lexLe_iff_toLex.mp (lexLe_etc1Pair_neighbor hadj)
    have hle2 : toLex (etc1Pair counterDigraph (toAlgoState st) j) ≤
        toLex (acc.e1Z, acc.e1Y) := by
      classical
      rw [etc1Pair_def, toLex_ofLex]
      refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hself
      · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hx'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        rw [← hrx i' hi']
        exact hnbr i'.1 ((hmem i').mpr hi')
    exact Prod.ext (congrArg (fun p ↦ (ofLex p).1) (le_antisymm hle1 hle2))
      (congrArg (fun p ↦ (ofLex p).2) (le_antisymm hle1 hle2))
  exact ⟨hy, hz, ht, he1⟩

private lemma toAlgoState_fastStep (st : FastState) :
    toAlgoState (fastStep st) =
      algoStep counterDigraph counterOutOrder counterUy counterUz (toAlgoState st) := by
  classical
  have hstep (j : Fin 35) :
      let nj' := fastGet (fastStep st) j.1
      let a := algoStep counterDigraph counterOutOrder counterUy counterUz (toAlgoState st)
      nj'.yBuf = a.yBuf j ∧ nj'.zBuf = a.zBuf j ∧ nj'.ys = a.ys j ∧ nj'.zs = a.zs j ∧
      nj'.subCnt = a.subCnt j ∧ nj'.rrPtr = a.rrPtr j ∧
      (∀ l : Fin 35, (match nj'.outMass with
        | some (t, ym, zm) => if t = l.1 then some (ym, zm) else none
        | none => none) = a.inMass j l) ∧
      (∀ l : Fin 35, (if nj'.bcast && counterAdj j l then some (nj'.ys, nj'.zs) else none) =
        a.inState j l) := by
    set nj := fastGet st j.1
    set acc := (inNbrs j.1).foldl (foldStep st j.1) ⟨false, nj.yBuf, nj.zBuf, nj.zs, nj.ys⟩
    obtain ⟨hy', hz', ht', he1⟩ := fastStep_acc st j
    have hy : acc.yP = yPost counterDigraph (toAlgoState st) j := hy'
    have hz : acc.zP = zPost counterDigraph (toAlgoState st) j := hz'
    have ht : acc.trig = true ↔ triggerCond counterDigraph (toAlgoState st) j := ht'
    have he1Z : acc.e1Z = (etc1Pair counterDigraph (toAlgoState st) j).1 := congrArg Prod.fst he1
    have he1Y : acc.e1Y = (etc1Pair counterDigraph (toAlgoState st) j).2 := congrArg Prod.snd he1
    set etc1 := fastLexLt nj.zs nj.ys acc.e1Z acc.e1Y
    set etc2 := fastLexLt acc.e1Z acc.e1Y acc.zP acc.yP
    set nsZ := if acc.trig then (if etc2 then acc.zP else acc.e1Z) else nj.zs
    set nsY := if acc.trig then (if etc2 then acc.yP else acc.e1Y) else nj.ys
    set sBr := acc.trig && (etc1 || etc2)
    set etc3 := (Nat.blt 0 acc.zP && Nat.blt acc.zP nsZ) ||
      (Nat.beq acc.zP nsZ && intLt acc.yP nsY)
    set mTr := (acc.trig && etc3) || Nat.beq (counterUzNat nj.subCnt) 1
    set outDeg := if Nat.beq j.1 0 || (Nat.ble 16 j.1 && Nat.ble j.1 33) then 1 else 2
    have he1_iff : etc1 = true ↔ etc1Cond counterDigraph (toAlgoState st) j := by
      simp only [etc1, fastLexLt_eq, he1Z, he1Y]
      change lexLt ((toAlgoState st).zs j) ((toAlgoState st).ys j) _ _ ↔ _
      constructor
      · intro hlt; by_contra hnot
        rw [etc1Pair_eq_self_of_not _ _ _ hnot, lexLt_def] at hlt
        rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
      · exact fun h ↦ (etc1Pair_of_cond h).1
    have he2_iff : etc2 = true ↔ etc2Cond counterDigraph (toAlgoState st) j := by
      simp only [etc2, fastLexLt_eq, he1Z, he1Y, hy, hz, etc2Cond_def]
    have hns : nsZ = (nextStatePair counterDigraph (toAlgoState st) j).1 ∧
        nsY = (nextStatePair counterDigraph (toAlgoState st) j).2 := by
      by_cases htb : acc.trig = true <;> by_cases he2b : etc2 = true
      · simp [nsZ, nsY, htb, he2b, hy, hz, nextStatePair_of_etc2 (ht.mp htb) (he2_iff.mp he2b)]
      · have hfb := Bool.eq_false_iff.mpr he2b
        simp [nsZ, nsY, htb, hfb, he1Z, he1Y,
          nextStatePair_of_not_etc2 (ht.mp htb) (fun h ↦ he2b (he2_iff.mpr h))]
      · have hfb := Bool.eq_false_iff.mpr htb
        simp only [nsZ, nsY, hfb, Bool.false_eq_true, ↓reduceIte,
          nextStatePair_of_not_trigger (fun h ↦ htb (ht.mpr h))]; exact ⟨rfl, rfl⟩
      · have hfb := Bool.eq_false_iff.mpr htb
        simp only [nsZ, nsY, hfb, Bool.false_eq_true, ↓reduceIte,
          nextStatePair_of_not_trigger (fun h ↦ htb (ht.mpr h))]; exact ⟨rfl, rfl⟩
    have hsBr_iff : sBr = true ↔ sBrFlag counterDigraph (toAlgoState st) j := by
      simp only [sBr, Bool.and_eq_true, Bool.or_eq_true, ht, he1_iff, he2_iff, sBrFlag_def]
    have he3_iff : etc3 = true ↔ etc3Cond counterDigraph (toAlgoState st) j := by
      simp only [etc3, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, intLt_eq,
        hz, hy, hns.1, hns.2, etc3Cond_def]
    have huz : counterUzNat nj.subCnt = counterUz j ((toAlgoState st).subCnt j) := by
      simp [counterUzNat_def, counterUz_def, Nat.ble_eq]; rfl
    have hmTr_iff : mTr = true ↔ mTrFlag counterDigraph counterUz (toAlgoState st) j := by
      simp only [mTr, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ht, he3_iff, huz, mTrFlag_def]
    have houtDeg : outDeg = counterDigraph.outDegree j := by
      rw [counterDigraph_outDegree]; simp [outDeg, Nat.beq_eq, Nat.ble_eq]
    have hnode : fastGet (fastStep st) j.1 =
        ⟨if mTr then 0 else acc.yP, if mTr then 0 else acc.zP, nsY, nsZ,
         if mTr then nj.subCnt + 1 else nj.subCnt,
         if mTr then (nj.rrPtr + 1) % outDeg else nj.rrPtr,
         if mTr then some (counterOutTarget j.1 nj.rrPtr,
           acc.yP + counterUyNat j.1 nj.subCnt, acc.zP + counterUzNat nj.subCnt) else none,
         sBr⟩ := by
      simp only [fastStep_def, fastGet_fastOfFn _ j.1 j.2, fastStepNode_lt _ j.2]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun l ↦ ?_, fun l ↦ ?_⟩
    · rw [hnode, algoStep_yBuf]; by_cases hm : mTr = true
      · simp [hm, hmTr_iff.mp hm]
      · have hm' : ¬ mTrFlag counterDigraph counterUz (toAlgoState st) j :=
          fun h ↦ hm (hmTr_iff.mpr h)
        simp [Bool.eq_false_iff.mpr hm, hm', hy]
    · rw [hnode, algoStep_zBuf]; by_cases hm : mTr = true
      · simp [hm, hmTr_iff.mp hm]
      · have hm' : ¬ mTrFlag counterDigraph counterUz (toAlgoState st) j :=
          fun h ↦ hm (hmTr_iff.mpr h)
        simp [Bool.eq_false_iff.mpr hm, hm', hz]
    · rw [hnode, algoStep_ys]; exact hns.2
    · rw [hnode, algoStep_zs]; exact hns.1
    · rw [hnode, algoStep_subCnt]; by_cases hm : mTr = true
      · simp [hm, hmTr_iff.mp hm]; rfl
      · have hm' : ¬ mTrFlag counterDigraph counterUz (toAlgoState st) j :=
          fun h ↦ hm (hmTr_iff.mpr h)
        simp [Bool.eq_false_iff.mpr hm, hm']; rfl
    · rw [hnode, algoStep_rrPtr]; by_cases hm : mTr = true
      · simp [hm, hmTr_iff.mp hm, houtDeg]; rfl
      · have hm' : ¬ mTrFlag counterDigraph counterUz (toAlgoState st) j :=
          fun h ↦ hm (hmTr_iff.mpr h)
        simp [Bool.eq_false_iff.mpr hm, hm']; rfl
    · rw [hnode, algoStep_inMass]; by_cases hm : mTr = true
      · have hrr : (counterOutTarget j.1 nj.rrPtr = l.1) ↔
            (rrNext counterDigraph counterOutOrder j ((toAlgoState st).rrPtr j) = l) := by
          rw [← rrNext_counterOutOrder j nj.rrPtr]; exact Fin.ext_iff.symm
        simp only [hm, ↓reduceIte, hmTr_iff.mp hm, true_and, hrr]
        split_ifs
        · rw [hy, hz, counterUyNat_eq, huz]; rfl
        · rfl
      · have hm' : ¬ (mTrFlag counterDigraph counterUz (toAlgoState st) j ∧
            rrNext counterDigraph counterOutOrder j ((toAlgoState st).rrPtr j) = l) :=
          fun h ↦ hm (hmTr_iff.mpr h.1)
        simp [Bool.eq_false_iff.mpr hm, hm']
    · rw [hnode, algoStep_inState]
      by_cases hs : sBr = true <;> by_cases hadj : counterAdj j l = true
      · have hadj' : counterDigraph.Adj j l := hadj
        simp [hs, hadj, hsBr_iff.mp hs, hadj', hns.1, hns.2]
      · have hadj' : ¬ counterDigraph.Adj j l := hadj
        simp [hs, hadj, hadj']
      · have hs' : ¬ (sBrFlag counterDigraph (toAlgoState st) j ∧ counterDigraph.Adj j l) :=
          fun h ↦ hs (hsBr_iff.mpr h.1)
        simp [Bool.eq_false_iff.mpr hs, hs']
      · have hs' : ¬ (sBrFlag counterDigraph (toAlgoState st) j ∧ counterDigraph.Adj j l) :=
          fun h ↦ hs (hsBr_iff.mpr h.1)
        simp [Bool.eq_false_iff.mpr hs, hadj, hs']
  apply AlgoState.ext
  · funext j; exact (hstep j).1
  · funext j; exact (hstep j).2.1
  · funext j; exact (hstep j).2.2.1
  · funext j; exact (hstep j).2.2.2.1
  · funext j; exact (hstep j).2.2.2.2.1
  · funext j; exact (hstep j).2.2.2.2.2.1
  · funext j l; exact (hstep j).2.2.2.2.2.2.1 l
  · funext j l; exact (hstep j).2.2.2.2.2.2.2 l

/-- Simulation equivalence between `fastExec` and `algoExec` on `counterDigraph`. -/
lemma toAlgoState_fastExec (k : ℕ) :
    toAlgoState (fastExec k) =
      algoExec counterDigraph counterOutOrder counterUy counterUz k := by
  induction k with
  | zero => rw [fastExec_zero, algoExec_zero]; exact toAlgoState_fastInit
  | succ k ih => rw [fastExec_succ, toAlgoState_fastStep, ih, algoExec_succ]


end Papers.arxiv_2207_08244
