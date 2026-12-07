module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Complexity.HardnessArena
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rosner Arena Owner, Edge, and Label Lookup Lemmas

Proves exact owner, edge, and atomic-proposition lookup characterizations for the Rosner arena
`rosnerInstance M c₁ c₂ w` (`Complexity.HardnessArena`), proves the synchronous cell-and-suffix
play decomposition (`PlayCell`, `rosner_play_cell`, `rosner_play_end_suffix`), and characterizes
satisfaction of the 8 conjuncts of `rosnerLTL` on plays of the arena.

## Main definitions

* `Papers.arxiv_2207_09707.PlayCell`: decoded data of a single `L`-tick tape cell in a play.
* `Papers.arxiv_2207_09707.encodeCell`: exact `L`-tick state sequence for a `PlayCell`.
* `Papers.arxiv_2207_09707.encodeEndSuffix`: exact post-`stEnd` state sequence for a target `a*`.

## Main results

* `Papers.arxiv_2207_09707.rosner_owner_iff`, `rosner_edges_*`, `rosner_label_*`: exact arena
  semantics for every state block.
* `Papers.arxiv_2207_09707.rosner_play_decomp`: every play satisfying `◇ apEnd` decomposes into
  `numCells` synchronous `PlayCell`s followed by `encodeEndSuffix a*`.
* `Papers.arxiv_2207_09707.eval_addrSucc_iff`: binary increment mod `2 ^ m` semantics.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Generic List Indexing Helpers -/

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_replicate_of_lt {α : Type*} (n : ℕ) (x d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, hi]


private theorem flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h x (by simp), ih fun y hy => h y (by simp [hy])]
    ring

private theorem getD_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ) (d : β)
    (hc : 0 < c) (hlen : ∀ x ∈ l, (f x).length = c) {i : ℕ} (hi : i < l.length * c) :
    (l.flatMap f).getD i d = (f (l[i / c]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))).getD
      (i % c) d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_cons] at hi ⊢
    have hxlen : (f x).length = c := hlen x (by simp)
    by_cases hlt : i < c
    · rw [getD_append_left _ _ _ (by omega)]
      have hdiv : i / c = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % c = i := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · rw [getD_append_right _ _ _ (by omega), hxlen]
      have hsub : i - c < xs.length * c := by
        rw [Nat.add_mul, Nat.one_mul] at hi; omega
      have hrec := ih (fun y hy => hlen y (by simp [hy])) hsub
      rw [hrec]
      have hdiv : i / c = (i - c) / c + 1 := by
        have h1 : i = (i - c) + c := by omega
        conv_lhs => rw [h1, Nat.add_div_right _ hc]
      have hmod : i % c = (i - c) % c := by
        have h1 : i = (i - c) + c := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      simp [hdiv, hmod]

private theorem getD_flatMap_range {β : Type*} (n : ℕ) (f : ℕ → List β) (c : ℕ) (d : β)
    (hc : 0 < c) (hlen : ∀ r < n, (f r).length = c) {r j : ℕ} (hr : r < n) (hj : j < c) :
    ((List.range n).flatMap f).getD (c * r + j) d = (f r).getD j d := by
  have hi : c * r + j < (List.range n).length * c := by
    rw [List.length_range]
    have : r + 1 ≤ n := hr
    nlinarith
  have h := getD_flatMap_const (List.range n) f c d hc
    (fun x hx => hlen x (List.mem_range.mp hx)) hi
  have hdiv : (c * r + j) / c = r := by
    rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (c * r + j) % c = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [h]
  simp [hdiv, hmod]

/-! ### Rosner Arena State Constructors and Bounds -/

section ArenaAPI

variable {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool)

/-- Local abbreviation for the Rosner arena of `M, c₁, c₂, w`. -/
abbrev rosnerArena {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) :
    Arena (Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) (Fin 2) ℕ :=
  (rosnerInstance M c₁ c₂ w).toArena (rosnerInstance_wellFormed M c₁ c₂ w)

theorem rosnerArena_isSerial : (rosnerArena M c₁ c₂ w).IsSerial :=
  (rosnerInstance M c₁ c₂ w).toArena_isSerial (rosnerInstance_wellFormed M c₁ c₂ w)

theorem stStart_lt (k numQ m : ℕ) : stStart < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]; simp only [stStart_eq]; omega

theorem stAddr_lt (k numQ m : ℕ) {r : ℕ} (hr : r < m) (az b : Bool) :
    stAddr r az b < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]; cases az <;> cases b <;> simp [stAddr_eq, b2n_eq] <;> omega

theorem stCtrl_lt (k numQ m : ℕ) (az : Bool) {q : ℕ} (hq : q < numQ + 1) :
    stCtrl m numQ az q < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]; cases az <;> simp [stCtrl_eq, offCtrl_eq, b2n_eq] <;> omega

theorem stBranch_lt (k numQ m : ℕ) (b : Bool) :
    stBranch m numQ b < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]; cases b <;> simp [stBranch_eq, offBranch_eq, offCtrl_eq,
    b2n_eq] <;> omega

theorem stOut_lt (k numQ m : ℕ) {o : ℕ} (ho : o < 3) :
    stOut m numQ o < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]; simp only [stOut_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega

theorem stInCell_lt (k numQ m : ℕ) {s : ℕ} (hs : s < 3) (hd : Bool) :
    stInCell m numQ s hd < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]
  cases hd <;> simp [stInCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq,
    b2n_eq] <;> omega

theorem stWorkCell_lt (k numQ m : ℕ) {j s : ℕ} (hj : j < k) (hs : s < 3) (hd : Bool) :
    stWorkCell m numQ j s hd < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]
  cases hd <;> simp [stWorkCell_eq, offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq,
    offCtrl_eq, b2n_eq] <;> omega

theorem stHeadIn_lt (k numQ m : ℕ) {s : ℕ} (hs : s < 3) :
    stHeadIn k m numQ s < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]
  simp only [stHeadIn_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq,
    offCtrl_eq]
  omega

theorem stHeadWork_lt (k numQ m : ℕ) {j s : ℕ} (hj : j < k) (hs : s < 3) :
    stHeadWork k m numQ j s < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]
  simp only [stHeadWork_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq,
    offBranch_eq, offCtrl_eq]
  omega

theorem stEnd_lt (k numQ m : ℕ) : stEnd k m numQ < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]
  simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
    offOut_eq, offBranch_eq, offCtrl_eq]
  omega

theorem stTarget_lt (k numQ m : ℕ) {r : ℕ} (hr : r < m) (b : Bool) :
    stTarget k m numQ r b < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]
  cases b <;> simp [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
    offBranch_eq, offCtrl_eq, b2n_eq] <;> omega

theorem stSink_lt (k numQ m : ℕ) : stSink k m numQ < rosnerNumStates k numQ m := by
  rw [rosnerNumStates_eq]
  simp only [stSink_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
    offOut_eq, offBranch_eq, offCtrl_eq]
  omega

/-! ### Exact Owner, Edge, and Label Lookup Lemmas -/

theorem rosnerSysTurn_getD_eq {k : ℕ} (M : FinATMData k) (m : ℕ) {u : ℕ}
    (hu : u < rosnerNumStates k M.numQ m) :
    (rosnerSysTurn M m).getD u true = false ↔
      (∃ q : Fin M.numQ, u = stCtrl m M.numQ true (1 + q.val) ∧ M.isUniv q = true) ∨
      u = stEnd k m M.numQ ∨
      (∃ r < m, ∃ b, u = stTarget k m M.numQ r b) := by
  simp only [rosnerSysTurn_eq]
  have hN := rosnerNumStates_eq k M.numQ m
  have h1 : ([true] ++ List.replicate (4 * m) true).length = 1 + 4 * m := by simp; omega
  have hctrlLen : (List.replicate (M.numQ + 1) true ++
      (true :: (List.finRange M.numQ).map fun q => !M.isUniv q)).length = 2 * (M.numQ + 1) := by
    simp; omega
  have hpreCtrl : ([true] ++ List.replicate (4 * m) true ++
      (List.replicate (M.numQ + 1) true ++
        (true :: (List.finRange M.numQ).map fun q => !M.isUniv q))).length =
      offBranch m M.numQ := by
    simp [offBranch_eq, offCtrl_eq]; omega
  have hpreEnd : ([true] ++ List.replicate (4 * m) true ++
      (List.replicate (M.numQ + 1) true ++
        (true :: (List.finRange M.numQ).map fun q => !M.isUniv q)) ++
      List.replicate (14 + 9 * k) true).length = offEnd k m M.numQ := by
    simp [offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq]
    omega
  have hpreSink : ([true] ++ List.replicate (4 * m) true ++
      (List.replicate (M.numQ + 1) true ++
        (true :: (List.finRange M.numQ).map fun q => !M.isUniv q)) ++
      List.replicate (14 + 9 * k) true ++ List.replicate (1 + 2 * m) false).length =
      stSink k m M.numQ := by
    simp [stSink_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
      offOut_eq, offBranch_eq,
      offCtrl_eq]
    omega
  have hEq : ∀ (a b c d e f : List Bool),
      a ++ b ++ c ++ d ++ e ++ f = (((((a ++ b) ++ c) ++ d) ++ e) ++ f) := fun _ _ _ _ _ _ => rfl
  by_cases hA : u < 1 + 4 * m
  · have hlt : u < ([true] ++ List.replicate (4 * m) true).length := by omega
    rw [getD_append_left _ _ _ (by rw [hpreSink]; simp only [stSink_eq, offEnd_eq, offHeadWork_eq,
      offHeadIn_eq,
          offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega),
      getD_append_left _ _ _ (by rw [hpreEnd]; simp only [offEnd_eq, offHeadWork_eq, offHeadIn_eq,
        offWorkCell_eq,
          offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega),
      getD_append_left _ _ _ (by rw [hpreCtrl]; simp only [offBranch_eq, offCtrl_eq]; omega),
      getD_append_left _ _ _ hlt]
    have htrue : ([true] ++ List.replicate (4 * m) true).getD u true = true := by
      rcases eq_or_ne u 0 with rfl | hne
      · rfl
      · rw [getD_append_right [true] _ true (by simp; omega), List.length_singleton,
        getD_replicate_of_lt _ _ _ (by omega)]
    rw [htrue]
    simp only [Bool.true_eq_false, false_iff, not_or, not_exists, not_and]
    refine ⟨fun q hq _ => ?_, ?_, fun r hr b hb => ?_⟩
    · simp [stCtrl_eq, offCtrl_eq, b2n_eq] at hq; omega
    · simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
      offOut_eq, offBranch_eq,
        offCtrl_eq]; omega
    · cases b <;> simp [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
      offInCell_eq,
        offOut_eq, offBranch_eq, offCtrl_eq, b2n_eq] at hb <;> omega
  · by_cases hB : u < offBranch m M.numQ
    · rw [getD_append_left _ _ _ (by rw [hpreSink]; simp only [stSink_eq, offEnd_eq, offHeadWork_eq,
      offHeadIn_eq,
          offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq] at hB ⊢; omega),
        getD_append_left _ _ _ (by rw [hpreEnd]; simp only [offEnd_eq, offHeadWork_eq, offHeadIn_eq,
          offWorkCell_eq,
          offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq] at hB ⊢; omega),
        getD_append_left _ _ _ (by rw [hpreCtrl]; exact hB),
        getD_append_right _ _ _ (by rw [h1]; omega), h1]
      set d := u - (1 + 4 * m)
      by_cases hd1 : d < M.numQ + 1
      · rw [getD_append_left _ _ _ (by simp; omega), getD_replicate_of_lt _ _ _ hd1]
        simp only [Bool.true_eq_false, false_iff, not_or, not_exists, not_and]
        refine ⟨fun q hq _ => ?_, ?_, fun r hr b hb => ?_⟩
        · simp [stCtrl_eq, offCtrl_eq, b2n_eq] at hq; omega
        · simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
          offInCell_eq, offOut_eq, offBranch_eq,
            offCtrl_eq] at hB ⊢; omega
        · cases b <;> simp [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
          offInCell_eq,
            offOut_eq, offBranch_eq, offCtrl_eq, b2n_eq] at hb <;> omega
      · rw [getD_append_right _ _ _ (by simp; omega), List.length_replicate]
        set d' := d - (M.numQ + 1)
        rcases eq_or_ne d' 0 with hd0 | hdne
        · rw [hd0]; simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some,
            Bool.true_eq_false, false_iff, not_or, not_exists, not_and]
          refine ⟨fun q hq _ => ?_, ?_, fun r hr b hb => ?_⟩
          · simp [stCtrl_eq, offCtrl_eq, b2n_eq] at hq; omega
          · simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
            offInCell_eq, offOut_eq, offBranch_eq,
              offCtrl_eq] at hB ⊢; omega
          · cases b <;> simp [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
            offInCell_eq,
              offOut_eq, offBranch_eq, offCtrl_eq, b2n_eq] at hb <;> omega
        · have hqlt : d' - 1 < M.numQ := by
            simp only [offBranch_eq, offCtrl_eq] at hB; omega
          have hcons : (true :: (List.finRange M.numQ).map fun q => !M.isUniv q).getD d' true =
              !M.isUniv ⟨d' - 1, hqlt⟩ := by
            obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hdne
            have he_lt : e < M.numQ := by omega
            rw [List.getD_eq_getElem?_getD]
            conv_lhs => rw [he]
            rw [List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem (by simp [he_lt]), List.getElem_finRange]
            simp only [Option.map_some, Option.getD_some]
            exact congrArg (fun q => !M.isUniv q) (Fin.ext (by simp; omega))
          rw [hcons, Bool.not_eq_false']
          constructor
          · intro hu1
            left
            refine ⟨⟨d' - 1, hqlt⟩, ?_, hu1⟩
            simp [stCtrl_eq, offCtrl_eq, b2n_eq]; omega
          · rintro (⟨q, hq, hu1⟩ | hend | ⟨r, hr, b, hb⟩)
            · have hqeq : q = ⟨d' - 1, hqlt⟩ := by
                apply Fin.ext; simp [stCtrl_eq, offCtrl_eq, b2n_eq] at hq; dsimp [d',
                  d] at hq ⊢; omega
              rwa [← hqeq]
            · simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
              offInCell_eq, offOut_eq,
                offBranch_eq, offCtrl_eq] at hend hB; omega
            · cases b <;> simp [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
              offWorkCell_eq, offInCell_eq,
                offOut_eq, offBranch_eq, offCtrl_eq, b2n_eq] at hb <;> omega
    · by_cases hC : u < offEnd k m M.numQ
      · rw [getD_append_left _ _ _ (by rw [hpreSink]; simp only [stSink_eq] at *; omega),
          getD_append_left _ _ _ (by rw [hpreEnd]; exact hC),
          getD_append_right _ _ _ (by rw [hpreCtrl]; omega), hpreCtrl,
          getD_replicate_of_lt _ _ _ (by
            simp only [offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
              offOut_eq, offBranch_eq,
              offCtrl_eq] at hB hC ⊢; omega)]
        simp only [Bool.true_eq_false, false_iff, not_or, not_exists, not_and]
        refine ⟨fun q hq _ => ?_, ?_, fun r hr b hb => ?_⟩
        · simp [stCtrl_eq, offBranch_eq, offCtrl_eq, b2n_eq] at hq hB; omega
        · simp only [stEnd_eq] at *; omega
        · cases b <;> simp [stTarget_eq, b2n_eq] at hb <;> omega
      · by_cases hD : u < stSink k m M.numQ
        · rw [getD_append_left _ _ _ (by rw [hpreSink]; exact hD),
            getD_append_right _ _ _ (by rw [hpreEnd]; omega), hpreEnd,
            getD_replicate_of_lt _ _ _ (by simp only [stSink_eq] at hD; omega)]
          simp only [true_iff]
          by_cases he : u = stEnd k m M.numQ
          · exact Or.inr (Or.inl he)
          · right; right
            set t := u - (offEnd k m M.numQ + 1)
            refine ⟨t / 2, by simp only [stSink_eq, stEnd_eq] at hD he; omega, decide (t % 2 =
              1), ?_⟩
            simp only [stTarget_eq, b2n_eq, decide_eq_true_eq]
            simp only [stEnd_eq] at he; split_ifs <;> omega
        · have hsink : u = stSink k m M.numQ := by
            simp only [stSink_eq, rosnerNumStates_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
              offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq] at hD hu ⊢
            omega
          have hu_eq : u = stSink k m M.numQ := hsink; rw [hu_eq]
          rw [getD_append_right _ _ _ (by rw [hpreSink]), hpreSink, Nat.sub_self]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            Bool.true_eq_false, false_iff, not_or, not_exists, not_and]
          refine ⟨fun q hq _ => ?_, ?_, fun r hr b hb => ?_⟩
          · simp [stSink_eq, stCtrl_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
            offInCell_eq, offOut_eq,
              offBranch_eq, offCtrl_eq, b2n_eq] at hq; omega
          · simp only [stSink_eq, stEnd_eq]; omega
          · cases b <;> simp [stSink_eq, stTarget_eq, b2n_eq] at hb <;> omega

theorem rosnerArena_owner_eq_one_iff (s : Fin (rosnerNumStates k M.numQ
    (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).owner s = 1 ↔
      (∃ q : Fin M.numQ, s.val = stCtrl (rosnerAddrBits c₁ c₂ w.length) M.numQ true (1 + q.val) ∧
        M.isUniv q = true) ∨
      s.val = stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ ∨
      (∃ r < rosnerAddrBits c₁ c₂ w.length, ∃ b,
        s.val = stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ r b) := by
  let m := rosnerAddrBits c₁ c₂ w.length
  have hval := (rosnerInstance M c₁ c₂ w).toArena_owner_val
    (rosnerInstance_wellFormed M c₁ c₂ w) s
  have hlt : s.val < (rosnerSysTurn M m).length := by
    rw [rosnerSysTurn_length]; exact s.isLt
  have hget : (rosnerInstance M c₁ c₂ w).ownerList[s.val]'(by
      rw [(rosnerInstance_wellFormed M c₁ c₂ w).ownerList_length]; exact s.isLt) =
      if (rosnerSysTurn M m).getD s.val true then 0 else 1 := by
    dsimp only [m]
    simp only [rosnerInstance_eq, toCareful2P_ownerList, List.getElem_map,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa [m] using hlt)]
    rfl
  rw [Fin.ext_iff, hval, hget]
  change (if (rosnerSysTurn M m).getD s.val true = true then 0 else 1) = 1 ↔ _
  rw [← rosnerSysTurn_getD_eq M m s.isLt]
  cases (rosnerSysTurn M m).getD s.val true <;> simp

/-! ### Exact Edge Characterization by State Block -/

private theorem rosnerEdges_getD_eq {k : ℕ} (M : FinATMData k) (m : ℕ) :
    let N := rosnerNumStates k M.numQ m
    (rosnerEdges M m).getD stStart [] = rowOfPair N (stAddr 0 true false) (stAddr 0 false true) ∧
    (∀ r < m, ∀ az b,
      (rosnerEdges M m).getD (stAddr r az b) [] =
        if r + 1 < m then rowOfPair N (stAddr (r + 1) az false) (stAddr (r + 1) false true)
        else rowOfRange N (stCtrl m M.numQ az 0) (stCtrl m M.numQ az 0 + (M.numQ + 1))) ∧
    (∀ az, ∀ q < M.numQ + 1,
      (rosnerEdges M m).getD (stCtrl m M.numQ az q) [] =
        rowOfRange N (offBranch m M.numQ) (offBranch m M.numQ + 2)) ∧
    (∀ b, (rosnerEdges M m).getD (stBranch m M.numQ b) [] =
        rowOfRange N (offOut m M.numQ) (offOut m M.numQ + 3)) ∧
    (∀ o < 3, (rosnerEdges M m).getD (stOut m M.numQ o) [] =
        rowOfRange N (offInCell m M.numQ) (offInCell m M.numQ + 6)) ∧
    (∀ s < 3, ∀ hd, (rosnerEdges M m).getD (stInCell m M.numQ s hd) [] =
        if k = 0 then rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3)
        else rowOfRange N (offWorkCell m M.numQ) (offWorkCell m M.numQ + 6)) ∧
    (∀ j < k, ∀ s < 3, ∀ hd, (rosnerEdges M m).getD (stWorkCell m M.numQ j s hd) [] =
        if j + 1 < k then
          rowOfRange N (offWorkCell m M.numQ + 6 * (j + 1)) (offWorkCell m M.numQ + 6 * (j + 2))
        else rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3)) ∧
    (∀ s < 3, (rosnerEdges M m).getD (stHeadIn k m M.numQ s) [] =
        if k = 0 then rowOfPair N stStart (stEnd k m M.numQ)
        else rowOfRange N (offHeadWork k m M.numQ) (offHeadWork k m M.numQ + 3)) ∧
    (∀ j < k, ∀ s < 3, (rosnerEdges M m).getD (stHeadWork k m M.numQ j s) [] =
        if j + 1 < k then
          rowOfRange N (offHeadWork k m M.numQ + 3 * (j + 1)) (offHeadWork k m M.numQ + 3 * (j + 2))
        else rowOfPair N stStart (stEnd k m M.numQ)) ∧
    ((rosnerEdges M m).getD (stEnd k m M.numQ) [] =
        rowOfPair N (stTarget k m M.numQ 0 false) (stTarget k m M.numQ 0 true)) ∧
    (∀ r < m, ∀ b, (rosnerEdges M m).getD (stTarget k m M.numQ r b) [] =
        if r + 1 < m then
          rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true)
        else rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ)) ∧
    ((rosnerEdges M m).getD (stSink k m M.numQ) [] =
        rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ)) := by
  intro N
  simp only [rosnerEdges_eq]
  set bStart : List (List Bool) := [rowOfPair N (stAddr 0 true false) (stAddr 0 false true)]
  set bAddr : List (List Bool) := (List.range m).flatMap fun r =>
    if r + 1 < m then
      [ rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
        rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
        rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true),
        rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true) ]
    else
      [ rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
        rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
        rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)),
        rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)) ]
  set bCtrl := List.replicate (2 * (M.numQ + 1))
    (rowOfRange N (offBranch m M.numQ) (offBranch m M.numQ + 2))
  set bBranch := List.replicate 2 (rowOfRange N (offOut m M.numQ) (offOut m M.numQ + 3))
  set bOut := List.replicate 3 (rowOfRange N (offInCell m M.numQ) (offInCell m M.numQ + 6))
  set bInCell := List.replicate 6
    (if k = 0 then rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3)
     else rowOfRange N (offWorkCell m M.numQ) (offWorkCell m M.numQ + 6))
  set bWorkCell : List (List Bool) := (List.range k).flatMap fun j =>
    List.replicate 6
      (if j + 1 < k then
        rowOfRange N (offWorkCell m M.numQ + 6 * (j + 1)) (offWorkCell m M.numQ + 6 * (j + 2))
       else rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3))
  set bHeadIn := List.replicate 3
    (if k = 0 then rowOfPair N stStart (stEnd k m M.numQ)
     else rowOfRange N (offHeadWork k m M.numQ) (offHeadWork k m M.numQ + 3))
  set bHeadWork : List (List Bool) := (List.range k).flatMap fun j =>
    List.replicate 3
      (if j + 1 < k then
        rowOfRange N (offHeadWork k m M.numQ + 3 * (j + 1)) (offHeadWork k m M.numQ + 3 * (j + 2))
       else rowOfPair N stStart (stEnd k m M.numQ))
  set bEnd := [rowOfPair N (stTarget k m M.numQ 0 false) (stTarget k m M.numQ 0 true)]
  set bTarget : List (List Bool) := (List.range m).flatMap fun r =>
    if r + 1 < m then
      [ rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true),
        rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true) ]
    else
      [ rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ),
        rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ) ]
  set bSink := [rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ)]
  have l0 : bStart.length = 1 := rfl
  have l1 : bAddr.length = 4 * m := by
    have := flatMap_length_const (List.range m) (fun r =>
      if r + 1 < m then
        [ rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
          rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
          rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true),
          rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true) ]
      else
        [ rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
          rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
          rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)),
          rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)) ])
      4 (fun _ _ => by split_ifs <;> rfl)
    rw [List.length_range] at this; dsimp [bAddr]; omega
  have l2 : bCtrl.length = 2 * (M.numQ + 1) := List.length_replicate
  have l3 : bBranch.length = 2 := rfl
  have l4 : bOut.length = 3 := rfl
  have l5 : bInCell.length = 6 := rfl
  have l6 : bWorkCell.length = 6 * k := by
    have := flatMap_length_const (List.range k) (fun j => List.replicate 6
      (if j + 1 < k then
        rowOfRange N (offWorkCell m M.numQ + 6 * (j + 1)) (offWorkCell m M.numQ + 6 * (j + 2))
       else rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3)))
      6 (fun _ _ => List.length_replicate)
    rw [List.length_range] at this; change ((List.range k).flatMap _).length = 6 * k; omega
  have l7 : bHeadIn.length = 3 := rfl
  have l8 : bHeadWork.length = 3 * k := by
    have := flatMap_length_const (List.range k) (fun j => List.replicate 3
      (if j + 1 < k then
        rowOfRange N (offHeadWork k m M.numQ + 3 * (j + 1)) (offHeadWork k m M.numQ + 3 * (j + 2))
       else rowOfPair N stStart (stEnd k m M.numQ)))
      3 (fun _ _ => List.length_replicate)
    rw [List.length_range] at this; change ((List.range k).flatMap _).length = 3 * k; omega
  have l9 : bEnd.length = 1 := rfl
  have l10 : bTarget.length = 2 * m := by
    have := flatMap_length_const (List.range m) (fun r =>
      if r + 1 < m then
        [ rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true),
          rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true) ]
      else
        [ rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ),
          rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ) ])
      2 (fun _ _ => by split_ifs <;> rfl)
    rw [List.length_range] at this; dsimp [bTarget]; omega
  have hget : ∀ (pre blk post : List (List Bool)) (i : ℕ),
      pre.length ≤ i → i < pre.length + blk.length →
      (pre ++ blk ++ post).getD i [] = blk.getD (i - pre.length) [] := by
    intro pre blk post i hlo hhi
    rw [getD_append_left (pre ++ blk) post [] (by simp; omega),
      getD_append_right pre blk [] hlo]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro r hr az b
    have hidx : stAddr r az b = 1 + (4 * r + (2 * b2n az + b2n b)) := by
      cases az <;> cases b <;> simp [stAddr_eq, b2n_eq] <;> omega
    have hsub : bStart.length ≤ stAddr r az b ∧ stAddr r az b < bStart.length + bAddr.length := by
      rw [l0, l1, hidx]; cases az <;> cases b <;> simp [b2n_eq] <;> omega
    have := hget bStart bAddr
      (bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++ bHeadWork ++ bEnd ++
        bTarget ++ bSink) (stAddr r az b) hsub.1 hsub.2
    simp only [List.append_assoc] at this ⊢
    rw [this, l0, hidx, Nat.add_sub_cancel_left]
    dsimp only [bAddr]
    rw [getD_flatMap_range m _ 4 [] (by decide)
      (fun _ _ => by split_ifs <;> rfl) hr (show 2 * b2n az + b2n b < 4 by
        cases az <;> cases b <;> decide)]
    split_ifs <;> cases az <;> cases b <;> rfl
  · intro az q hq
    have hpre : (bStart ++ bAddr).length = offCtrl m := by
      simp [l0, l1, offCtrl_eq]
    have hsub : (bStart ++ bAddr).length ≤ stCtrl m M.numQ az q ∧
        stCtrl m M.numQ az q < (bStart ++ bAddr).length + bCtrl.length := by
      rw [hpre, l2]; cases az <;> simp [stCtrl_eq, b2n_eq] <;> omega
    have := hget (bStart ++ bAddr) bCtrl
      (bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++ bHeadWork ++ bEnd ++ bTarget ++ bSink)
      (stCtrl m M.numQ az q) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, getD_replicate_of_lt _ _ _ (by rw [hpre, l2] at hsub; omega)]
  · intro b
    have hpre : (bStart ++ bAddr ++ bCtrl).length = offBranch m M.numQ := by
      simp [l0, l1, l2, offBranch_eq, offCtrl_eq]; omega
    have hsub : (bStart ++ bAddr ++ bCtrl).length ≤ stBranch m M.numQ b ∧
        stBranch m M.numQ b < (bStart ++ bAddr ++ bCtrl).length + bBranch.length := by
      rw [hpre, l3]; cases b <;> simp [stBranch_eq, b2n_eq]
    have := hget (bStart ++ bAddr ++ bCtrl) bBranch
      (bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++ bHeadWork ++ bEnd ++ bTarget ++ bSink)
      (stBranch m M.numQ b) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, getD_replicate_of_lt _ _ _ (by rw [hpre, l3] at hsub; omega)]
  · intro o ho
    have hpre : (bStart ++ bAddr ++ bCtrl ++ bBranch).length = offOut m M.numQ := by
      simp [l0, l1, l2, l3, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have hsub : (bStart ++ bAddr ++ bCtrl ++ bBranch).length ≤ stOut m M.numQ o ∧
        stOut m M.numQ o < (bStart ++ bAddr ++ bCtrl ++ bBranch).length + bOut.length := by
      rw [hpre, l4]; simp only [stOut_eq]; omega
    have := hget (bStart ++ bAddr ++ bCtrl ++ bBranch) bOut
      (bInCell ++ bWorkCell ++ bHeadIn ++ bHeadWork ++ bEnd ++ bTarget ++ bSink)
      (stOut m M.numQ o) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, getD_replicate_of_lt _ _ _ (by rw [hpre, l4] at hsub; omega)]
  · intro s hs hd
    have hpre : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut).length = offInCell m M.numQ := by
      simp [l0, l1, l2, l3, l4, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have hsub : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut).length ≤ stInCell m M.numQ s hd ∧
        stInCell m M.numQ s hd <
          (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut).length + bInCell.length := by
      rw [hpre, l5]; cases hd <;> simp [stInCell_eq, b2n_eq] <;> omega
    have := hget (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut) bInCell
      (bWorkCell ++ bHeadIn ++ bHeadWork ++ bEnd ++ bTarget ++ bSink)
      (stInCell m M.numQ s hd) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, getD_replicate_of_lt _ _ _ (by rw [hpre, l5] at hsub; omega)]
  · intro j hj s hs hd
    have hpre : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell).length =
        offWorkCell m M.numQ := by
      simp [l0, l1, l2, l3, l4, l5, offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq,
        offCtrl_eq]; omega
    have hsub : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell).length ≤
          stWorkCell m M.numQ j s hd ∧
        stWorkCell m M.numQ j s hd <
          (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell).length + bWorkCell.length := by
      rw [hpre, l6]; cases hd <;> simp [stWorkCell_eq, b2n_eq] <;> omega
    have := hget (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell) bWorkCell
      (bHeadIn ++ bHeadWork ++ bEnd ++ bTarget ++ bSink)
      (stWorkCell m M.numQ j s hd) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this]
    have hdiff : stWorkCell m M.numQ j s hd - offWorkCell m M.numQ =
        6 * j + (2 * s + b2n hd) := by
      cases hd <;> simp [stWorkCell_eq, b2n_eq] <;> omega
    rw [hdiff]
    dsimp only [bWorkCell]
    rw [getD_flatMap_range k _ 6 [] (by decide) (fun _ _ => List.length_replicate) hj
      (show 2 * s + b2n hd < 6 by cases hd <;> simp [b2n_eq] <;> omega),
      getD_replicate_of_lt _ _ _ (show 2 * s + b2n hd < 6 by cases hd <;> simp [b2n_eq] <;> omega)]
  · intro s hs
    have hpre : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell).length =
        offHeadIn k m M.numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq,
        offBranch_eq,
        offCtrl_eq]; omega
    have hsub : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell).length ≤
          stHeadIn k m M.numQ s ∧
        stHeadIn k m M.numQ s <
          (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell).length +
            bHeadIn.length := by
      rw [hpre, l7]; simp only [stHeadIn_eq]; omega
    have := hget (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell) bHeadIn
      (bHeadWork ++ bEnd ++ bTarget ++ bSink) (stHeadIn k m M.numQ s) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, getD_replicate_of_lt _ _ _ (by rw [hpre, l7] at hsub; omega)]
  · intro j hj s hs
    have hpre :
        (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn).length =
        offHeadWork k m M.numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
        offInCell_eq, offOut_eq,
        offBranch_eq, offCtrl_eq]; omega
    have hsub :
        (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn).length ≤
          stHeadWork k m M.numQ j s ∧
        stHeadWork k m M.numQ j s <
          (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn).length +
            bHeadWork.length := by
      rw [hpre, l8]; simp only [stHeadWork_eq]; omega
    have := hget (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn)
      bHeadWork (bEnd ++ bTarget ++ bSink) (stHeadWork k m M.numQ j s) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this]
    have hdiff : stHeadWork k m M.numQ j s - offHeadWork k m M.numQ = 3 * j + s := by
      simp only [stHeadWork_eq]; omega
    rw [hdiff]
    dsimp only [bHeadWork]
    rw [getD_flatMap_range k _ 3 [] (by decide) (fun _ _ => List.length_replicate) hj hs,
      getD_replicate_of_lt _ _ _ hs]
  · have hpre : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++
        bHeadWork).length = offEnd k m M.numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
        offWorkCell_eq,
        offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have := hget (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++
        bHeadWork) bEnd (bTarget ++ bSink) (stEnd k m M.numQ) (by rw [hpre]; exact le_rfl)
      (by rw [hpre, l9]; simp only [stEnd_eq]; omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, show stEnd k m M.numQ - offEnd k m M.numQ = 0 by simp only [stEnd_eq]; omega]
    rfl
  · intro r hr b
    have hpre : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++
        bHeadWork ++ bEnd).length = offEnd k m M.numQ + 1 := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
        offWorkCell_eq,
        offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have hsub : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++
          bHeadWork ++ bEnd).length ≤ stTarget k m M.numQ r b ∧
        stTarget k m M.numQ r b <
          (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++
            bHeadWork ++ bEnd).length + bTarget.length := by
      rw [hpre, l10]; cases b <;> simp [stTarget_eq, b2n_eq] <;> omega
    have := hget (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++
        bHeadWork ++ bEnd) bTarget bSink (stTarget k m M.numQ r b) hsub.1 hsub.2
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this]
    have hdiff : stTarget k m M.numQ r b - (offEnd k m M.numQ + 1) = 2 * r + b2n b := by
      cases b <;> simp [stTarget_eq, b2n_eq]; omega
    rw [hdiff]
    dsimp only [bTarget]
    rw [getD_flatMap_range m _ 2 [] (by decide) (fun _ _ => by split_ifs <;> rfl) hr
      (show b2n b < 2 by cases b <;> decide)]
    split_ifs <;> cases b <;> rfl
  · have hpre : (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++ bHeadIn ++
        bHeadWork ++ bEnd ++ bTarget).length = stSink k m M.numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, stSink_eq, offEnd_eq, offHeadWork_eq,
        offHeadIn_eq,
        offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have := getD_append_right (bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++
        bWorkCell ++ bHeadIn ++ bHeadWork ++ bEnd ++ bTarget) bSink [] (by rw [hpre])
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, Nat.sub_self]
    rfl

private theorem rosnerArena_edges_iff
    (u v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges u v ↔
      ((rosnerEdges M (rosnerAddrBits c₁ c₂ w.length)).getD u.val []).getD v.val false = true :=
  (rosnerInstance M c₁ c₂ w).toArena_edges (rosnerInstance_wellFormed M c₁ c₂ w) u v

theorem rosnerArena_edges_start
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges ⟨stStart, stStart_lt _ _ _⟩ v ↔
      v.val = stAddr 0 true false ∨ v.val = stAddr 0 false true := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).1, rowOfPair_getD]
  exact and_iff_right v.isLt

theorem rosnerArena_edges_addr {r : ℕ} (hr : r < rosnerAddrBits c₁ c₂ w.length) (az b : Bool)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges ⟨stAddr r az b, stAddr_lt _ _ _ hr az b⟩ v ↔
      if r + 1 < rosnerAddrBits c₁ c₂ w.length then
        v.val = stAddr (r + 1) az false ∨ v.val = stAddr (r + 1) false true
      else
        ∃ q < M.numQ + 1, v.val = stCtrl (rosnerAddrBits c₁ c₂ w.length) M.numQ az q := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.1 r hr az b]
  split_ifs with hlt
  · rw [rowOfPair_getD]; exact and_iff_right v.isLt
  · rw [rowOfRange_getD, and_iff_right v.isLt]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨v.val - stCtrl (rosnerAddrBits c₁ c₂ w.length) M.numQ az 0, by omega, ?_⟩
      cases az <;> simp [stCtrl_eq, b2n_eq] at h1 ⊢ <;> omega
    · rintro ⟨q, hq, hv⟩
      cases az <;> simp [stCtrl_eq, b2n_eq] at hv ⊢ <;> omega

theorem rosnerArena_edges_ctrl (az : Bool) {q : ℕ} (hq : q < M.numQ + 1)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stCtrl (rosnerAddrBits c₁ c₂ w.length) M.numQ az q, stCtrl_lt _ _ _ az hq⟩ v ↔
      ∃ b : Bool, v.val = stBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ b := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.1 az q hq,
    rowOfRange_getD, and_iff_right v.isLt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨decide (v.val = offBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ + 1), ?_⟩
    simp only [stBranch_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
  · rintro ⟨b, hb⟩; cases b <;> simp [stBranch_eq, b2n_eq] at hb <;> omega

theorem rosnerArena_edges_branch (b : Bool)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ b, stBranch_lt _ _ _ b⟩ v ↔
      ∃ o < 3, v.val = stOut (rosnerAddrBits c₁ c₂ w.length) M.numQ o := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.1 b,
    rowOfRange_getD, and_iff_right v.isLt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨v.val -
      offOut (rosnerAddrBits c₁ c₂ w.length) M.numQ, by omega, by simp only [stOut_eq]; omega⟩
  · rintro ⟨o, ho, hv⟩; simp only [stOut_eq] at hv; omega

theorem rosnerArena_edges_out {o : ℕ} (ho : o < 3)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stOut (rosnerAddrBits c₁ c₂ w.length) M.numQ o, stOut_lt _ _ _ ho⟩ v ↔
      ∃ s < 3, ∃ hd : Bool, v.val = stInCell (rosnerAddrBits c₁ c₂ w.length) M.numQ s hd := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.1 o ho,
    rowOfRange_getD, and_iff_right v.isLt]
  constructor
  · rintro ⟨h1, h2⟩
    set d := v.val - offInCell (rosnerAddrBits c₁ c₂ w.length) M.numQ
    refine ⟨d / 2, by omega, decide (d % 2 = 1), ?_⟩
    simp only [stInCell_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
  · rintro ⟨s, hs, hd, hv⟩; cases hd <;> simp [stInCell_eq, b2n_eq] at hv <;> omega

theorem rosnerArena_edges_inCell {s : ℕ} (hs : s < 3) (hd : Bool)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stInCell (rosnerAddrBits c₁ c₂ w.length) M.numQ s hd, stInCell_lt _ _ _ hs hd⟩ v ↔
      if k = 0 then ∃ s' < 3, v.val = stHeadIn k (rosnerAddrBits c₁ c₂ w.length) M.numQ s'
      else ∃ s' < 3, ∃ hd' : Bool,
        v.val = stWorkCell (rosnerAddrBits c₁ c₂ w.length) M.numQ 0 s' hd' := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.2.1 s hs hd]
  split_ifs with hk
  · rw [rowOfRange_getD, and_iff_right v.isLt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨v.val - offHeadIn k (rosnerAddrBits c₁ c₂ w.length) M.numQ, by omega,
        by simp only [stHeadIn_eq]; omega⟩
    · rintro ⟨s', hs', hv⟩; simp only [stHeadIn_eq] at hv; omega
  · rw [rowOfRange_getD, and_iff_right v.isLt]
    constructor
    · rintro ⟨h1, h2⟩
      set d := v.val - offWorkCell (rosnerAddrBits c₁ c₂ w.length) M.numQ
      refine ⟨d / 2, by omega, decide (d % 2 = 1), ?_⟩
      simp only [stWorkCell_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
    · rintro ⟨s', hs', hd', hv⟩; cases hd' <;> simp [stWorkCell_eq, b2n_eq] at hv <;> omega

theorem rosnerArena_edges_workCell {j s : ℕ} (hj : j < k) (hs : s < 3) (hd : Bool)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stWorkCell (rosnerAddrBits c₁ c₂ w.length) M.numQ j s hd, stWorkCell_lt _ _ _ hj hs hd⟩ v ↔
      if j + 1 < k then
        ∃ s' < 3, ∃ hd' : Bool,
          v.val = stWorkCell (rosnerAddrBits c₁ c₂ w.length) M.numQ (j + 1) s' hd'
      else ∃ s' < 3, v.val = stHeadIn k (rosnerAddrBits c₁ c₂ w.length) M.numQ s' := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.2.2.1 j hj s hs hd]
  split_ifs with hlt
  · rw [rowOfRange_getD, and_iff_right v.isLt]
    constructor
    · rintro ⟨h1, h2⟩
      set d := v.val - (offWorkCell (rosnerAddrBits c₁ c₂ w.length) M.numQ + 6 * (j + 1))
      refine ⟨d / 2, by omega, decide (d % 2 = 1), ?_⟩
      simp only [stWorkCell_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
    · rintro ⟨s', hs', hd', hv⟩; cases hd' <;> simp [stWorkCell_eq, b2n_eq] at hv <;> omega
  · rw [rowOfRange_getD, and_iff_right v.isLt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨v.val - offHeadIn k (rosnerAddrBits c₁ c₂ w.length) M.numQ, by omega,
        by simp only [stHeadIn_eq]; omega⟩
    · rintro ⟨s', hs', hv⟩; simp only [stHeadIn_eq] at hv; omega

theorem rosnerArena_edges_headIn {s : ℕ} (hs : s < 3)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stHeadIn k (rosnerAddrBits c₁ c₂ w.length) M.numQ s, stHeadIn_lt _ _ _ hs⟩ v ↔
      if k = 0 then
        v.val = stStart ∨ v.val = stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ
      else ∃ s' < 3, v.val = stHeadWork k (rosnerAddrBits c₁ c₂ w.length) M.numQ 0 s' := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.2.2.2.1 s hs]
  split_ifs with hk
  · rw [rowOfPair_getD]; exact and_iff_right v.isLt
  · rw [rowOfRange_getD, and_iff_right v.isLt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨v.val - offHeadWork k (rosnerAddrBits c₁ c₂ w.length) M.numQ, by omega,
        by simp only [stHeadWork_eq]; omega⟩
    · rintro ⟨s', hs', hv⟩; simp only [stHeadWork_eq] at hv; omega

theorem rosnerArena_edges_headWork {j s : ℕ} (hj : j < k) (hs : s < 3)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stHeadWork k (rosnerAddrBits c₁ c₂ w.length) M.numQ j s, stHeadWork_lt _ _ _ hj hs⟩ v ↔
      if j + 1 < k then
        ∃ s' < 3, v.val = stHeadWork k (rosnerAddrBits c₁ c₂ w.length) M.numQ (j + 1) s'
      else v.val = stStart ∨ v.val = stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.2.2.2.2.1 j hj s hs]
  split_ifs with hlt
  · rw [rowOfRange_getD, and_iff_right v.isLt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨v.val - (offHeadWork k (rosnerAddrBits c₁ c₂ w.length) M.numQ + 3 * (j + 1)), by omega,
        by simp only [stHeadWork_eq]; omega⟩
    · rintro ⟨s', hs', hv⟩; simp only [stHeadWork_eq] at hv; omega
  · rw [rowOfPair_getD]; exact and_iff_right v.isLt

theorem rosnerArena_edges_end
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ, stEnd_lt _ _ _⟩ v ↔
      v.val = stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ 0 false ∨
      v.val = stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ 0 true := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.2.2.2.2.2.1, rowOfPair_getD]
  exact and_iff_right v.isLt

theorem rosnerArena_edges_target {r : ℕ} (hr : r < rosnerAddrBits c₁ c₂ w.length) (b : Bool)
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ r b, stTarget_lt _ _ _ hr b⟩ v ↔
      if r + 1 < rosnerAddrBits c₁ c₂ w.length then
        v.val = stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ (r + 1) false ∨
        v.val = stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ (r + 1) true
      else v.val = stSink k (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.2.2.2.2.2.2.1 r hr b]
  split_ifs with hlt
  · rw [rowOfPair_getD]; exact and_iff_right v.isLt
  · rw [rowOfPair_getD, or_self]; exact and_iff_right v.isLt

theorem rosnerArena_edges_sink
    (v : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    (rosnerArena M c₁ c₂ w).edges
        ⟨stSink k (rosnerAddrBits c₁ c₂ w.length) M.numQ, stSink_lt _ _ _⟩ v ↔
      v.val = stSink k (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
  rw [rosnerArena_edges_iff, (rosnerEdges_getD_eq M _).2.2.2.2.2.2.2.2.2.2.2,
    rowOfPair_getD, or_self]
  exact and_iff_right v.isLt

/-! ### Exact Atomic Proposition Label Lookup Lemmas -/

theorem rosnerLabels_getD_eq (k numQ m : ℕ) :
    (rosnerLabels k numQ m).getD stStart [] = [apStart] ∧
    (∀ r < m, ∀ az b, (rosnerLabels k numQ m).getD (stAddr r az b) [] =
      if b then [apBit1] else []) ∧
    (∀ az, ∀ q < numQ + 1, (rosnerLabels k numQ m).getD (stCtrl m numQ az q) [] =
      if az then [apQ q, apAddr0] else [apQ q]) ∧
    (∀ b, (rosnerLabels k numQ m).getD (stBranch m numQ b) [] =
      if b then [apBranch1] else []) ∧
    (∀ o < 3, (rosnerLabels k numQ m).getD (stOut m numQ o) [] = [apOut o]) ∧
    (∀ s < 3, ∀ hd, (rosnerLabels k numQ m).getD (stInCell m numQ s hd) [] =
      if hd then [apSym s, apHead] else [apSym s]) ∧
    (∀ j < k, ∀ s < 3, ∀ hd, (rosnerLabels k numQ m).getD (stWorkCell m numQ j s hd) [] =
      if hd then [apSym s, apHead] else [apSym s]) ∧
    (∀ s < 3, (rosnerLabels k numQ m).getD (stHeadIn k m numQ s) [] = [apSym s]) ∧
    (∀ j < k, ∀ s < 3, (rosnerLabels k numQ m).getD (stHeadWork k m numQ j s) [] = [apSym s]) ∧
    ((rosnerLabels k numQ m).getD (stEnd k m numQ) [] = [apEnd]) ∧
    (∀ r < m, ∀ b, (rosnerLabels k numQ m).getD (stTarget k m numQ r b) [] =
      if b then [apBit1] else []) ∧
    ((rosnerLabels k numQ m).getD (stSink k m numQ) [] = []) := by
  simp only [rosnerLabels_eq]
  set cellSyms : List (List ℕ) :=
    [[apSym 0], [apSym 0, apHead], [apSym 1], [apSym 1, apHead], [apSym 2], [apSym 2, apHead]]
  set headSyms : List (List ℕ) := [[apSym 0], [apSym 1], [apSym 2]]
  set b0 : List (List ℕ) := [[apStart]]
  set b1 : List (List ℕ) := (List.range m).flatMap fun _ => [[], [apBit1], [], [apBit1]]
  set b2 : List (List ℕ) := ((List.range (numQ + 1)).map fun q => [apQ q]) ++
    ((List.range (numQ + 1)).map fun q => [apQ q, apAddr0])
  set b3 : List (List ℕ) := [[], [apBranch1]]
  set b4 : List (List ℕ) := [[apOut 0], [apOut 1], [apOut 2]]
  set b5 : List (List ℕ) := cellSyms
  set b6 : List (List ℕ) := (List.range k).flatMap fun _ => cellSyms
  set b7 : List (List ℕ) := headSyms
  set b8 : List (List ℕ) := (List.range k).flatMap fun _ => headSyms
  set b9 : List (List ℕ) := [[apEnd]]
  set b10 : List (List ℕ) := (List.range m).flatMap fun _ => [[], [apBit1]]
  set b11 : List (List ℕ) := [[]]
  have l0 : b0.length = 1 := rfl
  have l1 : b1.length = 4 * m := by
    have := flatMap_length_const (List.range m) (fun _ => [[], [apBit1], [], [apBit1]]) 4
      (fun _ _ => rfl)
    rw [List.length_range] at this; dsimp [b1]; omega
  have l2 : b2.length = 2 * (numQ + 1) := by simp [b2]; omega
  have l3 : b3.length = 2 := rfl
  have l4 : b4.length = 3 := rfl
  have l5 : b5.length = 6 := rfl
  have l6 : b6.length = 6 * k := by
    have := flatMap_length_const (List.range k) (fun _ => cellSyms) 6 (fun _ _ => rfl)
    rw [List.length_range] at this; dsimp [b6]; omega
  have l7 : b7.length = 3 := rfl
  have l8 : b8.length = 3 * k := by
    have := flatMap_length_const (List.range k) (fun _ => headSyms) 3 (fun _ _ => rfl)
    rw [List.length_range] at this; dsimp [b8]; omega
  have l9 : b9.length = 1 := rfl
  have l10 : b10.length = 2 * m := by
    have := flatMap_length_const (List.range m) (fun _ => [[], [apBit1]]) 2 (fun _ _ => rfl)
    rw [List.length_range] at this; dsimp [b10]; omega
  have hget : ∀ (pre blk post : List (List ℕ)) (i : ℕ),
      pre.length ≤ i → i < pre.length + blk.length →
      (pre ++ blk ++ post).getD i [] = blk.getD (i - pre.length) [] := by
    intro pre blk post i hlo hhi
    rw [getD_append_left (pre ++ blk) post [] (by simp; omega),
      getD_append_right pre blk [] hlo]
  have hcell : ∀ s < 3, ∀ hd : Bool, cellSyms.getD (2 * s + b2n hd) [] =
      if hd then [apSym s, apHead] else [apSym s] := by
    intro s hs hd
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with rfl | rfl | rfl <;> cases hd <;> rfl
  have hhead : ∀ s < 3, headSyms.getD s [] = [apSym s] := by
    intro s hs
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro r hr az b
    have hidx : stAddr r az b = 1 + (4 * r + (2 * b2n az + b2n b)) := by
      cases az <;> cases b <;> simp [stAddr_eq, b2n_eq] <;> omega
    have := hget b0 b1 (b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11)
      (stAddr r az b) (by rw [l0, hidx]; omega)
      (by rw [l0, l1, hidx]; cases az <;> cases b <;> simp [b2n_eq] <;> omega)
    simp only [List.append_assoc] at this ⊢
    rw [this, l0, hidx, Nat.add_sub_cancel_left]
    dsimp only [b1]
    rw [getD_flatMap_range m _ 4 [] (by decide) (fun _ _ => rfl) hr
      (show 2 * b2n az + b2n b < 4 by cases az <;> cases b <;> decide)]
    cases az <;> cases b <;> rfl
  · intro az q hq
    have hpre : (b0 ++ b1).length = offCtrl m := by simp [l0, l1, offCtrl_eq]
    have := hget (b0 ++ b1) b2 (b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11)
      (stCtrl m numQ az q) (by rw [hpre]; simp only [stCtrl_eq]; omega)
      (by rw [hpre, l2]; cases az <;> simp [stCtrl_eq, b2n_eq] <;> omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this]
    cases az
    · have hd : stCtrl m numQ false q - offCtrl m = q := by
        simp only [stCtrl_eq, b2n_false]; omega
      rw [hd]
      dsimp only [b2]
      rw [getD_append_left _ _ _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, hq]
    · have hd : stCtrl m numQ true q - offCtrl m = (numQ + 1) + q := by
        simp only [stCtrl_eq, b2n_true]; omega
      rw [hd]
      dsimp only [b2]
      rw [getD_append_right _ _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD, hq]
  · intro b
    have hpre : (b0 ++ b1 ++ b2).length = offBranch m numQ := by
      simp [l0, l1, l2, offBranch_eq, offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2) b3 (b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11)
      (stBranch m numQ b) (by rw [hpre]; simp only [stBranch_eq]; omega)
      (by rw [hpre, l3]; cases b <;> simp [stBranch_eq, b2n_eq])
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, show stBranch m numQ b - offBranch m numQ = b2n b by simp only [stBranch_eq]; omega]
    cases b <;> rfl
  · intro o ho
    have hpre : (b0 ++ b1 ++ b2 ++ b3).length = offOut m numQ := by
      simp [l0, l1, l2, l3, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2 ++ b3) b4 (b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11)
      (stOut m numQ o) (by rw [hpre]; simp only [stOut_eq]; omega)
      (by rw [hpre, l4]; simp only [stOut_eq]; omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, show stOut m numQ o - offOut m numQ = o by simp only [stOut_eq]; omega]
    have : o = 0 ∨ o = 1 ∨ o = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  · intro s hs hd
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = offInCell m numQ := by
      simp [l0, l1, l2, l3, l4, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2 ++ b3 ++ b4) b5 (b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11)
      (stInCell m numQ s hd) (by rw [hpre]; simp only [stInCell_eq]; omega)
      (by rw [hpre, l5]; cases hd <;> simp [stInCell_eq, b2n_eq] <;> omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this,
      show stInCell m numQ s hd - offInCell m numQ =
        2 * s + b2n hd by simp only [stInCell_eq]; omega]
    exact hcell s hs hd
  · intro j hj s hs hd
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5).length = offWorkCell m numQ := by
      simp [l0, l1, l2, l3, l4, l5, offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq,
        offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5) b6 (b7 ++ b8 ++ b9 ++ b10 ++ b11)
      (stWorkCell m numQ j s hd) (by rw [hpre]; simp only [stWorkCell_eq]; omega)
      (by rw [hpre, l6]; cases hd <;> simp [stWorkCell_eq, b2n_eq] <;> omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this,
      show stWorkCell m numQ j s hd - offWorkCell m numQ = 6 * j + (2 * s + b2n hd) by
        cases hd <;> simp [stWorkCell_eq, b2n_eq] <;> omega]
    dsimp only [b6]
    rw [getD_flatMap_range k _ 6 [] (by decide) (fun _ _ => rfl) hj
      (show 2 * s + b2n hd < 6 by cases hd <;> simp [b2n_eq] <;> omega)]
    exact hcell s hs hd
  · intro s hs
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6).length = offHeadIn k m numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq,
        offBranch_eq,
        offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) b7 (b8 ++ b9 ++ b10 ++ b11)
      (stHeadIn k m numQ s) (by rw [hpre]; simp only [stHeadIn_eq]; omega)
      (by rw [hpre, l7]; simp only [stHeadIn_eq]; omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, show stHeadIn k m numQ s - offHeadIn k m numQ = s by simp only [stHeadIn_eq]; omega]
    exact hhead s hs
  · intro j hj s hs
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7).length = offHeadWork k m numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
        offInCell_eq, offOut_eq,
        offBranch_eq, offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7) b8 (b9 ++ b10 ++ b11)
      (stHeadWork k m numQ j s) (by rw [hpre]; simp only [stHeadWork_eq]; omega)
      (by rw [hpre, l8]; simp only [stHeadWork_eq]; omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this,
      show stHeadWork k m numQ j s - offHeadWork k m numQ = 3 * j + s by
        simp only [stHeadWork_eq]; omega]
    dsimp only [b8]
    rw [getD_flatMap_range k _ 3 [] (by decide) (fun _ _ => rfl) hj hs]
    exact hhead s hs
  · have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8).length = offEnd k m numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
        offWorkCell_eq,
        offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8) b9 (b10 ++ b11)
      (stEnd k m numQ) (by rw [hpre]; exact le_rfl) (by rw [hpre, l9]; simp only [stEnd_eq]; omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, show stEnd k m numQ - offEnd k m numQ = 0 by simp only [stEnd_eq]; omega]
    rfl
  · intro r hr b
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9).length =
        offEnd k m numQ + 1 := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
        offWorkCell_eq,
        offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have := hget (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9) b10 b11
      (stTarget k m numQ r b) (by rw [hpre]; simp only [stTarget_eq]; omega)
      (by rw [hpre, l10]; cases b <;> simp [stTarget_eq, b2n_eq] <;> omega)
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this,
      show stTarget k m numQ r b - (offEnd k m numQ + 1) = 2 * r + b2n b by
        cases b <;> simp [stTarget_eq, b2n_eq]; omega]
    dsimp only [b10]
    rw [getD_flatMap_range m _ 2 [] (by decide) (fun _ _ => rfl) hr
      (show b2n b < 2 by cases b <;> decide)]
    cases b <;> rfl
  · have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10).length =
        stSink k m numQ := by
      simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, stSink_eq, offEnd_eq, offHeadWork_eq,
        offHeadIn_eq,
        offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
    have := getD_append_right (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10)
      b11 [] (by rw [hpre])
    rw [hpre] at this
    simp only [List.append_assoc] at this ⊢
    rw [this, Nat.sub_self]
    rfl


end ArenaAPI

end Papers.arxiv_2207_09707
