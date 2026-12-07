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

public import Papers.arxiv_2207_09707.Complexity.HardnessPlay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact LTL Formula Evaluation on Decomposed Rosner Plays (Core Conjuncts)

Packages the synchronous play decomposition of `HardnessPlay` into `RosnerDecomp` and establishes
exact semantic `↔` characterizations of every atomic proposition, helper predicate (`matchCtxAt`,
`addrSucc`, `isTargetAt`, `nextTargetFrom`, `targetIff`), and conjuncts 1–7 of `rosnerLTL`.

## Main definitions

* `Papers.arxiv_2207_09707.RosnerDecomp`: synchronous cell-and-suffix decomposition of a play of
  `rosnerArena` reaching `stEnd`.
* `Papers.arxiv_2207_09707.PlayCell.ctx`: transition context `(q, br, hIn, hW)` of a cell.

## Main results

* `Papers.arxiv_2207_09707.RosnerDecomp.eval_nextTargetFrom_of_mod`: exact semantics of
  `nextTargetFrom` along any address-modular decomposed play.
* `Papers.arxiv_2207_09707.RosnerDecomp.eval_ltlEndLegal_iff`,
  `eval_ltlAddr_iff`, `eval_ltlCtrlSame_iff`, `eval_ltlHeadReadMatch_iff`,
  `eval_ltlCtrlStep_iff`, `eval_ltlInit_iff`: exact `↔` evaluations of conjuncts 1–7 of `rosnerLTL`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

/-- Transition context `(q, br, hIn, hW)` encoded by a `PlayCell`. -/
@[expose] def PlayCell.ctx {k numQ : ℕ} (c : PlayCell k numQ) : ActionCtx k numQ :=
  (c.q, c.br, c.hIn, c.hW)

theorem PlayCell.ctx_eq {k numQ : ℕ} (c : PlayCell k numQ) :
    c.ctx = (c.q, c.br, c.hIn, c.hW) := by rfl

/-- Synchronous cell-and-suffix decomposition of a play `π` of `rosnerArena M c₁ c₂ w`. -/
structure RosnerDecomp {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool)
    (π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) where
  /-- Number of complete `L`-tick cells emitted before `stEnd`. -/
  numCells : ℕ
  /-- Decoded data of cell `i` (valid for `i < numCells`). -/
  cells : ℕ → PlayCell k M.numQ
  /-- Target cell address chosen by Environment after `stEnd`. -/
  aStar : ℕ
  /-- At least one cell is emitted before `stEnd`. -/
  numCells_pos : 0 < numCells
  /-- Every emitted cell has an `m`-bit address `< 2 ^ m`. -/
  addr_lt : ∀ i < numCells, (cells i).addr < 2 ^ rosnerAddrBits c₁ c₂ w.length
  /-- The post-run target address is `< 2 ^ m`. -/
  aStar_lt : aStar < 2 ^ rosnerAddrBits c₁ c₂ w.length
  /-- Cell phase agreement on every tick `i * L + p` (`i < numCells`, `p < L`). -/
  cell_eq : ∀ i < numCells, ∀ p < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length),
    (π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p)).val =
      encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (cells i) p
  /-- Post-`stEnd` suffix agreement for all `d : ℕ`. -/
  end_eq : ∀ d : ℕ,
    (π (numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + d)).val =
      encodeEndPhase k M.numQ (rosnerAddrBits c₁ c₂ w.length) aStar d

namespace RosnerDecomp

variable {k : ℕ} {M : FinATMData k} {c₁ c₂ : ℕ} {w : List Bool}
variable {π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}

/-- Extract a `RosnerDecomp` from any play satisfying `◇ apEnd`. -/
theorem exists_of_play (hπ : π ∈ (rosnerArena M c₁ c₂ w).Plays)
    (hend : LTLFormula.eval (rosnerArena M c₁ c₂ w).label π ltlEndReached) :
    Nonempty (RosnerDecomp M c₁ c₂ w π) := by
  obtain ⟨numCells, cells, aStar, hpos, haddr, haStar, hcell, hsuf⟩ :=
    rosner_play_decomp M c₁ c₂ w hπ hend
  exact ⟨⟨numCells, cells, aStar, hpos, haddr, haStar, hcell, hsuf⟩⟩

/-! ### Phase-Atom Evaluators on `RosnerDecomp` -/

theorem eval_apStart_iff (D : RosnerDecomp M c₁ c₂ w π) (u : ℕ) :
    apStart ∈ (rosnerArena M c₁ c₂ w).label (π u) ↔
      ∃ i < D.numCells, u = i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  rw [mem_label_apStart_iff]
  constructor
  · intro hu
    by_cases hlt : u < D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)
    · have hi : u / rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) < D.numCells :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hrem : u % rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) <
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := Nat.mod_lt u hLpos
      have heq := D.cell_eq _ hi _ hrem
      rw [show u / rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
          u % rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) = u by
            rw [Nat.mul_comm]; exact Nat.div_add_mod u _, hu] at heq
      by_cases hp0 : u % rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) = 0
      · refine ⟨u / rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length), hi, ?_⟩
        have hdm := Nat.div_add_mod u (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
        rw [hp0, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm.symm
      · exact absurd heq.symm (encodeCellPhase_ne_start_of_pos _ _ (Nat.pos_of_ne_zero hp0) hrem)
    · have hd := D.end_eq (u - D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
      rw [show D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
          (u - D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)) =
            u by omega, hu] at hd
      exact absurd hd.symm (encodeEndPhase_ne_start k M.numQ _ D.aStar _)
  · rintro ⟨i, hi, rfl⟩
    have := D.cell_eq i hi 0 hLpos
    simpa [encodeCellPhase_eq] using this

theorem eval_apEnd_iff (D : RosnerDecomp M c₁ c₂ w π) (u : ℕ) :
    apEnd ∈ (rosnerArena M c₁ c₂ w).label (π u) ↔
      u = D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  rw [mem_label_apEnd_iff]
  constructor
  · intro hu
    by_cases hlt : u < D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)
    · have hi : u / rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) < D.numCells :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hrem : u % rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) <
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := Nat.mod_lt u hLpos
      have heq := D.cell_eq _ hi _ hrem
      rw [show u / rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
          u % rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) = u by
            rw [Nat.mul_comm]; exact Nat.div_add_mod u _, hu] at heq
      exact absurd heq.symm (encodeCellPhase_ne_end _ _ hrem)
    · have hd := D.end_eq (u - D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
      rw [show D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
          (u - D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)) =
            u by omega, hu] at hd
      by_cases hd0 : u - D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) = 0
      · omega
      · exact absurd hd.symm (encodeEndPhase_ne_end_of_pos k M.numQ _ D.aStar
          (Nat.pos_of_ne_zero hd0))
  · rintro rfl
    have := D.end_eq 0
    simpa [encodeEndPhase_eq] using this

theorem eval_ltlEndReached (D : RosnerDecomp M c₁ c₂ w π) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π ltlEndReached := by
  rw [ltlEndReached_eq, eval_ltlEventually]
  refine ⟨D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length), ?_⟩
  rw [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero]
  exact (D.eval_apEnd_iff _).mpr rfl

private theorem eval_next_atom_at (D : RosnerDecomp M c₁ c₂ w π) {i p a : ℕ}
    (hi : i < D.numCells) (hp : p < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter p (.atom a)) ↔
      a ∈ (rosnerLabels k M.numQ (rosnerAddrBits c₁ c₂ w.length)).getD
        (encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i) p) [] := by
  rw [eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_apply, LTLFormula.shift_apply,
    Nat.add_zero, rosnerArena_label_iff, D.cell_eq i hi p hp]

theorem eval_bitAt_zero (D : RosnerDecomp M c₁ c₂ w π) {i r : ℕ}
    (hi : i < D.numCells) (hr : r < rosnerAddrBits c₁ c₂ w.length) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (bitAt 0 r) ↔ (D.cells i).addr.testBit r = true := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [bitAt_eq, Nat.zero_add, D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i) (1 + r) =
      stAddr r (decide (∀ j ≤ r, (D.cells i).addr.testBit j = false))
        ((D.cells i).addr.testBit r) := by
    simp only [encodeCellPhase_eq]
    simp only [show 1 + r ≠ 0 by omega, show 1 + r ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hph, hL.2.1 r hr]
  cases (D.cells i).addr.testBit r <;> simp

theorem eval_apAddr0 (D : RosnerDecomp M c₁ c₂ w π) {i : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 1) (.atom apAddr0)) ↔
      (D.cells i).addr = 0 := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 1) =
      stCtrl (rosnerAddrBits c₁ c₂ w.length) M.numQ
        (decide ((D.cells i).addr % 2 ^ rosnerAddrBits c₁ c₂ w.length = 0)) (D.cells i).q.val := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 1 ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 1 ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      ↓reduceIte]
  rw [hph, hL.2.2.1 _ _ (D.cells i).q.isLt, Nat.mod_eq_of_lt (D.addr_lt i hi)]
  by_cases hz : (D.cells i).addr = 0
  · simp [hz]
  · simp [hz, apAddr0_eq, apQ_eq]; omega

theorem eval_apQ (D : RosnerDecomp M c₁ c₂ w π) {i q : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 1) (.atom (apQ q))) ↔
      (D.cells i).q.val = q := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 1) =
      stCtrl (rosnerAddrBits c₁ c₂ w.length) M.numQ
        (decide ((D.cells i).addr % 2 ^ rosnerAddrBits c₁ c₂ w.length = 0)) (D.cells i).q.val := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 1 ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 1 ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      ↓reduceIte]
  rw [hph, hL.2.2.1 _ _ (D.cells i).q.isLt]
  cases decide ((D.cells i).addr % 2 ^ rosnerAddrBits c₁ c₂ w.length = 0) <;>
    simp [apQ_eq, apAddr0_eq] <;> omega

theorem eval_apBranch1 (D : RosnerDecomp M c₁ c₂ w π) {i : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 2) (.atom apBranch1)) ↔
      (D.cells i).br = true := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 2) =
      stBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ (D.cells i).br := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 2 ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 2 ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 2 ≠ rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      ↓reduceIte]
  rw [hph, hL.2.2.2.1]
  cases (D.cells i).br <;> simp

theorem eval_apOut (D : RosnerDecomp M c₁ c₂ w π) {i o : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o))) ↔
      (D.cells i).out.val = o := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 3) =
      stOut (rosnerAddrBits c₁ c₂ w.length) M.numQ (D.cells i).out.val := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 3 ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 3 ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 3 ≠ rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 3 ≠ rosnerAddrBits c₁ c₂ w.length + 2 by omega,
      ↓reduceIte]
  rw [hph, hL.2.2.2.2.1 _ (D.cells i).out.isLt]
  simp [apOut_eq]; omega

theorem eval_inSym (D : RosnerDecomp M c₁ c₂ w π) {i s : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom (apSym s))) ↔
      (D.cells i).inSym.val = s := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 4) =
      stInCell (rosnerAddrBits c₁ c₂ w.length) M.numQ (D.cells i).inSym.val (D.cells i).inHead := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 4 ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 4 ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 4 ≠ rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 4 ≠ rosnerAddrBits c₁ c₂ w.length + 2 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 4 ≠ rosnerAddrBits c₁ c₂ w.length + 3 by omega,
      ↓reduceIte]
  rw [hph, hL.2.2.2.2.2.1 _ (D.cells i).inSym.isLt]
  cases (D.cells i).inHead <;> simp [apSym_eq, apHead_eq] <;> omega

theorem eval_inHead (D : RosnerDecomp M c₁ c₂ w π) {i : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom apHead)) ↔
      (D.cells i).inHead = true := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 4) =
      stInCell (rosnerAddrBits c₁ c₂ w.length) M.numQ (D.cells i).inSym.val (D.cells i).inHead := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 4 ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 4 ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 4 ≠ rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 4 ≠ rosnerAddrBits c₁ c₂ w.length + 2 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 4 ≠ rosnerAddrBits c₁ c₂ w.length + 3 by omega,
      ↓reduceIte]
  rw [hph, hL.2.2.2.2.2.1 _ (D.cells i).inSym.isLt]
  cases (D.cells i).inHead <;> simp [apSym_eq, apHead_eq]; omega

theorem eval_wSym (D : RosnerDecomp M c₁ c₂ w π) {i s : ℕ} (hi : i < D.numCells) (j : Fin k) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym s))) ↔
      ((D.cells i).wSym j).val = s := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) =
      stWorkCell (rosnerAddrBits c₁ c₂ w.length) M.numQ j.val
        ((D.cells i).wSym j).val ((D.cells i).wHead j) := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 2 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 3 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 4 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val <
        rosnerAddrBits c₁ c₂ w.length + 5 + k by omega,
      ↓reduceIte, Nat.add_sub_cancel_left, j.isLt, ↓reduceDIte, Fin.eta]
  rw [hph, hL.2.2.2.2.2.2.1 j.val j.isLt _ ((D.cells i).wSym j).isLt]
  cases (D.cells i).wHead j <;> simp [apSym_eq, apHead_eq] <;> omega

theorem eval_wHead (D : RosnerDecomp M c₁ c₂ w π) {i : ℕ} (hi : i < D.numCells) (j : Fin k) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom apHead)) ↔
      (D.cells i).wHead j = true := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) =
      stWorkCell (rosnerAddrBits c₁ c₂ w.length) M.numQ j.val
        ((D.cells i).wSym j).val ((D.cells i).wHead j) := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 2 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 3 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val ≠ rosnerAddrBits c₁ c₂ w.length + 4 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + j.val <
        rosnerAddrBits c₁ c₂ w.length + 5 + k by omega,
      ↓reduceIte, Nat.add_sub_cancel_left, j.isLt, ↓reduceDIte, Fin.eta]
  rw [hph, hL.2.2.2.2.2.2.1 j.val j.isLt _ ((D.cells i).wSym j).isLt]
  cases (D.cells i).wHead j <;> simp [apSym_eq, apHead_eq]; omega

theorem eval_hIn (D : RosnerDecomp M c₁ c₂ w π) {i s : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + k) (.atom (apSym s))) ↔
      (D.cells i).hIn.val = s := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 5 + k) =
      stHeadIn k (rosnerAddrBits c₁ c₂ w.length) M.numQ (D.cells i).hIn.val := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 5 + k ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 5 + k ≤ rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + k ≠ rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + k ≠ rosnerAddrBits c₁ c₂ w.length + 2 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + k ≠ rosnerAddrBits c₁ c₂ w.length + 3 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 5 + k ≠ rosnerAddrBits c₁ c₂ w.length + 4 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 5 + k <
        rosnerAddrBits c₁ c₂ w.length + 5 + k by omega,
      ↓reduceIte]
  rw [hph, hL.2.2.2.2.2.2.2.1 _ (D.cells i).hIn.isLt]
  simp [apSym_eq]; omega

theorem eval_hW (D : RosnerDecomp M c₁ c₂ w π) {i s : ℕ} (hi : i < D.numCells) (j : Fin k) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s))) ↔
      ((D.cells i).hW j).val = s := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [D.eval_next_atom_at hi (by simp only [rosnerPeriod_eq]; omega)]
  have hph : encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (D.cells i)
      (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) =
      stHeadWork k (rosnerAddrBits c₁ c₂ w.length) M.numQ j.val ((D.cells i).hW j).val := by
    simp only [encodeCellPhase_eq]
    simp only [show rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val ≠ 0 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val ≤
        rosnerAddrBits c₁ c₂ w.length by omega,
      show rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val ≠
        rosnerAddrBits c₁ c₂ w.length + 1 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val ≠
        rosnerAddrBits c₁ c₂ w.length + 2 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val ≠
        rosnerAddrBits c₁ c₂ w.length + 3 by omega,
      show rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val ≠
        rosnerAddrBits c₁ c₂ w.length + 4 by omega,
      show ¬ rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val <
        rosnerAddrBits c₁ c₂ w.length + 5 + k by omega,
      show rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val ≠
        rosnerAddrBits c₁ c₂ w.length + 5 + k by omega,
      ↓reduceIte, Nat.add_sub_cancel_left, j.isLt, ↓reduceDIte, Fin.eta]
  rw [hph, hL.2.2.2.2.2.2.2.2.1 j.val j.isLt _ ((D.cells i).hW j).isLt]
  simp [apSym_eq]; omega

/-- Shift helper: `ltlNextIter (d * L + p) φ` at cell `i` equals `ltlNextIter p φ` at `i + d`. -/
theorem eval_next_block_shift (_D : RosnerDecomp M c₁ c₂ w π) (i d p : ℕ) (φ : LTLFormula ℕ) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (ltlNextIter (d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p) φ) ↔
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π ((i + d) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (ltlNextIter p φ) := by
  rw [eval_ltlNextIter, eval_ltlNextIter, LTLFormula.shift_shift, LTLFormula.shift_shift,
    show i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
      (d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p) =
      (i + d) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p by ring]

theorem eval_eqConstAt (D : RosnerDecomp M c₁ c₂ w π) {i d val : ℕ}
    (hid : i + d < D.numCells) (hval : val < 2 ^ rosnerAddrBits c₁ c₂ w.length) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (eqConstAt (d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
        (rosnerAddrBits c₁ c₂ w.length) val) ↔ (D.cells (i + d)).addr = val := by
  apply eval_eqConstAt_of_cell M c₁ c₂ w (D.addr_lt (i + d) hid) hval
  intro p hp
  rw [show i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
      d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p =
      (i + d) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p by ring]
  exact D.cell_eq (i + d) hid p hp

theorem eval_allOnesAt (D : RosnerDecomp M c₁ c₂ w π) {i d : ℕ} (hid : i + d < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (allOnesAt (d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
        (rosnerAddrBits c₁ c₂ w.length)) ↔
      (D.cells (i + d)).addr = 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 := by
  apply eval_allOnesAt_of_cell M c₁ c₂ w (D.addr_lt (i + d) hid)
  intro p hp
  rw [show i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
      d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p =
      (i + d) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p by ring]
  exact D.cell_eq (i + d) hid p hp

/-! ### Compound Predicates (`matchCtxAt`, `addrSucc`, `isTargetAt`, `nextTargetFrom`) -/

theorem eval_matchCtxAt (D : RosnerDecomp M c₁ c₂ w π) {i : ℕ} (hi : i < D.numCells)
    (ctx : ActionCtx k M.numQ) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (matchCtxAt (rosnerAddrBits c₁ c₂ w.length) ctx) ↔ (D.cells i).ctx = ctx := by
  rcases ctx with ⟨q, br, hIn, hW⟩
  simp only [matchCtxAt_eq, PlayCell.ctx]
  rw [eval_ltlAnd, eval_ltlAnd, eval_ltlAnd, eval_ltlAndList,
    D.eval_apQ hi, D.eval_hIn hi]
  have hbr : LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (if br then ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 2) (.atom apBranch1)
       else .not (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 2) (.atom apBranch1))) ↔
      (D.cells i).br = br := by
    cases br <;> simp [D.eval_apBranch1 hi]
  rw [hbr]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, D.eval_hW hi, Prod.mk.injEq, Fin.ext_iff, funext_iff]

theorem eval_addrSucc (D : RosnerDecomp M c₁ c₂ w π) {i : ℕ} (hi : i + 1 < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (addrSucc (rosnerAddrBits c₁ c₂ w.length)
        (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))) ↔
      (D.cells (i + 1)).addr =
        ((D.cells i).addr + 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length := by
  have hi0 : i < D.numCells := by omega
  have hbitL : ∀ r < rosnerAddrBits c₁ c₂ w.length,
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (bitAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)) r) ↔
        (D.cells (i + 1)).addr.testBit r = true := by
    intro r hr
    rw [bitAt_eq, show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + r =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (1 + r) by ring,
      D.eval_next_block_shift i 1 (1 + r)]
    simpa [bitAt_eq] using D.eval_bitAt_zero hi hr
  rw [addrSucc_eq, eval_ltlAndList, eq_succ_mod_two_pow_iff (D.addr_lt (i + 1) hi)]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_ltlAnd, eval_ltlImp, eval_ltlIff, LTLFormula.eval_not,
    eval_ltlAndList]
  refine forall₂_congr fun r hr => ?_
  have hcarry : (∀ j < r, LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))) (bitAt 0 j)) ↔
      ∀ j < r, (D.cells i).addr.testBit j = true :=
    forall₂_congr fun j hj => D.eval_bitAt_zero hi0 (by omega)
  rw [hbitL r hr, D.eval_bitAt_zero hi0 hr, hcarry]
  by_cases hc : ∀ j < r, (D.cells i).addr.testBit j = true
  · cases (D.cells (i + 1)).addr.testBit r <;> cases (D.cells i).addr.testBit r <;> simp
  · cases (D.cells (i + 1)).addr.testBit r <;> cases (D.cells i).addr.testBit r <;> simp [hc]

private theorem eval_end_target_bit (D : RosnerDecomp M c₁ c₂ w π) {u r : ℕ}
    (hu : u ≤ D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
    (hr : r < rosnerAddrBits c₁ c₂ w.length) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π u)
      (ltlEventually (ltlAnd (.atom apEnd) (bitAt 0 r))) ↔
      D.aStar.testBit r = true := by
  have hL := rosnerLabels_getD_eq k M.numQ (rosnerAddrBits c₁ c₂ w.length)
  rw [eval_ltlEventually]
  constructor
  · rintro ⟨d, hd⟩
    rw [eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_shift, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apEnd_iff] at hd
    have hbit := hd.2
    rw [bitAt_eq, Nat.zero_add, eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift,
      LTLFormula.shift_apply, Nat.add_zero,
      show u + d + (1 + r) =
        D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (1 + r)
        by omega,
      rosnerArena_label_iff, D.end_eq (1 + r)] at hbit
    have hph : encodeEndPhase k M.numQ (rosnerAddrBits c₁ c₂ w.length) D.aStar (1 + r) =
        stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ r (D.aStar.testBit r) := by
      simp only [encodeEndPhase_eq]
      simp only [show 1 + r ≠ 0 by omega, show 1 + r ≤ rosnerAddrBits c₁ c₂ w.length by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hph, hL.2.2.2.2.2.2.2.2.2.2.1 r hr] at hbit
    cases h : D.aStar.testBit r <;> simp [h] at hbit ⊢
  · intro hbit
    refine ⟨D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) - u, ?_⟩
    rw [eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_shift, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apEnd_iff]
    refine ⟨by omega, ?_⟩
    rw [bitAt_eq, Nat.zero_add, eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift,
      LTLFormula.shift_apply, Nat.add_zero,
      show u + (D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) - u) + (1 + r) =
        D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (1 + r) by omega,
      rosnerArena_label_iff, D.end_eq (1 + r)]
    have hph : encodeEndPhase k M.numQ (rosnerAddrBits c₁ c₂ w.length) D.aStar (1 + r) =
        stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ r (D.aStar.testBit r) := by
      simp only [encodeEndPhase_eq]
      simp only [show 1 + r ≠ 0 by omega, show 1 + r ≤ rosnerAddrBits c₁ c₂ w.length by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hph, hL.2.2.2.2.2.2.2.2.2.2.1 r hr, hbit]
    simp

theorem eval_isTargetAt (D : RosnerDecomp M c₁ c₂ w π) {i d : ℕ} (hid : i + d < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (isTargetAt (d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
        (rosnerAddrBits c₁ c₂ w.length)) ↔
      (D.cells (i + d)).addr = D.aStar := by
  have hi_le : i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) ≤
      D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [isTargetAt_eq, eval_ltlAndList]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_ltlIff]
  have hbit : ∀ r < rosnerAddrBits c₁ c₂ w.length,
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (bitAt (d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)) r) ↔
        (D.cells (i + d)).addr.testBit r = true := by
    intro r hr
    rw [bitAt_eq, show d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + r =
        d * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (1 + r) by ring,
      D.eval_next_block_shift i d (1 + r)]
    simpa [bitAt_eq] using D.eval_bitAt_zero hid hr
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < rosnerAddrBits c₁ c₂ w.length
    · have h := hall r hr
      rw [hbit r hr, D.eval_end_target_bit hi_le hr] at h
      exact Bool.eq_iff_iff.mpr h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (D.addr_lt (i + d) hid)
            (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le D.aStar_lt
            (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro heq r hr
    rw [hbit r hr, D.eval_end_target_bit hi_le hr, heq]

/-- **Golden `nextTargetFrom` Evaluator**: on an address-modular play starting at tick `t + off =
i₀ * L + 1` immediately after a cell `i₀` with address `aStar`, `nextTargetFrom off m P` evaluates
to `P` at `(i₀ + 2 ^ m) * L` if `i₀ + 2 ^ m < numCells`, and is vacuously true otherwise. -/
theorem eval_nextTargetFrom_of_mod (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ j < D.numCells, (D.cells j).addr = j % 2 ^ rosnerAddrBits c₁ c₂ w.length)
    {t off i₀ : ℕ} (hi₀ : i₀ < D.numCells) (haddr₀ : (D.cells i₀).addr = D.aStar)
    (htoff : t + off = i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)
    (P : LTLFormula ℕ) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π t)
      (nextTargetFrom off (rosnerAddrBits c₁ c₂ w.length) P) ↔
      (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells →
        LTLFormula.eval (rosnerArena M c₁ c₂ w).label
          (LTLFormula.shift π ((i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
            rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))) P) := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  rw [nextTargetFrom_eq, eval_ltlNextIter, LTLFormula.shift_shift, htoff, LTLFormula.eval_untl]
  have hnoHit : ∀ u, i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) < u →
      u < min D.numCells (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) →
      ¬ LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π u)
        (ltlAnd (.atom apStart) (isTargetAt 0 (rosnerAddrBits c₁ c₂ w.length))) ∧
      ¬ LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π u) (.atom apEnd) := by
    intro u hlo hhi
    have hltEnd : u < D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) :=
      lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ (min_le_left _ _))
    refine ⟨?_, ?_⟩
    · intro h
      rw [eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        D.eval_apStart_iff] at h
      obtain ⟨⟨j, hj, rfl⟩, htarg⟩ := h
      have hjeq := (D.eval_isTargetAt (d := 0) (by simpa using hj)).mp (by simpa using htarg)
      simp only [Nat.add_zero] at hjeq
      have h1 : i₀ < j := by nlinarith
      have h2 : j < i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length := by
        have : j * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) <
            (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
              rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) :=
          lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ (min_le_right _ _))
        nlinarith
      rw [hmod j hj] at hjeq
      rw [hmod i₀ hi₀] at haddr₀
      have hmodEq : j % 2 ^ rosnerAddrBits c₁ c₂ w.length =
          i₀ % 2 ^ rosnerAddrBits c₁ c₂ w.length := hjeq.trans haddr₀.symm
      have hdivi := Nat.div_add_mod i₀ (2 ^ rosnerAddrBits c₁ c₂ w.length)
      have hdivj := Nat.div_add_mod j (2 ^ rosnerAddrBits c₁ c₂ w.length)
      by_cases hq : j / 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
          i₀ / 2 ^ rosnerAddrBits c₁ c₂ w.length
      · nlinarith
      · have hq1 : i₀ / 2 ^ rosnerAddrBits c₁ c₂ w.length + 1 ≤
            j / 2 ^ rosnerAddrBits c₁ c₂ w.length := by omega
        nlinarith
    · rw [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff]
      omega
  by_cases hnext : i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells
  · have hmin : min D.numCells (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) =
        i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length := min_eq_right (by omega)
    have hD_le : i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 ≤
        (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
      have : 1 ≤ 2 ^ rosnerAddrBits c₁ c₂ w.length := Nat.one_le_two_pow
      nlinarith
    constructor
    · rintro ⟨d, hd, hall⟩ _
      have hu_ge : (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) ≤
          i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + d := by
        by_contra hlt
        have hnh := hnoHit (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + d)
          (by omega) (by rw [hmin]; omega)
        rw [LTLFormula.shift_shift, LTLFormula.eval_or] at hd
        rcases hd with hE | hS
        · exact hnh.2 hE
        · rw [eval_ltlAnd] at hS
          exact hnh.1 ((eval_ltlAnd _ _ _ _).mpr ⟨hS.1, ((eval_ltlAnd _ _ _ _).mp hS.2).1⟩)
      have hu_le : i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + d ≤
          (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
            rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
        by_contra hgt
        have hstep := hall ((i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) -
          (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)) (by omega)
        rw [LTLFormula.shift_shift,
          show i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 +
            ((i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
              rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) -
              (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)) =
            (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
              rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) by omega,
          eval_ltlAnd, LTLFormula.eval_not] at hstep
        apply hstep.1
        rw [eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
          D.eval_apStart_iff]
        refine ⟨⟨i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length, hnext, rfl⟩, ?_⟩
        have haddrNext : (D.cells (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length)).addr = D.aStar := by
          rw [hmod _ hnext, Nat.add_mod_right, ← hmod i₀ hi₀, haddr₀]
        simpa using (D.eval_isTargetAt (d := 0) (by simpa using hnext)).mpr haddrNext
      have hueq : i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + d =
          (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
            rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by omega
      rw [LTLFormula.shift_shift, hueq, LTLFormula.eval_or] at hd
      rcases hd with hE | hS
      · rw [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff] at hE
        nlinarith
      · rw [eval_ltlAnd, eval_ltlAnd] at hS
        exact hS.2.2
    · intro hP
      have hP' := hP hnext
      refine ⟨(i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) -
          (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1), ?_, ?_⟩
      · rw [LTLFormula.shift_shift,
          show i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 +
            ((i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
              rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) -
              (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)) =
            (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
              rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) by omega,
          LTLFormula.eval_or]
        right
        rw [eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
          D.eval_apStart_iff]
        refine ⟨⟨i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length, hnext, rfl⟩, ?_, hP'⟩
        have haddrNext : (D.cells (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length)).addr = D.aStar := by
          rw [hmod _ hnext, Nat.add_mod_right, ← hmod i₀ hi₀, haddr₀]
        simpa using (D.eval_isTargetAt (d := 0) (by simpa using hnext)).mpr haddrNext
      · intro j hj
        rw [LTLFormula.shift_shift, eval_ltlAnd, LTLFormula.eval_not, LTLFormula.eval_not]
        exact hnoHit (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + j)
          (by omega) (by rw [hmin]; omega)
  · simp only [hnext, false_implies, iff_true]
    have hmin : min D.numCells (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) = D.numCells :=
      min_eq_left (by omega)
    have hD_le : i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 ≤
        D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by nlinarith
    refine ⟨D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) -
        (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1), ?_, ?_⟩
    · rw [LTLFormula.shift_shift,
        show i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 +
          (D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) -
            (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)) =
          D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) by omega,
        LTLFormula.eval_or]
      left
      rw [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff]
    · intro j hj
      rw [LTLFormula.shift_shift, eval_ltlAnd, LTLFormula.eval_not, LTLFormula.eval_not]
      exact hnoHit (i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 + j)
        (by omega) (by rw [hmin]; omega)

theorem eval_targetIff_of_mod (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ j < D.numCells, (D.cells j).addr = j % 2 ^ rosnerAddrBits c₁ c₂ w.length)
    {t off i₀ : ℕ} (hi₀ : i₀ < D.numCells) (haddr₀ : (D.cells i₀).addr = D.aStar)
    (htoff : t + off = i₀ * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)
    (cond P : LTLFormula ℕ) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π t)
      (targetIff off (rosnerAddrBits c₁ c₂ w.length) cond P) ↔
      (i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells →
        (LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π t) cond ↔
          LTLFormula.eval (rosnerArena M c₁ c₂ w).label
            (LTLFormula.shift π ((i₀ + 2 ^ rosnerAddrBits c₁ c₂ w.length) *
              rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))) P)) := by
  rw [targetIff_eq, eval_ltlAnd, eval_ltlImp, eval_ltlImp, LTLFormula.eval_not,
    D.eval_nextTargetFrom_of_mod hmod hi₀ haddr₀ htoff P,
    D.eval_nextTargetFrom_of_mod hmod hi₀ haddr₀ htoff (.not P)]
  simp only [LTLFormula.eval_not]
  tauto

/-! ### Exact Characterizations of Conjuncts 2–7 of `rosnerLTL` -/

theorem eval_ltlEndLegal_iff (D : RosnerDecomp M c₁ c₂ w π) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π
      (ltlEndLegal k (rosnerAddrBits c₁ c₂ w.length)) ↔
      (D.cells (D.numCells - 1)).q = 0 ∧
      (D.cells (D.numCells - 1)).out = 1 ∧
      (D.cells (D.numCells - 1)).addr = 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  rw [ltlEndLegal_eq, eval_ltlAlways]
  constructor
  · intro hall
    have hi : D.numCells - 1 < D.numCells := Nat.sub_lt D.numCells_pos Nat.one_pos
    have h := hall ((D.numCells - 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
    rw [eval_ltlImp, eval_ltlImp, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
      D.eval_apStart_iff, eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift,
      LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff, eval_ltlAnd, eval_ltlAnd,
      D.eval_apQ hi, D.eval_apOut hi] at h
    have hlast : (D.numCells - 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) =
        D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
      have := D.numCells_pos
      cases hN : D.numCells with
      | zero => omega
      | succ n => simp [Nat.succ_mul]
    have hres := h ⟨D.numCells - 1, hi, rfl⟩ hlast
    refine ⟨Fin.ext hres.1, Fin.ext hres.2.1, ?_⟩
    exact (D.eval_allOnesAt (d := 0) (by simpa using hi)).mp (by simpa using hres.2.2)
  · rintro ⟨hq, hout, haddr⟩ u
    rw [eval_ltlImp, eval_ltlImp, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
      D.eval_apStart_iff]
    rintro ⟨i, hi, rfl⟩ hend
    rw [eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apEnd_iff] at hend
    have hieq : i = D.numCells - 1 := by
      have h1 : i + 1 = D.numCells := by nlinarith
      omega
    subst hieq
    rw [eval_ltlAnd, eval_ltlAnd, D.eval_apQ hi, D.eval_apOut hi]
    refine ⟨congrArg Fin.val hq, congrArg Fin.val hout, ?_⟩
    simpa using (D.eval_allOnesAt (d := 0) (by simpa using hi)).mpr haddr

theorem eval_ltlAddr_iff (D : RosnerDecomp M c₁ c₂ w π) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π
      (ltlAddr k (rosnerAddrBits c₁ c₂ w.length)) ↔
      ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  rw [ltlAddr_eq, eval_ltlAnd, eval_ltlAlways]
  constructor
  · rintro ⟨h0, hall⟩ i hi
    induction i with
    | zero =>
      have := (D.eval_apAddr0 D.numCells_pos).mp (by simpa using h0)
      simpa using this
    | succ i ih =>
      have hi0 : i < D.numCells := by omega
      have hstep := hall (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
      rw [eval_ltlImp, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        D.eval_apStart_iff, LTLFormula.eval_not, eval_ltlNextIter, LTLFormula.eval_atom,
        LTLFormula.shift_shift, LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff,
        D.eval_addrSucc hi] at hstep
      have hne : i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) ≠
          D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by nlinarith
      rw [hstep ⟨⟨i, hi0, rfl⟩, hne⟩, ih hi0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · intro hmod
    refine ⟨?_, ?_⟩
    · simpa using (D.eval_apAddr0 D.numCells_pos).mpr (by simpa using hmod 0 D.numCells_pos)
    · intro u
      rw [eval_ltlImp, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        D.eval_apStart_iff, LTLFormula.eval_not, eval_ltlNextIter, LTLFormula.eval_atom,
        LTLFormula.shift_shift, LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff]
      rintro ⟨⟨i, hi, rfl⟩, hne⟩
      have hi1 : i + 1 < D.numCells := by
        by_contra hge
        have : i + 1 = D.numCells := by omega
        exact hne (by rw [← this]; ring)
      rw [D.eval_addrSucc hi1, hmod i hi, hmod (i + 1) hi1]
      exact (Nat.mod_add_mod _ _ _).symm

/-- When `ltlEndLegal` and `ltlAddr` hold, `numCells` is a positive multiple of `2 ^ m`. -/
theorem numCells_dvd_of_endLegal_addr (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length)
    (hlast : (D.cells (D.numCells - 1)).addr = 2 ^ rosnerAddrBits c₁ c₂ w.length - 1) :
    ∃ T : ℕ, D.numCells = (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length := by
  have h2m : 0 < 2 ^ rosnerAddrBits c₁ c₂ w.length := Nat.two_pow_pos _
  have hmodLast : (D.numCells - 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length =
      2 ^ rosnerAddrBits c₁ c₂ w.length - 1 := by
    rw [← hmod (D.numCells - 1) (Nat.sub_lt D.numCells_pos Nat.one_pos), hlast]
  have hdvd : D.numCells % 2 ^ rosnerAddrBits c₁ c₂ w.length = 0 := by
    have hpos := D.numCells_pos
    have h1 : D.numCells = (D.numCells - 1) + 1 := by omega
    rw [h1, Nat.add_mod, hmodLast]
    rw [show 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 + 1 % 2 ^ rosnerAddrBits c₁ c₂ w.length =
        2 ^ rosnerAddrBits c₁ c₂ w.length by
      have : 1 < 2 ^ rosnerAddrBits c₁ c₂ w.length := by
        calc 1 < 2 ^ 4 := by decide
          _ ≤ 2 ^ rosnerAddrBits c₁ c₂ w.length :=
              Nat.pow_le_pow_right (by decide) (rosnerAddrBits_ge_four c₁ c₂ w.length)
      rw [Nat.mod_eq_of_lt this]; omega]
    exact Nat.mod_self _
  have hdiv := Nat.div_add_mod D.numCells (2 ^ rosnerAddrBits c₁ c₂ w.length)
  rw [hdvd, Nat.add_zero] at hdiv
  have hq_pos : 0 < D.numCells / 2 ^ rosnerAddrBits c₁ c₂ w.length := by
    have hpos := D.numCells_pos
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hdiv
    omega
  refine ⟨D.numCells / 2 ^ rosnerAddrBits c₁ c₂ w.length - 1, ?_⟩
  rw [Nat.sub_add_cancel hq_pos, Nat.mul_comm, hdiv]

theorem eval_ltlCtrlSame_iff (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π
      (ltlCtrlSame k M.numQ (rosnerAddrBits c₁ c₂ w.length)) ↔
      ∀ i, i + 1 < D.numCells → (i + 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length ≠ 0 →
        (D.cells (i + 1)).q = (D.cells i).q ∧
        (D.cells (i + 1)).br = (D.cells i).br ∧
        (D.cells (i + 1)).out = (D.cells i).out ∧
        (D.cells (i + 1)).hIn = (D.cells i).hIn ∧
        (D.cells (i + 1)).hW = (D.cells i).hW := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  rw [ltlCtrlSame_eq, eval_ltlAlways]
  have hstep_iff : ∀ i (hi1 : i + 1 < D.numCells),
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (ltlAnd
          (ltlAndList ((List.range (M.numQ + 1)).map fun q =>
            ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 1) (.atom (apQ q)))
              (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 1) (.atom (apQ q)))))
          (ltlAnd
            (ltlIff (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 2) (.atom apBranch1))
              (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 2) (.atom apBranch1)))
            (ltlAnd
              (ltlAndList ((List.range 3).map fun o =>
                ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o)))
                  (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                    rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o)))))
              (ltlAnd
                (ltlAndList ((List.range 3).map fun s =>
                  ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + k) (.atom (apSym s)))
                    (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                      rosnerAddrBits c₁ c₂ w.length + 5 + k) (.atom (apSym s)))))
                (ltlAndList ((List.finRange k).map fun j =>
                  ltlAndList ((List.range 3).map fun s =>
                    ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val)
                        (.atom (apSym s)))
                      (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                        rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s)))))))))) ↔
        (D.cells (i + 1)).q = (D.cells i).q ∧
        (D.cells (i + 1)).br = (D.cells i).br ∧
        (D.cells (i + 1)).out = (D.cells i).out ∧
        (D.cells (i + 1)).hIn = (D.cells i).hIn ∧
        (D.cells (i + 1)).hW = (D.cells i).hW := by
    intro i hi1
    have hi0 : i < D.numCells := by omega
    have hshift : ∀ p φ,
        LTLFormula.eval (rosnerArena M c₁ c₂ w).label
          (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
          (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p) φ) ↔
        LTLFormula.eval (rosnerArena M c₁ c₂ w).label
          (LTLFormula.shift π ((i + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
          (ltlNextIter p φ) := by
      intro p φ; simpa [one_mul] using D.eval_next_block_shift i 1 p φ
    simp only [eval_ltlAnd, eval_ltlAndList, eval_ltlImp, eval_ltlIff, List.mem_map,
      List.mem_range, List.mem_finRange, true_and, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, forall_apply_eq_imp_iff,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 2 =
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 2)
          by omega,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 3 =
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 3)
          by omega,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 5 +
        k =
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 5 + k)
          by omega,
      show ∀ j : Fin k, rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
          rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val =
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
          (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) by intro j; omega,
      hshift, D.eval_apQ hi0, D.eval_apQ hi1, D.eval_apBranch1 hi0, D.eval_apBranch1 hi1,
      D.eval_apOut hi0, D.eval_apOut hi1, D.eval_hIn hi0, D.eval_hIn hi1,
      D.eval_hW hi0, D.eval_hW hi1]
    constructor
    · rintro ⟨hq, hbr, hout, hhIn, hhW⟩
      refine ⟨Fin.ext (hq _ (D.cells i).q.isLt rfl), (Bool.eq_iff_iff.mpr hbr).symm,
        Fin.ext (hout _ (D.cells i).out.isLt rfl),
        Fin.ext (hhIn _ (D.cells i).hIn.isLt rfl),
        funext fun j => Fin.ext (hhW j _ ((D.cells i).hW j).isLt rfl)⟩
    · rintro ⟨hq, hbr, hout, hhIn, hhW⟩
      refine ⟨fun q _ h => by rw [hq, h], by rw [hbr], fun o _ h => by rw [hout, h],
        fun s _ h => by rw [hhIn, h], fun j s _ h => by rw [hhW, h]⟩
  constructor
  · intro hall i hi1 hnz
    have h := hall (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
    have hi0 : i < D.numCells := by omega
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apStart_iff, LTLFormula.eval_not, eval_ltlNextIter,
      LTLFormula.eval_atom, LTLFormula.shift_shift, LTLFormula.shift_apply, Nat.add_zero,
      D.eval_apEnd_iff, LTLFormula.eval_not, hstep_iff i hi1] at h
    apply h
    refine ⟨⟨i, hi0, rfl⟩, by nlinarith, ?_⟩
    rw [show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      D.eval_apAddr0 hi1, hmod (i + 1) hi1]
    exact hnz
  · intro hsame u
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apStart_iff]
    rintro ⟨⟨i, hi0, rfl⟩, hneEnd, hne0⟩
    rw [LTLFormula.eval_not, eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift,
      LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff] at hneEnd
    have hi1 : i + 1 < D.numCells := by
      by_contra hge
      have : i + 1 = D.numCells := by omega
      exact hneEnd (by rw [← this]; ring)
    rw [LTLFormula.eval_not,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      D.eval_apAddr0 hi1, hmod (i + 1) hi1] at hne0
    exact (hstep_iff i hi1).mpr (hsame i hi1 hne0)

theorem eval_ltlHeadReadMatch_iff (D : RosnerDecomp M c₁ c₂ w π) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π
      (ltlHeadReadMatch k (rosnerAddrBits c₁ c₂ w.length)) ↔
      ∀ i < D.numCells,
        ((D.cells i).inHead = true → (D.cells i).hIn = (D.cells i).inSym) ∧
        ∀ j : Fin k, (D.cells i).wHead j = true → (D.cells i).hW j = (D.cells i).wSym j := by
  rw [ltlHeadReadMatch_eq, eval_ltlAlways]
  constructor
  · intro hall i hi
    have h := hall (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
    rw [eval_ltlImp, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
      D.eval_apStart_iff, eval_ltlAnd, eval_ltlAndList, eval_ltlAndList] at h
    have hres := h ⟨i, hi, rfl⟩
    simp only [List.mem_map, List.mem_range, List.mem_finRange, true_and, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, forall_apply_eq_imp_iff, eval_ltlAndList, eval_ltlImp,
      eval_ltlAnd, D.eval_inHead hi, D.eval_inSym hi, D.eval_hIn hi,
      D.eval_wHead hi, D.eval_wSym hi, D.eval_hW hi] at hres
    exact ⟨fun hh => Fin.ext (hres.1 _ (D.cells i).inSym.isLt hh rfl),
      fun j hh => Fin.ext (hres.2 j _ ((D.cells i).wSym j).isLt hh rfl)⟩
  · intro hmatch u
    rw [eval_ltlImp, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
      D.eval_apStart_iff]
    rintro ⟨i, hi, rfl⟩
    simp only [eval_ltlAnd, eval_ltlAndList, eval_ltlImp, List.mem_map, List.mem_range,
      List.mem_finRange, true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      forall_apply_eq_imp_iff, D.eval_inHead hi, D.eval_inSym hi, D.eval_hIn hi,
      D.eval_wHead hi, D.eval_wSym hi, D.eval_hW hi]
    refine ⟨fun s _ hh hs => by rw [(hmatch i hi).1 hh, hs],
      fun j s _ hh hs => by rw [(hmatch i hi).2 j hh, hs]⟩

theorem eval_ltlCtrlStep_iff (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π
      (ltlCtrlStep M (rosnerAddrBits c₁ c₂ w.length)) ↔
      ∀ i, i + 1 < D.numCells → (i + 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length = 0 →
        ((D.cells (i + 1)).q, (D.cells (i + 1)).out) =
          ctxNextQOut M (D.cells i).ctx (D.cells i).out := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  rw [ltlCtrlStep_eq, eval_ltlAlways]
  constructor
  · intro hall i hi1 hzero
    have hi0 : i < D.numCells := by omega
    have h := hall (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apStart_iff, LTLFormula.eval_not, eval_ltlNextIter,
      LTLFormula.eval_atom, LTLFormula.shift_shift, LTLFormula.shift_apply, Nat.add_zero,
      D.eval_apEnd_iff,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      D.eval_apAddr0 hi1, hmod (i + 1) hi1] at h
    have hbody := h ⟨⟨i, hi0, rfl⟩, by nlinarith, hzero⟩
    rw [eval_ltlAndList] at hbody
    have hctx := hbody _ (List.mem_map_of_mem (mem_allActionCtx (D.cells i).ctx))
    rw [eval_ltlAndList] at hctx
    have ho := hctx _ (List.mem_map_of_mem (List.mem_finRange (D.cells i).out))
    rw [eval_ltlImp, eval_ltlAnd, D.eval_matchCtxAt hi0, D.eval_apOut hi0, eval_ltlAnd] at ho
    have hres := ho ⟨rfl, rfl⟩
    rw [D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 3 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 3)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 3),
      D.eval_apQ hi1, D.eval_apOut hi1] at hres
    exact Prod.ext (Fin.ext hres.1) (Fin.ext hres.2)
  · intro hstep u
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apStart_iff]
    rintro ⟨⟨i, hi0, rfl⟩, hneEnd, haddr0⟩
    rw [LTLFormula.eval_not, eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift,
      LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff] at hneEnd
    have hi1 : i + 1 < D.numCells := by
      by_contra hge
      have : i + 1 = D.numCells := by omega
      exact hneEnd (by rw [← this]; ring)
    rw [show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      D.eval_apAddr0 hi1, hmod (i + 1) hi1] at haddr0
    have hst := hstep i hi1 haddr0
    rw [eval_ltlAndList]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro ctx _
    rw [eval_ltlAndList]
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, eval_ltlImp, eval_ltlAnd, D.eval_matchCtxAt hi0, D.eval_apOut hi0,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 3 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 3)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 3),
      D.eval_apQ hi1, D.eval_apOut hi1]
    rintro o ⟨hctx, ho⟩
    have ho' : (D.cells i).out = o := Fin.ext ho
    rw [← hctx, ← ho']
    exact ⟨congrArg (fun p => p.1.val) hst, congrArg (fun p => p.2.val) hst⟩

theorem eval_initCellCond_iff (D : RosnerDecomp M c₁ c₂ w π) {i : ℕ} (hi : i < D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (initCellCond M c₁ c₂ w) ↔
      (D.cells i).q = ⟨1 + M.q₀.val, by omega⟩ ∧
      (D.cells i).out = 0 ∧
      ((D.cells i).inHead = true ↔ (D.cells i).addr = 1) ∧
      (∀ p < w.length, (D.cells i).addr = 1 + p →
        (D.cells i).inSym = symToFin (some (w.getD p false))) ∧
      ((∀ p < w.length, (D.cells i).addr ≠ 1 + p) → (D.cells i).inSym = 0) ∧
      (∀ j : Fin k, (D.cells i).wSym j = 0 ∧
        ((D.cells i).wHead j = true ↔ (D.cells i).addr = rosnerShift c₁ c₂ w.length)) := by
  have h2m := two_pow_rosnerAddrBits_ge c₁ c₂ w.length
  have h1lt : 1 < 2 ^ rosnerAddrBits c₁ c₂ w.length := by omega
  have hshlt : rosnerShift c₁ c₂ w.length < 2 ^ rosnerAddrBits c₁ c₂ w.length := by
    simp only [rosnerShift_eq]; omega
  have hplt : ∀ p < w.length, 1 + p < 2 ^ rosnerAddrBits c₁ c₂ w.length := fun p hp => by omega
  rw [initCellCond_eq]
  simp only [eval_ltlAnd, eval_ltlIff, eval_ltlImp, LTLFormula.eval_not, eval_ltlAndList,
    eval_ltlOrList, List.mem_map, List.mem_range, List.mem_finRange, true_and,
    forall_exists_index, exists_exists_and_eq_and, and_imp, forall_apply_eq_imp_iff₂,
    forall_apply_eq_imp_iff, D.eval_apQ hi, D.eval_apOut hi, D.eval_inHead hi, D.eval_inSym hi,
    D.eval_wSym hi, D.eval_wHead hi]
  have heq1 : LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (eqConstAt 0 (rosnerAddrBits c₁ c₂ w.length) 1) ↔ (D.cells i).addr = 1 := by
    simpa using D.eval_eqConstAt (d := 0) (by simpa using hi) h1lt
  have heqSh : LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (eqConstAt 0 (rosnerAddrBits c₁ c₂ w.length) (rosnerShift c₁ c₂ w.length)) ↔
      (D.cells i).addr = rosnerShift c₁ c₂ w.length := by
    simpa using D.eval_eqConstAt (d := 0) (by simpa using hi) hshlt
  have heqP : ∀ p (hp : p < w.length), LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (eqConstAt 0 (rosnerAddrBits c₁ c₂ w.length) (1 + p)) ↔
      (D.cells i).addr = 1 + p := fun p hp => by
    simpa using D.eval_eqConstAt (d := 0) (by simpa using hi) (hplt p hp)
  simp only [heq1, heqSh, Fin.ext_iff]
  constructor
  · rintro ⟨hq, hout, hinH, hinP, hinB, hW⟩
    refine ⟨hq, hout, hinH, fun p hp ha => hinP p hp ((heqP p hp).mpr ha), fun hne => ?_, hW⟩
    apply hinB
    rintro ⟨p, hp, ha⟩
    exact hne p hp ((heqP p hp).mp ha)
  · rintro ⟨hq, hout, hinH, hinP, hinB, hW⟩
    refine ⟨hq, hout, hinH, fun p hp ha => hinP p hp ((heqP p hp).mp ha), fun hne => ?_, hW⟩
    apply hinB
    intro p hp ha
    exact hne ⟨p, hp, (heqP p hp).mpr ha⟩

theorem eval_ltlInit_iff (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length)
    (hge : 2 ^ rosnerAddrBits c₁ c₂ w.length ≤ D.numCells) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π (ltlInit M c₁ c₂ w) ↔
      ∀ a < 2 ^ rosnerAddrBits c₁ c₂ w.length,
        LTLFormula.eval (rosnerArena M c₁ c₂ w).label
          (LTLFormula.shift π (a * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
          (initCellCond M c₁ c₂ w) := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  have h2mPos : 0 < 2 ^ rosnerAddrBits c₁ c₂ w.length := Nat.two_pow_pos _
  rw [ltlInit_eq, eval_ltlAnd, LTLFormula.eval_next, LTLFormula.eval_untl]
  have hstop_at : LTLFormula.eval (rosnerArena M c₁ c₂ w).label
      (LTLFormula.shift π
        (2 ^ rosnerAddrBits c₁ c₂ w.length * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
      (.or (.atom apEnd)
        (ltlAnd (.atom apStart)
          (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 1) (.atom apAddr0)))) := by
    rw [LTLFormula.eval_or]
    by_cases heq : 2 ^ rosnerAddrBits c₁ c₂ w.length = D.numCells
    · left
      rw [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff, heq]
    · right
      have hlt : 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells := by omega
      rw [eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        D.eval_apStart_iff, D.eval_apAddr0 hlt, hmod _ hlt, Nat.mod_self]
      exact ⟨⟨2 ^ rosnerAddrBits c₁ c₂ w.length, hlt, rfl⟩, rfl⟩
  have hno_before : ∀ u, 1 ≤ u →
      u < 2 ^ rosnerAddrBits c₁ c₂ w.length * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) →
      ¬ LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π u)
        (.or (.atom apEnd)
          (ltlAnd (.atom apStart)
            (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 1) (.atom apAddr0)))) := by
    intro u h1 hlt h
    rw [LTLFormula.eval_or] at h
    rcases h with hE | hS
    · rw [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff] at hE
      have : 2 ^ rosnerAddrBits c₁ c₂ w.length * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) ≤
          D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) :=
        Nat.mul_le_mul_right _ hge
      omega
    · rw [eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        D.eval_apStart_iff] at hS
      obtain ⟨⟨a, ha, rfl⟩, ha0⟩ := hS
      rw [D.eval_apAddr0 ha, hmod a ha] at ha0
      have haPos : 0 < a := by nlinarith
      have haLt : a < 2 ^ rosnerAddrBits c₁ c₂ w.length := by nlinarith
      rw [Nat.mod_eq_of_lt haLt] at ha0
      omega
  constructor
  · rintro ⟨hc0, d, hd, hall⟩ a ha
    cases a with
    | zero => simpa using hc0
    | succ a =>
      have hd_ge : 2 ^ rosnerAddrBits c₁ c₂ w.length *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) ≤ 1 + d := by
        by_contra hlt
        rw [LTLFormula.shift_shift] at hd
        exact hno_before (1 + d) (by omega) (by omega) hd
      have ha1_pos : 1 ≤ (a + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by nlinarith
      have hlt_mul : (a + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) <
          2 ^ rosnerAddrBits c₁ c₂ w.length * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
        nlinarith
      have hst := hall ((a + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) - 1) (by omega)
      rw [LTLFormula.shift_shift,
        show 1 + ((a + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) - 1) =
          (a + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) by omega,
        eval_ltlImp, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        D.eval_apStart_iff] at hst
      exact hst ⟨a + 1, by omega, rfl⟩
  · intro hall
    have h2mL_pos : 1 ≤ 2 ^ rosnerAddrBits c₁ c₂ w.length *
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by nlinarith
    refine ⟨by simpa using hall 0 h2mPos,
      2 ^ rosnerAddrBits c₁ c₂ w.length * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) - 1,
      ?_, ?_⟩
    · rw [LTLFormula.shift_shift,
        show 1 + (2 ^ rosnerAddrBits c₁ c₂ w.length *
          rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) - 1) =
          2 ^ rosnerAddrBits c₁ c₂ w.length * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)
            by omega]
      exact hstop_at
    · intro j hj
      rw [LTLFormula.shift_shift, eval_ltlImp, LTLFormula.eval_atom, LTLFormula.shift_apply,
        Nat.add_zero, D.eval_apStart_iff]
      rintro ⟨a, ha, heq⟩
      have haLt : a < 2 ^ rosnerAddrBits c₁ c₂ w.length := by
        have hlt1 : a * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) <
            2 ^ rosnerAddrBits c₁ c₂ w.length * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
          omega
        nlinarith
      rw [heq]
      exact hall a haLt

end RosnerDecomp

end Papers.arxiv_2207_09707
