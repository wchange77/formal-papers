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

public import Papers.arxiv_2207_09707.BoundedUnfolding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Running Examples (Section 1, Examples 1 and 2)

Formalizes the 2-resource, 3-player game of Figure 1 (`fig:example`, `main.tex:315-398`):
* Example 1 (`example1_no_careful_solution`): with unbounded resources, no solution to the careful
  cooperative rational synthesis problem exists.
* Example 2 (`example2_has_bounded_careful_solution`): with resource capacities `(3, 3)`, the
  strategy profile where Player 1 pumps thrice on `a` then goes to `b`, Player 2 goes to `c`, and
  Player 3 goes to `(◯, □)` is a bounded careful cooperative rational synthesis solution.

These examples also serve as concrete, non-degenerate intended-domain witnesses for both unbounded
and bounded careful cooperative rational synthesis.

## Main definitions

* `Papers.arxiv_2207_09707.ExampleState`, `ExampleAP`, `exampleArena`, `exampleCost`,
  `examplePlayerObj`, `exampleGlobalObj`: the 3-player, 2-resource game of Figure 1.

## Main results

* `Papers.arxiv_2207_09707.exampleArena_isSerial`: the running-example arena is serial.
* `Papers.arxiv_2207_09707.example1_no_careful_solution`: Example 1 (`main.tex:315-340`).
* `Papers.arxiv_2207_09707.example2_has_bounded_careful_solution`: Example 2 (`main.tex:378-398`).

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-- The 6 states of Figure 1 (`fig:example`). -/
inductive ExampleState : Type where
  | a | b | c | sBox | sBoxDiam | sCircBox
  deriving DecidableEq, Repr

/-- Atomic propositions `{◯, □, ◇}` of Figure 1. -/
inductive ExampleAP : Type where
  | circle | box | diamond
  deriving DecidableEq, Repr

/-- Edge relation of Figure 1 (`fig:example`, `main.tex:353-364`). -/
def exampleEdges : ExampleState → ExampleState → Prop
  | .a, .a => True
  | .a, .b => True
  | .b, .c => True
  | .b, .sBox => True
  | .c, .c => True
  | .c, .sBoxDiam => True
  | .c, .sCircBox => True
  | .sBox, .sBox => True
  | .sBoxDiam, .sBoxDiam => True
  | .sCircBox, .sCircBox => True
  | _, _ => False

/-- The 3-player turn-based arena of Figure 1 (`0` = Player 1, `1` = Player 2, `2` = Player 3). -/
def exampleArena : Arena ExampleState (Fin 3) ExampleAP where
  owner
    | .a => 0
    | .b => 1
    | .c => 2
    | .sBox => 0
    | .sBoxDiam => 0
    | .sCircBox => 0
  init := .a
  edges := exampleEdges
  label
    | .a => ∅
    | .b => ∅
    | .c => ∅
    | .sBox => {.box}
    | .sBoxDiam => {.box, .diamond}
    | .sCircBox => {.circle, .box}

theorem exampleArena_isSerial : exampleArena.IsSerial := by
  rw [Arena.isSerial_iff]
  intro s
  cases s with
  | a => exact ⟨.a, trivial⟩
  | b => exact ⟨.c, trivial⟩
  | c => exact ⟨.c, trivial⟩
  | sBox => exact ⟨.sBox, trivial⟩
  | sBoxDiam => exact ⟨.sBoxDiam, trivial⟩
  | sCircBox => exact ⟨.sCircBox, trivial⟩

/-- Two-dimensional resource cost vector of Figure 1 (`main.tex:353-364`). -/
def exampleCost : ExampleState → ExampleState → Fin 2 → ℤ
  | .a, .a, 0 => 2
  | .a, .a, 1 => 1
  | .a, .b, 0 => 0
  | .a, .b, 1 => -1
  | .b, .c, 0 => -2
  | .b, .c, 1 => -1
  | .b, .sBox, 0 => 0
  | .b, .sBox, 1 => -2
  | .c, .c, 0 => 1
  | .c, .c, 1 => -2
  | .c, .sBoxDiam, 0 => -3
  | .c, .sBoxDiam, 1 => 0
  | .c, .sCircBox, 0 => -1
  | .c, .sCircBox, 1 => -1
  | _, _, _ => 0

/-- LTL objectives of Players 1, 2, 3 in Figure 1: `◇◯`, `◇□`, `◇◇`. -/
def examplePlayerLTL : Fin 3 → LTLFormula ExampleAP
  | 0 => LTLFormula.eventually (.atom .circle)
  | 1 => LTLFormula.eventually (.atom .box)
  | 2 => LTLFormula.eventually (.atom .diamond)

/-- Player objectives `Obj_i` of Figure 1. -/
def examplePlayerObj (i : Fin 3) : Arena.Objective ExampleState :=
  (examplePlayerLTL i).objective exampleArena

/-- Global system objective `◇◯` of Figure 1. -/
def exampleGlobalObj : Arena.Objective ExampleState :=
  (LTLFormula.eventually (.atom .circle)).objective exampleArena

private theorem example_invariant_cost {π : ℕ → ExampleState} (hπ : π ∈ exampleArena.Plays) :
    ∀ k : ℕ,
      (π k = .a → Arena.playMultiCost exampleCost π k 0 = 2 * (k : ℤ) ∧
        Arena.playMultiCost exampleCost π k 1 = (k : ℤ)) ∧
      (π k = .b → ∃ p : ℕ, k = p + 1 ∧
        Arena.playMultiCost exampleCost π k 0 = 2 * (p : ℤ) ∧
        Arena.playMultiCost exampleCost π k 1 = (p : ℤ) - 1) ∧
      (π k = .c → ∃ p m : ℕ, k = p + 2 + m ∧
        Arena.playMultiCost exampleCost π k 0 = 2 * (p : ℤ) - 2 + (m : ℤ) ∧
        Arena.playMultiCost exampleCost π k 1 = (p : ℤ) - 2 - 2 * (m : ℤ)) ∧
      (π k = .sCircBox → ∃ p m : ℕ,
        Arena.playMultiCost exampleCost π k 0 = 2 * (p : ℤ) - 3 + (m : ℤ) ∧
        Arena.playMultiCost exampleCost π k 1 = (p : ℤ) - 3 - 2 * (m : ℤ)) ∧
      (π k = .sCircBox → ∀ j, π j ≠ .sBoxDiam) := by
  have hstay : ∀ k, π k = .sCircBox → ∀ n, π (k + n) = .sCircBox := by
    intro k hk n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      have he := exampleArena.mem_Plays_edge hπ (k + n)
      rw [ih] at he
      cases hnext : π (k + n + 1) <;> rw [hnext] at he <;>
        simp [exampleArena, exampleEdges] at he
  have hstayDiam : ∀ k, π k = .sBoxDiam → ∀ n, π (k + n) = .sBoxDiam := by
    intro k hk n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      have he := exampleArena.mem_Plays_edge hπ (k + n)
      rw [ih] at he
      cases hnext : π (k + n + 1) <;> rw [hnext] at he <;>
        simp [exampleArena, exampleEdges] at he
  have hnoDiam : ∀ k, π k = .sCircBox → ∀ j, π j ≠ .sBoxDiam := by
    intro k hk j hj
    rcases le_total k j with hkj | hjk
    · have := hstay k hk (j - k)
      rw [Nat.add_sub_of_le hkj, hj] at this
      exact ExampleState.noConfusion this
    · have := hstayDiam j hj (k - j)
      rw [Nat.add_sub_of_le hjk, hk] at this
      exact ExampleState.noConfusion this
  intro k
  induction k with
  | zero =>
    have h0 : π 0 = .a := exampleArena.mem_Plays_init hπ
    refine ⟨fun _ => by simp,
      (fun h => by rw [h0] at h; cases h),
      (fun h => by rw [h0] at h; cases h),
      (fun h => by rw [h0] at h; cases h),
      hnoDiam 0⟩
  | succ k ih =>
    have he := exampleArena.mem_Plays_edge hπ k
    refine ⟨?_, ?_, ?_, ?_, hnoDiam (k + 1)⟩
    · intro hk1
      cases hk : π k <;> rw [hk, hk1] at he <;> simp [exampleArena, exampleEdges] at he
      obtain ⟨h0, h1⟩ := ih.1 hk
      simp [Arena.playMultiCost_succ, hk, hk1, exampleCost, h0, h1]
      omega
    · intro hk1
      cases hk : π k <;> rw [hk, hk1] at he <;> simp [exampleArena, exampleEdges] at he
      obtain ⟨h0, h1⟩ := ih.1 hk
      refine ⟨k, rfl, ?_, ?_⟩
      · rw [Arena.playMultiCost_succ, hk, hk1, h0]; simp [exampleCost]
      · rw [Arena.playMultiCost_succ, hk, hk1, h1]; simp [exampleCost]; omega
    · intro hk1
      cases hk : π k <;> rw [hk, hk1] at he <;> simp [exampleArena, exampleEdges] at he
      · obtain ⟨p, rfl, h0, h1⟩ := ih.2.1 hk
        refine ⟨p, 0, by omega, ?_, ?_⟩
        · rw [Arena.playMultiCost_succ, hk, hk1, h0]; simp [exampleCost]; omega
        · rw [Arena.playMultiCost_succ, hk, hk1, h1]; simp [exampleCost]; omega
      · obtain ⟨p, m, hlen, h0, h1⟩ := ih.2.2.1 hk
        refine ⟨p, m + 1, by omega, ?_, ?_⟩
        · rw [Arena.playMultiCost_succ, hk, hk1, h0]; simp [exampleCost]; omega
        · rw [Arena.playMultiCost_succ, hk, hk1, h1]; simp [exampleCost]; omega
    · intro hk1
      cases hk : π k <;> rw [hk, hk1] at he <;> simp [exampleArena, exampleEdges] at he
      · obtain ⟨p, m, _, h0, h1⟩ := ih.2.2.1 hk
        refine ⟨p, m, ?_, ?_⟩
        · rw [Arena.playMultiCost_succ, hk, hk1, h0]; simp [exampleCost]; omega
        · rw [Arena.playMultiCost_succ, hk, hk1, h1]; simp [exampleCost]; omega
      · obtain ⟨p, m, h0, h1⟩ := ih.2.2.2.1 hk
        refine ⟨p, m, ?_, ?_⟩
        · rw [Arena.playMultiCost_succ, hk, hk1, h0]; simp [exampleCost]
        · rw [Arena.playMultiCost_succ, hk, hk1, h1]; simp [exampleCost]

/-- **Example 1** (`main.tex:315-340`): With unbounded resources, the 2-resource, 3-player game of
Figure 1 has no solution to the careful cooperative rational synthesis problem. -/
theorem example1_no_careful_solution :
    ¬ exampleArena.HasCarefulSolution exampleCost examplePlayerObj exampleGlobalObj := by
  classical
  rw [exampleArena.hasCarefulSolution_iff]
  rintro ⟨σ, hsol⟩
  rw [exampleArena.isCarefulSolution_iff] at hsol
  rcases hsol with ⟨π, hπ_out, hπ_en, hπ_glob, hne⟩
  have hπ_play : π ∈ exampleArena.Plays := hπ_out.mem_Plays
  rw [exampleGlobalObj, LTLFormula.mem_objective_iff, LTLFormula.eval_eventually] at hπ_glob
  rcases hπ_glob with ⟨k_hit, hk_hit⟩
  simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero] at hk_hit
  have h_is_circ : π k_hit = .sCircBox := by
    cases h : π k_hit <;> rw [h] at hk_hit <;> simp [exampleArena] at hk_hit
  -- Find the first time π reaches sCircBox
  have hex_circ : ∃ k, π k = .sCircBox := ⟨k_hit, h_is_circ⟩
  let k0 := Nat.find hex_circ
  have hk0 : π k0 = .sCircBox := Nat.find_spec hex_circ
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk00 : k0 = 0 := by omega
    have hinit := exampleArena.mem_Plays_init hπ_play
    rw [hk00, hinit] at hk0
    exact ExampleState.noConfusion hk0
  let t := k0 - 1
  have ht_succ : t + 1 = k0 := by omega
  have ht_ne : π t ≠ .sCircBox := Nat.find_min hex_circ (by omega)
  have ht_c : π t = .c := by
    have he := exampleArena.mem_Plays_edge hπ_play t
    rw [ht_succ, hk0] at he
    cases h : π t <;> rw [h] at he <;> simp [exampleArena, exampleEdges] at he
    exact (ht_ne h).elim
  -- Compute resources at time t
  have hinv_t := (example_invariant_cost hπ_play t).2.2.1 ht_c
  rcases hinv_t with ⟨p, m, _, hc0, hc1⟩
  have hnn_k0_1 : 0 ≤ Arena.playMultiCost exampleCost π k0 1 :=
    ((exampleArena.mem_multiEnergyObjective_iff _ _).mp hπ_en).2 k0 1
  have hstep_k0 : Arena.playMultiCost exampleCost π k0 1 = (p : ℤ) - 3 - 2 * (m : ℤ) := by
    rw [← ht_succ, Arena.playMultiCost_succ, ht_c, ht_succ, hk0, hc1]
    simp [exampleCost]; omega
  -- Hence p ≥ 3 + 2m, so at time t: cost_0 = 2p - 2 + m ≥ 4 + 5m ≥ 3 and cost_1 ≥ 1
  have hge3 : 3 ≤ Arena.playMultiCost exampleCost π t 0 := by omega
  have hge0 : 0 ≤ Arena.playMultiCost exampleCost π t 1 := by omega
  -- Construct Player 3 (index 2) deviation: agree with σ 2 except at prefixOf π t go to sBoxDiam
  let σ' : exampleArena.Strategy 2 :=
    { move := fun h hh =>
        if h = Arena.prefixOf π t then .sBoxDiam
        else (σ 2).move h hh
      valid := fun h hh => by
        split_ifs with heq
        · have hlast : exampleArena.histLast (exampleArena.mem_Hist_of_mem_HistOf hh) = .c := by
            rw [exampleArena.histLast_eq_getLast]
            simp [heq, Arena.getLast_prefixOf, ht_c]
          rw [hlast]
          trivial
        · exact (σ 2).valid h hh }
  let π' : ℕ → ExampleState := fun n => if n ≤ t then π n else .sBoxDiam
  have hπ'_play : π' ∈ exampleArena.Plays := by
    rw [exampleArena.mem_Plays_iff]
    refine ⟨by simp [π', exampleArena.mem_Plays_init hπ_play], fun n => ?_⟩
    by_cases hn : n < t
    · have h1 : n ≤ t := Nat.le_of_lt hn
      have h2 : n + 1 ≤ t := hn
      simpa [π', h1, h2] using exampleArena.mem_Plays_edge hπ_play n
    · by_cases hnt : n = t
      · subst hnt
        have hnot : ¬ t + 1 ≤ t := by omega
        simp [π', hnot, ht_c, exampleArena, exampleEdges]
      · have h1 : ¬ n ≤ t := by omega
        have h2 : ¬ n + 1 ≤ t := by omega
        simp [π', h1, h2, exampleArena, exampleEdges]
  have hπ'_out : exampleArena.IsOutcome (exampleArena.updateProfile σ 2 σ') π' := by
    rw [exampleArena.isOutcome_iff_compatible]
    refine ⟨hπ'_play, fun j => (exampleArena.compatible_iff _ _).mpr ⟨hπ'_play, fun n hn => ?_⟩⟩
    by_cases hnt : n < t
    · have hpref : Arena.prefixOf π' n = Arena.prefixOf π n :=
        Arena.prefixOf_eq_iff.mpr fun r hr => by simp [π', show r ≤ t by omega]
      have hn_le : n + 1 ≤ t := hnt
      have hne_pref : Arena.prefixOf π' n ≠ Arena.prefixOf π t := by
        intro h
        have := congrArg List.length h
        simp at this
        omega
      have hmove_eq : ∀ (f : exampleArena.Strategy j) (h₁ h₂ : List ExampleState) (_ : h₁ = h₂)
          (p₁ : h₁ ∈ exampleArena.HistOf j) (p₂ : h₂ ∈ exampleArena.HistOf j),
          f.move h₁ p₁ = f.move h₂ p₂ := by rintro _ _ _ rfl _ _; rfl
      have hnπ : Arena.prefixOf π n ∈ exampleArena.HistOf j := by rw [← hpref]; exact hn
      by_cases hj2 : j = 2
      · subst hj2
        rw [exampleArena.updateProfile_same]
        simp only [σ', hne_pref, ↓reduceIte]
        rw [hmove_eq (σ 2) _ _ hpref hn hnπ, (hπ_out.compatible 2).step n hnπ]
        simp [π', hn_le]
      · rw [exampleArena.updateProfile_ne _ hj2]
        rw [hmove_eq (σ j) _ _ hpref hn hnπ, (hπ_out.compatible j).step n hnπ]
        simp [π', hn_le]
    · by_cases hneq : n = t
      · subst hneq
        have hown : j = 2 := by
          have ho := exampleArena.owner_histLast_of_mem_HistOf hn
          rw [exampleArena.histLast_prefixOf hπ'_play t] at ho
          simp only [π', le_refl, ↓reduceIte, ht_c, exampleArena] at ho
          exact ho.symm
        subst hown
        rw [exampleArena.updateProfile_same]
        have hpref : Arena.prefixOf π' t = Arena.prefixOf π t :=
          Arena.prefixOf_eq_iff.mpr fun r hr => by simp [π', hr]
        have hnot : ¬ t + 1 ≤ t := by omega
        simp [σ', hpref, π', hnot]
      · have hgt : ¬ n ≤ t := by omega
        have hgt1 : ¬ n + 1 ≤ t := by omega
        have hv := (exampleArena.updateProfile σ 2 σ' j).valid (Arena.prefixOf π' n) hn
        rw [exampleArena.histLast_prefixOf hπ'_play n] at hv
        simp only [π', hgt, hgt1, ↓reduceIte] at hv ⊢
        cases hmv : (exampleArena.updateProfile σ 2 σ' j).move (Arena.prefixOf π' n) hn <;>
          rw [hmv] at hv <;> simp [exampleArena, exampleEdges] at hv
  have hπ'_en : π' ∈ exampleArena.multiEnergyObjective exampleCost := by
    rw [exampleArena.mem_multiEnergyObjective_iff]
    refine ⟨hπ'_play, fun n r => ?_⟩
    have hcost_le : ∀ m ≤ t, Arena.playMultiCost exampleCost π' m r =
        Arena.playMultiCost exampleCost π m r := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Arena.playMultiCost_succ, Arena.playMultiCost_succ, ih (by omega)]
        simp [π', show m ≤ t by omega, hm]
    by_cases hn : n ≤ t
    · rw [hcost_le n hn]
      exact ((exampleArena.mem_multiEnergyObjective_iff _ _).mp hπ_en).2 n r
    · have hconst : ∀ m, Arena.playMultiCost exampleCost π' (t + 1 + m) r =
          Arena.playMultiCost exampleCost π t r + exampleCost .c .sBoxDiam r := by
        intro m
        induction m with
        | zero =>
          simp only [Nat.add_zero, Arena.playMultiCost_succ, hcost_le t le_rfl]
          have hnot : ¬ t + 1 ≤ t := by omega
          simp [π', hnot, ht_c]
        | succ m ih =>
          rw [show t + 1 + (m + 1) = (t + 1 + m) + 1 by omega, Arena.playMultiCost_succ, ih]
          have h1 : ¬ t + 1 + m ≤ t := by omega
          have h2 : ¬ t + 1 + m + 1 ≤ t := by omega
          simp [π', h1, h2, exampleCost]
      have hrewrite : n = t + 1 + (n - (t + 1)) := by omega
      rw [hrewrite, hconst]
      fin_cases r <;> simp [exampleCost] <;> omega
  have hπ'_obj : π' ∈ examplePlayerObj 2 := by
    dsimp only [examplePlayerObj, examplePlayerLTL]
    rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually]
    refine ⟨t + 1, ?_⟩
    have hnot : ¬ t + 1 ≤ t := by omega
    simp [π', hnot, exampleArena]
  have hπ_win2 : π ∈ examplePlayerObj 2 := hne 2 σ' π' hπ'_out hπ'_obj hπ'_en
  dsimp only [examplePlayerObj, examplePlayerLTL] at hπ_win2
  rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually] at hπ_win2
  rcases hπ_win2 with ⟨j, hj⟩
  simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero] at hj
  have hj_diam : π j = .sBoxDiam := by
    cases h : π j <;> rw [h] at hj <;> simp [exampleArena] at hj
  exact (example_invariant_cost hπ_play k0).2.2.2.2 hk0 j hj_diam

/-- Resource bounds `(3, 3)` of Example 2 (`main.tex:379`). -/
def example2Bounds : Fin 2 → ℕ
  | 0 => 3
  | 1 => 3

/-- **Example 2** (`main.tex:378-398`): With bounded resources `B = (3, 3)`, the running-example
game of Figure 1 admits a bounded careful cooperative rational synthesis solution (Player 1 pumps
thrice on `a` then moves to `b`, Player 2 moves to `c`, Player 3 moves to `(◯, □)`). -/
theorem example2_has_bounded_careful_solution :
    exampleArena.HasBoundedCarefulSolution exampleCost example2Bounds
      examplePlayerObj exampleGlobalObj := by
  let σ0 : exampleArena.Strategy 0 :=
    { move := fun h hh =>
        match exampleArena.histLast (exampleArena.mem_Hist_of_mem_HistOf hh) with
        | .a => if h.length < 4 then .a else .b
        | .sBox => .sBox
        | .sBoxDiam => .sBoxDiam
        | .sCircBox => .sCircBox
        | .b => .c
        | .c => .c
      valid := fun h hh => by
        cases hlast : exampleArena.histLast (exampleArena.mem_Hist_of_mem_HistOf hh)
        · split_ifs <;> trivial
        · trivial
        · trivial
        · trivial
        · trivial
        · trivial }
  let σ1 : exampleArena.Strategy 1 :=
    { move := fun _ _ => .c
      valid := fun h hh => by
        have ho := exampleArena.owner_histLast_of_mem_HistOf hh
        cases hlast : exampleArena.histLast (exampleArena.mem_Hist_of_mem_HistOf hh) <;>
          rw [hlast] at ho <;> simp [exampleArena] at ho
        trivial }
  let σ2 : exampleArena.Strategy 2 :=
    { move := fun _ _ => .sCircBox
      valid := fun h hh => by
        have ho := exampleArena.owner_histLast_of_mem_HistOf hh
        cases hlast : exampleArena.histLast (exampleArena.mem_Hist_of_mem_HistOf hh) <;>
          rw [hlast] at ho <;> simp [exampleArena] at ho
        trivial }
  let σ : exampleArena.Profile := fun
    | 0 => σ0
    | 1 => σ1
    | 2 => σ2
  let π : ℕ → ExampleState
    | 0 => .a
    | 1 => .a
    | 2 => .a
    | 3 => .a
    | 4 => .b
    | 5 => .c
    | _ + 6 => .sCircBox
  have hπ_play : π ∈ exampleArena.Plays := by
    rw [exampleArena.mem_Plays_iff]
    refine ⟨rfl, fun k => ?_⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => trivial
  have hπ_out : exampleArena.IsOutcome σ π := by
    rw [exampleArena.isOutcome_iff_compatible]
    refine ⟨hπ_play, fun j => (exampleArena.compatible_iff _ _).mpr ⟨hπ_play, fun k hk => ?_⟩⟩
    have ho := exampleArena.owner_histLast_of_mem_HistOf hk
    rw [exampleArena.histLast_prefixOf hπ_play k] at ho
    match k with
    | 0 | 1 | 2 | 3 =>
      have hj : j = 0 := by simpa [π, exampleArena] using ho.symm
      subst hj
      dsimp only [σ, σ0]
      rw [exampleArena.histLast_prefixOf hπ_play]
      simp [π]
    | 4 =>
      have hj : j = 1 := by simpa [π, exampleArena] using ho.symm
      subst hj
      rfl
    | 5 =>
      have hj : j = 2 := by simpa [π, exampleArena] using ho.symm
      subst hj
      rfl
    | m + 6 =>
      have hj : j = 0 := by simpa [π, exampleArena] using ho.symm
      subst hj
      dsimp only [σ, σ0]
      rw [exampleArena.histLast_prefixOf hπ_play]
  have hπ_en : π ∈ exampleArena.boundedMultiEnergy exampleCost example2Bounds := by
    rw [exampleArena.mem_boundedMultiEnergy_iff]
    refine ⟨hπ_play, fun k r => ?_⟩
    have hcost_ge6 : ∀ m, Arena.playBoundedCost exampleCost example2Bounds π (m + 6) =
        fun _ => 0 := by
      intro m
      induction m with
      | zero =>
        funext i
        fin_cases i <;>
          simp [Arena.playBoundedCost_succ, π, exampleCost, example2Bounds]
      | succ m ih =>
        funext i
        rw [show m + 1 + 6 = (m + 6) + 1 by omega, Arena.playBoundedCost_succ, ih]
        fin_cases i <;> simp [π, exampleCost, example2Bounds]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      fin_cases r <;>
        simp [Arena.playBoundedCost_succ, π, exampleCost, example2Bounds]
    | m + 6 => rw [hcost_ge6 m]
  have hπ_glob : π ∈ exampleGlobalObj := by
    rw [exampleGlobalObj, LTLFormula.mem_objective_iff, LTLFormula.eval_eventually]
    exact ⟨6, by simp [π, exampleArena]⟩
  have hπ_win0 : π ∈ examplePlayerObj 0 := hπ_glob
  have hπ_win1 : π ∈ examplePlayerObj 1 := by
    dsimp only [examplePlayerObj, examplePlayerLTL]
    rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually]
    exact ⟨6, by simp [π, exampleArena]⟩
  rw [exampleArena.hasBoundedCarefulSolution_iff]
  refine ⟨σ, (exampleArena.isBoundedCarefulSolution_iff _ _ _ _ _).mpr
    ⟨π, hπ_out, hπ_en, hπ_glob, fun i σ' π' hπ'_out hπ'_obj hπ'_en => ?_⟩⟩
  fin_cases i
  · exact hπ_win0
  · exact hπ_win1
  · -- Player 3 cannot carefully deviate to sBoxDiam under bounds (3, 3)
    exfalso
    have hπ'_play : π' ∈ exampleArena.Plays := hπ'_out.mem_Plays
    -- Up to step 5, Players 1 and 2 fix π' 0..5 = a, a, a, a, b, c
    have h0 : π' 0 = .a := exampleArena.mem_Plays_init hπ'_play
    have h1 : π' 1 = .a := by
      have hm : Arena.prefixOf π' 0 ∈ exampleArena.HistOf 0 :=
        exampleArena.prefixOf_mem_HistOf hπ'_play (by simp [h0, exampleArena])
      have hs := (hπ'_out.compatible 0).step 0 hm
      rw [exampleArena.updateProfile_ne _ (by decide)] at hs
      dsimp only [σ, σ0] at hs
      rw [exampleArena.histLast_prefixOf hπ'_play] at hs
      simpa [h0] using hs.symm
    have h2 : π' 2 = .a := by
      have hm : Arena.prefixOf π' 1 ∈ exampleArena.HistOf 0 :=
        exampleArena.prefixOf_mem_HistOf hπ'_play (by simp [h1, exampleArena])
      have hs := (hπ'_out.compatible 0).step 1 hm
      rw [exampleArena.updateProfile_ne _ (by decide)] at hs
      dsimp only [σ, σ0] at hs
      rw [exampleArena.histLast_prefixOf hπ'_play] at hs
      simpa [h1] using hs.symm
    have h3 : π' 3 = .a := by
      have hm : Arena.prefixOf π' 2 ∈ exampleArena.HistOf 0 :=
        exampleArena.prefixOf_mem_HistOf hπ'_play (by simp [h2, exampleArena])
      have hs := (hπ'_out.compatible 0).step 2 hm
      rw [exampleArena.updateProfile_ne _ (by decide)] at hs
      dsimp only [σ, σ0] at hs
      rw [exampleArena.histLast_prefixOf hπ'_play] at hs
      simpa [h2] using hs.symm
    have h4 : π' 4 = .b := by
      have hm : Arena.prefixOf π' 3 ∈ exampleArena.HistOf 0 :=
        exampleArena.prefixOf_mem_HistOf hπ'_play (by simp [h3, exampleArena])
      have hs := (hπ'_out.compatible 0).step 3 hm
      rw [exampleArena.updateProfile_ne _ (by decide)] at hs
      dsimp only [σ, σ0] at hs
      rw [exampleArena.histLast_prefixOf hπ'_play] at hs
      simpa [h3] using hs.symm
    have h5 : π' 5 = .c := by
      have hm : Arena.prefixOf π' 4 ∈ exampleArena.HistOf 1 :=
        exampleArena.prefixOf_mem_HistOf hπ'_play (by simp [h4, exampleArena])
      have hs := (hπ'_out.compatible 1).step 4 hm
      rw [exampleArena.updateProfile_ne _ (by decide)] at hs
      simpa [σ, σ1] using hs.symm
    -- Compute bounded costs at step 5: (1, 1)
    have hc5_0 : Arena.playBoundedCost exampleCost example2Bounds π' 5 0 = 1 := by
      simp [Arena.playBoundedCost_succ, h0, h1, h2, h3, h4, h5, exampleCost, example2Bounds]
    have hc5_1 : Arena.playBoundedCost exampleCost example2Bounds π' 5 1 = 1 := by
      simp [Arena.playBoundedCost_succ, h0, h1, h2, h3, h4, h5, exampleCost, example2Bounds]
    -- At step 5 (state c), examine π' 6
    have he5 := exampleArena.mem_Plays_edge hπ'_play 5
    rw [h5] at he5
    cases h6 : π' 6 <;> rw [h6] at he5 <;> simp [exampleArena, exampleEdges] at he5
    · -- π' 6 = c: resource 2 drops to 1 + (-2) = -1 < 0!
      have hnn := ((exampleArena.mem_boundedMultiEnergy_iff _ _ _).mp hπ'_en).2 6 1
      rw [Arena.playBoundedCost_succ, hc5_1, h5, h6] at hnn
      simp [exampleCost, example2Bounds] at hnn
    · -- π' 6 = sBoxDiam: resource 1 drops to 1 + (-3) = -2 < 0!
      have hnn := ((exampleArena.mem_boundedMultiEnergy_iff _ _ _).mp hπ'_en).2 6 0
      rw [Arena.playBoundedCost_succ, hc5_0, h5, h6] at hnn
      simp [exampleCost, example2Bounds] at hnn
    · -- π' 6 = sCircBox: stays at sCircBox forever, never visits sBoxDiam!
      have hstay : ∀ n, π' (6 + n) = .sCircBox := by
        intro n
        induction n with
        | zero => exact h6
        | succ n ih =>
          have he := exampleArena.mem_Plays_edge hπ'_play (6 + n)
          rw [ih] at he
          cases hnext : π' (6 + n + 1) <;> rw [hnext] at he <;>
            simp [exampleArena, exampleEdges] at he
      dsimp only [examplePlayerObj, examplePlayerLTL] at hπ'_obj
      rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually] at hπ'_obj
      rcases hπ'_obj with ⟨k, hk⟩
      simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero] at hk
      match k with
      | 0 => rw [h0] at hk; simp [exampleArena] at hk
      | 1 => rw [h1] at hk; simp [exampleArena] at hk
      | 2 => rw [h2] at hk; simp [exampleArena] at hk
      | 3 => rw [h3] at hk; simp [exampleArena] at hk
      | 4 => rw [h4] at hk; simp [exampleArena] at hk
      | 5 => rw [h5] at hk; simp [exampleArena] at hk
      | m + 6 =>
        have hkm : π' (m + 6) = .sCircBox := by simpa [Nat.add_comm] using hstay m
        rw [hkm] at hk; simp [exampleArena] at hk

end Papers.arxiv_2207_09707
