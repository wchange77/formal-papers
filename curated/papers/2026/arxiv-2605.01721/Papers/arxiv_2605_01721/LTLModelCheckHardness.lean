module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01721.ModelCheckPSPACE
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_2605_01721.LTLSimProcess
import CslibFrontier.Computability.Complexity.CookLevin.Clauses
import CslibFrontier.Computability.Complexity.CookLevin.Correctness
import CslibFrontier.Computability.Complexity.CookLevin.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# PSPACE-Hardness of Explicit LTL Model Checking

This module proves that both `LTLModelCheckViolation` and `LTLModelCheckValid` are `PSPACE`-hard
(`Cslib.Complexity.PSPACEHard encMCInstance`), and hence `PSPACE`-complete together with
`ModelCheckPSPACE`.

For any problem `A ∈ PSPACE enc`, a deterministic multi-tape Turing machine `tm` deciding `A` within
a polynomial space bound `W(n) = c * (n + 1)^d` is simulated along an infinite run of the
linear-size cyclic `FinProcess` `simProcess M` (`LTLSimProcess`), while a polynomial-size
`LTLFormula ℕ` checks the initial configuration, one-hot/read/step Cook–Levin tableau clauses
across consecutive rounds (`X^{M + j}`), and eventual acceptance.

## Main results

* `Papers.arxiv_2605_01721.ltlModelCheckViolation_pspaceHard`:
  `PSPACEHard encMCInstance LTLModelCheckViolation`.
* `Papers.arxiv_2605_01721.ltlModelCheckValid_pspaceHard`:
  `PSPACEHard encMCInstance LTLModelCheckValid`.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

/-! ### Part 3: Translating Cook–Levin Clauses to LTL -/

section TableauToLTL

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

private noncomputable def basicFeats (u : List Bool) (W : ℕ) :
    List (Feature k State) :=
  (Feature.groups (k := k) (State := State) u.length W).flatten

private noncomputable def initC (tm : MultiTapeTM k Bool State) (W : ℕ) :
    CNF (CookLevin.Var k State) :=
  CookLevin.initClauses tm W

private noncomputable def rowC (u : List Bool) (W : ℕ) : CNF (CookLevin.Var k State) :=
  CookLevin.oneHotClauses (k := k) (State := State) u 0 W 0 ++
    CookLevin.readClauses (k := k) (State := State) u 0 W 0 ++
    CookLevin.sitClauses (k := k) (State := State) 0 ++
    CookLevin.uniqueClauses (k := k) (State := State) 0

private noncomputable def stepC (tm : MultiTapeTM k Bool State) (u : List Bool) (W : ℕ) :
    CNF (CookLevin.Var k State) :=
  CookLevin.stepClauses tm u 0 W 0

private def accC : CNF (CookLevin.Var k State) :=
  CookLevin.acceptClauses (k := k) (State := State) 0

private noncomputable def nextVars (u : List Bool) (W : ℕ) : List (CookLevin.Var k State) :=
  (basicFeats (k := k) (State := State) u W).map (CookLevin.Var.holds 1)

private noncomputable def pairList (u : List Bool) (W : ℕ) :
    List (CookLevin.Var k State × CookLevin.Var k State) :=
  (basicFeats (k := k) (State := State) u W).map fun φ =>
    (CookLevin.Var.holds 0 φ, CookLevin.Var.holds 1 φ)

private noncomputable def vars0 (tm : MultiTapeTM k Bool State) (u : List Bool) (W : ℕ) :
    List (CookLevin.Var k State) :=
  CNF.distinctVars
    ([(basicFeats (k := k) (State := State) u W).map fun φ => (CookLevin.Var.holds 0 φ, true)] ++
      initC tm W ++
      rowC (k := k) (State := State) u W ++
      accC (k := k) (State := State) ++
      (stepC tm u W).map (List.filter fun l =>
        !(nextVars (k := k) (State := State) u W).contains l.1))

private def litPos (vs : List (CookLevin.Var k State))
    (ps : List (CookLevin.Var k State × CookLevin.Var k State))
    (v : CookLevin.Var k State) : ℕ :=
  if vs.contains v then vs.idxOf v
  else (ps.find? fun p => p.2 == v).elim 0 fun p => vs.length + vs.idxOf p.1

private def litToLTL (pos : ℕ) (b : Bool) : LTLFormula ℕ :=
  if b then iterNext pos (.atom 1) else .neg (iterNext pos (.atom 1))

private def clauseToLTL (vs : List (CookLevin.Var k State))
    (ps : List (CookLevin.Var k State × CookLevin.Var k State))
    (c : Clause (CookLevin.Var k State)) : LTLFormula ℕ :=
  disjLTL (c.map fun l => litToLTL (litPos vs ps l.1) l.2)

private def cnfToLTL (vs : List (CookLevin.Var k State))
    (ps : List (CookLevin.Var k State × CookLevin.Var k State))
    (φ : CNF (CookLevin.Var k State)) : LTLFormula ℕ :=
  conjLTL (φ.map (clauseToLTL vs ps))

private noncomputable def simFormulaPair (tm : MultiTapeTM k Bool State) (u : List Bool) (W : ℕ) :
    LTLFormula ℕ × LTLFormula ℕ :=
  ((LTLFormula.next (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W)
      (initC tm W))).and
    (ltlAlways (ltlImp (.atom 0)
      ((cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W)
          (rowC (k := k) (State := State) u W)).and
        (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W) (stepC tm u W))))),
   ltlEventually ((LTLFormula.atom 0).and
    (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W)
      (accC (k := k) (State := State)))))

private lemma var_holds_zero_mem_vars0_of_basic {tm : MultiTapeTM k Bool State}
    {u : List Bool} {W : ℕ} {φ : Feature k State}
    (hφ : φ ∈ Feature.basic (k := k) (State := State) u.length W) :
    CookLevin.Var.holds 0 φ ∈ vars0 tm u W := by
  rw [vars0, CNF.mem_distinctVars, CNF.mem_vars]
  refine ⟨(basicFeats (k := k) (State := State) u W).map fun ψ =>
      (CookLevin.Var.holds 0 ψ, true), ?_, true, ?_⟩
  · simp
  · simp only [List.mem_map, Prod.mk.injEq, and_true]
    exact ⟨φ, hφ, rfl⟩

private lemma vars0_pos (tm : MultiTapeTM k Bool State) (u : List Bool) (W : ℕ) :
    0 < (vars0 tm u W).length :=
  List.length_pos_of_mem
    (var_holds_zero_mem_vars0_of_basic (Feature.state_mem_basic none))

omit [Fintype State] [DecidableEq State] in
private lemma var_eq_holds_zero_of_mem_initC {tm : MultiTapeTM k Bool State} {W : ℕ}
    {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ initC tm W) (hl : l ∈ c) :
    ∃ φ, l.1 = .holds 0 φ := by
  simp only [initC, CookLevin.initClauses, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap, List.mem_finRange, List.mem_map] at hc
  rcases hc with (rfl | rfl | rfl) | ⟨i, _, hmem⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨_, rfl⟩
  · rcases hmem with rfl | ⟨z, _, rfl⟩ <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨_, rfl⟩

private lemma var_eq_holds_zero_of_mem_rowC {u : List Bool} {W : ℕ}
    {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ rowC (k := k) (State := State) u W) (hl : l ∈ c) :
    ∃ φ, l.1 = .holds 0 φ := by
  simp only [rowC, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · simp only [CookLevin.oneHotClauses, List.mem_flatMap] at hc
    rcases hc with ⟨g, _, hcg⟩
    have hv := CNF.fst_mem_of_mem_exactlyOne hcg hl
    rw [List.mem_map] at hv
    rcases hv with ⟨φ, _, heq⟩
    exact ⟨φ, heq.symm⟩
  · simp only [CookLevin.readClauses, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_map, List.mem_range] at hc
    rcases hc with ⟨i, _, z, _, s, _, rfl⟩ | ⟨j, _, hc⟩
    · rcases Clause.fst_mem_of_mem_imp hl with hmem | heq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 <;> exact ⟨_, ‹_›⟩
      · exact ⟨_, heq⟩
    · simp only [CookLevin.inputClauses, Nat.add_zero] at hc
      split_ifs at hc with h1 h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        rcases Clause.fst_mem_of_mem_imp hl with hmem | heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact ⟨_, hmem⟩
        · exact ⟨_, heq⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        rcases Clause.fst_mem_of_mem_imp hl with hmem | heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact ⟨_, hmem⟩
        · exact ⟨_, heq⟩
      · omega
  · simp only [CookLevin.sitClauses, List.mem_map] at hc
    rcases hc with ⟨y, _, rfl⟩
    rcases Clause.fst_mem_of_mem_imp hl with hmem | heq
    · simp only [List.mem_cons, List.mem_map, List.mem_finRange] at hmem
      rcases hmem with h1 | h2 | ⟨i, _, h3⟩
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
      · exact ⟨_, h3.symm⟩
    · exact ⟨_, heq⟩
  · simp only [CookLevin.uniqueClauses, List.mem_append, List.mem_flatMap,
      List.mem_finRange] at hc
    rcases hc with (⟨i, _, hcg⟩ | hcg) | ⟨y, _, hmem⟩
    · have hv := CNF.fst_mem_of_mem_atMostOne hcg hl
      rw [List.mem_map] at hv
      rcases hv with ⟨s, _, heq⟩
      exact ⟨_, heq.symm⟩
    · have hv := CNF.fst_mem_of_mem_atMostOne hcg hl
      rw [List.mem_map] at hv
      rcases hv with ⟨s, _, heq⟩
      exact ⟨_, heq.symm⟩
    · simp only [List.mem_cons, List.mem_map, List.mem_finRange] at hmem
      rcases hmem with rfl | rfl | ⟨i, _, rfl⟩ <;>
        · rcases Clause.fst_mem_of_mem_imp hl with hmem' | heq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'; exact ⟨_, hmem'⟩
          · exact ⟨_, heq⟩

omit [Fintype State] [DecidableEq State] in
private lemma var_eq_holds_zero_of_mem_accC
    {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ accC (k := k) (State := State)) (hl : l ∈ c) :
    ∃ φ, l.1 = .holds 0 φ := by
  simp only [accC, CookLevin.acceptClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨_, rfl⟩

private lemma mem_stepC_cases {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ stepC tm u W) (hl : l ∈ c) :
    (∃ φ, l.1 = .holds 0 φ) ∨
      ∃ φ ∈ Feature.basic (k := k) (State := State) u.length W,
        l.1 = .holds 1 φ := by
  simp only [stepC, CookLevin.stepClauses, Nat.add_zero, List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨φ, hφ, t, _, rfl⟩
  rcases Clause.fst_mem_of_mem_impLits hl with ⟨p, hp, heq⟩ | heq
  · simp only [List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩
    left; exact ⟨q.1, heq⟩
  · right; exact ⟨φ, hφ, heq⟩

private lemma vars0_all_holds_zero {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {v : CookLevin.Var k State} (hv : v ∈ vars0 tm u W) :
    ∃ φ, v = .holds 0 φ := by
  rw [vars0, CNF.mem_distinctVars, CNF.mem_vars] at hv
  rcases hv with ⟨c, hc, b, hl⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
  rcases hc with (((rfl | hc) | hc) | hc) | ⟨c', hc', rfl⟩
  · simp only [List.mem_map, Prod.mk.injEq] at hl
    rcases hl with ⟨φ, _, h1, _⟩
    exact ⟨φ, h1.symm⟩
  · exact var_eq_holds_zero_of_mem_initC hc hl
  · exact var_eq_holds_zero_of_mem_rowC hc hl
  · exact var_eq_holds_zero_of_mem_accC hc hl
  · simp only [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff] at hl
    rcases mem_stepC_cases hc' hl.1 with h0 | ⟨φ, hφ, heq⟩
    · exact h0
    · exfalso
      apply hl.2
      rw [List.contains_iff_mem, nextVars, List.mem_map]
      exact ⟨φ, hφ, heq.symm⟩

private lemma holds_zero_mem_vars0_of_mem_initC {tm : MultiTapeTM k Bool State} {u : List Bool}
    {W : ℕ} {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ initC tm W) (hl : l ∈ c) :
    l.1 ∈ vars0 tm u W := by
  rw [vars0, CNF.mem_distinctVars, CNF.mem_vars]
  exact ⟨c, by simp [hc], l.2, by simpa using hl⟩

private lemma holds_zero_mem_vars0_of_mem_rowC {tm : MultiTapeTM k Bool State} {u : List Bool}
    {W : ℕ} {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ rowC (k := k) (State := State) u W) (hl : l ∈ c) :
    l.1 ∈ vars0 tm u W := by
  rw [vars0, CNF.mem_distinctVars, CNF.mem_vars]
  exact ⟨c, by simp [hc], l.2, by simpa using hl⟩

private lemma holds_zero_mem_vars0_of_mem_accC {tm : MultiTapeTM k Bool State} {u : List Bool}
    {W : ℕ} {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ accC (k := k) (State := State)) (hl : l ∈ c) :
    l.1 ∈ vars0 tm u W := by
  rw [vars0, CNF.mem_distinctVars, CNF.mem_vars]
  exact ⟨c, by simp [hc], l.2, by simpa using hl⟩

private lemma holds_zero_mem_vars0_of_mem_stepC {tm : MultiTapeTM k Bool State} {u : List Bool}
    {W : ℕ} {c : Clause (CookLevin.Var k State)} {l : Std.Sat.Literal (CookLevin.Var k State)}
    (hc : c ∈ stepC tm u W) (hl : l ∈ c) {φ : Feature k State}
    (hl1 : l.1 = .holds 0 φ) :
    l.1 ∈ vars0 tm u W := by
  rw [vars0, CNF.mem_distinctVars, CNF.mem_vars]
  refine ⟨c.filter (fun m => !(nextVars (k := k) (State := State) u W).contains m.1),
    ?_, l.2, ?_⟩
  · simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨c, hc, rfl⟩
  · simp only [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨by simpa using hl, fun hcon => ?_⟩
    rw [List.contains_iff_mem, nextVars, List.mem_map] at hcon
    rcases hcon with ⟨ψ, _, hψ⟩
    rw [hl1] at hψ
    cases hψ

private lemma litPos_of_mem_vars0 {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {v : CookLevin.Var k State} (hv : v ∈ vars0 tm u W) :
    litPos (vars0 tm u W) (pairList (k := k) (State := State) u W) v = (vars0 tm u W).idxOf v := by
  simp [litPos, hv]

private lemma litPos_holds_one {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {φ : Feature k State}
    (hφ : φ ∈ Feature.basic (k := k) (State := State) u.length W) :
    litPos (vars0 tm u W) (pairList (k := k) (State := State) u W) (.holds 1 φ) =
      (vars0 tm u W).length + (vars0 tm u W).idxOf (.holds 0 φ) := by
  have hnot : CookLevin.Var.holds 1 φ ∉ vars0 tm u W := by
    intro hmem
    obtain ⟨ψ, hψ⟩ := vars0_all_holds_zero hmem
    cases hψ
  simp only [litPos, List.contains_iff_mem, hnot, ↓reduceIte]
  have hmemP : (CookLevin.Var.holds 0 φ, CookLevin.Var.holds 1 φ) ∈
      pairList (k := k) (State := State) u W := by
    rw [pairList, List.mem_map]
    exact ⟨φ, hφ, rfl⟩
  have hfind : ∃ p, (pairList (k := k) (State := State) u W).find?
      (fun p => p.2 == CookLevin.Var.holds 1 φ) = some p := by
    by_contra hnone
    have hnone' : (pairList (k := k) (State := State) u W).find?
        (fun p => p.2 == CookLevin.Var.holds 1 φ) = none := by
      cases h : (pairList (k := k) (State := State) u W).find?
          (fun p => p.2 == CookLevin.Var.holds 1 φ) with
      | none => rfl
      | some p => exact False.elim (hnone ⟨p, h⟩)
    rw [List.find?_eq_none] at hnone'
    exact absurd (beq_self_eq_true _) (hnone' _ hmemP)
  rcases hfind with ⟨p, hp⟩
  rw [hp]
  have h1 : p ∈ pairList (k := k) (State := State) u W := List.mem_of_find?_eq_some hp
  have h2 : (p.2 == CookLevin.Var.holds 1 φ) = true :=
    @List.find?_some (CookLevin.Var k State × CookLevin.Var k State)
      (fun p => p.2 == CookLevin.Var.holds 1 φ) _ _ hp
  rw [pairList, List.mem_map] at h1
  rcases h1 with ⟨ψ, _, rfl⟩
  simp only [beq_iff_eq, CookLevin.Var.holds.injEq, true_and] at h2
  subst h2
  rfl

private noncomputable def roundAssign {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (bits : ℕ → Bool) (t : ℕ) : CookLevin.Var k State → Bool
  | .holds 0 φ =>
    if .holds 0 φ ∈ vars0 tm u W then
      bits (t * (vars0 tm u W).length + (vars0 tm u W).idxOf (.holds 0 φ))
    else false
  | .holds 1 φ =>
    if φ ∈ Feature.basic (k := k) (State := State) u.length W then
      bits ((t + 1) * (vars0 tm u W).length + (vars0 tm u W).idxOf (.holds 0 φ))
    else false
  | _ => false

private lemma roundAssign_holds_one {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (bits : ℕ → Bool) (t : ℕ) {φ : Feature k State}
    (hφ : φ ∈ Feature.basic (k := k) (State := State) u.length W) :
    roundAssign (tm := tm) (u := u) (W := W) bits t (.holds 1 φ) =
      roundAssign (tm := tm) (u := u) (W := W) bits (t + 1) (.holds 0 φ) := by
  simp [roundAssign, hφ, var_holds_zero_mem_vars0_of_basic hφ]

private def traceBit (M : ℕ) (ss : ωSequence (Fin (simProcess M).labels.length)) (j : ℕ) :
    Bool :=
  (simProcess M).labels[ss (j + 1)].contains 1

private lemma traceBit_eq_true_iff {M : ℕ} (hM : 0 < M)
    (ss : ωSequence (Fin (simProcess M).labels.length)) (j : ℕ) :
    traceBit M ss j = true ↔
      1 ∈ ((simProcess M).toProcess (simProcess_wellFormed hM)).labelTrace ss (j + 1) := by
  rw [Process.labelTrace_apply, FinProcess.toProcess_label, Set.mem_ofPred_eq,
    traceBit, List.contains_iff_mem]

private lemma sat_litToLTL_iff {M : ℕ} (hM : 0 < M)
    {ss : ωSequence (Fin (simProcess M).labels.length)} {αs : ωSequence (Option ℕ)}
    (_hrun : ((simProcess M).toProcess (simProcess_wellFormed hM)).Run ss αs)
    (t pos : ℕ) (b : Bool) :
    LTLFormula.Sat
        (((simProcess M).toProcess (simProcess_wellFormed hM)).labelTrace ss)
        (1 + t * M) (litToLTL pos b) ↔
      traceBit M ss (t * M + pos) = b := by
  have hidx : 1 + t * M + pos = t * M + pos + 1 := by omega
  have htb' : traceBit M ss (t * M + pos) = true ↔
      1 ∈ ((simProcess M).toProcess (simProcess_wellFormed hM)).label
        (ss (t * M + pos + 1)) := by
    simpa [Process.labelTrace_apply] using traceBit_eq_true_iff hM ss (t * M + pos)
  cases b
  · rw [litToLTL]
    simp only [Bool.false_eq_true, ↓reduceIte, LTLFormula.sat_neg_iff, sat_iterNext_iff,
      LTLFormula.sat_atom_iff, hidx, Process.labelTrace_apply, ← htb']
    simp
  · rw [litToLTL]
    simp only [↓reduceIte, sat_iterNext_iff, LTLFormula.sat_atom_iff,
      hidx, Process.labelTrace_apply, ← htb']

private lemma sat_cnfToLTL_holds_zero_iff {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {ss : ωSequence (Fin (simProcess (vars0 tm u W).length).labels.length)}
    {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess (vars0 tm u W).length).toProcess
      (simProcess_wellFormed (vars0_pos tm u W))).Run ss αs) (t : ℕ)
    (cnf : CNF (CookLevin.Var k State))
    (h0 : ∀ c ∈ cnf, ∀ l ∈ c, ∃ φ, l.1 = .holds 0 φ)
    (hmem0 : ∀ c ∈ cnf, ∀ l ∈ c, l.1 ∈ vars0 tm u W) :
    LTLFormula.Sat
        (((simProcess (vars0 tm u W).length).toProcess
          (simProcess_wellFormed (vars0_pos tm u W))).labelTrace ss)
        (1 + t * (vars0 tm u W).length)
        (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W) cnf) ↔
      cnf.eval (roundAssign (tm := tm) (u := u) (W := W)
        (traceBit (vars0 tm u W).length ss) t) = true := by
  simp only [cnfToLTL, sat_conjLTL_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    rw [Clause.eval_eq_true_iff]
    obtain ⟨f, hf, hsat⟩ := (sat_disjLTL_iff _ _ _).mp (h c hc)
    rw [List.mem_map] at hf
    rcases hf with ⟨l, hl, rfl⟩
    refine ⟨l, hl, ?_⟩
    obtain ⟨φ, hφ⟩ := h0 c hc l hl
    have hmem := hmem0 c hc l hl
    rw [sat_litToLTL_iff (vars0_pos tm u W) hrun, litPos_of_mem_vars0 hmem] at hsat
    rw [hφ] at hsat hmem ⊢
    simp only [roundAssign, hmem, ↓reduceIte]
    exact hsat
  · intro h c hc
    obtain ⟨l, hl, heval⟩ := (Clause.eval_eq_true_iff _ _).mp (h c hc)
    rw [clauseToLTL, sat_disjLTL_iff]
    refine ⟨litToLTL (litPos (vars0 tm u W) (pairList (k := k) (State := State) u W) l.1) l.2,
      List.mem_map_of_mem hl, ?_⟩
    obtain ⟨φ, hφ⟩ := h0 c hc l hl
    have hmem := hmem0 c hc l hl
    rw [sat_litToLTL_iff (vars0_pos tm u W) hrun, litPos_of_mem_vars0 hmem]
    rw [hφ] at heval hmem ⊢
    simp only [roundAssign, hmem, ↓reduceIte] at heval
    exact heval

private lemma sat_cnfToLTL_init_iff {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {ss : ωSequence (Fin (simProcess (vars0 tm u W).length).labels.length)}
    {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess (vars0 tm u W).length).toProcess
      (simProcess_wellFormed (vars0_pos tm u W))).Run ss αs) (t : ℕ) :
    LTLFormula.Sat
        (((simProcess (vars0 tm u W).length).toProcess
          (simProcess_wellFormed (vars0_pos tm u W))).labelTrace ss)
        (1 + t * (vars0 tm u W).length)
        (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W) (initC tm W)) ↔
      (initC tm W).eval (roundAssign (tm := tm) (u := u) (W := W)
        (traceBit (vars0 tm u W).length ss) t) = true :=
  sat_cnfToLTL_holds_zero_iff hrun t (initC tm W)
    (fun _ hc _ hl => var_eq_holds_zero_of_mem_initC hc hl)
    (fun _ hc _ hl => holds_zero_mem_vars0_of_mem_initC hc hl)

private lemma sat_cnfToLTL_row_iff {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {ss : ωSequence (Fin (simProcess (vars0 tm u W).length).labels.length)}
    {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess (vars0 tm u W).length).toProcess
      (simProcess_wellFormed (vars0_pos tm u W))).Run ss αs) (t : ℕ) :
    LTLFormula.Sat
        (((simProcess (vars0 tm u W).length).toProcess
          (simProcess_wellFormed (vars0_pos tm u W))).labelTrace ss)
        (1 + t * (vars0 tm u W).length)
        (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W)
          (rowC (k := k) (State := State) u W)) ↔
      (rowC (k := k) (State := State) u W).eval
        (roundAssign (tm := tm) (u := u) (W := W)
          (traceBit (vars0 tm u W).length ss) t) = true :=
  sat_cnfToLTL_holds_zero_iff hrun t (rowC (k := k) (State := State) u W)
    (fun _ hc _ hl => var_eq_holds_zero_of_mem_rowC hc hl)
    (fun _ hc _ hl => holds_zero_mem_vars0_of_mem_rowC hc hl)

private lemma sat_cnfToLTL_acc_iff {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {ss : ωSequence (Fin (simProcess (vars0 tm u W).length).labels.length)}
    {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess (vars0 tm u W).length).toProcess
      (simProcess_wellFormed (vars0_pos tm u W))).Run ss αs) (t : ℕ) :
    LTLFormula.Sat
        (((simProcess (vars0 tm u W).length).toProcess
          (simProcess_wellFormed (vars0_pos tm u W))).labelTrace ss)
        (1 + t * (vars0 tm u W).length)
        (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W)
          (accC (k := k) (State := State))) ↔
      (accC (k := k) (State := State)).eval
        (roundAssign (tm := tm) (u := u) (W := W)
          (traceBit (vars0 tm u W).length ss) t) = true :=
  sat_cnfToLTL_holds_zero_iff hrun t (accC (k := k) (State := State))
    (fun _ hc _ hl => var_eq_holds_zero_of_mem_accC hc hl)
    (fun _ hc _ hl => holds_zero_mem_vars0_of_mem_accC hc hl)

private lemma sat_cnfToLTL_step_iff {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    {ss : ωSequence (Fin (simProcess (vars0 tm u W).length).labels.length)}
    {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess (vars0 tm u W).length).toProcess
      (simProcess_wellFormed (vars0_pos tm u W))).Run ss αs) (t : ℕ) :
    LTLFormula.Sat
        (((simProcess (vars0 tm u W).length).toProcess
          (simProcess_wellFormed (vars0_pos tm u W))).labelTrace ss)
        (1 + t * (vars0 tm u W).length)
        (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W) (stepC tm u W)) ↔
      (stepC tm u W).eval
        (roundAssign (tm := tm) (u := u) (W := W)
          (traceBit (vars0 tm u W).length ss) t) = true := by
  let M := (vars0 tm u W).length
  simp only [cnfToLTL, sat_conjLTL_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    rw [Clause.eval_eq_true_iff]
    obtain ⟨f, hf, hsat⟩ := (sat_disjLTL_iff _ _ _).mp (h c hc)
    rw [List.mem_map] at hf
    rcases hf with ⟨l, hl, rfl⟩
    refine ⟨l, hl, ?_⟩
    rw [sat_litToLTL_iff (vars0_pos tm u W) hrun] at hsat
    rcases mem_stepC_cases hc hl with ⟨φ, hφ⟩ | ⟨φ, hφ, heq⟩
    · have hmem := holds_zero_mem_vars0_of_mem_stepC (tm := tm) (u := u) (W := W) hc hl hφ
      rw [litPos_of_mem_vars0 hmem] at hsat
      rw [hφ] at hsat hmem ⊢
      simp only [roundAssign, hmem, ↓reduceIte]
      exact hsat
    · rw [heq, litPos_holds_one hφ] at hsat
      rw [heq]
      simp only [roundAssign, hφ, ↓reduceIte]
      rw [← hsat]
      congr 1
      ring
  · intro h c hc
    obtain ⟨l, hl, heval⟩ := (Clause.eval_eq_true_iff _ _).mp (h c hc)
    rw [clauseToLTL, sat_disjLTL_iff]
    refine ⟨litToLTL (litPos (vars0 tm u W) (pairList (k := k) (State := State) u W) l.1) l.2,
      List.mem_map_of_mem hl, ?_⟩
    rw [sat_litToLTL_iff (vars0_pos tm u W) hrun]
    rcases mem_stepC_cases hc hl with ⟨φ, hφ⟩ | ⟨φ, hφ, heq⟩
    · have hmem := holds_zero_mem_vars0_of_mem_stepC (tm := tm) (u := u) (W := W) hc hl hφ
      rw [litPos_of_mem_vars0 hmem]
      rw [hφ] at heval hmem ⊢
      simp only [roundAssign, hmem, ↓reduceIte] at heval
      exact heval
    · rw [heq, litPos_holds_one hφ]
      rw [heq] at heval
      simp only [roundAssign, hφ, ↓reduceIte] at heval
      rw [← heval]
      congr 1
      ring

end TableauToLTL

/-! ### Part 4: Soundness, Completeness, and PSPACE-Hardness -/

section SoundnessCompleteness

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

private lemma agrees_of_validComp {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (hb : ∀ t i, |(tm.runFrom (tm.initCfg u) t).workTapePos i| ≤ W)
    {ss : ωSequence (Fin (simProcess (vars0 tm u W).length).labels.length)}
    {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess (vars0 tm u W).length).toProcess
      (simProcess_wellFormed (vars0_pos tm u W))).Run ss αs)
    (hvalid : LTLFormula.Sat
      (((simProcess (vars0 tm u W).length).toProcess
        (simProcess_wellFormed (vars0_pos tm u W))).labelTrace ss)
      0 (simFormulaPair tm u W).1) :
    ∀ t : ℕ, CookLevin.Agrees
      (roundAssign (tm := tm) (u := u) (W := W)
        (traceBit (vars0 tm u W).length ss) t)
      u.length W 0 (tm.runFrom (tm.initCfg u) t) := by
  let M := (vars0 tm u W).length
  let P := (simProcess M).toProcess (simProcess_wellFormed (vars0_pos tm u W))
  let bits : ℕ → Bool := traceBit M ss
  have hvalid' : LTLFormula.Sat (P.labelTrace ss) 1
      (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W) (initC tm W)) ∧
      ∀ n ≥ 0, (0 ∈ P.labelTrace ss n →
        LTLFormula.Sat (P.labelTrace ss) n
          (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W)
            (rowC (k := k) (State := State) u W)) ∧
        LTLFormula.Sat (P.labelTrace ss) n
          (cnfToLTL (vars0 tm u W) (pairList (k := k) (State := State) u W) (stepC tm u W))) := by
    simpa [simFormulaPair, LTLFormula.sat_and_iff, LTLFormula.sat_next_iff,
      sat_ltlAlways_iff, sat_ltlImp_iff] using hvalid
  have hinit : (initC tm W).eval (roundAssign (tm := tm) (u := u) (W := W) bits 0) = true := by
    rw [← sat_cnfToLTL_init_iff hrun 0]
    simpa using hvalid'.1
  have hround : ∀ t : ℕ,
      (rowC (k := k) (State := State) u W).eval
        (roundAssign (tm := tm) (u := u) (W := W) bits t) = true ∧
      (stepC tm u W).eval (roundAssign (tm := tm) (u := u) (W := W) bits t) = true := by
    intro t
    have h0 : 0 ∈ P.labelTrace ss (1 + t * M) :=
      (simProcess_atom0_iff (vars0_pos tm u W) hrun (1 + t * M)).mpr ⟨t, rfl⟩
    obtain ⟨hr, hs⟩ := hvalid'.2 (1 + t * M) (Nat.zero_le _) h0
    exact ⟨(sat_cnfToLTL_row_iff hrun t).mp hr, (sat_cnfToLTL_step_iff hrun t).mp hs⟩
  intro t
  induction t with
  | zero =>
    obtain ⟨i₁, i₂, i₃, i₄⟩ := (CookLevin.eval_initClauses (tm := tm) (T := W)).mp hinit
    have hone : (CookLevin.oneHotClauses (k := k) (State := State) u 0 W 0).eval
        (roundAssign (tm := tm) (u := u) (W := W) bits 0) = true := by
      have hr := (hround 0).1
      simp only [rowC, CNF.eval_append, Bool.and_eq_true] at hr
      exact hr.1.1.1
    refine CookLevin.Agrees.of_oneHot (L := 0) (by simp) hone (hb 0) fun φ hφ hφs => ?_
    rcases Turing.MultiTapeTM.Feature.mem_basic.mp hφ with
      ⟨q, rfl⟩ | ⟨j, -, rfl⟩ | ⟨i, z, hz, rfl⟩ | ⟨i, z, s, hz, rfl⟩ | ⟨o, rfl⟩ <;>
      simp only [Turing.MultiTapeTM.Feature.Holds, runFrom, Function.iterate_zero_apply,
        initCfg_eq_wordsCfg, wordsCfg, tapeOfList_nil] at hφs <;> subst hφs
    exacts [i₁, i₂, (i₄ i).1, (i₄ i).2 z hz, i₃]
  | succ t ih =>
    have hr := (hround t).1
    simp only [rowC, CNF.eval_append, Bool.and_eq_true] at hr
    have hread : (CookLevin.readClauses (k := k) (State := State) u 0 W 0).eval
        (roundAssign (tm := tm) (u := u) (W := W) bits t) = true := hr.1.1.2
    have hsit : (CookLevin.sitClauses (k := k) (State := State) 0).eval
        (roundAssign (tm := tm) (u := u) (W := W) bits t) = true := hr.1.2
    have hstep : (CookLevin.stepClauses tm u 0 W 0).eval
        (roundAssign (tm := tm) (u := u) (W := W) bits t) = true := (hround t).2
    have hr1 := (hround (t + 1)).1
    simp only [rowC, CNF.eval_append, Bool.and_eq_true] at hr1
    have hone1 : (CookLevin.oneHotClauses (k := k) (State := State) u 0 W 0).eval
        (roundAssign (tm := tm) (u := u) (W := W) bits (t + 1)) = true := hr1.1.1.1
    let σt := roundAssign (tm := tm) (u := u) (W := W) bits t
    have hread_empty : ∀ j < u.length + 0 + 2,
        σt (.holds 0 (.inPos j)) = true →
          σt (.holds 0 (.inRead (Turing.inputAt (u ++ []) j))) = true := by
      simp only [List.append_nil]
      have hrc := hread
      simp only [CookLevin.readClauses, CNF.eval_append, Bool.and_eq_true,
        CNF.eval_flatMap_eq_true_iff, List.mem_range] at hrc
      intro j hj hinp
      have hic := hrc.2 j hj
      simp only [CookLevin.inputClauses, Nat.add_zero] at hic
      split_ifs at hic with h1 h2
      · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
          List.mem_singleton, forall_eq] at hic
        have hin : Turing.inputAt u j = none := by
          rcases h1 with rfl | hgt
          · simp [Turing.inputAt]
          · rw [Turing.inputAt]
            split_ifs with h0
            · rfl
            · exact List.getElem?_eq_none (by omega)
        simpa [hin] using hic hinp
      · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
          List.mem_singleton, forall_eq] at hic
        have hne0 : j ≠ 0 := fun h0 => h1 (Or.inl h0)
        have hinat : Turing.inputAt u j = u[j - 1]? := by
          simp [Turing.inputAt, hne0]
        simpa [hinat] using hic hinp
      · omega
    have hsit_ok : ∀ {y : Turing.MultiTapeTM.Situation k State},
        (Feature.sit y).Holds (tm.runFrom (tm.initCfg u) t) →
          σt (.holds 0 (.sit y)) = true := by
      intro y hy
      rw [Feature.holds_sit_iff] at hy
      have hst : σt (.holds 0 (.state (some y.1))) = true :=
        (ih (.state (some y.1)) (Feature.state_mem_basic (some y.1))).mpr hy.1
      have hinr : σt (.holds 0 (.inRead y.2.1)) = true := by
        obtain ⟨j, hj, hpos, hinat⟩ :=
          (Feature.holds_inRead_iff y.2.1).mp hy.2.1
        rw [Finset.mem_range] at hj
        have hp' : σt (.holds 0 (.inPos j)) = true :=
          (ih (.inPos j) (Feature.inPos_mem_basic hj)).mpr hpos
        simpa [hinat] using hread_empty j (by omega) hp'
      have hrd : ∀ i : Fin k, σt (.holds 0 (.read i (y.2.2 i))) = true := by
        intro i
        obtain ⟨z, hz, hhd, hcl⟩ :=
          (Feature.holds_read_iff (hb t i) (y.2.2 i)).mp (hy.2.2 i)
        rw [Turing.mem_window_iff_abs_le] at hz
        have hhd' : σt (.holds 0 (.head i z)) = true :=
          (ih (.head i z) (Feature.head_mem_basic i hz)).mpr hhd
        have hcl' : σt (.holds 0 (.cell i z (y.2.2 i))) = true :=
          (ih (.cell i z (y.2.2 i))
            (Feature.cell_mem_basic i hz (y.2.2 i))).mpr hcl
        have hrc := hread
        simp only [CookLevin.readClauses, CNF.eval_append, Bool.and_eq_true,
          CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
          Turing.mem_windowList, Feature.mem_symbols] at hrc
        have hr1 := hrc.1 i trivial z hz (y.2.2 i) trivial
        simp only [Clause.eval_imp] at hr1
        exact hr1 fun _ hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> assumption
      have hsit' := hsit
      simp only [CookLevin.sitClauses, CNF.eval_map_eq_true_iff, Clause.eval_imp] at hsit'
      exact hsit' y (Feature.mem_situations y) (fun l hl => by
        simp only [List.mem_cons, List.mem_map, List.mem_finRange] at hl
        rcases hl with rfl | rfl | ⟨i, _, rfl⟩
        exacts [hst, hinr, hrd i])
    rw [runFrom_succ]
    refine CookLevin.Agrees.of_oneHot (L := 0) (by simp) hone1
      (by simpa [← runFrom_succ] using hb (t + 1)) fun φ hφ hφs => ?_
    obtain ⟨c, hc, hct⟩ :=
      (Feature.holds_step_iff_exists_stepTerms tm
        (show u.length = u.length + 0 by simp) (hb t) hφ).mp hφs
    have hsc := (CookLevin.eval_stepClauses (tm := tm) (u := u) (L := 0) (T := W) 0).mp hstep
      φ (by simpa using hφ) c (by simpa using hc)
    have hprem : ∀ l ∈ c, σt (.holds 0 l.1) = l.2 := by
      intro l hl
      rcases Feature.mem_basic_of_mem_stepTerms tm
          (by simpa using hφ) (by simpa using hc) hl with hlb | ⟨y, rfl⟩
      · exact Bool.eq_iff_iff.mpr ((ih _ (by simpa using hlb)).trans (hct l hl))
      · exact hsit_ok ((hct _ hl).2 rfl)
    have hnext := hsc hprem
    rwa [← roundAssign_holds_one bits t (by simpa using hφ)]

private noncomputable def trueRunBits {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (j : ℕ) : Bool :=
  let M := (vars0 tm u W).length
  let t := j / M
  let i := j % M
  if h : i < M then
    match (vars0 tm u W)[i]'h with
    | .holds 0 φ => decide (φ.Holds (tm.runFrom (tm.initCfg u) t))
    | _ => false
  else false

private lemma roundAssign_trueRunBits {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (t : ℕ) :
    (∀ v ∈ vars0 tm u W,
      ∃ φ, v = .holds 0 φ ∧
        roundAssign (tm := tm) (u := u) (W := W)
          (trueRunBits (tm := tm) (u := u) (W := W)) t v =
          decide (φ.Holds (tm.runFrom (tm.initCfg u) t))) ∧
    (∀ φ ∈ Feature.basic (k := k) (State := State) u.length W,
      roundAssign (tm := tm) (u := u) (W := W)
          (trueRunBits (tm := tm) (u := u) (W := W)) t (.holds 1 φ) =
        decide (φ.Holds (tm.runFrom (tm.initCfg u) (t + 1)))) := by
  have hM : 0 < (vars0 tm u W).length := vars0_pos tm u W
  have h0 : ∀ s φ, .holds 0 φ ∈ vars0 tm u W →
      roundAssign (tm := tm) (u := u) (W := W)
          (trueRunBits (tm := tm) (u := u) (W := W)) s (.holds 0 φ) =
        decide (φ.Holds (tm.runFrom (tm.initCfg u) s)) := by
    intro s φ hmem
    simp only [roundAssign, hmem, ↓reduceIte, trueRunBits]
    have hidx : (vars0 tm u W).idxOf (.holds 0 φ) < (vars0 tm u W).length :=
      List.idxOf_lt_length_of_mem hmem
    have hdiv : (s * (vars0 tm u W).length + (vars0 tm u W).idxOf (.holds 0 φ)) /
        (vars0 tm u W).length = s := by
      rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hidx, Nat.add_zero]
    have hmod : (s * (vars0 tm u W).length + (vars0 tm u W).idxOf (.holds 0 φ)) %
        (vars0 tm u W).length = (vars0 tm u W).idxOf (.holds 0 φ) := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hidx]
    simp only [hdiv, hmod, hidx, ↓reduceDIte]
    have hget : (vars0 tm u W)[(vars0 tm u W).idxOf (.holds 0 φ)]'hidx = .holds 0 φ :=
      List.getElem_idxOf hidx
    rw [hget]
    rfl
  constructor
  · intro v hv
    obtain ⟨φ, rfl⟩ := vars0_all_holds_zero hv
    exact ⟨φ, rfl, h0 t φ hv⟩
  · intro φ hφ
    rw [roundAssign_holds_one _ t hφ]
    exact h0 (t + 1) φ (var_holds_zero_mem_vars0_of_basic hφ)

private lemma mem_vars0_inRead {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (s : Option Bool) : CookLevin.Var.holds 0 (.inRead s) ∈ vars0 tm u W := by
  have hs_ne : ∃ s' ∈ Feature.symbols, s' ≠ s := by
    rcases s with _ | (_ | _)
    · exact ⟨some false, by simp [Feature.symbols], by decide⟩
    · exact ⟨none, by simp [Feature.symbols], by decide⟩
    · exact ⟨none, by simp [Feature.symbols], by decide⟩
  rcases hs_ne with ⟨s', _, hne⟩
  have hne' : CookLevin.Var.holds (k := k) (State := State) 0 (.inRead s') ≠
      CookLevin.Var.holds 0 (.inRead s) := fun h =>
    hne (Feature.inRead.inj (CookLevin.Var.holds.inj h).2)
  have hc_am : [(CookLevin.Var.holds (k := k) (State := State) 0 (.inRead s), false),
      (.holds 0 (.inRead s'), false)] ∈
      CNF.atMostOne (Feature.symbols.map fun x => CookLevin.Var.holds 0 (.inRead x)) := by
    simp only [CNF.atMostOne, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨.holds 0 (.inRead s), ⟨s, Feature.mem_symbols s, rfl⟩,
      .holds 0 (.inRead s'), ⟨⟨s', Feature.mem_symbols s', rfl⟩, hne'⟩, rfl⟩
  have hc_u : [(CookLevin.Var.holds (k := k) (State := State) 0 (.inRead s), false),
      (.holds 0 (.inRead s'), false)] ∈ CookLevin.uniqueClauses (k := k) (State := State) 0 := by
    simp [CookLevin.uniqueClauses, hc_am]
  have hc_row : [(CookLevin.Var.holds (k := k) (State := State) 0 (.inRead s), false),
      (.holds 0 (.inRead s'), false)] ∈ rowC (k := k) (State := State) u W := by
    simp [rowC, hc_u]
  exact holds_zero_mem_vars0_of_mem_rowC
    (l := (CookLevin.Var.holds 0 (.inRead s), false)) hc_row (by simp)

private lemma mem_vars0_read {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (i : Fin k) (s : Option Bool) :
    CookLevin.Var.holds 0 (.read i s) ∈ vars0 tm u W := by
  have hc : Clause.imp [CookLevin.Var.holds 0 (.head i 0),
      CookLevin.Var.holds 0 (.cell i 0 s)] (.holds 0 (.read i s)) ∈
      CookLevin.readClauses (k := k) (State := State) u 0 W 0 := by
    simp only [CookLevin.readClauses, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_map, Turing.mem_windowList, Feature.mem_symbols]
    left
    exact ⟨i, trivial, 0, by simp, s, trivial, rfl⟩
  have hc_row : Clause.imp [CookLevin.Var.holds 0 (.head i 0),
      CookLevin.Var.holds 0 (.cell i 0 s)] (.holds 0 (.read i s)) ∈
      rowC (k := k) (State := State) u W := by
    simp [rowC, hc]
  exact holds_zero_mem_vars0_of_mem_rowC
    (l := (CookLevin.Var.holds 0 (.read i s), true)) hc_row (by simp [Clause.imp, Clause.impLits])

private lemma mem_vars0_sit {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (y : Turing.MultiTapeTM.Situation k State) :
    CookLevin.Var.holds 0 (.sit y) ∈ vars0 tm u W := by
  have hc : Clause.imp (.holds 0 (.state (some y.1)) :: .holds 0 (.inRead y.2.1) ::
      (List.finRange k).map fun i => .holds 0 (.read i (y.2.2 i))) (.holds 0 (.sit y)) ∈
      CookLevin.sitClauses (k := k) (State := State) 0 := by
    simp [CookLevin.sitClauses, Feature.mem_situations]
  have hc_row : Clause.imp (.holds 0 (.state (some y.1)) :: .holds 0 (.inRead y.2.1) ::
      (List.finRange k).map fun i => .holds 0 (.read i (y.2.2 i))) (.holds 0 (.sit y)) ∈
      rowC (k := k) (State := State) u W := by
    simp [rowC, hc]
  exact holds_zero_mem_vars0_of_mem_rowC
    (l := (CookLevin.Var.holds 0 (.sit y), true)) hc_row (by simp [Clause.imp, Clause.impLits])

private lemma trueRun_validComp {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (hb : ∀ t i, |(tm.runFrom (tm.initCfg u) t).workTapePos i| ≤ W) :
    let M := (vars0 tm u W).length
    let ss := mkSimRun (vars0_pos tm u W) (trueRunBits (tm := tm) (u := u) (W := W))
    LTLFormula.Sat
      (((simProcess M).toProcess (simProcess_wellFormed (vars0_pos tm u W))).labelTrace ss)
      0 (simFormulaPair tm u W).1 := by
  intro M ss
  have hrun := mkSimRun_valid (vars0_pos tm u W) (trueRunBits (tm := tm) (u := u) (W := W))
  have hbits : traceBit M ss = trueRunBits (tm := tm) (u := u) (W := W) := by
    ext j
    rw [Bool.eq_iff_iff]
    exact (traceBit_eq_true_iff (vars0_pos tm u W) ss j).trans
      (mkSimRun_bit (vars0_pos tm u W) _ j)
  simp only [simFormulaPair, LTLFormula.sat_and_iff, LTLFormula.sat_next_iff,
    sat_ltlAlways_iff, sat_ltlImp_iff]
  refine ⟨?_, ?_⟩
  · rw [show (0 + 1 : ℕ) = 1 + 0 * M by simp]
    rw [sat_cnfToLTL_init_iff hrun 0, hbits]
    have h0 := (roundAssign_trueRunBits (tm := tm) (u := u) (W := W) 0).1
    have hev : ∀ φ : Feature k State, .holds 0 φ ∈ vars0 tm u W →
        (roundAssign (tm := tm) (u := u) (W := W)
            (trueRunBits (tm := tm) (u := u) (W := W)) 0 (.holds 0 φ) = true ↔
          φ.Holds (tm.initCfg u)) := by
      intro φ hmem
      obtain ⟨ψ, hψ, hval⟩ := h0 _ hmem
      cases hψ
      rw [hval, decide_eq_true_iff]
      rfl
    refine (CookLevin.eval_initClauses (tm := tm) (T := W)).mpr ?_
    refine ⟨?_, ?_, ?_, fun i => ⟨?_, fun z hz => ?_⟩⟩
    · exact (hev _ (holds_zero_mem_vars0_of_mem_initC (tm := tm) (u := u) (W := W)
        (c := [(CookLevin.Var.holds 0 (.state (some tm.q₀)), true)])
        (l := (CookLevin.Var.holds 0 (.state (some tm.q₀)), true))
        (by simp [initC, CookLevin.initClauses]) (by simp))).mpr rfl
    · exact (hev _ (holds_zero_mem_vars0_of_mem_initC (tm := tm) (u := u) (W := W)
        (c := [(CookLevin.Var.holds 0 (.inPos 1), true)])
        (l := (CookLevin.Var.holds 0 (.inPos 1), true))
        (by simp [initC, CookLevin.initClauses]) (by simp))).mpr rfl
    · exact (hev _ (holds_zero_mem_vars0_of_mem_initC (tm := tm) (u := u) (W := W)
        (c := [(CookLevin.Var.holds 0 (.out .empty), true)])
        (l := (CookLevin.Var.holds 0 (.out .empty), true))
        (by simp [initC, CookLevin.initClauses]) (by simp))).mpr (by simp [OutView.ofList])
    · exact (hev _ (holds_zero_mem_vars0_of_mem_initC (tm := tm) (u := u) (W := W)
        (c := [(CookLevin.Var.holds 0 (.head i 0), true)])
        (l := (CookLevin.Var.holds 0 (.head i 0), true))
        (by simp [initC, CookLevin.initClauses]) (by simp))).mpr rfl
    · exact (hev _ (holds_zero_mem_vars0_of_mem_initC (tm := tm) (u := u) (W := W)
        (c := [(CookLevin.Var.holds 0 (.cell i z none), true)])
        (l := (CookLevin.Var.holds 0 (.cell i z none), true))
        (by
          simp only [initC, CookLevin.initClauses, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange, List.mem_map]
          exact Or.inr ⟨i, trivial, Or.inr ⟨z, by simpa [Turing.mem_windowList] using hz, rfl⟩⟩)
        (by simp))).mpr rfl
  · intro n _ hn0
    rw [LTLFormula.sat_atom_iff] at hn0
    obtain ⟨t, rfl⟩ := (simProcess_atom0_iff (vars0_pos tm u W) hrun n).mp hn0
    rw [sat_cnfToLTL_row_iff hrun t, sat_cnfToLTL_step_iff hrun t, hbits]
    have h0 := (roundAssign_trueRunBits (tm := tm) (u := u) (W := W) t).1
    have h1 := (roundAssign_trueRunBits (tm := tm) (u := u) (W := W) t).2
    let σt := roundAssign (tm := tm) (u := u) (W := W)
      (trueRunBits (tm := tm) (u := u) (W := W)) t
    have hev_mem : ∀ φ : Feature k State, .holds 0 φ ∈ vars0 tm u W →
        (σt (.holds 0 φ) = true ↔ φ.Holds (tm.runFrom (tm.initCfg u) t)) := by
      intro φ hmem
      obtain ⟨ψ, hψ, hval⟩ := h0 _ hmem
      cases hψ
      dsimp only [σt]
      rw [hval, decide_eq_true_iff]
    have hev0 : ∀ {c : Clause (CookLevin.Var k State)}
        {l : Std.Sat.Literal (CookLevin.Var k State)},
        c ∈ rowC (k := k) (State := State) u W → l ∈ c →
          ∃ φ, l.1 = .holds 0 φ ∧ (σt l.1 = true ↔ φ.Holds (tm.runFrom (tm.initCfg u) t)) := by
      intro c l hc hl
      have hmem := holds_zero_mem_vars0_of_mem_rowC (tm := tm) (u := u) (W := W) hc hl
      obtain ⟨φ, hφ, hval⟩ := h0 l.1 hmem
      exact ⟨φ, hφ, by dsimp only [σt]; rw [hval, decide_eq_true_iff]⟩
    refine ⟨?_, ?_⟩
    · simp only [rowC, CNF.eval_append, Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [CookLevin.oneHotClauses, CNF.eval_flatMap_eq_true_iff]
        intro g hg
        obtain ⟨ψ, hψg, hψ⟩ :=
          Feature.exists_holds_of_mem_groups rfl (hb t) hg
        refine CNF.eval_exactlyOne_map_of_iff (CookLevin.Var.holds_right_injective 0) hψg
          fun φ hφ => ?_
        have hmem := var_holds_zero_mem_vars0_of_basic (tm := tm) (u := u) (W := W)
          (List.mem_flatten.mpr ⟨g, hg, hφ⟩)
        exact (hev_mem φ hmem).trans
          ⟨fun h => Feature.eq_of_holds_of_mem_groups hg hφ hψg h hψ,
            fun e => e ▸ hψ⟩
      · simp only [CookLevin.readClauses, CNF.eval_append, Bool.and_eq_true,
          CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
          Turing.mem_windowList, Feature.mem_symbols, List.mem_range]
        refine ⟨fun i _ z hz s _ => ?_, fun j hj => ?_⟩
        · have hc : Clause.imp [CookLevin.Var.holds 0 (.head i z),
              CookLevin.Var.holds 0 (.cell i z s)] (.holds 0 (.read i s)) ∈
              CookLevin.readClauses (k := k) (State := State) u 0 W 0 := by
            simp only [CookLevin.readClauses, List.mem_append, List.mem_flatMap, List.mem_finRange,
              List.mem_map, Turing.mem_windowList, Feature.mem_symbols]
            left; exact ⟨i, trivial, z, hz, s, trivial, rfl⟩
          have hc_row : Clause.imp [CookLevin.Var.holds 0 (.head i z),
              CookLevin.Var.holds 0 (.cell i z s)] (.holds 0 (.read i s)) ∈
              rowC (k := k) (State := State) u W := by simp [rowC, hc]
          simp only [Clause.eval_imp]
          intro hall
          have hhd := hall (.holds 0 (.head i z)) (by simp)
          have hcl := hall (.holds 0 (.cell i z s)) (by simp)
          obtain ⟨_, h1, hhd_iff⟩ := hev0 hc_row
            (l := (CookLevin.Var.holds 0 (.head i z), false))
            (by simp [Clause.imp, Clause.impLits, Std.Sat.Literal.negate])
          obtain ⟨_, h2, hcl_iff⟩ := hev0 hc_row
            (l := (CookLevin.Var.holds 0 (.cell i z s), false))
            (by simp [Clause.imp, Clause.impLits, Std.Sat.Literal.negate])
          obtain ⟨_, h3, hrd_iff⟩ := hev0 hc_row
            (l := (CookLevin.Var.holds 0 (.read i s), true))
            (by simp [Clause.imp, Clause.impLits])
          cases h1; cases h2; cases h3
          rw [hrd_iff]
          have hhd' := hhd_iff.mp hhd
          have hcl' := hcl_iff.mp hcl
          rw [Feature.holds_read, Cfg.workTapeSymbols,
            Feature.holds_head.mp hhd', Feature.holds_cell.mp hcl']
        · simp only [CookLevin.inputClauses, Nat.add_zero]
          split_ifs with h1 h2
          · have hc : Clause.imp [CookLevin.Var.holds (k := k) (State := State) 0 (.inPos j)]
                (.holds 0 (.inRead none)) ∈
                CookLevin.readClauses (k := k) (State := State) u 0 W 0 := by
              simp only [CookLevin.readClauses, List.mem_append, List.mem_flatMap, List.mem_range]
              right; refine ⟨j, hj, ?_⟩
              simp [CookLevin.inputClauses, h1]
            have hc_row : Clause.imp [CookLevin.Var.holds (k := k) (State := State) 0 (.inPos j)]
                (.holds 0 (.inRead none)) ∈ rowC (k := k) (State := State) u W := by
              simp [rowC, hc]
            simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
              List.mem_singleton, forall_eq]
            intro hp
            obtain ⟨_, ha, ha_iff⟩ := hev0 hc_row
              (l := (CookLevin.Var.holds 0 (.inPos j), false))
              (by simp [Clause.imp, Clause.impLits, Std.Sat.Literal.negate])
            obtain ⟨_, hb', hb_iff⟩ := hev0 hc_row
              (l := (CookLevin.Var.holds 0 (.inRead none), true))
              (by simp [Clause.imp, Clause.impLits])
            cases ha; cases hb'
            rw [hb_iff]
            have hp' := ha_iff.mp hp
            rw [Feature.holds_inRead, Cfg.inputSymbol_eq_inputAt, Feature.holds_inPos.mp hp']
            rcases h1 with rfl | hgt
            · simp [Turing.inputAt]
            · rw [Turing.inputAt]
              split_ifs with h0
              · rfl
              · exact List.getElem?_eq_none (by omega)
          · have hc : Clause.imp [CookLevin.Var.holds (k := k) (State := State) 0 (.inPos j)]
                (.holds 0 (.inRead u[j - 1]?)) ∈
                CookLevin.readClauses (k := k) (State := State) u 0 W 0 := by
              simp only [CookLevin.readClauses, List.mem_append, List.mem_flatMap, List.mem_range]
              right; refine ⟨j, hj, ?_⟩
              simp [CookLevin.inputClauses, h1, h2]
            have hc_row : Clause.imp [CookLevin.Var.holds (k := k) (State := State) 0 (.inPos j)]
                (.holds 0 (.inRead u[j - 1]?)) ∈ rowC (k := k) (State := State) u W := by
              simp [rowC, hc]
            simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
              List.mem_singleton, forall_eq]
            intro hp
            obtain ⟨_, ha, ha_iff⟩ := hev0 hc_row
              (l := (CookLevin.Var.holds 0 (.inPos j), false))
              (by simp [Clause.imp, Clause.impLits, Std.Sat.Literal.negate])
            obtain ⟨_, hb', hb_iff⟩ := hev0 hc_row
              (l := (CookLevin.Var.holds 0 (.inRead u[j - 1]?), true))
              (by simp [Clause.imp, Clause.impLits])
            cases ha; cases hb'
            rw [hb_iff]
            have hp' := ha_iff.mp hp
            rw [Feature.holds_inRead, Cfg.inputSymbol_eq_inputAt, Feature.holds_inPos.mp hp']
            have hne0 : j ≠ 0 := fun h0 => h1 (Or.inl h0)
            simp [Turing.inputAt, hne0]
          · omega
      · simp only [CookLevin.sitClauses, CNF.eval_map_eq_true_iff, Clause.eval_imp]
        intro y _ hall
        rw [hev_mem _ (mem_vars0_sit y), Feature.holds_sit_iff]
        refine ⟨(hev_mem _ (var_holds_zero_mem_vars0_of_basic
            (Feature.state_mem_basic (some y.1)))).mp (hall _ (by simp)),
          (hev_mem _ (mem_vars0_inRead y.2.1)).mp (hall _ (by simp)), fun i =>
            (hev_mem _ (mem_vars0_read i (y.2.2 i))).mp (hall _ (by simp))⟩
      · refine (CookLevin.eval_uniqueClauses (k := k) (State := State) 0).mpr ?_
        refine ⟨fun i s s' hs hs' => ?_, fun s s' hs hs' => ?_, fun y hy => ?_⟩
        · exact ((hev_mem _ (mem_vars0_read i s)).mp hs).symm.trans
            ((hev_mem _ (mem_vars0_read i s')).mp hs')
        · exact ((hev_mem _ (mem_vars0_inRead s)).mp hs).symm.trans
            ((hev_mem _ (mem_vars0_inRead s')).mp hs')
        · obtain ⟨hs, hi, hr⟩ := (Feature.holds_sit_iff y).mp
            ((hev_mem _ (mem_vars0_sit y)).mp hy)
          exact ⟨(hev_mem _ (var_holds_zero_mem_vars0_of_basic
              (Feature.state_mem_basic (some y.1)))).mpr hs,
            (hev_mem _ (mem_vars0_inRead y.2.1)).mpr hi,
            fun i => (hev_mem _ (mem_vars0_read i (y.2.2 i))).mpr (hr i)⟩
    · refine (CookLevin.eval_stepClauses (tm := tm) (u := u) (L := 0) (T := W) 0).mpr
        fun φ hφ c hc hall => ?_
      have hφ' : φ ∈ Feature.basic (k := k) (State := State) u.length W := by
        simpa using hφ
      rw [h1 φ hφ', decide_eq_true_iff, runFrom_succ]
      refine (Feature.holds_step_iff_exists_stepTerms tm
        (show u.length = u.length + 0 by simp) (hb t) hφ').mpr
        ⟨c, by simpa using hc, fun l hl => ?_⟩
      have hcl : Clause.impLits (c.map fun m => (CookLevin.Var.holds 0 m.1, m.2))
          (.holds 1 φ) ∈ stepC tm u W := by
        simp only [stepC, CookLevin.stepClauses, Nat.add_zero, List.mem_flatMap, List.mem_map]
        exact ⟨φ, hφ', c, by simpa using hc, rfl⟩
      have hmem := holds_zero_mem_vars0_of_mem_stepC (tm := tm) (u := u) (W := W)
        hcl (l := Std.Sat.Literal.negate (CookLevin.Var.holds 0 l.1, l.2))
        (by
          simp only [Clause.impLits, List.mem_append, List.mem_map]
          left
          exact ⟨(CookLevin.Var.holds 0 l.1, l.2), ⟨l, hl, rfl⟩, rfl⟩)
        (rfl : (Std.Sat.Literal.negate (CookLevin.Var.holds 0 l.1, l.2)).1 = .holds 0 l.1)
      have hval := hev_mem l.1 hmem
      have hval' : σt (.holds 0 l.1) = l.2 := hall l hl
      cases hb2 : l.2
      · simp only [Bool.false_eq_true, iff_false]
        intro hH
        exact absurd ((hval.mpr hH).symm.trans (hval'.trans hb2)) (by decide)
      · simp only [iff_true]
        exact hval.mp (hval'.trans hb2)

omit [Fintype State] [DecidableEq State] in
private lemma runFrom_eq_of_halted (tm : MultiTapeTM k Bool State) {input : List Bool}
    (cfg : Cfg k Bool State input) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : (tm.runFrom cfg t₁).state = none) :
    tm.runFrom cfg t₂ = tm.runFrom cfg t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, runFrom_succ, ih (by omega), MultiTapeTM.step_of_halt h]

omit [Fintype State] [DecidableEq State] in
private lemma runsInSpace_workTapePos_le {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (hsp : tm.RunsInSpace u W) (t : ℕ) (i : Fin k) :
    |(tm.runFrom (tm.initCfg u) t).workTapePos i| ≤ W := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm u t
  have hps : p.space ≤ W := hsp p
  have htape : p.spaceUsedByTape i ≤ p.space :=
    Finset.single_le_sum (f := p.spaceUsedByTape) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hfit := p.storage_fitsIn
  have hpos := (hfit.pos_le i).trans (htape.trans hps)
  have hlast : p.last = tm.runFrom (tm.initCfg u) t := rfl
  rw [hlast] at hpos
  change |(tm.runFrom (tm.initCfg u) t).workTapePos i| ≤ (W : ℤ)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hpos

private lemma accepts_iff_simFormula {tm : MultiTapeTM k Bool State} {u : List Bool} {W : ℕ}
    (hb : ∀ t i, |(tm.runFrom (tm.initCfg u) t).workTapePos i| ≤ W)
    {b : Bool} (hcomp : tm.Computes u [b]) :
    let M := (vars0 tm u W).length
    let P := (simProcess M).toProcess (simProcess_wellFormed (vars0_pos tm u W))
    (b = true ↔ ∃ ss αs, P.Run ss αs ∧
      LTLFormula.Sat (P.labelTrace ss) 0 (simFormulaPair tm u W).1 ∧
      LTLFormula.Sat (P.labelTrace ss) 0 (simFormulaPair tm u W).2) ∧
    (b = true ↔ P.Models (ltlImp (simFormulaPair tm u W).1 (simFormulaPair tm u W).2)) := by
  intro M P
  rcases hcomp with ⟨τ, hhalt, hout⟩
  have hacc_of_true : b = true →
      ∃ ss αs, P.Run ss αs ∧
        LTLFormula.Sat (P.labelTrace ss) 0 (simFormulaPair tm u W).1 ∧
        LTLFormula.Sat (P.labelTrace ss) 0 (simFormulaPair tm u W).2 := by
    rintro rfl
    let ss := mkSimRun (vars0_pos tm u W) (trueRunBits (tm := tm) (u := u) (W := W))
    have hrun := mkSimRun_valid (vars0_pos tm u W) (trueRunBits (tm := tm) (u := u) (W := W))
    refine ⟨ss, ⟨fun _ => none⟩, hrun, trueRun_validComp hb, ?_⟩
    simp only [simFormulaPair, sat_ltlEventually_iff, LTLFormula.sat_and_iff,
      LTLFormula.sat_atom_iff]
    refine ⟨1 + τ * M, Nat.zero_le _,
      (simProcess_atom0_iff (vars0_pos tm u W) hrun (1 + τ * M)).mpr ⟨τ, rfl⟩, ?_⟩
    rw [sat_cnfToLTL_acc_iff hrun τ]
    have hbits : traceBit M ss = trueRunBits (tm := tm) (u := u) (W := W) := by
      ext j
      rw [Bool.eq_iff_iff]
      exact (traceBit_eq_true_iff (vars0_pos tm u W) ss j).trans
        (mkSimRun_bit (vars0_pos tm u W) _ j)
    rw [hbits]
    have h0 := (roundAssign_trueRunBits (tm := tm) (u := u) (W := W) τ).1
    have hc1_acc : [(CookLevin.Var.holds (k := k) (State := State) 0 (.state none), true)] ∈
        accC (k := k) (State := State) := by
      simp [accC, CookLevin.acceptClauses]
    have hc2_acc : [(CookLevin.Var.holds (k := k) (State := State) 0 (.out (.one true)), true)] ∈
        accC (k := k) (State := State) := by
      simp [accC, CookLevin.acceptClauses]
    have hc1 : CookLevin.Var.holds (k := k) (State := State) 0 (.state none) ∈ vars0 tm u W :=
      holds_zero_mem_vars0_of_mem_accC (tm := tm) (u := u) (W := W)
        (l := (CookLevin.Var.holds 0 (.state none), true)) hc1_acc (by simp)
    have hc2 : CookLevin.Var.holds (k := k) (State := State) 0 (.out (.one true)) ∈
        vars0 tm u W :=
      holds_zero_mem_vars0_of_mem_accC (tm := tm) (u := u) (W := W)
        (l := (CookLevin.Var.holds 0 (.out (.one true)), true)) hc2_acc (by simp)
    obtain ⟨_, h1, hv1⟩ := h0 _ hc1
    obtain ⟨_, h2, hv2⟩ := h0 _ hc2
    cases h1; cases h2
    simp only [accC, CookLevin.acceptClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
      Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, beq_true, Bool.and_eq_true]
    exact ⟨by rw [hv1, decide_eq_true_iff]; exact hhalt,
      by rw [hv2, decide_eq_true_iff]
         change OutView.ofList (tm.runFrom (tm.initCfg u) τ).output = .one true
         rw [hout]; rfl⟩
  have htrue_of_acc :
      (∃ ss αs, P.Run ss αs ∧
        LTLFormula.Sat (P.labelTrace ss) 0 (simFormulaPair tm u W).1 ∧
        LTLFormula.Sat (P.labelTrace ss) 0 (simFormulaPair tm u W).2) → b = true := by
    rintro ⟨ss, αs, hrun, hvalid, hacc⟩
    have hag := agrees_of_validComp hb hrun hvalid
    simp only [simFormulaPair, sat_ltlEventually_iff, LTLFormula.sat_and_iff,
      LTLFormula.sat_atom_iff] at hacc
    rcases hacc with ⟨n, _, hn0, hacc⟩
    obtain ⟨t, rfl⟩ := (simProcess_atom0_iff (vars0_pos tm u W) hrun n).mp hn0
    rw [sat_cnfToLTL_acc_iff hrun t] at hacc
    simp only [accC, CookLevin.acceptClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
      Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, beq_true,
      Bool.and_eq_true] at hacc
    have hst : (tm.runFrom (tm.initCfg u) t).state = none :=
      (hag t (.state none) (Feature.state_mem_basic none)).mp hacc.1
    have hout_t : OutView.ofList (tm.runFrom (tm.initCfg u) t).output = .one true :=
      (hag t (.out (.one true)) (Feature.out_mem_basic (.one true))).mp hacc.2
    rw [OutView.ofList_eq_one_iff] at hout_t
    have heq_cfg : tm.runFrom (tm.initCfg u) (max t τ) = tm.runFrom (tm.initCfg u) t :=
      runFrom_eq_of_halted tm (tm.initCfg u) (le_max_left t τ) hst
    have heq_cfg2 : tm.runFrom (tm.initCfg u) (max t τ) = tm.runFrom (tm.initCfg u) τ :=
      runFrom_eq_of_halted tm (tm.initCfg u) (le_max_right t τ) hhalt
    have hout_eq : [true] = [b] := by
      rw [← hout_t, ← hout]
      exact congrArg Cfg.output (heq_cfg.symm.trans heq_cfg2)
    simpa using hout_eq.symm
  have hvalid_iff : b = true ↔
      P.Models (ltlImp (simFormulaPair tm u W).1 (simFormulaPair tm u W).2) := by
    rw [Process.models_iff]
    constructor
    · rintro rfl ss αs hrun
      rw [LTLFormula.modelsWord_iff, sat_ltlImp_iff]
      intro hvalid
      have hag := agrees_of_validComp hb hrun hvalid
      have hst : roundAssign (tm := tm) (u := u) (W := W)
          (traceBit M ss) τ (.holds 0 (.state none)) = true :=
        (hag τ (.state none) (Feature.state_mem_basic none)).mpr hhalt
      have hout_τ : roundAssign (tm := tm) (u := u) (W := W)
          (traceBit M ss) τ (.holds 0 (.out (.one true))) = true :=
        (hag τ (.out (.one true)) (Feature.out_mem_basic (.one true))).mpr
          (by change OutView.ofList (tm.runFrom (tm.initCfg u) τ).output = .one true
              rw [hout]; rfl)
      simp only [simFormulaPair, sat_ltlEventually_iff, LTLFormula.sat_and_iff,
        LTLFormula.sat_atom_iff]
      refine ⟨1 + τ * M, Nat.zero_le _,
        (simProcess_atom0_iff (vars0_pos tm u W) hrun (1 + τ * M)).mpr ⟨τ, rfl⟩, ?_⟩
      rw [sat_cnfToLTL_acc_iff hrun τ]
      simp only [accC, CookLevin.acceptClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, beq_true, Bool.and_eq_true]
      exact ⟨hst, hout_τ⟩
    · intro hmod
      by_contra hbf
      have hbf' : b = false := Bool.eq_false_iff.mpr hbf
      subst hbf'
      let ss := mkSimRun (vars0_pos tm u W) (trueRunBits (tm := tm) (u := u) (W := W))
      have hrun := mkSimRun_valid (vars0_pos tm u W) (trueRunBits (tm := tm) (u := u) (W := W))
      have hsat := hmod ss ⟨fun _ => none⟩ hrun
      rw [LTLFormula.modelsWord_iff, sat_ltlImp_iff] at hsat
      have hacc := hsat (trueRun_validComp hb)
      have hb_true := htrue_of_acc ⟨ss, ⟨fun _ => none⟩, hrun, trueRun_validComp hb, hacc⟩
      exact absurd hb_true (by decide)
  exact ⟨⟨hacc_of_true, htrue_of_acc⟩, hvalid_iff⟩

omit [DecidableEq State] in
@[local fun_prop]
private lemma basicFeats_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => basicFeats (k := k) (State := State) p.1 p.2)
      (encPair encBits encUnary) (encList CookLevin.encFeature) := by
  fun_prop [basicFeats]

omit [DecidableEq State] in
@[local fun_prop]
private lemma nextVars_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => nextVars (k := k) (State := State) p.1 p.2)
      (encPair encBits encUnary) (encList CookLevin.encVar) := by
  fun_prop [nextVars]

omit [DecidableEq State] in
@[local fun_prop]
private lemma pairList_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => pairList (k := k) (State := State) p.1 p.2)
      (encPair encBits encUnary)
      (encList (encPair CookLevin.encVar CookLevin.encVar)) := by
  fun_prop [pairList]

omit [DecidableEq State] in
@[local fun_prop]
private lemma initC_polyTime (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => initC tm p.2)
      (encPair encBits encUnary) (encCNFOver CookLevin.encVar) := by
  fun_prop [initC]

@[local fun_prop]
private lemma rowC_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => rowC (k := k) (State := State) p.1 p.2)
      (encPair encBits encUnary) (encCNFOver CookLevin.encVar) := by
  fun_prop [rowC]

@[local fun_prop]
private lemma stepC_polyTime (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => stepC tm p.1 p.2)
      (encPair encBits encUnary) (encCNFOver CookLevin.encVar) := by
  fun_prop [stepC]

omit [DecidableEq State] in
private lemma vars0_unitClause_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        [(basicFeats (k := k) (State := State) p.1 p.2).map fun φ =>
          (CookLevin.Var.holds 0 φ, true)])
      (encPair encBits encUnary) (encCNFOver CookLevin.encVar) :=
  polyTime_singleton (encClause (CookLevin.encVar (k := k) (State := State))) (by fun_prop)

private lemma vars0_step_filt_polyTime (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (stepC tm p.1 p.2).map (List.filter fun l =>
          !(nextVars (k := k) (State := State) p.1 p.2).contains l.1))
      (encPair encBits encUnary) (encCNFOver CookLevin.encVar) := by
  let encV : CookLevin.Var k State ↪ List Bool := CookLevin.encVar
  let encC := encClause encV
  refine ComputableInPolyTime.mapWithInput (stepC_polyTime tm) ?_
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.snd (encPair encBits encUnary) encC) ?_
  have hctx := (ComputableInPolyTime.fst (encPair encBits encUnary) encC).comp
    (ComputableInPolyTime.fst (encPair (encPair encBits encUnary) encC) (encPair encV encBool))
  have hl := ComputableInPolyTime.snd
    (encPair (encPair encBits encUnary) encC) (encPair encV encBool)
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.contains (nextVars_polyTime.comp hctx)
      ((ComputableInPolyTime.fst encV encBool).comp hl))

private lemma vars0_polyTime {tm : MultiTapeTM k Bool State} :
    ComputableInPolyTime (fun p : List Bool × ℕ => vars0 tm p.1 p.2)
      (encPair encBits encUnary)
      (encList (CookLevin.encVar (k := k) (State := State))) := by
  have hacc : ComputableInPolyTime
      (fun _ : List Bool × ℕ => accC (k := k) (State := State))
      (encPair encBits encUnary) (encCNFOver CookLevin.encVar) :=
    ComputableInPolyTime.const _
  have hcomb := polyTime_append (encClause (CookLevin.encVar (k := k) (State := State)))
    (polyTime_append (encClause CookLevin.encVar)
      (polyTime_append (encClause CookLevin.encVar)
        (polyTime_append (encClause CookLevin.encVar)
          vars0_unitClause_polyTime (initC_polyTime tm))
        rowC_polyTime)
      hacc)
    (vars0_step_filt_polyTime tm)
  unfold vars0
  exact (CNF.computableInPolyTime_distinctVars CookLevin.encVar).comp hcomb

private lemma litPos_polyTime :
    ComputableInPolyTime
      (fun q : (List (CookLevin.Var k State) ×
          List (CookLevin.Var k State × CookLevin.Var k State)) ×
          CookLevin.Var k State => litPos q.1.1 q.1.2 q.2)
      (encPair (encPair (encList CookLevin.encVar)
        (encList (encPair CookLevin.encVar CookLevin.encVar)))
        CookLevin.encVar) encUnary := by
  unfold litPos
  let encV : CookLevin.Var k State ↪ List Bool := CookLevin.encVar
  let encP : CookLevin.Var k State × CookLevin.Var k State ↪ List Bool :=
    encPair encV encV
  let encCtx := encPair (encList encV) (encList encP)
  have hq1 := ComputableInPolyTime.fst encCtx encV
  have hvs := (ComputableInPolyTime.fst (encList encV) (encList encP)).comp hq1
  have hps := (ComputableInPolyTime.snd (encList encV) (encList encP)).comp hq1
  have hv := ComputableInPolyTime.snd encCtx encV
  have hfind : ComputableInPolyTime
      (fun q : (List (CookLevin.Var k State) ×
          List (CookLevin.Var k State × CookLevin.Var k State)) ×
          CookLevin.Var k State => q.1.2.find? fun p => p.2 == q.2)
      (encPair encCtx encV) (encOption encP) := by
    refine ComputableInPolyTime.findWithInput hps ?_
    have hr1 := ComputableInPolyTime.fst (encPair encCtx encV) encP
    have hr2 := ComputableInPolyTime.snd (encPair encCtx encV) encP
    exact ComputableInPolyTime.beq
      ((ComputableInPolyTime.snd encV encV).comp hr2) (hv.comp hr1)
  have helim : ComputableInPolyTime
      (fun q : (List (CookLevin.Var k State) ×
          List (CookLevin.Var k State × CookLevin.Var k State)) ×
          CookLevin.Var k State =>
        (q.1.2.find? fun p => p.2 == q.2).elim 0 fun p =>
          q.1.1.length + q.1.1.idxOf p.1)
      (encPair encCtx encV) encUnary := by
    refine ComputableInPolyTime.optionElimWithInput hfind
      (ComputableInPolyTime.const (encOut := encUnary) 0) ?_
    have hr1 := ComputableInPolyTime.fst (encPair encCtx encV) encP
    have hr2 := ComputableInPolyTime.snd (encPair encCtx encV) encP
    exact ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encV).comp (hvs.comp hr1))
      (ComputableInPolyTime.idxOfWithInput (hvs.comp hr1)
        ((ComputableInPolyTime.fst encV encV).comp hr2))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.contains hvs hv)
    (ComputableInPolyTime.idxOfWithInput hvs hv) helim

private lemma cnfToLTL_polyTime :
    ComputableInPolyTime
      (fun q : (List (CookLevin.Var k State) ×
          List (CookLevin.Var k State × CookLevin.Var k State)) ×
          CNF (CookLevin.Var k State) => cnfToLTL q.1.1 q.1.2 q.2)
      (encPair (encPair (encList CookLevin.encVar)
        (encList (encPair CookLevin.encVar CookLevin.encVar)))
        (encCNFOver CookLevin.encVar)) encLTL := by
  let encV : CookLevin.Var k State ↪ List Bool := CookLevin.encVar
  let encC : Clause (CookLevin.Var k State) ↪ List Bool := encClause encV
  let encCtx := encPair (encList encV) (encList (encPair encV encV))
  let encCtx1 := encPair encCtx (encCNFOver encV)
  have hcnf := ComputableInPolyTime.snd encCtx (encCNFOver encV)
  unfold cnfToLTL
  refine ltl_conj_polyTime (ComputableInPolyTime.mapWithInput hcnf ?_)
  unfold clauseToLTL
  refine ltl_disj_polyTime ?_
  have hc := ComputableInPolyTime.snd encCtx1 encC
  refine ComputableInPolyTime.mapWithInput hc ?_
  have hctx := (ComputableInPolyTime.fst encCtx (encCNFOver encV)).comp
    ((ComputableInPolyTime.fst encCtx1 encC).comp
      (ComputableInPolyTime.fst (encPair encCtx1 encC) (encPair encV encBool)))
  have hl := ComputableInPolyTime.snd (encPair encCtx1 encC) (encPair encV encBool)
  have hpos := litPos_polyTime.comp
    (hctx.prod ((ComputableInPolyTime.fst encV encBool).comp hl))
  have hb := (ComputableInPolyTime.snd encV encBool).comp hl
  have hnextAtom := ltl_iterNext_polyTime hpos
    (ComputableInPolyTime.const (encOut := encLTL) (LTLFormula.atom 1))
  unfold litToLTL
  exact ComputableInPolyTime.ite hb hnextAtom (ltl_neg_polyTime hnextAtom)

private lemma vars0_length_polyTime (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => (vars0 tm p.1 p.2).length)
      (encPair encBits encUnary) encUnary :=
  (ComputableInPolyTime.length_list CookLevin.encVar).comp vars0_polyTime

private lemma simFormulaPair_polyTime {tm : MultiTapeTM k Bool State} :
    ComputableInPolyTime (fun p : List Bool × ℕ => simFormulaPair tm p.1 p.2)
      (encPair encBits encUnary) (encPair encLTL encLTL) := by
  have hctx := (vars0_polyTime (tm := tm)).prod
    (pairList_polyTime (k := k) (State := State))
  have haccC : ComputableInPolyTime
      (fun _ : List Bool × ℕ => accC (k := k) (State := State))
      (encPair encBits encUnary) (encCNFOver CookLevin.encVar) :=
    ComputableInPolyTime.const _
  have hφInit := cnfToLTL_polyTime.comp (hctx.prod (initC_polyTime tm))
  have hφRow := cnfToLTL_polyTime.comp (hctx.prod rowC_polyTime)
  have hφStep := cnfToLTL_polyTime.comp (hctx.prod (stepC_polyTime tm))
  have hφAcc := cnfToLTL_polyTime.comp (hctx.prod haccC)
  have hvalid := ltl_and_polyTime (ltl_next_polyTime hφInit)
    (ltl_always_polyTime (ltl_imp_polyTime
      (ComputableInPolyTime.const (encOut := encLTL) (LTLFormula.atom 0))
      (ltl_and_polyTime hφRow hφStep)))
  have haccept := ltl_eventually_polyTime
    (ltl_and_polyTime
      (ComputableInPolyTime.const (encOut := encLTL) (LTLFormula.atom 0)) hφAcc)
  unfold simFormulaPair
  exact hvalid.prod haccept

omit [Fintype State] [DecidableEq State] in
private lemma mcPair_polyTime :
    ComputableInPolyTime
      (fun q : FinProcess × LTLFormula ℕ × LTLFormula ℕ =>
        ((q.1, LTLFormula.neg (q.2.1.and q.2.2)), (q.1, ltlImp q.2.1 q.2.2)))
      (encPair encFinProcess (encPair encLTL encLTL))
      (encPair encMCInstance encMCInstance) := by
  have hP := ComputableInPolyTime.fst encFinProcess (encPair encLTL encLTL)
  have hF := ComputableInPolyTime.snd encFinProcess (encPair encLTL encLTL)
  have hF1 := (ComputableInPolyTime.fst encLTL encLTL).comp hF
  have hF2 := (ComputableInPolyTime.snd encLTL encLTL).comp hF
  exact (hP.prod (ltl_neg_polyTime (ltl_and_polyTime hF1 hF2))).prod
    (hP.prod (ltl_imp_polyTime hF1 hF2))

private lemma pspace_hardness_core {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PSPACE enc) :
    ∃ f : α → MCInstance × MCInstance,
      ComputableInPolyTime f enc (encPair encMCInstance encMCInstance) ∧
      ∀ a : α, (a ∈ A ↔ (f a).1 ∈ LTLModelCheckViolation) ∧
        (a ∈ A ↔ (f a).2 ∈ LTLModelCheckValid) := by
  obtain ⟨g, ⟨t, s, hs, hcomp, _⟩, hg⟩ := mem_PSPACE.mp hA
  obtain ⟨k, State, hFin, tm, htm⟩ := hcomp
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  let W : α → ℕ := fun a => c * ((enc a).length + 1) ^ d
  have hlen : ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
    ComputableInPolyTime.encoding_length enc
  have hW : ComputableInPolyTime W enc encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) c)
      ((ComputableInPolyTime.unary_pow d).comp
        (ComputableInPolyTime.unary_add' hlen
          (ComputableInPolyTime.const (encOut := encUnary) 1)))
  have henc : ComputableInPolyTime (fun a => enc a) enc encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpair := henc.prod hW
  let _instF : Fintype State := Fintype.ofFinite State
  let _instD : DecidableEq State := Classical.decEq State
  have hP := simProcess_polyTime.comp ((vars0_length_polyTime tm).comp hpair)
  have hF := (simFormulaPair_polyTime (tm := tm)).comp hpair
  refine ⟨_, mcPair_polyTime.comp (hP.prod hF), fun a => ?_⟩
  have hsp : tm.RunsInSpace (enc a) (W a) := (htm a).2.2.mono (hcd (enc a).length)
  have hb : ∀ step i, |(tm.runFrom (tm.initCfg (enc a)) step).workTapePos i| ≤ W a :=
    runsInSpace_workTapePos_le hsp
  have hiff := accepts_iff_simFormula (tm := tm) (u := enc a) (W := W a) hb (htm a).1
  have hWF := simProcess_wellFormed (vars0_pos tm (enc a) (W a))
  have hviol : (g a = true) ↔
      (simProcess (vars0 tm (enc a) (W a)).length,
        LTLFormula.neg ((simFormulaPair tm (enc a) (W a)).1.and
          (simFormulaPair tm (enc a) (W a)).2)) ∈ LTLModelCheckViolation := by
    rw [hiff.1, mem_ltlModelCheckViolation_iff]
    constructor
    · rintro ⟨ss, αs, hrun, hv, ha⟩
      refine ⟨hWF, fun hmod => ?_⟩
      rw [Process.models_iff] at hmod
      have hsat := hmod ss αs hrun
      rw [LTLFormula.modelsWord_iff, LTLFormula.sat_neg_iff, LTLFormula.sat_and_iff] at hsat
      exact hsat ⟨hv, ha⟩
    · rintro ⟨_, hnot⟩
      rw [Process.models_iff] at hnot; push Not at hnot
      rcases hnot with ⟨ss, αs, hrun, hsat⟩
      rw [LTLFormula.modelsWord_iff, LTLFormula.sat_neg_iff, LTLFormula.sat_and_iff,
        not_not] at hsat
      exact ⟨ss, αs, hrun, hsat.1, hsat.2⟩
  have hval : (g a = true) ↔
      (simProcess (vars0 tm (enc a) (W a)).length,
        ltlImp (simFormulaPair tm (enc a) (W a)).1
          (simFormulaPair tm (enc a) (W a)).2) ∈ LTLModelCheckValid := by
    rw [hiff.2, mem_ltlModelCheckValid_iff, mem_ltlModelCheckViolation_iff]
    push Not
    exact ⟨fun h => ⟨hWF, fun _ => h⟩, fun ⟨_, h⟩ => h hWF⟩
  exact ⟨(hg a).trans hviol, (hg a).trans hval⟩

/-- **`LTLModelCheckViolation` is `PSPACE`-hard**: every problem in `PSPACE` reduces in polynomial
time to `LTLModelCheckViolation`. -/
theorem ltlModelCheckViolation_pspaceHard :
    PSPACEHard encMCInstance LTLModelCheckViolation := by
  intro α enc A hA
  obtain ⟨f, hf, hiff⟩ := pspace_hardness_core hA
  exact ⟨fun a => (f a).1,
    (ComputableInPolyTime.fst encMCInstance encMCInstance).comp hf,
    fun a => (hiff a).1⟩

/-- **`LTLModelCheckValid` is `PSPACE`-hard**: every problem in `PSPACE` reduces in polynomial time
to `LTLModelCheckValid`. -/
theorem ltlModelCheckValid_pspaceHard :
    PSPACEHard encMCInstance LTLModelCheckValid := by
  intro α enc A hA
  obtain ⟨f, hf, hiff⟩ := pspace_hardness_core hA
  exact ⟨fun a => (f a).2,
    (ComputableInPolyTime.snd encMCInstance encMCInstance).comp hf,
    fun a => (hiff a).2⟩

end SoundnessCompleteness

end Papers.arxiv_2605_01721
