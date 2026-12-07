module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2601_12361.HierarchyTreeEnc
public import Papers.arxiv_2601_12361.HierarchyTreeUpper
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.CookLevin.Encoding
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-!
# Polynomial-Hierarchy Completeness for Hyper²LTL on Tree-Shaped Structures (Section 5)

This module proves **Theorem `proofs:hierarchycomplete:complete`** (`main.tex:669-773`): for every
`k : ℕ`, `MCHyper2Tree (phiSigmaTree k)` is `Σ^p_{k+1}`-complete and
`MCHyper2Tree (phiPiTree k)` is `Π^p_{k+1}`-complete under polynomial-time many-one reductions.

## Main results

* `satisfies_htBody_cnfToTree_iff`: semantic correctness of the first-order CNF verifier body
  `htBody k` on `cnfToTree`.
* `exists_tree_reduction`: polynomial-time reduction from any `Σ^p_{k+1}` language to
  `MCHyper2Tree (phiSigmaTree k)` whose outputs are always tree-shaped.
* `mcHyper2Tree_sigmaPComplete`, `mcHyper2Tree_piPComplete`: **Theorem
  `proofs:hierarchycomplete:complete`**.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Semantic Correctness of `htBody k` on `cnfToTree` -/

private def updateByOffset (base : ℕ) {m : ℕ} (ts : Fin m → Trace) (ρ : ℕ → Trace) :
    ℕ → Trace :=
  fun v ↦
    if h : base ≤ v ∧ v < base + 2 * m ∧ (v - base) % 2 = 0 then
      ts ⟨(v - base) / 2, by omega⟩
    else
      ρ v

private theorem updateByOffset_cons (base : ℕ) {m : ℕ} (t0 : Trace) (ts : Fin m → Trace)
    (ρ : ℕ → Trace) :
    updateByOffset (base + 2) ts (Function.update ρ base t0) =
      updateByOffset base (Fin.cons t0 ts) ρ := by
  funext v
  simp only [updateByOffset]
  by_cases hv : v = base
  · subst hv
    split_ifs <;> first | omega | simp
  · by_cases h1 : base + 2 ≤ v ∧ v < base + 2 + 2 * m ∧ (v - (base + 2)) % 2 = 0
    · have h2 : base ≤ v ∧ v < base + 2 * (m + 1) ∧ (v - base) % 2 = 0 := by omega
      simp only [h1, h2]
      have hidx : (v - base) / 2 = (v - (base + 2)) / 2 + 1 := by omega
      simp [Fin.cons, hidx]
    · have h2 : ¬ (base ≤ v ∧ v < base + 2 * (m + 1) ∧ (v - base) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceDIte, Function.update_of_ne hv]

private theorem fin_cons_zero_succ {m : ℕ} {α : Type*} (f : Fin (m + 1) → α) :
    Fin.cons (f 0) (fun j : Fin m ↦ f j.succ) = f := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

private theorem satisfies_wrapExFrom (T : Set Trace) (Δ : ℕ → Set Trace) (b m : ℕ) (φ : Formula)
    (ρ : ℕ → Trace) :
    Formula.satisfies T ρ Δ (wrapExFrom b m φ) ↔
      ∃ ps : Fin m → Trace, (∀ i, ps i ∈ Δ (b + 1 + i.1)) ∧
        Formula.satisfies T (updateByOffset (3 + 2 * b) ps ρ) Δ φ := by
  induction m generalizing b ρ with
  | zero =>
    simp only [wrapExFrom_zero]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
      convert h using 2
      funext v; simp [updateByOffset]; omega
    · rintro ⟨_, _, h⟩
      convert h using 2
      funext v; simp [updateByOffset]; omega
  | succ m ih =>
    simp only [wrapExFrom_succ, Formula.satisfies_existsTrace, ih (b + 1)]
    constructor
    · rintro ⟨p0, hp0, ps, hps, hsat⟩
      refine ⟨Fin.cons p0 ps, fun i ↦ ?_, ?_⟩
      · refine Fin.cases (by simpa using hp0) (fun j ↦ ?_) i
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hps j
      · have hup := updateByOffset_cons (3 + 2 * b) p0 ps ρ
        have hbase : 3 + 2 * (b + 1) = 3 + 2 * b + 2 := by omega
        rwa [hbase, hup] at hsat
    · rintro ⟨ps, hps, hsat⟩
      refine ⟨ps 0, by simpa using hps 0, fun j ↦ ps j.succ, fun j ↦ ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hps j.succ
      · have hbase : 3 + 2 * (b + 1) = 3 + 2 * b + 2 := by omega
        rwa [hbase, updateByOffset_cons, fin_cons_zero_succ]

private theorem satisfies_wrapAllFrom (T : Set Trace) (Δ : ℕ → Set Trace) (b m : ℕ) (φ : Formula)
    (ρ : ℕ → Trace) :
    Formula.satisfies T ρ Δ (wrapAllFrom b m φ) ↔
      ∀ qs : Fin m → Trace, (∀ i, qs i ∈ Δ (b + 1 + i.1)) →
        Formula.satisfies T (updateByOffset (4 + 2 * b) qs ρ) Δ φ := by
  induction m generalizing b ρ with
  | zero =>
    simp only [wrapAllFrom_zero]
    constructor
    · intro h _ _
      convert h using 2
      funext v; simp [updateByOffset]; omega
    · intro h
      have h0 := h Fin.elim0 fun i ↦ i.elim0
      convert h0 using 2
      funext v; simp [updateByOffset]; omega
  | succ m ih =>
    simp only [wrapAllFrom_succ, Formula.satisfies_forallTrace, ih (b + 1)]
    constructor
    · intro hall qs hqs
      have h1 := hall (qs 0) (by simpa using hqs 0) (fun j ↦ qs j.succ) (fun j ↦ by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hqs j.succ)
      have hbase : 4 + 2 * (b + 1) = 4 + 2 * b + 2 := by omega
      rwa [hbase, updateByOffset_cons, fin_cons_zero_succ] at h1
    · intro hall q0 hq0 qs hqs
      have h1 := hall (Fin.cons q0 qs) (fun i ↦ Fin.cases (by simpa using hq0) (fun j ↦ by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hqs j) i)
      have hbase : 4 + 2 * (b + 1) = 4 + 2 * b + 2 := by omega
      rwa [hbase, updateByOffset_cons]

private theorem eval_htMatrix_env (k : ℕ) (tC tL : Trace) (ps qs : Fin (k + 1) → Trace)
    (ρ : ℕ → Trace) :
    let env := updateByOffset 4 qs
      (updateByOffset 3 ps (Function.update (Function.update ρ 1 tC) 2 tL))
    env 1 = tC ∧ env 2 = tL ∧
      (∀ b (hb : b < k + 1), env (3 + 2 * b) = ps ⟨b, hb⟩) ∧
      (∀ b (hb : b < k + 1), env (4 + 2 * b) = qs ⟨b, hb⟩) := by
  dsimp only
  refine ⟨?_, ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · simp [updateByOffset]
  · simp [updateByOffset]
  · have h4 : ¬ (4 ≤ 3 + 2 * b ∧ 3 + 2 * b < 4 + 2 * (k + 1) ∧ (3 + 2 * b - 4) % 2 = 0) := by
      omega
    have h3 : 3 ≤ 3 + 2 * b ∧ 3 + 2 * b < 3 + 2 * (k + 1) ∧ (3 + 2 * b - 3) % 2 = 0 := by omega
    simp only [updateByOffset, h4, h3, and_self, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  · have h4 : 4 ≤ 4 + 2 * b ∧ 4 + 2 * b < 4 + 2 * (k + 1) ∧ (4 + 2 * b - 4) % 2 = 0 := by omega
    simp only [updateByOffset, h4, and_self, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega

private theorem mem_traces_cnfToTree_cases {k m B : ℕ} {clauses : RawCNF}
    {t : Trace} (ht : t ∈ (cnfToTree k m B clauses).traces) :
    t = htSentTrace B ∨
    (∃ u, (u ∈ ((List.range ((k + 1) * m)).map (Nat.pair 1)) ∨
        ∃ C ∈ clauses, ∃ l ∈ C, l.1 = u) ∧ t = htVarTrace B u) ∨
    (∃ cIdx < clauses.length, t = htClauseTrace B cIdx) ∨
    (∃ cIdx, ∃ (hc : cIdx < clauses.length), ∃ l ∈ clauses[cIdx]'hc,
        t = htLitTrace B cIdx l.1 l.2 (blockOfVar k m l.1)) := by
  rw [cnfToTree_eq, mem_traces_starTree_iff (by omega) (cnfBranches_len k m B clauses)] at ht
  rcases ht with ⟨br, hbr, rfl⟩
  simp only [cnfBranches_eq, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_flatten] at hbr
  rcases hbr with rfl | ⟨u, hu, rfl⟩ | ⟨cIdx, hc, rfl⟩ | ⟨p, hp, l, hl, rfl⟩
  · exact Or.inl rfl
  · right; left
    refine ⟨u, ?_, rfl⟩
    rcases hu with ⟨j, hj, rfl⟩ | ⟨l, ⟨C, hC, hl⟩, rfl⟩
    · exact Or.inl (List.mem_map.mpr ⟨j, hj, rfl⟩)
    · exact Or.inr ⟨C, hC, l, hl, rfl⟩
  · right; right; left
    rw [List.mem_range] at hc
    exact ⟨cIdx, hc, rfl⟩
  · right; right; right
    rcases p with ⟨C, cIdx⟩
    rw [List.mem_zipIdx_iff_getElem?] at hp
    have hc : cIdx < clauses.length := (List.getElem?_eq_some_iff.mp hp).1
    rw [List.getElem?_eq_getElem hc, Option.some.injEq] at hp
    refine ⟨cIdx, hc, l, hp ▸ hl, rfl⟩

/-- Exact characterization of `htBody k` on `cnfToTree k m B clauses` under nonempty set
assignments `Δ 1, ..., Δ (k + 1) ⊆ K.traces`. -/
theorem satisfies_htBody_cnfToTree_iff {k m B : ℕ} {clauses : RawCNF}
    (hm : 1 ≤ m) (hClen : clauses.length < 2 ^ B)
    (hCert : ∀ j < (k + 1) * m, Nat.pair 1 j < 2 ^ B)
    (hVars : ∀ C ∈ clauses, ∀ l ∈ C, l.1 < 2 ^ B)
    {Δ : ℕ → Set Trace} (hG : Δ globalSetVar = (cnfToTree k m B clauses).traces)
    (hne : ∀ b < k + 1, (Δ (b + 1)).Nonempty ∧ Δ (b + 1) ⊆ (cnfToTree k m B clauses).traces)
    (ρ : ℕ → Trace) :
    Formula.satisfies (cnfToTree k m B clauses).traces ρ Δ (htBody k) ↔
      CNF.eval (fun u ↦ by classical exact decide (htVarTrace B u ∈ Δ (blockOfVar k m u + 1)))
        clauses = true := by
  classical
  let K := cnfToTree k m B clauses
  have hSentMem : htSentTrace B ∈ K.traces := by
    dsimp only [K]
    rw [cnfToTree_eq, mem_traces_starTree_iff (by omega) (cnfBranches_len k m B clauses)]
    exact ⟨htSentBranch B, List.mem_cons_self, rfl⟩
  have hClauseMem : ∀ cIdx < clauses.length, htClauseTrace B cIdx ∈ K.traces := fun cIdx hc ↦ by
    dsimp only [K]
    rw [cnfToTree_eq, mem_traces_starTree_iff (by omega) (cnfBranches_len k m B clauses)]
    refine ⟨htClauseBranch B cIdx, ?_, rfl⟩
    simp only [cnfBranches_eq, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr (Or.inr (Or.inl ⟨cIdx, hc, rfl⟩))
  have hLitMem : ∀ cIdx (hc : cIdx < clauses.length), ∀ l ∈ clauses[cIdx]'hc,
      htLitTrace B cIdx l.1 l.2 (blockOfVar k m l.1) ∈ K.traces := fun cIdx hc l hl ↦ by
    dsimp only [K]
    rw [cnfToTree_eq, mem_traces_starTree_iff (by omega) (cnfBranches_len k m B clauses)]
    refine ⟨htLitBranch B cIdx l.1 l.2 (blockOfVar k m l.1), ?_, rfl⟩
    simp only [cnfBranches_eq, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inr (Or.inr (Or.inr ⟨(clauses[cIdx]'hc, cIdx), ?_, l, hl, rfl⟩))
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hc]
  have hVarLt : ∀ u, (u ∈ ((List.range ((k + 1) * m)).map (Nat.pair 1)) ∨
      ∃ C ∈ clauses, ∃ l ∈ C, l.1 = u) → u < 2 ^ B := by
    rintro u (h1 | ⟨C, hC, l, hl, rfl⟩)
    · simp only [List.mem_map, List.mem_range] at h1
      rcases h1 with ⟨j, hj, rfl⟩
      exact hCert j hj
    · exact hVars C hC l hl
  have hVar_of_at1 : ∀ t ∈ K.traces, htApVar ∈ t 1 →
      ∃ u < 2 ^ B, t = htVarTrace B u := by
    intro t ht h1
    rcases mem_traces_cnfToTree_cases ht with rfl | ⟨u, hu, rfl⟩ | ⟨cIdx, _, rfl⟩ |
      ⟨cIdx, _, l, _, rfl⟩
    · rw [htSentTrace_mem] at h1; exact absurd h1.2 (by decide)
    · exact ⟨u, hVarLt u hu, rfl⟩
    · rw [htClauseTrace_at1] at h1; exact absurd h1 (by decide)
    · rw [htLitTrace_at1] at h1
      cases hs : l.2 <;>
        simp only [hs, htApVar_eq, htApLit_eq, htApPos_eq, htApNeg_eq, htApBlock_eq, ↓reduceIte,
          Bool.false_eq_true] at h1 <;>
        rcases h1 with h | h | h <;> omega
  have hClause_of_at1 : ∀ t ∈ K.traces, htApClause ∈ t 1 →
      ∃ cIdx < clauses.length, t = htClauseTrace B cIdx := by
    intro t ht h1
    rcases mem_traces_cnfToTree_cases ht with rfl | ⟨u, _, rfl⟩ | ⟨cIdx, hc, rfl⟩ |
      ⟨cIdx, _, l, _, rfl⟩
    · rw [htSentTrace_mem] at h1; exact absurd h1.2 (by decide)
    · rw [htVarTrace_at1] at h1; exact absurd h1 (by decide)
    · exact ⟨cIdx, hc, rfl⟩
    · rw [htLitTrace_at1] at h1
      cases hs : l.2 <;>
        simp only [hs, htApClause_eq, htApLit_eq, htApPos_eq, htApNeg_eq, htApBlock_eq, ↓reduceIte,
          Bool.false_eq_true] at h1 <;>
        rcases h1 with h | h | h <;> omega
  have hLit_of_at1 : ∀ t ∈ K.traces, htApLit ∈ t 1 →
      ∃ cIdx, ∃ (hc : cIdx < clauses.length), ∃ l ∈ clauses[cIdx]'hc,
        t = htLitTrace B cIdx l.1 l.2 (blockOfVar k m l.1) := by
    intro t ht h1
    rcases mem_traces_cnfToTree_cases ht with rfl | ⟨u, _, rfl⟩ | ⟨cIdx, _, rfl⟩ |
      ⟨cIdx, hc, l, hl, rfl⟩
    · rw [htSentTrace_mem] at h1; exact absurd h1.2 (by decide)
    · rw [htVarTrace_at1] at h1; exact absurd h1 (by decide)
    · rw [htClauseTrace_at1] at h1; exact absurd h1 (by decide)
    · exact ⟨cIdx, hc, l, hl, rfl⟩
  simp only [htBody_eq, Formula.satisfies_forallTrace, Formula.satisfies_existsTrace,
    Formula.satisfies_qf, hG, satisfies_wrapExFrom, satisfies_wrapAllFrom]
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro hall C hC
    obtain ⟨cIdx, hc, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨tL, htL, ps, hps, hmat_all⟩ := hall (htClauseTrace B cIdx) (hClauseMem cIdx hc)
    let qs0 : Fin (k + 1) → Trace := fun i ↦ (hne i.1 i.2).1.choose
    have hqs0 : ∀ i : Fin (k + 1), qs0 i ∈ Δ (0 + 1 + i.1) := fun i ↦ by
      simpa [Nat.add_comm] using (hne i.1 i.2).1.choose_spec
    have hmat0 := hmat_all qs0 hqs0
    have henv0 := eval_htMatrix_env k (htClauseTrace B cIdx) tL ps qs0 ρ
    have hcAt1 : htApClause ∈ (htClauseTrace B cIdx) 1 := (htClauseTrace_at1 B cIdx _).mpr rfl
    simp only [htMatrix_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
      satisfies_htAt1_iff, satisfies_htSameBit_iff, satisfies_htBigOr, List.mem_map,
      List.mem_range, henv0.1, henv0.2.1, hcAt1, forall_true_left] at hmat0
    rcases hmat0 with ⟨hLitAt1, hSameC, _, ⟨b, hb, rfl⟩, hblk⟩
    obtain ⟨cIdx', hc', l, hl, rfl⟩ := hLit_of_at1 tL htL hLitAt1
    have hcEq : cIdx' = cIdx := nat_eq_of_testBit_lt_ht (lt_trans hc' hClen) (lt_trans hc hClen)
      fun j hj ↦ Bool.eq_iff_iff.mpr <| by
        have h := hSameC (j + 2)
        rw [htLitTrace_clauseBit, htClauseTrace_clauseBit] at h
        simpa [hj] using h
    subst hcEq
    have hltU : l.1 < 2 ^ B := hVars _ (List.getElem_mem hc') l hl
    have hbEq : b = blockOfVar k m l.1 := by
      simp only [QFFormula.satisfies_and, satisfies_htAt1_iff, henv0.2.1, htLitTrace_at1] at hblk
      rcases hblk.1 with h | h | h
      · simp [htApBlock_eq, htApLit_eq] at h; omega
      · cases hs0 : l.2 <;> simp [hs0, htApBlock_eq, htApPos_eq, htApNeg_eq] at h <;> omega
      · simp [htApBlock_eq] at h; omega
    subst hbEq
    rw [Clause.eval_eq_true_iff]
    refine ⟨l, hl, ?_⟩
    cases hs : l.2
    · simp only [decide_eq_false_iff_not]
      intro hmem
      let bIdx : Fin (k + 1) := ⟨blockOfVar k m l.1, blockOfVar_lt k m l.1 hm⟩
      let qs1 : Fin (k + 1) → Trace := Function.update qs0 bIdx (htVarTrace B l.1)
      have hqs1 : ∀ i : Fin (k + 1), qs1 i ∈ Δ (0 + 1 + i.1) := fun i ↦ by
        by_cases hi : i = bIdx
        · subst hi; simpa [qs1, bIdx, Nat.add_comm] using hmem
        · simp [qs1, hi, hqs0 i]
      have hmat1 := hmat_all qs1 hqs1
      have henv1 := eval_htMatrix_env k (htClauseTrace B cIdx')
        (htLitTrace B cIdx' l.1 l.2 (blockOfVar k m l.1)) ps qs1 ρ
      simp only [htMatrix_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
        satisfies_htAt1_iff, satisfies_htSameBit_iff, satisfies_htBigOr, List.mem_map,
        List.mem_range, henv1.1, henv1.2.1, hcAt1, forall_true_left] at hmat1
      rcases hmat1.2.2 with ⟨_, ⟨b', hb', rfl⟩, hblk1⟩
      simp only [QFFormula.satisfies_and, QFFormula.satisfies_or, QFFormula.satisfies_neg,
        satisfies_htAt1_iff, satisfies_htSameBit_iff, henv1.2.1,
        henv1.2.2.1 b' hb', henv1.2.2.2 b' hb'] at hblk1
      have hb'eq : b' = blockOfVar k m l.1 := by
        rw [htLitTrace_at1] at hblk1
        rcases hblk1.1 with h | h | h
        · simp [htApBlock_eq, htApLit_eq] at h; omega
        · simp [hs, htApBlock_eq, htApNeg_eq] at h; omega
        · simp [htApBlock_eq] at h; omega
      subst hb'eq
      rcases hblk1.2 with ⟨hpos, _⟩ | ⟨_, hneg⟩
      · rw [htLitTrace_at1] at hpos
        rcases hpos with h | h | h <;>
          simp [hs, htApPos_eq, htApLit_eq, htApNeg_eq, htApBlock_eq] at h
        omega
      · apply hneg
        have hqEq : qs1 ⟨blockOfVar k m l.1, hb'⟩ = htVarTrace B l.1 := by
          simp [qs1, bIdx]
        rw [hqEq]
        refine ⟨(htVarTrace_at1 B l.1 _).mpr rfl, fun n ↦ ?_⟩
        rw [htLitTrace_varBit, htVarTrace_varBit]
    · simp only [decide_eq_true_eq]
      simp only [QFFormula.satisfies_and, QFFormula.satisfies_or, QFFormula.satisfies_neg,
        satisfies_htAt1_iff, satisfies_htSameBit_iff, henv0.2.1,
        henv0.2.2.1 _ hb, henv0.2.2.2 _ hb] at hblk
      rcases hblk.2 with ⟨_, hpAt1, hpSame⟩ | ⟨hneg, _⟩
      · have hpMem : ps ⟨blockOfVar k m l.1, hb⟩ ∈ Δ (blockOfVar k m l.1 + 1) := by
          simpa [Nat.add_comm] using hps ⟨blockOfVar k m l.1, hb⟩
        have hpK : ps ⟨blockOfVar k m l.1, hb⟩ ∈ K.traces := (hne _ hb).2 hpMem
        obtain ⟨u', hu', hpeq⟩ := hVar_of_at1 _ hpK hpAt1
        have huEq : l.1 = u' := nat_eq_of_testBit_lt_ht hltU hu' fun j hj ↦
          Bool.eq_iff_iff.mpr <| by
          have h := hpSame (j + 2)
          rw [hpeq, htLitTrace_varBit, htVarTrace_varBit] at h
          simpa [hj] using h
        subst huEq
        rwa [← hpeq]
      · rw [htLitTrace_at1] at hneg
        rcases hneg with h | h | h <;>
          simp [hs, htApNeg_eq, htApLit_eq, htApPos_eq, htApBlock_eq] at h
        omega
  · intro heval tC htC
    by_cases hcAt1 : htApClause ∈ tC 1
    · obtain ⟨cIdx, hc, rfl⟩ := hClause_of_at1 tC htC hcAt1
      have hCeval := heval (clauses[cIdx]'hc) (List.getElem_mem hc)
      rw [Clause.eval_eq_true_iff] at hCeval
      rcases hCeval with ⟨l, hl, hleval⟩
      let bStar := blockOfVar k m l.1
      have hbStar : bStar < k + 1 := blockOfVar_lt k m l.1 hm
      have hltU : l.1 < 2 ^ B := hVars _ (List.getElem_mem hc) l hl
      refine ⟨htLitTrace B cIdx l.1 l.2 bStar, hLitMem cIdx hc l hl, ?_⟩
      let ps : Fin (k + 1) → Trace := fun i ↦
        if i.1 = bStar ∧ l.2 = true then htVarTrace B l.1 else (hne i.1 i.2).1.choose
      refine ⟨ps, fun i ↦ ?_, fun qs hqs ↦ ?_⟩
      · simp only [ps]
        split_ifs with hcond
        · rcases hcond with ⟨hi, hs⟩
          simp only [hs, decide_eq_true_eq] at hleval
          simpa [hi, bStar, Nat.add_comm] using hleval
        · simpa [Nat.add_comm] using (hne i.1 i.2).1.choose_spec
      · have henv := eval_htMatrix_env k (htClauseTrace B cIdx)
          (htLitTrace B cIdx l.1 l.2 bStar) ps qs ρ
        simp only [htMatrix_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
          satisfies_htAt1_iff, satisfies_htSameBit_iff, satisfies_htBigOr, List.mem_map,
          List.mem_range, henv.1, henv.2.1]
        intro _
        refine ⟨(htLitTrace_at1 ..).mpr (Or.inl rfl), fun n ↦ ?_, ?_⟩
        · rw [htLitTrace_clauseBit, htClauseTrace_clauseBit]
        · refine ⟨_, ⟨bStar, hbStar, rfl⟩, ?_⟩
          simp only [QFFormula.satisfies_and, QFFormula.satisfies_or, QFFormula.satisfies_neg,
            satisfies_htAt1_iff, satisfies_htSameBit_iff, henv.2.1,
            henv.2.2.1 bStar hbStar, henv.2.2.2 bStar hbStar]
          refine ⟨(htLitTrace_at1 ..).mpr (Or.inr (Or.inr rfl)), ?_⟩
          cases hs : l.2
          · right
            refine ⟨(htLitTrace_at1 ..).mpr (Or.inr (Or.inl (by simp))), ?_⟩
            rintro ⟨hqAt1, hqSame⟩
            have hqMem : qs ⟨bStar, hbStar⟩ ∈ Δ (bStar + 1) := by
              simpa [Nat.add_comm] using hqs ⟨bStar, hbStar⟩
            have hqK : qs ⟨bStar, hbStar⟩ ∈ K.traces := (hne bStar hbStar).2 hqMem
            obtain ⟨u', hu', hqeq⟩ := hVar_of_at1 _ hqK hqAt1
            have huEq : l.1 = u' := nat_eq_of_testBit_lt_ht hltU hu' fun j hj ↦
              Bool.eq_iff_iff.mpr <| by
                have h := hqSame (j + 2)
                rw [hqeq, htLitTrace_varBit, htVarTrace_varBit] at h
                simpa [hj] using h
            subst huEq
            simp only [hs, decide_eq_false_iff_not] at hleval
            exact hleval (hqeq ▸ hqMem)
          · left
            have hpEq : ps ⟨bStar, hbStar⟩ = htVarTrace B l.1 := by simp [ps, hs]
            rw [hpEq]
            refine ⟨(htLitTrace_at1 ..).mpr (Or.inr (Or.inl (by simp))),
              (htVarTrace_at1 B l.1 _).mpr rfl, fun n ↦ ?_⟩
            rw [htLitTrace_varBit, htVarTrace_varBit]
    · refine ⟨htSentTrace B, hSentMem, fun i ↦ (hne i.1 i.2).1.choose,
        fun i ↦ by simpa [Nat.add_comm] using (hne i.1 i.2).1.choose_spec, fun qs _ ↦ ?_⟩
      have henv := eval_htMatrix_env k tC (htSentTrace B)
        (fun i ↦ (hne i.1 i.2).1.choose) qs ρ
      simp only [htMatrix_eq, QFFormula.satisfies_imp, satisfies_htAt1_iff, henv.1]
      intro hcontra; exact absurd hcontra hcAt1

/-! ### Bridging `AltNonempty` to `Alternation` on Cook–Levin Tableaux -/

private noncomputable def decodeBlock (B m b : ℕ) (A : Set Trace) : List Bool :=
  (List.range m).map fun j ↦ by classical exact decide (htVarTrace B (Nat.pair 1 (b * m + j)) ∈ A)

private def encodeBlock (B m b : ℕ) (u : List Bool) : Set Trace :=
  { htSentTrace B } ∪
    { t | ∃ j < m, u[j]? = some true ∧ t = htVarTrace B (Nat.pair 1 (b * m + j)) }

private theorem length_decodeBlock (B m b : ℕ) (A : Set Trace) :
    (decodeBlock B m b A).length = m := by
  simp [decodeBlock]

private theorem encodeBlock_nonempty (B m b : ℕ) (u : List Bool) :
    (encodeBlock B m b u).Nonempty :=
  ⟨htSentTrace B, Or.inl rfl⟩

private theorem mem_encodeBlock_var_iff {k m B b j : ℕ} (hCert : ∀ i < (k + 1) * m,
    Nat.pair 1 i < 2 ^ B) (hb : b < k + 1) (hj : j < m) {u : List Bool} (hu : u.length = m) :
    htVarTrace B (Nat.pair 1 (b * m + j)) ∈ encodeBlock B m b u ↔ u[j]'(by omega) = true := by
  simp only [encodeBlock, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨j', hj', hget, heq⟩)
    · exact absurd h.symm (htSentTrace_ne_htVarTrace B _)
    · have hij1 : b * m + j < (k + 1) * m := by nlinarith
      have hij2 : b * m + j' < (k + 1) * m := by nlinarith
      have hp := htVarTrace_injective (hCert _ hij1) (hCert _ hij2) heq
      have hjeq : j = j' := by
        have := (Nat.pair_eq_pair.mp hp).2
        omega
      subst hjeq
      rw [List.getElem?_eq_getElem (by omega)] at hget
      exact Option.some.inj hget
  · intro htrue
    right
    exact ⟨j, hj, by rw [List.getElem?_eq_getElem (by omega), htrue], rfl⟩

private theorem decodeBlock_encodeBlock {k m B b : ℕ}
    (hCert : ∀ i < (k + 1) * m, Nat.pair 1 i < 2 ^ B) (hb : b < k + 1)
    {u : List Bool} (hu : u.length = m) :
    decodeBlock B m b (encodeBlock B m b u) = u := by
  classical
  apply List.ext_getElem (by simp [decodeBlock, hu])
  intro j hj1 hj2
  simp only [decodeBlock, List.getElem_map, List.getElem_range]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact mem_encodeBlock_var_iff hCert hb (by omega) hu

private theorem encodeBlock_subset_cnfToTree {k m B b : ℕ} {clauses : RawCNF}
    (hb : b < k + 1) (u : List Bool) :
    encodeBlock B m b u ⊆ (cnfToTree k m B clauses).traces := by
  intro t ht
  rw [cnfToTree_eq, mem_traces_starTree_iff (by omega) (cnfBranches_len k m B clauses)]
  rcases ht with rfl | ⟨j, hj, _, rfl⟩
  · exact ⟨htSentBranch B, List.mem_cons_self, rfl⟩
  · refine ⟨htVarBranch B (Nat.pair 1 (b * m + j)), ?_, rfl⟩
    simp only [cnfBranches_eq, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    refine Or.inr (Or.inl ⟨Nat.pair 1 (b * m + j), Or.inl ⟨b * m + j, by nlinarith, rfl⟩, rfl⟩)

private theorem cnf_eval_congr {α : Type*} {φ : CNF α} {σ₁ σ₂ : α → Bool}
    (h : ∀ C ∈ φ, ∀ l ∈ C, σ₁ l.1 = σ₂ l.1) : φ.eval σ₁ = φ.eval σ₂ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  refine forall₂_congr fun C hC ↦ ?_
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  refine exists_congr fun l ↦ and_congr_right fun hl ↦ ?_
  simp [h C hC l hl]

private theorem altNonempty_bridge {tapes : ℕ} {State : Type} [Fintype State]
    (k m B : ℕ) (hm : 1 ≤ m) (tab : CNF (CookLevin.Var tapes State))
    (hClen : tab.length < 2 ^ B)
    (hCert : ∀ j < (k + 1) * m, Nat.pair 1 j < 2 ^ B)
    (hVars : ∀ C ∈ tab, ∀ l ∈ C, l.1.index < 2 ^ B)
    (P : List Bool → Prop)
    (hP : ∀ w : List Bool, w.length = (k + 1) * m →
      ((if k % 2 = 0 then
          ∃ τ : CookLevin.Var tapes State → Bool,
            CookLevin.certWord τ ((k + 1) * m) = w ∧ tab.eval τ = true
        else
          ¬ ∃ τ : CookLevin.Var tapes State → Bool,
            CookLevin.certWord τ ((k + 1) * m) = w ∧ tab.eval τ = true) ↔ P w)) :
    let clauses : RawCNF := tab.map (·.map fun l ↦ (l.1.index, l.2))
    let K := cnfToTree k m B clauses
    Formula.models K (phiSigmaTree k) ↔
      Alternation true (List.replicate (k + 1) m) P := by
  classical
  dsimp only
  let clauses : RawCNF := tab.map (·.map fun l ↦ (l.1.index, l.2))
  let K := cnfToTree k m B clauses
  have hClen' : clauses.length < 2 ^ B := by simpa [clauses] using hClen
  have hVars' : ∀ C ∈ clauses, ∀ l ∈ C, l.1 < 2 ^ B := by
    intro C hC l hl
    simp only [clauses, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩
    simp only [List.mem_map] at hl
    rcases hl with ⟨l₀, hl₀, rfl⟩
    exact hVars C₀ hC₀ l₀ hl₀
  have hft : (if k % 2 = 0 then htBody k else (htBody k).dual).freeTraceVars = [] := by
    split_ifs <;> simp [freeTraceVars_dual, freeTraceVars_htBody]
  simp only [Formula.models_iff, phiSigmaTree_eq]
  change Formula.satisfies K.traces Formula.emptyTraceEnv (Formula.initSetEnv K.traces)
    (wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1)
      (if k % 2 = 0 then htBody k else (htBody k).dual))) ↔ _
  rw [satisfies_wrapSO_wrapNonempty_iff K.traces Formula.emptyTraceEnv
      (Formula.initSetEnv K.traces) 0 (k + 1) _ hft]
  let evalOf : (ℕ → Set Trace) → Prop := fun Δ ↦
    let σ : ℕ → Bool := fun u ↦ decide (htVarTrace B u ∈ Δ (blockOfVar k m u + 1))
    if k % 2 = 0 then tab.eval (fun v ↦ σ v.index) = true
    else ¬ (tab.eval (fun v ↦ σ v.index) = true)
  have hcongr :
      AltNonempty K.traces 0 (k + 1)
          (fun Δ' ↦ Formula.satisfies K.traces Formula.emptyTraceEnv Δ'
            (if k % 2 = 0 then htBody k else (htBody k).dual))
          (Formula.initSetEnv K.traces) ↔
        AltNonempty K.traces 0 (k + 1) evalOf (Formula.initSetEnv K.traces) := by
    refine altNonempty_congr fun Δ' hne hle ↦ ?_
    have hG : Δ' globalSetVar = K.traces := by
      have := hle 0 le_rfl
      simpa [Formula.initSetEnv_apply, globalSetVar_eq] using this
    have hne' : ∀ b < k + 1, (Δ' (b + 1)).Nonempty ∧ Δ' (b + 1) ⊆ K.traces := fun b hb ↦ by
      simpa [Nat.add_comm] using hne b hb
    have hEvalEq :
        CNF.eval (fun u ↦ decide (htVarTrace B u ∈ Δ' (blockOfVar k m u + 1))) clauses =
          tab.eval (fun v ↦ decide (htVarTrace B v.index ∈ Δ' (blockOfVar k m v.index + 1))) := by
      rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
      simp only [clauses, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun C _ ↦ ?_
      rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
      simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, hle⟩; exact ⟨l, hl, hle⟩
      · rintro ⟨l, hl, hle⟩; exact ⟨(l.1.index, l.2), ⟨l, hl, rfl⟩, hle⟩
    split_ifs with hk
    · rw [satisfies_htBody_cnfToTree_iff hm hClen' hCert hVars' hG hne', hEvalEq]
      simp only [evalOf, hk, ↓reduceIte]
    · rw [Formula.satisfies_dual_iff,
        satisfies_htBody_cnfToTree_iff hm hClen' hCert hVars' hG hne', hEvalEq]
      simp only [evalOf, hk, ↓reduceIte]
  rw [hcongr]
  let prefWord : ℕ → (ℕ → Set Trace) → List Bool := fun b Δ ↦
    ((List.range b).map fun i ↦ decodeBlock B m i (Δ (i + 1))).flatten
  have hPrefLen : ∀ b Δ, (prefWord b Δ).length = b * m := fun b Δ ↦ by
    simp only [prefWord]
    rw [length_flatten_eq_mul (L := m) (fun l hl ↦ by
      simp only [List.mem_map] at hl
      rcases hl with ⟨i, _, rfl⟩
      exact length_decodeBlock B m i _)]
    simp
  have hPrefSucc : ∀ b Δ A,
      prefWord (b + 1) (Function.update Δ (b + 1) A) = prefWord b Δ ++ decodeBlock B m b A := by
    intro b Δ A
    simp only [prefWord, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, Function.update_self]
    congr 2
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    rw [Function.update_of_ne (by omega)]
  have hPrefGet : ∀ b Δ (j : ℕ) (hj : j < b * m),
      (prefWord b Δ)[j]'(by rw [hPrefLen]; exact hj) =
        decide (htVarTrace B (Nat.pair 1 j) ∈ Δ (j / m + 1)) := by
    intro b Δ j hj
    have hq : j / m < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj
    have hr : j % m < m := Nat.mod_lt j (by omega)
    have hdiv : (j / m) * m + j % m = j := by simpa [Nat.mul_comm] using Nat.div_add_mod j m
    simp only [prefWord]
    have hget := getElem_flatten_uniform
      (ls := (List.range b).map fun i ↦ decodeBlock B m i (Δ (i + 1))) (L := m)
      (fun l hl ↦ by
        simp only [List.mem_map] at hl
        rcases hl with ⟨i, _, rfl⟩
        exact length_decodeBlock B m i _)
      (i := j / m) (j := j % m) (by simpa using hq) hr
    simp only [hdiv, List.getElem_map, List.getElem_range, decodeBlock] at hget
    exact hget
  suffices hmain : ∀ r b (hbr : b + r = k) (Δ : ℕ → Set Trace),
      AltNonempty K.traces b (r + 1) evalOf Δ ↔
        Alternation (decide (b % 2 = 0)) (List.replicate (r + 1) m)
          (fun rest ↦ P (prefWord b Δ ++ rest)) by
    simpa [prefWord] using hmain k 0 (Nat.zero_add k) (Formula.initSetEnv K.traces)
  intro r
  induction r with
  | zero =>
    intro b hbr Δ
    have hbk : b = k := by omega
    subst b
    have hFinal : ∀ (Δ' : ℕ → Set Trace), (∀ i < k, Δ' (i + 1) = Δ (i + 1)) →
        ((∃ A ⊆ K.traces, A.Nonempty ∧
          tab.eval (fun v ↦ decide (htVarTrace B v.index ∈
            Function.update Δ' (k + 1) A (blockOfVar k m v.index + 1))) = true) ↔
        ∃ u : List Bool, u.length = m ∧
          ∃ τ : CookLevin.Var tapes State → Bool,
            CookLevin.certWord τ ((k + 1) * m) = prefWord k Δ ++ u ∧ tab.eval τ = true) := by
      intro Δ' hΔ'
      constructor
      · rintro ⟨A, _, _, heval⟩
        let τ : CookLevin.Var tapes State → Bool := fun v ↦
          decide (htVarTrace B v.index ∈ Function.update Δ' (k + 1) A (blockOfVar k m v.index + 1))
        refine ⟨decodeBlock B m k A, length_decodeBlock B m k A, τ, ?_, heval⟩
        apply List.ext_getElem
        · simp [CookLevin.length_certWord, hPrefLen, length_decodeBlock]; ring
        · intro j hj1 hj2
          simp only [CookLevin.certWord, List.getElem_map, List.getElem_range]
          have hj : j < (k + 1) * m := by simpa [CookLevin.length_certWord] using hj1
          have hblk : blockOfVar k m (CookLevin.Var.cert (k := tapes) (State := State) j).index =
              j / m :=
            blockOfVar_pair_one hm hj
          by_cases hlt : j < k * m
          · rw [List.getElem_append_left (by rw [hPrefLen]; exact hlt), hPrefGet k Δ j hlt]
            have hdiv : j / m < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
            simp only [τ, hblk, Function.update_of_ne (by omega : j / m + 1 ≠ k + 1),
              hΔ' (j / m) hdiv]
            rfl
          · rw [List.getElem_append_right (by rw [hPrefLen]; omega)]
            simp only [hPrefLen, decodeBlock, List.getElem_map, List.getElem_range]
            have hdiv : j / m = k := by
              have h1 : k ≤ j / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              have h2 : j / m < k + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj
              omega
            have hj_eq : k * m + (j - k * m) = j := by omega
            simp only [τ, hblk, hdiv, Function.update_self, hj_eq]
            rfl
      · rintro ⟨u, hu, τ, hcert, heval⟩
        let A : Set Trace :=
          { htSentTrace B } ∪
          { t | ∃ v : CookLevin.Var tapes State,
              blockOfVar k m v.index = k ∧ τ v = true ∧
              (v.index ∈ ((List.range ((k + 1) * m)).map (Nat.pair 1)) ∨
                ∃ C ∈ tab, ∃ l ∈ C, l.1 = v) ∧
              t = htVarTrace B v.index }
        have hAK : A ⊆ K.traces := by
          intro t ht
          dsimp only [K]
          rw [cnfToTree_eq, mem_traces_starTree_iff (by omega) (cnfBranches_len k m B clauses)]
          rcases ht with rfl | ⟨v, _, _, hvmem, rfl⟩
          · exact ⟨htSentBranch B, List.mem_cons_self, rfl⟩
          · refine ⟨htVarBranch B v.index, ?_, rfl⟩
            simp only [cnfBranches_eq, List.mem_cons, List.mem_append, List.mem_map,
              List.mem_flatten, clauses]
            refine Or.inr (Or.inl ⟨v.index, ?_, rfl⟩)
            rcases hvmem with h1 | ⟨C, hC, l, hl, rfl⟩
            · exact Or.inl (List.mem_map.mp h1)
            · right
              exact ⟨(l.1.index, l.2), ⟨C.map (fun x ↦ (x.1.index, x.2)),
                ⟨C, hC, rfl⟩, List.mem_map_of_mem hl⟩, rfl⟩
        refine ⟨A, hAK, ⟨htSentTrace B, Or.inl rfl⟩, ?_⟩
        rw [← heval]
        refine cnf_eval_congr fun C hC l hl ↦ ?_
        have hlt_v : l.1.index < 2 ^ B := hVars C hC l hl
        by_cases hblk : blockOfVar k m l.1.index = k
        · rw [hblk, Function.update_self, Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, A, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          constructor
          · rintro (h | ⟨v', _, hτ', hv'mem, heq⟩)
            · exact absurd h.symm (htSentTrace_ne_htVarTrace B _)
            · have hlt_v' : v'.index < 2 ^ B := by
                rcases hv'mem with h1 | ⟨C', hC', l', hl', rfl⟩
                · simp only [List.mem_map, List.mem_range] at h1
                  rcases h1 with ⟨j, hj, hj_eq⟩
                  rw [← hj_eq]; exact hCert j hj
                · exact hVars C' hC' l' hl'
              have hveq : l.1 = v' :=
                CookLevin.Var.index_injective (htVarTrace_injective hlt_v hlt_v' heq)
              rwa [hveq]
          · intro hτ
            right
            exact ⟨l.1, hblk, hτ, Or.inr ⟨C, hC, l, hl, rfl⟩, rfl⟩
        · have hlt_k : blockOfVar k m l.1.index < k := by
            have := blockOfVar_lt k m l.1.index hm; omega
          cases hv : l.1 with
          | holds t φ =>
            rw [hv] at hblk
            exact absurd (blockOfVar_pair_zero k m _) hblk
          | cert j =>
            rw [hv] at hblk hlt_k
            have hj_lt : j < k * m := by
              by_contra hge
              by_cases hj_all : j < (k + 1) * m
              · change blockOfVar k m (Nat.pair 1 j) < k at hlt_k
                rw [blockOfVar_pair_one hm hj_all] at hlt_k
                have : k ≤ j / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
                omega
              · simp [blockOfVar_eq, CookLevin.Var.index, hj_all] at hblk
            have hj_all : j < (k + 1) * m := by nlinarith
            have hblk_eq : blockOfVar k m
                (CookLevin.Var.cert (k := tapes) (State := State) j).index = j / m :=
              blockOfVar_pair_one hm hj_all
            have hget_c : (prefWord k Δ ++ u)[j]'(by
                rw [← hcert, CookLevin.length_certWord]; exact hj_all) = τ (.cert j) := by
              have h1 := congrArg (·[j]?) hcert
              rw [List.getElem?_eq_getElem (by simp [CookLevin.length_certWord, hj_all]),
                List.getElem?_eq_getElem (by rw [← hcert, CookLevin.length_certWord]; exact hj_all)]
                at h1
              simpa [CookLevin.certWord] using (Option.some.inj h1).symm
            rw [List.getElem_append_left (by rw [hPrefLen]; exact hj_lt),
              hPrefGet k Δ j hj_lt] at hget_c
            rw [hblk_eq, Function.update_of_ne (by omega), hΔ' (j / m) (by omega)]
            exact hget_c
    simp only [AltNonempty_succ, AltNonempty_zero, List.replicate_succ, List.replicate_zero]
    split_ifs with hk
    · simp only [hk, decide_true, evalOf, ↓reduceIte]
      rw [hFinal Δ (fun _ _ ↦ rfl)]
      refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
      have hlen : (prefWord k Δ ++ u).length = (k + 1) * m := by
        simp [hPrefLen, hu]; ring
      simpa [hk] using hP (prefWord k Δ ++ u) hlen
    · simp only [hk, decide_false, evalOf, ↓reduceIte]
      have hnot_iff :
          (∀ A ⊆ K.traces, A.Nonempty →
            ¬ tab.eval (fun v ↦ decide (htVarTrace B v.index ∈
              Function.update Δ (k + 1) A (blockOfVar k m v.index + 1))) = true) ↔
          ¬ ∃ A ⊆ K.traces, A.Nonempty ∧
            tab.eval (fun v ↦ decide (htVarTrace B v.index ∈
              Function.update Δ (k + 1) A (blockOfVar k m v.index + 1))) = true := by
        push Not; rfl
      rw [hnot_iff, hFinal Δ (fun _ _ ↦ rfl)]
      push Not
      refine forall₂_congr fun u hu ↦ ?_
      have hlen : (prefWord k Δ ++ u).length = (k + 1) * m := by
        simp [hPrefLen, hu]; ring
      have hPu := hP (prefWord k Δ ++ u) hlen
      simp only [hk, ↓reduceIte] at hPu
      push Not at hPu
      simpa [Alternation] using hPu
  | succ r ih =>
    intro b hbr Δ
    have hbk : b < k + 1 := by omega
    rw [AltNonempty_succ, List.replicate_succ]
    by_cases hb : b % 2 = 0
    · simp only [hb, ↓reduceIte, decide_true, alternation_true_cons]
      have hmod1 : decide ((b + 1) % 2 = 0) = false := by simp [show (b + 1) % 2 ≠ 0 by omega]
      constructor
      · rintro ⟨A, hAK, hAne, hrest⟩
        rw [ih (b + 1) (by omega), hmod1, hPrefSucc] at hrest
        refine ⟨decodeBlock B m b A, length_decodeBlock B m b A, ?_⟩
        simpa [List.append_assoc] using hrest
      · rintro ⟨u, hu, hrest⟩
        refine ⟨encodeBlock B m b u, encodeBlock_subset_cnfToTree hbk u,
          encodeBlock_nonempty B m b u, ?_⟩
        rw [ih (b + 1) (by omega), hmod1, hPrefSucc, decodeBlock_encodeBlock hCert hbk hu]
        simpa [List.append_assoc] using hrest
    · simp only [hb, ↓reduceIte, decide_false, alternation_false_cons]
      have hmod1 : decide ((b + 1) % 2 = 0) = true := by simp [show (b + 1) % 2 = 0 by omega]
      constructor
      · intro hall u hu
        have hrest := hall (encodeBlock B m b u) (encodeBlock_subset_cnfToTree hbk u)
          (encodeBlock_nonempty B m b u)
        rw [ih (b + 1) (by omega), hmod1, hPrefSucc, decodeBlock_encodeBlock hCert hbk hu] at hrest
        simpa [List.append_assoc] using hrest
      · intro hall A hAK hAne
        rw [ih (b + 1) (by omega), hmod1, hPrefSucc]
        have hrest := hall (decodeBlock B m b A) (length_decodeBlock B m b A)
        simpa [List.append_assoc] using hrest

/-! ### Theorem `proofs:hierarchycomplete:complete` -/

private theorem nat_pair_one_mono {a b : ℕ} (h : a ≤ b) : Nat.pair 1 a ≤ Nat.pair 1 b := by
  simp only [Nat.pair]
  split_ifs <;> nlinarith

private theorem elem_le_encList_length {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  calc (enc x).length
      ≤ (l.map fun a ↦ (enc a).length).sum := List.le_sum_of_mem (List.mem_map_of_mem hx)
    _ ≤ (encList enc l).length := sum_length_le_length_encList enc l

private theorem length_le_encList_length {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem pos_verifier {α : Type} {enc : α ↪ List Bool} {A : Set α} {i : ℕ}
    (hA : A ∈ SigmaP i enc) :
    ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      (∀ n, 1 ≤ p.eval n) ∧ ComputableInPolyTime V (encPair enc encBits) encBool ∧
      ∀ a, a ∈ A ↔ Alternation true (List.replicate i (p.eval (enc a).length))
        (fun w ↦ V (a, w) = true) := by
  obtain ⟨p, V, hV, hAV⟩ := exists_replicate_of_mem_SigmaP hA
  let p' := p + 1
  let trim (x : α × List Bool) :=
    trimUniformBlocks (List.replicate i p) (enc x.1).length (p'.eval (enc x.1).length) x.2
  have hn : ComputableInPolyTime (fun x : α × List Bool ↦ (enc x.1).length)
      (encPair enc encBits) encUnary :=
    (ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst _ _)
  refine ⟨p', fun x ↦ V (x.1, trim x), fun _ ↦ by simp [p'],
    hV.comp ((ComputableInPolyTime.fst _ _).prod (computableInPolyTime_trimUniformBlocks _ hn
      ((ComputableInPolyTime.unary_eval p').comp hn) (ComputableInPolyTime.snd _ _))), fun a ↦ ?_⟩
  rw [hAV a]
  simpa only [List.length_replicate, List.map_replicate, trim] using
    (alternation_trimUniformBlocks (q := true) (ps := List.replicate i p) (n := (enc a).length)
      (M := p'.eval (enc a).length) (P := fun w ↦ V (a, w) = true) fun p₀ hp₀ ↦ by
        obtain rfl := List.eq_of_mem_replicate hp₀
        simp [p']).symm

private theorem computableInPolyTime_size_of_unary {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).size) enc encUnary :=
  (ComputableInPolyTime.length_bits.comp
    (ComputableInPolyTime.natBits.comp (ComputableInPolyTime.unary_to_binary.comp hf))).of_enc_eq
    fun a ↦ congrArg encUnary (by simp [Nat.size_eq_bits_len])

/-- Every language in `Σ^p_{k+1}` reduces in polynomial time to `MCHyper2Tree (phiSigmaTree k)`
via a reduction whose outputs are always tree-shaped (supporting both `Σ^p_{k+1}`-hardness and
dual `Π^p_{k+1}`-hardness). -/
theorem exists_tree_reduction (k : ℕ) {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ SigmaP (k + 1) enc) :
    ∃ f : α → KripkeStructure, ComputableInPolyTime f enc encKripke ∧
      ∀ a, (f a).IsTreeShaped ∧ (a ∈ A ↔ f a ∈ MCHyper2Tree (phiSigmaTree k)) := by
  obtain ⟨p, V, hp, hV, hAV⟩ := pos_verifier hA
  let lastEx : Bool := decide (k % 2 = 0)
  let W (x : α × List Bool) : Bool := if lastEx then V x else !(V x)
  have hW : ComputableInPolyTime W (encPair enc encBits) encBool := by
    unfold W
    cases lastEx
    · exact ComputableInPolyTime.bool_not.comp hV
    · exact hV
  obtain ⟨c, d, tapes, State, hfin, tm, htm⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime hW
  let _ : Fintype State := Fintype.ofFinite State
  classical
  let m (a : α) : ℕ := p.eval (enc a).length
  let L (a : α) : ℕ := (k + 1) * m a
  let time (a : α) : ℕ := c * (2 * (enc a).length + 1 + L a + 1) ^ d
  let params (a : α) : List Bool × ℕ × ℕ := (frame (enc a), (L a, time a))
  let tab : α → CNF (CookLevin.Var tapes State) :=
    (fun q : List Bool × ℕ × ℕ ↦ CookLevin.tableau tm q.1 q.2.1 q.2.2) ∘ params
  let rawCl (a : α) : RawCNF := (tab a).map (·.map fun l ↦ (l.1.index, l.2))
  let bound : α → ℕ :=
    fun a ↦ (((fun x ↦ (encRawCNF x).length) ∘ rawCl) a + Nat.pair 1 (L a)) + 1
  let B : α → ℕ := fun a ↦ (bound a).size
  let inp (a : α) : (ℕ × ℕ) × RawCNF := ((m a, B a), rawCl a)
  let red : α → KripkeStructure := (fun q : (ℕ × ℕ) × RawCNF ↦ cnfToTree k q.1.1 q.1.2 q.2) ∘ inp
  refine ⟨red, ?_, fun a ↦ ?_⟩
  · have hLen : ComputableInPolyTime (fun a : α ↦ (enc a).length) enc encUnary :=
      ComputableInPolyTime.encoding_length enc
    have hM : ComputableInPolyTime m enc encUnary :=
      (ComputableInPolyTime.unary_eval p).comp hLen
    have hL : ComputableInPolyTime L enc encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (k + 1)) hM
    have hTime : ComputableInPolyTime time enc encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c)
        ((ComputableInPolyTime.unary_pow d).comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hLen)
                (ComputableInPolyTime.const 1))
              hL)
            (ComputableInPolyTime.const 1)))
    have hFrame : ComputableInPolyTime (fun a : α ↦ frame (enc a)) enc encBits :=
      ComputableInPolyTime.bitsFrame enc
    have hParams : ComputableInPolyTime params enc (encPair encBits (encPair encUnary encUnary)) :=
      hFrame.prod (hL.prod hTime)
    have hTab : ComputableInPolyTime tab enc
        (encCNFOver (CookLevin.encVar (k := tapes) (State := State))) :=
      (CookLevin.computableInPolyTime_tableau tm).comp hParams
    have hRaw : ComputableInPolyTime rawCl enc encRawCNF := by
      refine hTab.of_enc_eq fun a ↦ ?_
      simp only [rawCl, encRawCNF_eq, encCNFOver]
      have hmap : ∀ (l : List (Clause (CookLevin.Var tapes State))),
          encList (encList (encPair encUnary encBool))
            (l.map (·.map fun x ↦ (x.1.index, x.2))) =
          encList (encList (encPair CookLevin.encVar encBool)) l := by
        intro l
        induction l with
        | nil => rfl
        | cons C Cs ih =>
          simp only [List.map_cons, encList_cons, ih]
          congr 2
          induction C with
          | nil => rfl
          | cons x xs ihx =>
            simp only [List.map_cons, encList_cons, ihx]
            rfl
      exact hmap (tab a)
    have hRawLen : ComputableInPolyTime ((fun x ↦ (encRawCNF x).length) ∘ rawCl) enc encUnary :=
      (ComputableInPolyTime.encoding_length encRawCNF).comp hRaw
    have hPairL : ComputableInPolyTime (fun a : α ↦ Nat.pair 1 (L a)) enc encUnary :=
      ComputableInPolyTime.unary_pair.comp ((ComputableInPolyTime.const 1).prod hL)
    have hBound : ComputableInPolyTime bound enc encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hRawLen hPairL) (ComputableInPolyTime.const 1)
    have hB : ComputableInPolyTime B enc encUnary :=
      computableInPolyTime_size_of_unary hBound
    have hInp : ComputableInPolyTime inp enc (encPair (encPair encUnary encUnary) encRawCNF) :=
      (hM.prod hB).prod hRaw
    exact (computableInPolyTime_cnfToTree k).comp hInp
  · have hTree : (red a).IsTreeShaped := cnfToTree_isTreeShaped k (m a) (B a) (rawCl a)
    refine ⟨hTree, ?_⟩
    simp only [mem_mcHyper2Tree_iff, hTree, true_and]
    have hClen : (tab a).length < 2 ^ B a := by
      have h1 : (tab a).length = (rawCl a).length := by simp [rawCl]
      have h2 : (rawCl a).length ≤ (encRawCNF (rawCl a)).length :=
        length_le_encList_length _ (rawCl a)
      exact lt_of_le_of_lt (by dsimp only [bound, Function.comp_apply]; omega) (Nat.lt_size_self _)
    have hCert : ∀ j < (k + 1) * m a, Nat.pair 1 j < 2 ^ B a := fun j hj ↦ by
      have h1 : Nat.pair 1 j ≤ Nat.pair 1 (L a) := nat_pair_one_mono (le_of_lt hj)
      exact lt_of_le_of_lt (by dsimp only [bound, Function.comp_apply]; omega) (Nat.lt_size_self _)
    have hVars : ∀ C ∈ tab a, ∀ l ∈ C, l.1.index < 2 ^ B a := by
      intro C hC l hl
      have hC' : C.map (fun x ↦ (x.1.index, x.2)) ∈ rawCl a := List.mem_map_of_mem hC
      have hl' : (l.1.index, l.2) ∈ C.map (fun x ↦ (x.1.index, x.2)) := List.mem_map_of_mem hl
      have h1 : (encPair encUnary encBool (l.1.index, l.2)).length ≤
          (encList (encPair encUnary encBool) (C.map (fun x ↦ (x.1.index, x.2)))).length :=
        elem_le_encList_length (encPair encUnary encBool) hl'
      have h2 : (encList (encPair encUnary encBool) (C.map (fun x ↦ (x.1.index, x.2)))).length ≤
          (encRawCNF (rawCl a)).length :=
        elem_le_encList_length (encList (encPair encUnary encBool)) hC'
      have h3 : l.1.index ≤ (encPair encUnary encBool (l.1.index, l.2)).length := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      exact lt_of_le_of_lt (by dsimp only [bound, Function.comp_apply]; omega) (Nat.lt_size_self _)
    rw [hAV a]
    symm
    exact altNonempty_bridge k (m a) (B a) (hp (enc a).length) (tab a) hClen hCert hVars
      (fun w ↦ V (a, w) = true) fun w hw ↦ by
        have hw' : w.length = L a := hw
        have hrun := (htm (a, w)).runFrom_initCfg
        have hlen : (encPair enc encBits (a, w)).length = 2 * (enc a).length + 1 + L a := by
          simp only [length_encPair, encBits_apply, hw, L]
        rw [hlen, encPair_apply, encBits_apply] at hrun
        have hbase : (∃ τ : CookLevin.Var tapes State → Bool,
            CookLevin.certWord τ (L a) = w ∧ (tab a).eval τ = true) ↔ W (a, w) = true := by
          rw [← hw', show tab a = CookLevin.tableau tm (frame (enc a)) w.length (time a) by
              simp [tab, params, hw', L],
            CookLevin.exists_eval_tableau_iff,
            show time a = c * (2 * (enc a).length + 1 + L a + 1) ^ d from rfl, hrun.2]
          simpa only [encBool_apply, List.cons.injEq, and_true] using and_iff_right hrun.1
        split_ifs with hk
        · have hle : lastEx = true := by simp [lastEx, hk]
          simpa [W, hle] using hbase
        · have hle : lastEx = false := by simp [lastEx, hk]
          rw [hbase]
          simp [W, hle]

/-- **Theorem `proofs:hierarchycomplete:complete` (`Σ_k` case, `main.tex:669-773`)**:
`MCHyper2Tree (phiSigmaTree k)` is `Σ^p_{k+1}`-complete for every `k : ℕ`. -/
theorem mcHyper2Tree_sigmaPComplete (k : ℕ) :
    SigmaPComplete (k + 1) encKripke (MCHyper2Tree (phiSigmaTree k)) :=
  ⟨mcHyper2Tree_sigmaK_mem_SigmaP k (phiSigmaTree k) (phiSigmaTree_isSigmaK k).1,
    fun {_ _ _} hA ↦
      let ⟨f, hf, hred⟩ := exists_tree_reduction k hA
      ⟨f, hf, fun a ↦ (hred a).2⟩⟩

/-- **Theorem `proofs:hierarchycomplete:complete` (`Π_k` case, `main.tex:669-773`)**:
`MCHyper2Tree (phiPiTree k)` is `Π^p_{k+1}`-complete for every `k : ℕ`. -/
theorem mcHyper2Tree_piPComplete (k : ℕ) :
    PiPComplete (k + 1) encKripke (MCHyper2Tree (phiPiTree k)) := by
  refine ⟨mcHyper2Tree_piK_mem_PiP k (phiPiTree k) (phiPiTree_isPiK k).1, ?_⟩
  intro α enc A hA
  have hAc : Aᶜ ∈ SigmaP (k + 1) enc := compl_mem_SigmaP_of_mem_PiP hA
  obtain ⟨f, hf, hred⟩ := exists_tree_reduction k hAc
  refine ⟨f, hf, fun a ↦ ?_⟩
  have hTree := (hred a).1
  have hiff := (hred a).2
  rw [phiPiTree_eq, mcHyper2Tree_dual_iff (phiSigmaTree k) hTree, ← hiff]
  simp

end Papers.arxiv_2601_12361
