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

public import Papers.arxiv_2601_12361.ExpHierarchyEval
public import Papers.arxiv_2601_12361.ExpHierarchyUpper
public import Papers.arxiv_2601_12361.SuccinctDAGPolyTime
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Assembly
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Circuit
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential-Hierarchy Completeness for Hyper²LTL on Acyclic Structures (Section 6)

This module proves **Theorem `proofs:exphierarchy:complete`** (`main.tex:806-830`) of
`arXiv:2601.12361`: for every `k : ℕ`, the data-complexity model-checking problem
`MCHyper2Acyclic (phiSigmaAcyclic k)` is `Σ^{EXP}_{k+1}`-complete and
`MCHyper2Acyclic (phiPiAcyclic k)` is `Π^{EXP}_{k+1}`-complete under polynomial-time many-one
reductions.

## Main definitions

* `ehBlockSpec`: bit-mask specification identifying input-variable block `b` inside a
  succinct-tableau 3-CNF over `Tableau.inputLabel` indices.

## Main results

* `mcHyper2Acyclic_sigmaEXPHard`, `mcHyper2Acyclic_sigmaEXPComplete`:
  **Theorem `proofs:exphierarchy:complete` (`Σ_k` / `Σ^{EXP}_{k+1}`)**.
* `mcHyper2Acyclic_piEXPHard`, `mcHyper2Acyclic_piEXPComplete`:
  **Theorem `proofs:exphierarchy:complete` (`Π_k` / `Π^{EXP}_{k+1}`)**.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open Turing Turing.MultiTapeTM

/-! ### Partial-Assignment Extension for `Tableau.succinctCNF` -/

private theorem eval_succinctCNF_extend_iff {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x y : List Bool} {n T : ℕ}
    (hn : n < 2 * T) (hylen : y.length = n) (hpref : x <+: y) (σ : ℕ → Bool) :
    (Tableau.succinctCNF tm y n T).eval σ = true ↔
      (Tableau.succinctCNF tm x n T).eval σ = true ∧
      ∀ i (hi : i < n), σ (Tableau.inputLabel i) = y[i]'(hylen.symm ▸ hi) := by
  have hxle : x.length ≤ y.length := hpref.length_le
  have hcb_lt : ∀ p < n, 0 + 4 * (1 + 4 * p) < 2 ^ Tableau.clauseBits k State T := by
    intro p hp
    apply Tableau.fields_lt_clauseBits (by omega) (by omega)
    have h1 : p < 2 * T := by omega
    have h2 : 2 * T < 2 ^ Tableau.colBits T := by
      rw [Tableau.colBits]
      exact Nat.lt_size_self (2 * T)
    have h3 : 2 ^ Tableau.colBits T ≤
        2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  simp only [CNF.eval_eq_true_iff, Tableau.succinctCNF, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hall
    refine ⟨fun idx hidx ↦ ?_, fun i hi ↦ ?_⟩
    · have hy := hall idx hidx
      simp only [Tableau.clauseAt, Tableau.clauseOf] at hy ⊢
      by_cases hj : idx % 4 < 3
      · simp only [hj, ↓reduceDIte] at hy ⊢
        by_cases h0 : idx / 4 % 4 = 0
        · simp only [h0, ↓reduceIte] at hy ⊢; exact hy
        · simp only [h0, ↓reduceIte] at hy ⊢
          by_cases h1 : idx / 4 % 4 = 1
          · simp only [h1, ↓reduceIte] at hy ⊢
            by_cases hpx : idx % 4 = 0 ∧ idx / 16 < x.length
            · have hpy : idx % 4 = 0 ∧ idx / 16 < y.length :=
                ⟨hpx.1, Nat.lt_of_lt_of_le hpx.2 hxle⟩
              simp only [hpx, hpy, and_self, ↓reduceDIte] at hy ⊢
              have hxy : x[idx / 16]'hpx.2 = y[idx / 16]'hpy.2 := hpref.getElem hpx.2
              rwa [hxy]
            · simp only [hpx, ↓reduceDIte]; exact Tableau.eval_tautology σ
          · simp only [h1, ↓reduceIte] at hy ⊢; exact hy
      · simp only [hj, ↓reduceDIte] at hy ⊢; exact hy
    · have hy := hall (0 + 4 * (1 + 4 * i)) (hcb_lt i hi)
      rw [Tableau.clauseAt_fields tm y n T i (by omega) (by omega)] at hy
      simp only [Tableau.clauseOf, show (0 : ℕ) < 3 by omega, ↓reduceDIte,
        show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hylen, hi, and_self, eval_unitClause,
        Literal.eval, beq_iff_eq] at hy
      exact hy
  · rintro ⟨hxall, hσy⟩ idx hidx
    have hx := hxall idx hidx
    simp only [Tableau.clauseAt, Tableau.clauseOf] at hx ⊢
    by_cases hj : idx % 4 < 3
    · simp only [hj, ↓reduceDIte] at hx ⊢
      by_cases h0 : idx / 4 % 4 = 0
      · simp only [h0, ↓reduceIte] at hx ⊢; exact hx
      · simp only [h0, ↓reduceIte] at hx ⊢
        by_cases h1 : idx / 4 % 4 = 1
        · simp only [h1, ↓reduceIte] at hx ⊢
          by_cases hpy : idx % 4 = 0 ∧ idx / 16 < y.length
          · simp only [hpy, and_self, ↓reduceDIte, eval_unitClause, Literal.eval, beq_iff_eq]
            exact hσy (idx / 16) (hylen ▸ hpy.2)
          · simp only [hpy, ↓reduceDIte]; exact Tableau.eval_tautology σ
        · simp only [h1, ↓reduceIte] at hx ⊢; exact hx
    · simp only [hj, ↓reduceDIte] at hx ⊢; exact hx

private theorem exists_eval_succinctCNF_input_iff {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x y : List Bool} {n T : ℕ}
    (hn : n < 2 * T) (hylen : y.length = n) (hpref : x <+: y) :
    (∃ σ : ℕ → Bool, (Tableau.succinctCNF tm x n T).eval σ = true ∧
        ∀ i (hi : i < n), σ (Tableau.inputLabel i) = y[i]'(hylen.symm ▸ hi)) ↔
      OutView.ofList (tm.runFrom (tm.initCfg y) T).output = .one true := by
  have h1 : (∃ σ : ℕ → Bool, (Tableau.succinctCNF tm x n T).eval σ = true ∧
      ∀ i (hi : i < n), σ (Tableau.inputLabel i) = y[i]'(hylen.symm ▸ hi)) ↔
      (Tableau.succinctCNF tm y n T).Satisfiable := by
    refine exists_congr fun σ ↦ (eval_succinctCNF_extend_iff tm hn hylen hpref σ).symm
  rw [h1, Tableau.satisfiable_succinctCNF_iff tm hn (by omega)]
  constructor
  · rintro ⟨y', hy'len, hy'pref, hout⟩
    have hy' : y' = y := (hy'pref.eq_of_length (hylen.trans hy'len.symm)).symm
    rwa [← hy']
  · intro hout
    exact ⟨y, hylen, List.prefix_refl y, hout⟩

private theorem eval_succinctCNF_prefix {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ}
    (hn : n < 2 * T) (hxn : x.length ≤ n) {σ : ℕ → Bool}
    (hσ : (Tableau.succinctCNF tm x n T).eval σ = true) :
    ∀ i (hi : i < x.length), σ (Tableau.inputLabel i) = x[i]'hi := by
  intro i hi
  have hcb : 0 + 4 * (1 + 4 * i) < 2 ^ Tableau.clauseBits k State T := by
    apply Tableau.fields_lt_clauseBits (by omega) (by omega)
    have h1 : i < 2 * T := by omega
    have h2 : 2 * T < 2 ^ Tableau.colBits T := by
      rw [Tableau.colBits]; exact Nat.lt_size_self (2 * T)
    have h3 : 2 ^ Tableau.colBits T ≤
        2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc := (CNF.eval_eq_true_iff ..).mp hσ (Tableau.clauseAt tm x n T (0 + 4 * (1 + 4 * i)))
    (by simp only [Tableau.succinctCNF, List.mem_map, List.mem_range]; exact ⟨_, hcb, rfl⟩)
  rw [Tableau.clauseAt_fields tm x n T i (by omega) (by omega)] at hc
  simp only [Tableau.clauseOf, show (0 : ℕ) < 3 by omega, ↓reduceDIte,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hi, and_self, eval_unitClause, Literal.eval,
    beq_iff_eq] at hc
  exact hc

/-! ### Witness-Block Bit-Mask Specifications -/

/-- Bit-mask specification for witness block `b` over `r`-bit variable indices with block width
`2 ^ P`: selects exactly the input labels `Tableau.inputLabel ((b + 1) * 2 ^ P + j)` for
`j < 2 ^ P`. -/
def ehBlockSpec (r P b : ℕ) : List (Bool × Bool) :=
  (List.range r).map fun m ↦
    if m = 0 then (true, true)
    else if m = 1 then (true, false)
    else if m < P + 2 then (false, false)
    else (true, (b + 1).testBit (m - (P + 2)))

private theorem testBit_inputLabel (i m : ℕ) :
    (Tableau.inputLabel i).testBit (m + 2) = i.testBit m := by
  have hdiv : Tableau.inputLabel i / 2 ^ 2 = i := by
    simp only [Tableau.inputLabel]; omega
  conv_rhs => rw [← hdiv]
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

private theorem matchesSpec_ehBlockSpec_iff {r P k b v : ℕ}
    (hb : b < k) (hr : P + 2 + (k + 2).size ≤ r) (hv : v < 2 ^ r) :
    matchesSpec r (ehBlockSpec r P b) v = true ↔
      ∃ j < 2 ^ P, v = Tableau.inputLabel ((b + 1) * 2 ^ P + j) := by
  rw [matchesSpec_eq_true_iff]
  have hget : ∀ m (hm : m < r),
      (ehBlockSpec r P b).getD m (false, false) =
        if m = 0 then (true, true)
        else if m = 1 then (true, false)
        else if m < P + 2 then (false, false)
        else (true, (b + 1).testBit (m - (P + 2))) := by
    intro m hm
    simp [ehBlockSpec, List.getD_eq_getElem?_getD, hm]
  constructor
  · intro h
    have hm0 := h 0 (by omega) (by rw [hget 0 (by omega)]; rfl)
    rw [hget 0 (by omega)] at hm0
    have hm1 := h 1 (by omega) (by rw [hget 1 (by omega)]; rfl)
    rw [hget 1 (by omega)] at hm1
    have hmod4 : v % 4 = 1 := by
      have h0 : v % 2 = 1 := by simpa [Nat.testBit_zero] using hm0
      have h1 : (v / 2) % 2 = 0 := by
        simpa [Nat.testBit_succ, Nat.testBit_zero] using hm1
      omega
    let i := v / 4
    have hvi : v = Tableau.inputLabel i := by
      simp only [Tableau.inputLabel, i]; omega
    have hi_lt : i < 2 ^ (r - 2) := by
      have : 4 * i < 2 ^ r := by omega
      have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
        conv_lhs => rw [show r = 2 + (r - 2) by omega]
        rw [Nat.pow_add]
      omega
    have hq_lt : i / 2 ^ P < 2 ^ (r - (P + 2)) := by
      have hpow : 2 ^ (r - 2) = 2 ^ P * 2 ^ (r - (P + 2)) := by
        rw [← Nat.pow_add]; congr 1; omega
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P)).mpr
        (by rw [Nat.mul_comm, ← hpow]; exact hi_lt)
    have hb1_lt : b + 1 < 2 ^ (r - (P + 2)) := by
      have h1 : b + 1 < k + 2 := by omega
      have h2 : k + 2 < 2 ^ (k + 2).size := Nat.lt_size_self (k + 2)
      have h3 : 2 ^ (k + 2).size ≤ 2 ^ (r - (P + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hq_eq : i / 2 ^ P = b + 1 := by
      refine nat_eq_of_testBit_lt hq_lt hb1_lt fun t ht ↦ ?_
      have hm_lt : P + 2 + t < r := by omega
      have hspec := h (P + 2 + t) hm_lt (by
        rw [hget (P + 2 + t) hm_lt]
        simp [show P + 2 + t ≠ 1 by omega, show ¬(P + 2 + t < P + 2) by omega])
      rw [hget (P + 2 + t) hm_lt] at hspec
      simp only [show P + 2 + t ≠ 0 by omega, show P + 2 + t ≠ 1 by omega,
        show ¬(P + 2 + t < P + 2) by omega, ↓reduceIte,
        show P + 2 + t - (P + 2) = t by omega] at hspec
      rw [← hspec, hvi, show P + 2 + t = (P + t) + 2 by omega, testBit_inputLabel,
        Nat.testBit_div_two_pow, Nat.add_comm]
    refine ⟨i % 2 ^ P, Nat.mod_lt i (Nat.two_pow_pos P), ?_⟩
    rw [hvi]
    congr 1
    have hdm := Nat.div_add_mod i (2 ^ P)
    rw [hq_eq, Nat.mul_comm] at hdm
    omega
  · rintro ⟨j, hj, rfl⟩ m hm hmask
    rw [hget m hm] at hmask ⊢
    by_cases h0 : m = 0
    · subst h0
      simp only [↓reduceIte, Tableau.inputLabel, Nat.testBit_zero, decide_eq_true_eq]
      omega
    · by_cases h1 : m = 1
      · subst h1
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        rw [Tableau.inputLabel, Nat.testBit_succ, Nat.testBit_zero]
        have : (1 + 4 * ((b + 1) * 2 ^ P + j)) / 2 % 2 = 0 := by omega
        simp [this]
      · by_cases h2 : m < P + 2
        · simp [h0, h1, h2] at hmask
        · simp only [h0, h1, h2, ↓reduceIte]
          have hm2 : m = (P + (m - (P + 2))) + 2 := by omega
          have hdiv : ((b + 1) * 2 ^ P + j) / 2 ^ P = b + 1 := by
            rw [Nat.mul_comm (b + 1), Nat.mul_add_div (Nat.two_pow_pos P),
              Nat.div_eq_of_lt hj, Nat.add_zero]
          conv_lhs => rw [hm2]
          rw [testBit_inputLabel, Nat.add_comm P, ← Nat.testBit_div_two_pow, hdiv]

private theorem ehBlockSpecs_disjoint {r P k : ℕ} (hr : P + 2 + (k + 2).size ≤ r) :
    let blocks := (List.range k).map (ehBlockSpec r P)
    ∀ b₁ (hb₁ : b₁ < k) b₂ (hb₂ : b₂ < k), b₁ ≠ b₂ → ∀ v < 2 ^ r,
      ¬(matchesSpec r
          (blocks[b₁]'(by simp only [blocks, List.length_map, List.length_range]; exact hb₁))
          v = true ∧
        matchesSpec r
          (blocks[b₂]'(by simp only [blocks, List.length_map, List.length_range]; exact hb₂))
          v = true) := by
  intro blocks b₁ hb₁ b₂ hb₂ hne v hv ⟨h1, h2⟩
  simp only [blocks, List.getElem_map, List.getElem_range] at h1 h2
  obtain ⟨j₁, hj₁, hv1⟩ := (matchesSpec_ehBlockSpec_iff hb₁ hr hv).mp h1
  obtain ⟨j₂, hj₂, hv2⟩ := (matchesSpec_ehBlockSpec_iff hb₂ hr hv).mp h2
  have heq : (b₁ + 1) * 2 ^ P + j₁ = (b₂ + 1) * 2 ^ P + j₂ := by
    simp only [Tableau.inputLabel] at hv1 hv2; omega
  have hdiv1 : ((b₁ + 1) * 2 ^ P + j₁) / 2 ^ P = b₁ + 1 := by
    rw [Nat.mul_comm (b₁ + 1), Nat.mul_add_div (Nat.two_pow_pos P),
      Nat.div_eq_of_lt hj₁, Nat.add_zero]
  have hdiv2 : ((b₂ + 1) * 2 ^ P + j₂) / 2 ^ P = b₂ + 1 := by
    rw [Nat.mul_comm (b₂ + 1), Nat.mul_add_div (Nat.two_pow_pos P),
      Nat.div_eq_of_lt hj₂, Nat.add_zero]
  rw [heq] at hdiv1
  omega

private theorem blockIndexOf_ehBlockSpecs_input {r P k b j : ℕ}
    (hb : b < k) (hj : j < 2 ^ P) (hr : P + 2 + (k + 2).size ≤ r)
    (hv : Tableau.inputLabel ((b + 1) * 2 ^ P + j) < 2 ^ r) :
    blockIndexOf r ((List.range k).map (ehBlockSpec r P))
      (Tableau.inputLabel ((b + 1) * 2 ^ P + j)) = b := by
  have hlen : ((List.range k).map (ehBlockSpec r P)).length = k := by simp
  have hmatch : matchesSpec r (((List.range k).map (ehBlockSpec r P))[b]'(by omega))
      (Tableau.inputLabel ((b + 1) * 2 ^ P + j)) = true := by
    simp only [List.getElem_map, List.getElem_range]
    exact (matchesSpec_ehBlockSpec_iff hb hr hv).mpr ⟨j, hj, rfl⟩
  refine blockIndexOf_eq_of_unique (by omega) hmatch fun b' hb' hm' ↦ ?_
  by_contra hne
  exact ehBlockSpecs_disjoint hr b' (by omega) b hb hne _ hv ⟨hm', hmatch⟩

private theorem blockIndexOf_ehBlockSpecs_other {r P k v : ℕ}
    (hr : P + 2 + (k + 2).size ≤ r) (hv : v < 2 ^ r)
    (hno : ∀ b < k, ∀ j < 2 ^ P, v ≠ Tableau.inputLabel ((b + 1) * 2 ^ P + j)) :
    blockIndexOf r ((List.range k).map (ehBlockSpec r P)) v = k := by
  have hlen : ((List.range k).map (ehBlockSpec r P)).length = k := by simp
  refine (blockIndexOf_eq_length_of_none fun b hb hmatch ↦ ?_).trans hlen
  have hbk : b < k := by omega
  simp only [List.getElem_map, List.getElem_range] at hmatch
  obtain ⟨j, hj, hveq⟩ := (matchesSpec_ehBlockSpec_iff hbk hr hv).mp hmatch
  exact hno b hbk j hj hveq

private theorem computableInPolyTime_ehBlockSpec (b : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ ehBlockSpec p.1 p.2 b)
      (encPair encUnary encUnary) (encList (encPair encBool encBool)) := by
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) ?_
  have hP := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
  have hM := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hP2 := ComputableInPolyTime.unary_add' hP (ComputableInPolyTime.const 2)
  have hEq0 := ComputableInPolyTime.unary_beq hM (ComputableInPolyTime.const 0)
  have hEq1 := ComputableInPolyTime.unary_beq hM (ComputableInPolyTime.const 1)
  have hLt := ComputableInPolyTime.unary_lt' hM hP2
  have hSub := ComputableInPolyTime.unary_sub' hM hP2
  have hBit := ComputableInPolyTime.unary_testBit' (ComputableInPolyTime.const (b + 1)) hSub
  have hLast : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ (true, (b + 1).testBit (p.2 - (p.1.2 + 2))))
      (encPair (encPair encUnary encUnary) encUnary) (encPair encBool encBool) :=
    (ComputableInPolyTime.const true).prod hBit
  exact (ComputableInPolyTime.ite' hEq0 (ComputableInPolyTime.const (true, true))
    (ComputableInPolyTime.ite' hEq1 (ComputableInPolyTime.const (true, false))
      (ComputableInPolyTime.ite' hLt (ComputableInPolyTime.const (false, false)) hLast))).of_enc_eq
    fun p ↦ congrArg (encPair encBool encBool) (by
      dsimp only [Function.comp_apply]
      by_cases h0 : p.2 = 0 <;> by_cases h1 : p.2 = 1 <;>
        by_cases h2 : p.2 < p.1.2 + 2 <;> simp [h0, h1, h2])

private theorem computableInPolyTime_ehBlockSpecs (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ (List.range k).map (ehBlockSpec p.1 p.2))
      (encPair encUnary encUnary) (encList (encList (encPair encBool encBool))) := by
  induction k with
  | zero => exact ComputableInPolyTime.const []
  | succ m ih =>
    have hSingle := ComputableInPolyTime.cons' (computableInPolyTime_ehBlockSpec m)
      (ComputableInPolyTime.const [])
    exact ((ComputableInPolyTime.listAppend (encList (encPair encBool encBool))).comp
      (ih.prod hSingle)).of_enc_eq fun p ↦ congrArg (encList (encList (encPair encBool encBool)))
        (by simp [List.range_succ])

/-! ### Poly-Time Unpacking of Padded Alternating Certificates -/

private noncomputable def ehUnpackBlocks (ps : List (Polynomial ℕ)) (y : List Bool) (B n : ℕ) :
    ℕ → List Bool
  | 0 => []
  | m + 1 =>
    let p := ps.getD m 0
    let len := Cslib.BitString.boundedBinaryValue B (encNat (2 ^ p.eval n)).reverse
    ehUnpackBlocks ps y B n m ++ (y.drop ((m + 1) * B)).take len

private noncomputable def ehUnpack (ps : List (Polynomial ℕ)) (y : List Bool) : List Bool :=
  let encA := unframe y
  let B := y.length / (ps.length + 1)
  frame encA ++ ehUnpackBlocks ps y B encA.length ps.length

private theorem computableInPolyTime_ehUnpackBlocks (ps : List (Polynomial ℕ)) (m : ℕ) :
    ComputableInPolyTime
      (fun y : List Bool ↦
        ehUnpackBlocks ps y (y.length / (ps.length + 1)) (unframe y).length m)
      encBits encBits := by
  induction m with
  | zero => exact ComputableInPolyTime.const []
  | succ m ih =>
    let p := ps.getD m 0
    have hY : ComputableInPolyTime (fun y : List Bool ↦ y) encBits encBits :=
      ComputableInPolyTime.id'
    have hLenY : ComputableInPolyTime (fun y : List Bool ↦ y.length) encBits encUnary :=
      ComputableInPolyTime.encoding_length encBits
    have hB : ComputableInPolyTime (fun y : List Bool ↦ y.length / (ps.length + 1))
        encBits encUnary :=
      ComputableInPolyTime.unary_div' hLenY (ComputableInPolyTime.const (ps.length + 1))
    have hN : ComputableInPolyTime (fun y : List Bool ↦ (unframe y).length) encBits encUnary :=
      ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe
    have h2P : ComputableInPolyTime (fun y : List Bool ↦ 2 ^ p.eval (unframe y).length)
        encBits encNat :=
      ComputableInPolyTime.binary_two_pow.comp ((ComputableInPolyTime.unary_eval p).comp hN)
    have h2PBits : ComputableInPolyTime
        (fun y : List Bool ↦ encNat (2 ^ p.eval (unframe y).length)) encBits encBits :=
      (ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp h2P
    have hRev : ComputableInPolyTime
        (fun y : List Bool ↦ (encNat (2 ^ p.eval (unframe y).length)).reverse) encBits encBits :=
      ComputableInPolyTime.bitsReverseWithInput h2PBits
    have hLen : ComputableInPolyTime
        (fun y : List Bool ↦
          Cslib.BitString.boundedBinaryValue (y.length / (ps.length + 1))
            (encNat (2 ^ p.eval (unframe y).length)).reverse)
        encBits encUnary :=
      ComputableInPolyTime.bitsBoundedBinaryValueWithInput hB hRev
    have hOff : ComputableInPolyTime
        (fun y : List Bool ↦ (m + 1) * (y.length / (ps.length + 1))) encBits encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (m + 1)) hB
    have hSlice : ComputableInPolyTime
        (fun y : List Bool ↦
          (y.drop ((m + 1) * (y.length / (ps.length + 1)))).take
            (Cslib.BitString.boundedBinaryValue (y.length / (ps.length + 1))
              (encNat (2 ^ p.eval (unframe y).length)).reverse))
        encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hY hOff) hLen
    exact ComputableInPolyTime.bitsAppend ih hSlice

private theorem computableInPolyTime_ehUnpack (ps : List (Polynomial ℕ)) :
    ComputableInPolyTime (ehUnpack ps) encBits encBits := by
  have hF := ComputableInPolyTime.frame.comp ComputableInPolyTime.unframe
  have hB := computableInPolyTime_ehUnpackBlocks ps ps.length
  exact ComputableInPolyTime.bitsAppend hF hB

private theorem ehUnpackBlocks_eq_sliceBlocks (ps : List (Polynomial ℕ)) (n B : ℕ)
    (hB : ∀ p ∈ ps, 2 ^ p.eval n ≤ B) (pref w : List Bool) (hpref : pref.length = B) :
    ∀ (m : ℕ), m ≤ ps.length →
      ehUnpackBlocks ps (pref ++ w) B n m =
        sliceBlocks ((ps.take m).map fun p ↦ 2 ^ p.eval n) (List.replicate m B) w := by
  intro m
  induction m with
  | zero => intro _; simp [ehUnpackBlocks, sliceBlocks_nil_left]
  | succ m ih =>
    intro hm
    have hlt : m < ps.length := by omega
    have hgetD : ps.getD m 0 = ps[m]'hlt := by simp [List.getD_eq_getElem?_getD, hlt]
    have hlen : Cslib.BitString.boundedBinaryValue B (encNat (2 ^ (ps.getD m 0).eval n)).reverse =
        2 ^ (ps[m]'hlt).eval n := by
      rw [hgetD, Cslib.BitString.boundedBinaryValue_eq, encNat_apply,
        Cslib.BitString.binaryValue_reverse_bits, min_eq_right (hB _ (List.getElem_mem hlt))]
    have hslice_append : ∀ (ns₁ ns₂ ms₁ ms₂ : List ℕ) (u : List Bool),
        ns₁.length = ms₁.length →
        sliceBlocks (ns₁ ++ ns₂) (ms₁ ++ ms₂) u =
          sliceBlocks ns₁ ms₁ u ++ sliceBlocks ns₂ ms₂ (u.drop ms₁.sum) := by
      intro ns₁
      induction ns₁ with
      | nil =>
        intro ns₂ ms₁ ms₂ u hlen'
        obtain rfl := List.length_eq_zero_iff.mp hlen'.symm
        simp [sliceBlocks_nil_left]
      | cons a ns₁ ihs =>
        intro ns₂ ms₁ ms₂ u hlen'
        cases ms₁ with
        | nil => simp at hlen'
        | cons b ms₁ =>
          simp only [List.cons_append, sliceBlocks_cons_cons, List.sum_cons]
          rw [ihs ns₂ ms₁ ms₂ (u.drop b) (by simpa using hlen'), List.drop_drop,
            List.append_assoc]
    have htake_succ : ps.take (m + 1) = ps.take m ++ [ps[m]'hlt] :=
      List.take_succ_eq_append_getElem hlt
    have hrep_succ : List.replicate (m + 1) B = List.replicate m B ++ [B] := List.replicate_succ'
    rw [htake_succ, List.map_append, List.map_singleton, hrep_succ,
      hslice_append _ _ _ _ w (by simp; omega)]
    simp only [ehUnpackBlocks, ih (by omega), hlen, sliceBlocks_cons_cons, sliceBlocks_nil_left,
      List.append_nil, List.sum_replicate, smul_eq_mul]
    congr 2
    rw [show (m + 1) * B = B + m * B by ring, ← List.drop_drop,
      List.drop_append_of_le_length (by omega), ← hpref, List.drop_length, List.nil_append]

private theorem ehUnpack_eq {α : Type} (enc : α ↪ List Bool) (ps : List (Polynomial ℕ))
    (a : α) (P : ℕ) (hB : ∀ p ∈ ps, 2 ^ p.eval (enc a).length ≤ 2 ^ P)
    (y : List Bool) (hylen : y.length = (ps.length + 1) * 2 ^ P) (hpref : frame (enc a) <+: y) :
    ehUnpack ps y =
      encPair enc encBits
        (a, sliceBlocks (ps.map fun p ↦ 2 ^ p.eval (enc a).length)
              (List.replicate ps.length (2 ^ P)) (y.drop (2 ^ P))) := by
  have hunf : unframe y = enc a := by
    obtain ⟨t, rfl⟩ := hpref
    exact unframe_frame_append (enc a) t
  have hdiv : y.length / (ps.length + 1) = 2 ^ P := by
    rw [hylen, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  have hsplit : y = y.take (2 ^ P) ++ y.drop (2 ^ P) := (List.take_append_drop _ _).symm
  have hplen : (y.take (2 ^ P)).length = 2 ^ P := by
    rw [List.length_take, hylen]
    exact min_eq_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  simp only [ehUnpack, hunf, hdiv, encPair_apply, encBits_apply]
  congr 1
  conv_lhs => rw [hsplit]
  rw [ehUnpackBlocks_eq_sliceBlocks ps (enc a).length (2 ^ P) hB (y.take (2 ^ P)) (y.drop (2 ^ P))
    hplen ps.length le_rfl, List.take_length]

private theorem computableInPolyTime_binary_pow_const {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) (d : ℕ) :
    ComputableInPolyTime (fun a ↦ (f a) ^ d) enc encNat := by
  induction d with
  | zero => simpa using (ComputableInPolyTime.const (encIn := enc) (encOut := encNat) 1)
  | succ d ih =>
    exact (ComputableInPolyTime.binary_mul' ih hf).of_enc_eq fun a ↦
      congrArg encNat (by rw [Nat.pow_succ])

private theorem length_sliceBlocks_eq (ns ms : List ℕ) (w : List Bool)
    (hlen : ns.length = ms.length)
    (hle : ∀ i (h1 : i < ns.length) (h2 : i < ms.length), ns[i] ≤ ms[i])
    (hw : w.length = ms.sum) :
    (sliceBlocks ns ms w).length = ns.sum := by
  induction ns generalizing ms w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hlen.symm
    simp [sliceBlocks_nil_left]
  | cons n ns ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      simp only [sliceBlocks_cons_cons, List.length_append, List.length_take,
        List.sum_cons] at hw ⊢
      have hnm : n ≤ m := hle 0 (by simp) (by simp)
      have htake : min n w.length = n := min_eq_left (by omega)
      rw [htake, ih ms (w.drop m) (by simpa using hlen)
        (fun i h1 h2 ↦ hle (i + 1) (by simpa using h1) (by simpa using h2))
        (by rw [List.length_drop, hw]; omega)]

private theorem list_eq_three_eh {α : Type*} {l : List α} (h : l.length = 3) :
    l = [l[0], l[1], l[2]] := by
  match l, h with
  | [_, _, _], _ => rfl

private theorem decoder_eval_to_eh {q r : ℕ} (c : Circuit signature q (3 * (r + 1)))
    (cnf : CNF ℕ) (hlen : cnf.length = 2 ^ q) (h3 : ∀ C ∈ cnf, C.length = 3)
    (hdecode : ∀ idx (hidx : idx < 2 ^ q),
      List.ofFn (c.eval interpretation fun i : Fin q ↦ idx.testBit i) =
        (cnf[idx]'(hlen.symm ▸ hidx)).flatMap (Tableau.Decoder.litBits r)) :
    ∀ idx (hidx : idx < 2 ^ q) (j : ℕ) (hj : j < 3),
      let lit := (cnf[idx]'(hlen.symm ▸ hidx))[j]'(by rw [h3 _ (List.getElem_mem _)]; exact hj)
      (∀ m (hm : m < r),
        c.eval interpretation (fun i : Fin q ↦ idx.testBit i) ⟨j * (r + 1) + m, by nlinarith⟩ =
          lit.1.testBit m) ∧
      c.eval interpretation (fun i : Fin q ↦ idx.testBit i) ⟨j * (r + 1) + r, by nlinarith⟩ =
        lit.2 := by
  intro idx hidx j hj lit
  have hcl3 : (cnf[idx]'(hlen.symm ▸ hidx)).length = 3 := h3 _ (List.getElem_mem _)
  have hflat_get : ∀ m ≤ r,
      ((cnf[idx]'(hlen.symm ▸ hidx)).flatMap (Tableau.Decoder.litBits r))[j * (r + 1) + m]? =
        some (if m < r then lit.1.testBit m else lit.2) := by
    intro m hm
    have hCeq : cnf[idx]'(hlen.symm ▸ hidx) =
        [(cnf[idx]'(hlen.symm ▸ hidx))[0]'(by omega),
         (cnf[idx]'(hlen.symm ▸ hidx))[1]'(by omega),
         (cnf[idx]'(hlen.symm ▸ hidx))[2]'(by omega)] := list_eq_three_eh hcl3
    have hlen_lb : ∀ l : Literal ℕ, (Tableau.Decoder.litBits r l).length = r + 1 := fun l ↦ by
      simp [Tableau.Decoder.litBits]
    have hget_lb := Tableau.Decoder.getElem?_litBits r lit (i := m) (by omega)
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rw [hCeq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases hj' with rfl | rfl | rfl
    · rw [List.getElem?_append_left (by rw [hlen_lb]; omega)]
      simpa [lit] using hget_lb
    · rw [List.getElem?_append_right (by rw [hlen_lb]; omega),
        List.getElem?_append_left (by rw [hlen_lb, hlen_lb]; omega)]
      simpa [lit, hlen_lb, show 1 * (r + 1) + m - (r + 1) = m by omega] using hget_lb
    · rw [List.getElem?_append_right (by rw [hlen_lb]; omega),
        List.getElem?_append_right (by rw [hlen_lb, hlen_lb]; omega)]
      simpa [lit, hlen_lb, show 2 * (r + 1) + m - (r + 1) - (r + 1) = m by omega] using hget_lb
  have hbit_eq : ∀ m (hm : m ≤ r),
      c.eval interpretation (fun i : Fin q ↦ idx.testBit i) ⟨j * (r + 1) + m, by nlinarith⟩ =
        if m < r then lit.1.testBit m else lit.2 := by
    intro m hm
    have ho : j * (r + 1) + m < 3 * (r + 1) := by nlinarith
    have hdec := congrArg (·[j * (r + 1) + m]?) (hdecode idx hidx)
    rw [List.getElem?_ofFn, hflat_get m hm] at hdec
    simp only [ho, ↓reduceDIte] at hdec
    exact Option.some.inj hdec
  exact ⟨fun m hm ↦ by simpa [hm] using hbit_eq m (by omega), by simpa using hbit_eq r le_rfl⟩

/-! ### Bridging `phiSigmaAcyclic k` on `succinctDAG` to Alternating Verifiers -/

private noncomputable def decodeExpBlock (r P b : ℕ) (A : Set Trace) : List Bool :=
  (List.range (2 ^ P)).map fun j ↦
    @decide (sdVarTrace r (Tableau.inputLabel ((b + 1) * 2 ^ P + j)) true ∈ A)
      (Classical.propDecidable _)

private theorem length_decodeExpBlock (r P b : ℕ) (A : Set Trace) :
    (decodeExpBlock r P b A).length = 2 ^ P := by
  simp [decodeExpBlock]

private theorem sdEvalTrace_ne_sdOutMapTrace {q W idx w r j m oWire : ℕ} {val isInit : Bool}
    (hj : j < 3) :
    sdEvalTrace q W idx w val isInit ≠ sdOutMapTrace r W j m oWire := by
  intro heq
  have h1 := (sdEvalTrace_mem_at1 q W idx w val isInit).1
  rw [heq] at h1
  interval_cases j <;>
    simp [sdOutMapTrace_apply, sdApEval_eq, sdApOutMap_eq, sdApSignMap_eq, sdLitAp_eq,
      sdApLit0_eq, sdApLit1_eq, sdApLit2_eq] at h1

private theorem sdEvalTrace_ne_sdVarTrace {q W idx w r v : ℕ} {val isInit s : Bool} :
    sdEvalTrace q W idx w val isInit ≠ sdVarTrace r v s := by
  intro heq
  have h1 := (sdEvalTrace_mem_at1 q W idx w val isInit).1
  rw [heq] at h1
  cases s <;> simp [sdVarTrace_apply, sdApEval_eq, sdApVar_eq, sdApSign_eq] at h1

private theorem length_flatten_eq_mul_eh {α : Type*} {L : ℕ} {ls : List (List α)}
    (h : ∀ l ∈ ls, l.length = L) : ls.flatten.length = ls.length * L := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h l List.mem_cons_self, ih (fun x hx ↦ h x (List.mem_cons_of_mem l hx))]
    ring

private theorem getElem_flatten_uniform_eh {α : Type*} {L : ℕ} {ls : List (List α)}
    (h : ∀ l ∈ ls, l.length = L) {i j : ℕ} (hi : i < ls.length) (hj : j < L) :
    ls.flatten[i * L + j]'(by rw [length_flatten_eq_mul_eh h]; nlinarith) =
      (ls[i]'hi)[j]'(by rw [h _ (List.getElem_mem hi)]; exact hj) := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    cases i with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [h l List.mem_cons_self]; exact hj)]
    | succ i =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hl : l.length = L := h l List.mem_cons_self
      rw [List.getElem_append_right (by rw [hl]; nlinarith)]
      have hidx : (i + 1) * L + j - l.length = i * L + j := by rw [hl]; ring_nf; omega
      simpa [hidx] using ih (fun x hx ↦ h x (List.mem_cons_of_mem l hx)) (by simpa using hi)

private theorem sdOutMapTrace_ne_sdVarTrace {r W j m oWire v : ℕ} {s : Bool} (hj : j < 3) :
    sdOutMapTrace r W j m oWire ≠ sdVarTrace r v s := by
  intro heq
  have h1 := (sdOutMapTrace_at1 r W j m oWire hj).1
  rw [heq] at h1
  cases s <;> simp [sdVarTrace_apply, sdApOutMap_eq, sdApVar_eq, sdApSign_eq] at h1

private theorem sdVarTrace_injective_eh {r v₁ v₂ : ℕ} {s₁ s₂ : Bool}
    (hv₁ : v₁ < 2 ^ r) (hv₂ : v₂ < 2 ^ r)
    (heq : sdVarTrace r v₁ s₁ = sdVarTrace r v₂ s₂) : v₁ = v₂ ∧ s₁ = s₂ := by
  have hv := sdVarTrace_inj_on_bit hv₁ hv₂ fun n ↦ by rw [heq]
  have hs : s₁ = s₂ := by
    apply Bool.eq_iff_iff.mpr
    rw [← (sdVarTrace_sign_at1 r v₁ s₁).2, ← (sdVarTrace_sign_at1 r v₂ s₂).2, heq]
  exact ⟨hv, hs⟩

private noncomputable def ehPrefWord (r P b : ℕ) (Δ : ℕ → Set Trace) : List Bool :=
  ((List.range b).map fun i ↦ decodeExpBlock r P i (Δ (i + 1))).flatten

private theorem length_ehPrefWord (r P b : ℕ) (Δ : ℕ → Set Trace) :
    (ehPrefWord r P b Δ).length = b * 2 ^ P := by
  simp only [ehPrefWord]
  rw [length_flatten_eq_mul_eh (L := 2 ^ P) (fun l hl ↦ by
    simp only [List.mem_map] at hl; rcases hl with ⟨i, _, rfl⟩; exact length_decodeExpBlock ..)]
  simp

private theorem ehPrefWord_succ (r P b : ℕ) (Δ : ℕ → Set Trace) (A : Set Trace) :
    ehPrefWord r P (b + 1) (Function.update Δ (b + 1) A) =
      ehPrefWord r P b Δ ++ decodeExpBlock r P b A := by
  simp only [ehPrefWord, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
    List.flatten_singleton, Function.update_self]
  congr 2
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [Function.update_of_ne (by omega)]

private theorem getElem_ehPrefWord (r P b : ℕ) (Δ : ℕ → Set Trace) {i j : ℕ}
    (hi : i < b) (hj : j < 2 ^ P) :
    (ehPrefWord r P b Δ)[i * 2 ^ P + j]'(by rw [length_ehPrefWord]; nlinarith) =
      @decide (sdVarTrace r (Tableau.inputLabel ((i + 1) * 2 ^ P + j)) true ∈ Δ (i + 1))
        (Classical.propDecidable _) := by
  simp only [ehPrefWord]
  have hget := getElem_flatten_uniform_eh
    (ls := (List.range b).map fun m ↦ decodeExpBlock r P m (Δ (m + 1))) (L := 2 ^ P)
    (fun l hl ↦ by
      simp only [List.mem_map] at hl; rcases hl with ⟨m, _, rfl⟩; exact length_decodeExpBlock ..)
    (i := i) (j := j) (by simpa using hi) hj
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  simp only [decodeExpBlock, List.getElem_map]
  rw [List.getElem_range]

private theorem altNonempty_succinctDAG_final {k q r P : ℕ}
    {x : List Bool} (hx : x.length ≤ 2 ^ P)
    (hrP : P + 2 + (k + 2).size ≤ r)
    (c : Circuit signature q (3 * (r + 1)))
    (cnf : CNF ℕ)
    (hvars : ∀ C ∈ cnf, ∀ l ∈ C, l.1 < 2 ^ r)
    (hInputLt : ∀ b < k + 1, ∀ j < 2 ^ P, Tableau.inputLabel ((b + 1) * 2 ^ P + j) < 2 ^ r)
    (hPrefSat : ∀ σ : ℕ → Bool, cnf.eval σ = true →
      ∀ i (hi : i < x.length), σ (Tableau.inputLabel i) = x[i])
    (W_of : List Bool → Prop)
    (hCnfIff : ∀ y : List Bool, y.length = (k + 2) * 2 ^ P → x <+: y →
      ((∃ σ : ℕ → Bool, cnf.eval σ = true ∧
          ∀ i (hi : i < y.length), σ (Tableau.inputLabel i) = y[i]) ↔
        W_of (y.drop (2 ^ P))))
    (Δ : ℕ → Set Trace) :
    (∃ A ⊆ (succinctDAG q r c.code false ((List.range k).map (ehBlockSpec r P))).traces,
        A.Nonempty ∧
        (∀ idx < 2 ^ q, ∀ w < q + c.code.1.length, ∀ val : Bool,
          sdEvalTrace q (wireWidth q c.code.1.length) idx w val
            (evalIsInit q c.code.1 idx w val) ∈ Function.update Δ (k + 1) A (k + 1) ↔
            val = sdValOf c idx w) ∧
        cnf.eval (fun v ↦
          @decide (sdVarTrace r v true ∈
            Function.update Δ (k + 1) A
              (blockIndexOf r ((List.range k).map (ehBlockSpec r P)) v + 1))
            (Classical.propDecidable _)) = true) ↔
      ∃ u : List Bool, u.length = 2 ^ P ∧ W_of (ehPrefWord r P k Δ ++ u) := by
  classical
  set blocks := (List.range k).map (ehBlockSpec r P)
  set K := succinctDAG q r c.code false blocks
  set N := (k + 2) * 2 ^ P
  have hSentMem : sdOutMapTrace r (wireWidth q c.code.1.length) 0 0 (c.code.2.getD 0 0) ∈
      K.traces :=
    (mem_traces_succinctDAG_iff ..).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, 0, Nat.zero_le r, by simp⟩))))
  set sentT := sdOutMapTrace r (wireWidth q c.code.1.length) 0 0 (c.code.2.getD 0 0)
  constructor
  · rintro ⟨A, _, _, _, heval⟩
    let σ : ℕ → Bool := fun v ↦
      @decide (sdVarTrace r v true ∈ Function.update Δ (k + 1) A (blockIndexOf r blocks v + 1))
        (Classical.propDecidable _)
    let y : List Bool := (List.range N).map fun i ↦ σ (Tableau.inputLabel i)
    have hylen : y.length = N := by simp [y]
    have hxpref : x <+: y := by
      rw [List.prefix_iff_getElem?]
      intro i hi
      have hiN : i < N := by
        have : 2 ^ P ≤ N := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [List.getElem?_eq_getElem (by rw [hylen]; exact hiN)]
      congr 1
      simp only [y, List.getElem_map, List.getElem_range]
      exact (hPrefSat σ heval i hi)
    have hWy : W_of (y.drop (2 ^ P)) :=
      (hCnfIff y hylen hxpref).mp ⟨σ, heval, fun i hi ↦ by simp [y]⟩
    refine ⟨decodeExpBlock r P k A, length_decodeExpBlock r P k A, ?_⟩
    have hdropEq : y.drop (2 ^ P) = ehPrefWord r P k Δ ++ decodeExpBlock r P k A := by
      apply List.ext_getElem
      · rw [List.length_drop, hylen, List.length_append, length_ehPrefWord, length_decodeExpBlock]
        dsimp only [N]; ring_nf; omega
      · intro idx h1 h2
        rw [List.getElem_drop]
        simp only [y, List.getElem_map, List.getElem_range]
        by_cases hlt : idx < k * 2 ^ P
        · rw [List.getElem_append_left (by rw [length_ehPrefWord]; exact hlt)]
          have hi_b : idx / 2 ^ P < k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P)).mpr hlt
          have hj_b : idx % 2 ^ P < 2 ^ P := Nat.mod_lt idx (Nat.two_pow_pos P)
          have hdm : (idx / 2 ^ P) * 2 ^ P + idx % 2 ^ P = idx := by
            simpa [Nat.mul_comm] using Nat.div_add_mod idx (2 ^ P)
          have hidx_eq : 2 ^ P + idx = (idx / 2 ^ P + 1) * 2 ^ P + idx % 2 ^ P := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hidx_eq]
          have hblk := blockIndexOf_ehBlockSpecs_input hi_b hj_b hrP
            (hInputLt (idx / 2 ^ P) (by omega) (idx % 2 ^ P) hj_b)
          have hpg := getElem_ehPrefWord r P k Δ hi_b hj_b
          simp only [σ, blocks, hblk, Function.update_of_ne (by omega : idx / 2 ^ P + 1 ≠ k + 1)]
          simpa [hdm] using hpg.symm
        · rw [List.getElem_append_right (by rw [length_ehPrefWord]; omega)]
          have hidx_lt : idx < (k + 1) * 2 ^ P := by
            rw [List.length_append, length_ehPrefWord, length_decodeExpBlock] at h2
            linarith
          have hj : idx - k * 2 ^ P < 2 ^ P := by
            rw [Nat.add_mul, Nat.one_mul] at hidx_lt; omega
          have hidx_eq : 2 ^ P + idx = (k + 1) * 2 ^ P + (idx - k * 2 ^ P) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hidx_eq]
          have hno : ∀ b' < k, ∀ j' < 2 ^ P,
              Tableau.inputLabel ((k + 1) * 2 ^ P + (idx - k * 2 ^ P)) ≠
                Tableau.inputLabel ((b' + 1) * 2 ^ P + j') := by
            intro b' hb' j' hj' heq
            simp only [Tableau.inputLabel] at heq
            have hdiv1 : ((k + 1) * 2 ^ P + (idx - k * 2 ^ P)) / 2 ^ P = k + 1 := by
              rw [Nat.mul_comm (k + 1), Nat.mul_add_div (Nat.two_pow_pos P),
                Nat.div_eq_of_lt hj, Nat.add_zero]
            have hdiv2 : ((b' + 1) * 2 ^ P + j') / 2 ^ P = b' + 1 := by
              rw [Nat.mul_comm (b' + 1), Nat.mul_add_div (Nat.two_pow_pos P),
                Nat.div_eq_of_lt hj', Nat.add_zero]
            have : (k + 1) * 2 ^ P + (idx - k * 2 ^ P) = (b' + 1) * 2 ^ P + j' := by omega
            rw [this] at hdiv1; omega
          have hblk := blockIndexOf_ehBlockSpecs_other hrP
            (hInputLt k (by omega) (idx - k * 2 ^ P) hj) hno
          simp only [σ, blocks, hblk, Function.update_self, decodeExpBlock, List.getElem_map,
            List.getElem_range, length_ehPrefWord]
    rwa [← hdropEq]
  · rintro ⟨u, hu, hWu⟩
    let y : List Bool :=
      x ++ List.replicate (2 ^ P - x.length) false ++ (ehPrefWord r P k Δ ++ u)
    have hpref0 : (x ++ List.replicate (2 ^ P - x.length) false).length = 2 ^ P := by
      simp [hx]
    have hylen : y.length = N := by
      simp only [y, List.length_append, hpref0, length_ehPrefWord, hu, N]; ring
    have hxpref : x <+: y := by
      simp only [y, List.append_assoc]; exact List.prefix_append x _
    have hdrop : y.drop (2 ^ P) = ehPrefWord r P k Δ ++ u := List.drop_left' hpref0
    obtain ⟨σ, hσcnf, hσy⟩ := (hCnfIff y hylen hxpref).mpr (by rwa [hdrop])
    let evalExactSet : Set Trace :=
      { t | ∃ idx < 2 ^ q, ∃ w < q + c.code.1.length,
          t = sdEvalTrace q (wireWidth q c.code.1.length) idx w (sdValOf c idx w)
                (evalIsInit q c.code.1 idx w (sdValOf c idx w)) }
    let A : Set Trace :=
      ({ sentT } ∪ evalExactSet) ∪
      { t | ∃ v < 2 ^ r, blockIndexOf r blocks v = k ∧ σ v = true ∧ t = sdVarTrace r v true }
    have hAK : A ⊆ K.traces := by
      rintro t ((rfl | ⟨idx, hidx, w, hw, rfl⟩) | ⟨v, hv, _, _, rfl⟩)
      · exact hSentMem
      · exact (mem_traces_succinctDAG_iff ..).mpr
          (Or.inr (Or.inl ⟨idx, hidx, w, hw, sdValOf c idx w, rfl⟩))
      · exact (mem_traces_succinctDAG_iff ..).mpr (Or.inl ⟨v, hv, true, rfl⟩)
    refine ⟨A, hAK, ⟨sentT, Or.inl (Or.inl rfl)⟩, ?_, ?_⟩
    · intro idx hidx w hw val
      rw [Function.update_self]
      constructor
      · rintro ((h1 | ⟨idx', hidx', w', hw', heq⟩) | ⟨v', _, _, _, heq⟩)
        · exact absurd h1 (sdEvalTrace_ne_sdOutMapTrace (by omega))
        · have hidxEq : idx = idx' := nat_eq_of_testBit_lt hidx hidx' fun m hm ↦
            Bool.eq_iff_iff.mpr <| by
              have h := congrArg (fun tr : Trace ↦ sdApIdx ∈ tr (m + 2)) heq
              rw [sdEvalTrace_mem_idx, sdEvalTrace_mem_idx] at h
              simpa [hm] using h
          have hwEq : w = w' := by
            have := nat_eq_of_testBit_lt (lt_two_pow_wireWidth hw) (lt_two_pow_wireWidth hw')
              fun m hm ↦ Bool.eq_iff_iff.mpr <| by
                have h := congrArg (fun tr : Trace ↦ sdApWire ∈ tr (m + 2)) heq
                rw [sdEvalTrace_mem_wire, sdEvalTrace_mem_wire] at h
                simpa [hm] using h
            omega
          subst hidxEq; subst hwEq
          have hval := congrArg (fun tr : Trace ↦ sdApVal ∈ tr 1) heq
          rw [(sdEvalTrace_mem_at1 ..).2.1, (sdEvalTrace_mem_at1 ..).2.1] at hval
          exact Bool.eq_iff_iff.mpr (by simpa using hval)
        · exact absurd heq sdEvalTrace_ne_sdVarTrace
      · rintro rfl
        exact Or.inl (Or.inr ⟨idx, hidx, w, hw, rfl⟩)
    · have hcongrC : ∀ C ∈ cnf, ∀ l ∈ C,
          @decide (sdVarTrace r l.1 true ∈
            Function.update Δ (k + 1) A (blockIndexOf r blocks l.1 + 1))
            (Classical.propDecidable _) = σ l.1 := by
        intro C hC l hl
        have hlt := hvars C hC l hl
        by_cases hblk : blockIndexOf r blocks l.1 = k
        · rw [hblk, Function.update_self, Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, A, Set.mem_union, Set.mem_singleton_iff,
            Set.mem_ofPred_eq]
          constructor
          · rintro ((h | ⟨_, _, _, _, heq⟩) | ⟨v', hv', _, hσv', heq⟩)
            · exact absurd h.symm (sdOutMapTrace_ne_sdVarTrace (by omega))
            · exact absurd heq.symm sdEvalTrace_ne_sdVarTrace
            · have hveq := (sdVarTrace_injective_eh hlt hv' heq).1
              rwa [hveq]
          · intro hσl; exact Or.inr ⟨l.1, hlt, hblk, hσl, rfl⟩
        · have hbl : blocks.length = k := by simp [blocks]
          have hlt_k : blockIndexOf r blocks l.1 < k := by
            have := blockIndexOf_le r blocks l.1; omega
          have hmatch : matchesSpec r (ehBlockSpec r P (blockIndexOf r blocks l.1)) l.1 = true := by
            rw [blockIndexOf_eq] at hlt_k ⊢
            cases hfind : (List.range blocks.length).find?
                (fun b ↦ matchesSpec r (blocks.getD b []) l.1) with
            | none =>
              simp only [hfind] at hlt_k
              omega
            | some b0 =>
              simp only [hfind] at hlt_k ⊢
              have hp := List.find?_some hfind
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hbl]; exact hlt_k), Option.getD_some] at hp
              simpa [blocks] using hp
          obtain ⟨j, hj, hveq⟩ := (matchesSpec_ehBlockSpec_iff hlt_k hrP hlt).mp hmatch
          set b0 := blockIndexOf r blocks l.1
          have hiN : (b0 + 1) * 2 ^ P + j < N := by
            dsimp only [N]; nlinarith [Nat.two_pow_pos P]
          rw [Function.update_of_ne (by omega : b0 + 1 ≠ k + 1), hveq,
            hσy _ (by rw [hylen]; exact hiN)]
          have hgetY : y[(b0 + 1) * 2 ^ P + j]'(by rw [hylen]; exact hiN) =
              (ehPrefWord r P k Δ)[b0 * 2 ^ P + j]'(by rw [length_ehPrefWord]; nlinarith) := by
            have h1 : (b0 + 1) * 2 ^ P + j = 2 ^ P + (b0 * 2 ^ P + j) := by ring
            have h2 : y[(b0 + 1) * 2 ^ P + j]'(by rw [hylen]; exact hiN) =
                (y.drop (2 ^ P))[b0 * 2 ^ P + j]'(by
                  rw [List.length_drop, hylen]; dsimp only [N]
                  have hsub : 2 ^ P ≤ (k + 2) * 2 ^ P := Nat.le_mul_of_pos_left _ (by omega)
                  nlinarith [Nat.two_pow_pos P, Nat.sub_add_cancel hsub]) := by
              rw [List.getElem_drop]; congr 1
            rw [h2]
            simp only [hdrop]
            rw [List.getElem_append_left (by rw [length_ehPrefWord]; nlinarith)]
          rw [hgetY, getElem_ehPrefWord r P k Δ hlt_k hj]
      simp only [CNF.eval, List.all_eq_true]
      intro C hC
      simp only [Clause.eval, List.any_eq_true]
      have hCtrue := (CNF.eval_eq_true_iff ..).mp hσcnf C hC
      rw [Clause.eval_eq_true_iff] at hCtrue
      rcases hCtrue with ⟨l, hl, hlsat⟩
      refine ⟨l, hl, ?_⟩
      simp only [Literal.eval] at hlsat ⊢
      rw [hcongrC C hC l hl]
      exact beq_iff_eq.mpr hlsat

private theorem altNonempty_succinctDAG_bridge {k q r P : ℕ}
    (hq : 1 ≤ q)
    {x : List Bool} (hx : x.length ≤ 2 ^ P)
    (hrP : P + 2 + (k + 2).size ≤ r)
    (c : Circuit signature q (3 * (r + 1)))
    (cnf : CNF ℕ)
    (hlen : cnf.length = 2 ^ q)
    (h3 : ∀ C ∈ cnf, C.length = 3)
    (hvars : ∀ C ∈ cnf, ∀ l ∈ C, l.1 < 2 ^ r)
    (heval_eh : ∀ idx (hidx : idx < 2 ^ q),
      ∀ j (hj : j < 3),
        let lit := (cnf[idx]'(hlen.symm ▸ hidx))[j]'(by rw [h3 _ (List.getElem_mem _)]; exact hj)
        (∀ m (hm : m < r),
          c.eval interpretation (fun i : Fin q ↦ idx.testBit i)
            ⟨j * (r + 1) + m, by nlinarith⟩ = lit.1.testBit m) ∧
        c.eval interpretation (fun i : Fin q ↦ idx.testBit i)
          ⟨j * (r + 1) + r, by nlinarith⟩ = lit.2)
    (hInputLt : ∀ b < k + 1, ∀ j < 2 ^ P, Tableau.inputLabel ((b + 1) * 2 ^ P + j) < 2 ^ r)
    (hPrefSat : ∀ σ : ℕ → Bool, cnf.eval σ = true →
      ∀ i (hi : i < x.length), σ (Tableau.inputLabel i) = x[i])
    (W_of : List Bool → Prop)
    (hCnfIff : ∀ y : List Bool, y.length = (k + 2) * 2 ^ P → x <+: y →
      ((∃ σ : ℕ → Bool, cnf.eval σ = true ∧
          ∀ i (hi : i < y.length), σ (Tableau.inputLabel i) = y[i]) ↔
        W_of (y.drop (2 ^ P)))) :
    Formula.models
        (succinctDAG q r c.code false ((List.range k).map (ehBlockSpec r P)))
        (phiSigmaAcyclic k) ↔
      Alternation true (List.replicate (k + 1) (2 ^ P))
        (fun w ↦ if k % 2 = 0 then W_of w else ¬W_of w) := by
  classical
  set blocks := (List.range k).map (ehBlockSpec r P)
  set K := succinctDAG q r c.code false blocks
  have hbl : blocks.length = k := by simp [blocks]
  have hdisj := ehBlockSpecs_disjoint (r := r) (P := P) (k := k) hrP
  have hSentMem : sdOutMapTrace r (wireWidth q c.code.1.length) 0 0 (c.code.2.getD 0 0) ∈
      K.traces :=
    (mem_traces_succinctDAG_iff ..).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, 0, Nat.zero_le r, by simp⟩))))
  set sentT := sdOutMapTrace r (wireWidth q c.code.1.length) 0 0 (c.code.2.getD 0 0)
  have hft : (if k % 2 = 0 then ehBody k else (ehBody k).dual).freeTraceVars = [] := by
    split_ifs
    · exact freeTraceVars_ehBody k
    · rw [Formula.freeTraceVars_dual, freeTraceVars_ehBody]
  rw [Formula.models_iff, phiSigmaAcyclic_eq, satisfies_wrapSO_wrapNonempty_iff _ _ _ _ _ _ hft]
  let P_alt : List Bool → Prop := fun w ↦ if k % 2 = 0 then W_of w else ¬W_of w
  let evalCond : (ℕ → Set Trace) → Prop := fun Δ ↦
    (∀ idx < 2 ^ q, ∀ w < q + c.code.1.length, ∀ val : Bool,
      sdEvalTrace q (wireWidth q c.code.1.length) idx w val (evalIsInit q c.code.1 idx w val) ∈
        Δ (k + 1) ↔ val = sdValOf c idx w) ∧
    cnf.eval (fun v ↦
      @decide (sdVarTrace r v true ∈ Δ (blockIndexOf r blocks v + 1))
        (Classical.propDecidable _)) = true
  let evalOf : (ℕ → Set Trace) → Prop := fun Δ ↦
    if k % 2 = 0 then evalCond Δ else ¬evalCond Δ
  have hcongr : AltNonempty K.traces 0 (k + 1)
      (fun Δ ↦ Formula.satisfies K.traces Formula.emptyTraceEnv Δ
        (if k % 2 = 0 then ehBody k else (ehBody k).dual))
      (Formula.initSetEnv K.traces) ↔
      AltNonempty K.traces 0 (k + 1) evalOf (Formula.initSetEnv K.traces) := by
    refine altNonempty_congr fun Δ hne hle ↦ ?_
    have hG : Δ globalSetVar = K.traces := by
      rw [hle globalSetVar (by simp [globalSetVar_eq]), Formula.initSetEnv_global]
    have hne' : ∀ b < k + 1, (Δ (b + 1)).Nonempty ∧ Δ (b + 1) ⊆ K.traces :=
      fun b hb ↦ by simpa [Nat.zero_add, Nat.add_comm] using hne b hb
    have hsat := satisfies_ehBody_succinctDAG_iff hq c cnf hlen h3 hvars heval_eh hbl hdisj
      hG hne' Formula.emptyTraceEnv
    have heq_cond : Formula.satisfies K.traces Formula.emptyTraceEnv Δ (ehBody k) ↔ evalCond Δ := by
      rw [hsat]
    split_ifs with hk
    · simpa only [evalOf, hk, ↓reduceIte] using heq_cond
    · rw [Formula.satisfies_dual_iff]
      simpa only [evalOf, hk, ↓reduceIte] using not_congr heq_cond
  rw [hcongr]
  suffices hmain : ∀ m b (hbm : b + m = k) (Δ : ℕ → Set Trace),
      AltNonempty K.traces b (m + 1) evalOf Δ ↔
        Alternation (decide (b % 2 = 0)) (List.replicate (m + 1) (2 ^ P))
          (fun rest ↦ P_alt (ehPrefWord r P b Δ ++ rest)) by
    simpa [ehPrefWord] using hmain k 0 (Nat.zero_add k) (Formula.initSetEnv K.traces)
  intro m
  induction m with
  | zero =>
    intro b hbm Δ
    have hbk : b = k := by omega
    subst b
    have hFinal := altNonempty_succinctDAG_final hx hrP c cnf hvars hInputLt hPrefSat W_of
      hCnfIff Δ
    by_cases hk : k % 2 = 0
    · simp only [AltNonempty_succ, AltNonempty_zero, hk, ↓reduceIte, decide_true,
        List.replicate_succ, List.replicate_zero, alternation_true_cons, alternation_nil,
        List.append_nil, evalOf, P_alt]
      exact hFinal
    · simp only [AltNonempty_succ, AltNonempty_zero, hk, ↓reduceIte, decide_false,
        List.replicate_succ, List.replicate_zero, alternation_false_cons, alternation_nil,
        List.append_nil, evalOf, P_alt]
      constructor
      · intro hall u hu hW'
        obtain ⟨A, hAK, hAne, hsat⟩ := hFinal.mpr ⟨u, hu, hW'⟩
        exact hall A hAK hAne hsat
      · intro hall A hAK hAne hsat
        obtain ⟨u, hu, hW'⟩ := hFinal.mp ⟨A, hAK, hAne, hsat⟩
        exact hall u hu hW'
  | succ m ih =>
    intro b hbm Δ
    have hbk : b < k := by omega
    have hEncode : ∀ u : List Bool, u.length = 2 ^ P →
        ∃ A ⊆ K.traces, A.Nonempty ∧ decodeExpBlock r P b A = u := by
      intro u hu
      let A : Set Trace :=
        { sentT } ∪
        { t | ∃ (j : ℕ) (hj : j < 2 ^ P), u[j]'(hu.symm ▸ hj) = true ∧
            t = sdVarTrace r (Tableau.inputLabel ((b + 1) * 2 ^ P + j)) true }
      have hAK : A ⊆ K.traces := by
        rintro t (rfl | ⟨j, hj, _, rfl⟩)
        · exact hSentMem
        · exact (mem_traces_succinctDAG_iff ..).mpr
            (Or.inl ⟨_, hInputLt b (by omega) j hj, true, rfl⟩)
      refine ⟨A, hAK, ⟨sentT, Or.inl rfl⟩, ?_⟩
      apply List.ext_getElem
      · rw [length_decodeExpBlock, hu]
      · intro j hj1 hj2
        have hj : j < 2 ^ P := by simpa [length_decodeExpBlock] using hj1
        simp only [decodeExpBlock, List.getElem_map, List.getElem_range]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, A, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro (h | ⟨j', hj', hu', heq⟩)
          · exact absurd h.symm (sdOutMapTrace_ne_sdVarTrace (by omega))
          · have hveq := (sdVarTrace_injective_eh (hInputLt b (by omega) j hj)
              (hInputLt b (by omega) j' hj') heq).1
            simp only [Tableau.inputLabel] at hveq
            have hjeq : j = j' := by omega
            subst hjeq; exact hu'
        · intro huj; exact Or.inr ⟨j, hj, huj, rfl⟩
    by_cases hb : b % 2 = 0
    · have hb1 : ¬((b + 1) % 2 = 0) := by omega
      simp only [AltNonempty_succ, hb, ↓reduceIte, decide_true, List.replicate_succ,
        alternation_true_cons]
      constructor
      · rintro ⟨A, _, _, hrest⟩
        refine ⟨decodeExpBlock r P b A, length_decodeExpBlock r P b A, ?_⟩
        have hstep := (ih (b + 1) (by omega) (Function.update Δ (b + 1) A)).mp hrest
        simp only [hb1, decide_false] at hstep ⊢
        refine (alternation_congr fun rest ↦ ?_).mp hstep
        rw [ehPrefWord_succ, List.append_assoc]
      · rintro ⟨u, hu, hrest⟩
        obtain ⟨A, hAK, hAne, hdec⟩ := hEncode u hu
        refine ⟨A, hAK, hAne, (ih (b + 1) (by omega) (Function.update Δ (b + 1) A)).mpr ?_⟩
        simp only [hb1, decide_false] at hrest ⊢
        refine (alternation_congr fun rest ↦ ?_).mp hrest
        rw [ehPrefWord_succ, hdec, List.append_assoc]
    · have hb1 : (b + 1) % 2 = 0 := by omega
      simp only [AltNonempty_succ, hb, ↓reduceIte, decide_false, List.replicate_succ,
        alternation_false_cons]
      constructor
      · intro hall u hu
        obtain ⟨A, hAK, hAne, hdec⟩ := hEncode u hu
        have hstep := (ih (b + 1) (by omega) (Function.update Δ (b + 1) A)).mp (hall A hAK hAne)
        simp only [hb1, decide_true] at hstep ⊢
        refine (alternation_congr fun rest ↦ ?_).mp hstep
        rw [ehPrefWord_succ, hdec, List.append_assoc]
      · intro hall A hAK hAne
        have hrest := hall (decodeExpBlock r P b A) (length_decodeExpBlock r P b A)
        refine (ih (b + 1) (by omega) (Function.update Δ (b + 1) A)).mpr ?_
        simp only [hb1, decide_true] at hrest ⊢
        refine (alternation_congr fun rest ↦ ?_).mp hrest
        rw [ehPrefWord_succ, List.append_assoc]

/-! ### Theorem `proofs:exphierarchy:complete`: `Σ^{EXP}_{k+1}` and `Π^{EXP}_{k+1}` Completeness -/

private theorem poly_eval_le_sum_eval (ps : List (Polynomial ℕ)) {p : Polynomial ℕ} (hp : p ∈ ps)
    (n : ℕ) : p.eval n ≤ ps.sum.eval n := by
  induction ps with
  | nil => simp at hp
  | cons p0 ps0 ih =>
    simp only [List.sum_cons, Polynomial.eval_add]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private theorem mcHyper2Acyclic_sigmaEXPHard_acyclic (k : ℕ) {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ SigmaEXP (k + 1) enc) :
    ∃ f : α → KripkeStructure, ComputableInPolyTime f enc encKripke ∧
      (∀ a, (f a).IsAcyclic) ∧
      (∀ a, a ∈ A ↔ f a ∈ MCHyper2Acyclic (phiSigmaAcyclic k)) := by
  rw [mem_SigmaEXP_iff] at hA
  obtain ⟨ps, V, d, T_V, hpsLen, hVO, hTbnd, hV⟩ := hA
  let W : α × List Bool → Bool := fun p ↦ if k % 2 = 0 then V p else !V p
  have hWO : ComputableInO W (encPair enc encBits) encBool T_V T_V := by
    by_cases hk : k % 2 = 0
    · simpa [W, hk] using hVO
    · have hNot : ComputableInO (fun b : Bool ↦ !b) encBool encBool
          (fun b ↦ (encBool b).length) (fun b ↦ (encBool b).length) := by
        obtain ⟨T', S', hT', hS', hO'⟩ := ComputableInPolyTime.bool_not.exists_computableInO
        obtain ⟨c, dc, hc⟩ := hT'.exists_le
        obtain ⟨c2, d2, hc2⟩ := hS'.exists_le
        have hlen : ∀ b : Bool, (encBool b).length = 1 := fun b ↦ by cases b <;> rfl
        refine hO'.weaken ⟨c * 2 ^ dc + 1, fun b ↦ ?_⟩ ⟨c2 * 2 ^ d2 + 1, fun b ↦ ?_⟩
        · have := hc b; dsimp only at this ⊢; rw [hlen] at this ⊢
          have h2 : (1 + 1 : ℕ) ^ dc = 2 ^ dc := rfl
          rw [h2] at this; omega
        · have := hc2 b; dsimp only at this ⊢; rw [hlen] at this ⊢
          have h2 : (1 + 1 : ℕ) ^ d2 = 2 ^ d2 := rfl
          rw [h2] at this; omega
      have hcomp := hNot.comp_linear hVO
      simpa only [W, hk, ↓reduceIte, Function.comp_def] using hcomp
  obtain ⟨c₁, d₁, k₁, Q₁, _, tm₁, htm₁⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_ehUnpack ps)
  obtain ⟨c₂, k₂, Q₂, _, tm₂, htm₂⟩ :=
    Internal.NormalForm.bigO hWO.computableInBigO
  let tm := tm₂.comp tm₁ true
  let kT := max k₁ k₂ + 2
  let StateT := ((Q₁ ⊕ RewindWorkState) ⊕ (MarkWorkState ⊕ Q₂ ⊕ MarkWorkState) ⊕
    Unit ⊕ RewindWorkState)
  let _ : Fintype StateT := Fintype.ofFinite StateT
  let _ : DecidableEq StateT := Classical.decEq StateT
  let P_poly : Polynomial ℕ := ps.sum + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  let P (a : α) : ℕ := P_poly.eval (enc a).length
  let N (a : α) : ℕ := (k + 2) * 2 ^ P a
  let T (a : α) : ℕ :=
    2 ^ (P a + (k + 2).size + 1) +
    5 * c₁ * (N a + 1) ^ d₁ +
    c₂ * (2 ^ ((enc a).length ^ d + d) + 1) + 10
  let q (a : α) : ℕ := Tableau.clauseBits kT StateT (T a)
  let r (a : α) : ℕ := Tableau.labelBits kT StateT (T a)
  let blocks (a : α) : List (List (Bool × Bool)) := (List.range k).map (ehBlockSpec (r a) (P a))
  let inp (a : α) : SuccinctDAGInput :=
    (((q a, r a), Tableau.Decoder.decoderCode tm (frame (enc a), N a, T a)), (false, blocks a))
  let red : α → KripkeStructure :=
    (fun p : SuccinctDAGInput ↦ succinctDAG p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) ∘ inp
  have hP_ge : ∀ a, ∀ p ∈ ps, p.eval (enc a).length ≤ P a := by
    intro a p hp
    have hsum := poly_eval_le_sum_eval ps hp (enc a).length
    have : P a = ps.sum.eval (enc a).length + 2 * (enc a).length + 2 := by
      simp [P, P_poly]
    omega
  have hFrameLe : ∀ a, (frame (enc a)).length ≤ 2 ^ P a := by
    intro a
    have hP2 : 2 * (enc a).length + 2 ≤ P a := by simp [P, P_poly]
    have hflen : (frame (enc a)).length = 2 * (enc a).length + 1 := length_frame (enc a)
    exact (by omega : (frame (enc a)).length ≤ P a).trans Nat.lt_two_pow_self.le
  refine ⟨red, ?_,
    fun a ↦ by simp only [red, inp, Function.comp_apply]; exact succinctDAG_isAcyclic ..,
    fun a ↦ ?_⟩
  · -- Polynomial-time computability of `red`.
    have hFrame : ComputableInPolyTime (fun a : α ↦ frame (enc a)) enc encBits :=
      ComputableInPolyTime.bitsFrame enc
    have hLenU : ComputableInPolyTime (fun a : α ↦ (enc a).length) enc encUnary :=
      ComputableInPolyTime.encoding_length enc
    have hP : ComputableInPolyTime P enc encUnary :=
      (ComputableInPolyTime.unary_eval P_poly).comp hLenU
    have h2P : ComputableInPolyTime (fun a : α ↦ 2 ^ P a) enc encNat :=
      ComputableInPolyTime.binary_two_pow.comp hP
    have hN : ComputableInPolyTime N enc encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (k + 2)) h2P
    have hN1 : ComputableInPolyTime (fun a : α ↦ N a + 1) enc encNat :=
      ComputableInPolyTime.binary_add' hN (ComputableInPolyTime.const 1)
    have hNpow : ComputableInPolyTime (fun a : α ↦ (N a + 1) ^ d₁) enc encNat :=
      computableInPolyTime_binary_pow_const hN1 d₁
    have hTerm1 : ComputableInPolyTime (fun a : α ↦ 2 ^ (P a + (k + 2).size + 1)) enc encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hP (ComputableInPolyTime.const (k + 2).size))
          (ComputableInPolyTime.const 1))
    have hTerm2 : ComputableInPolyTime (fun a : α ↦ 5 * c₁ * (N a + 1) ^ d₁) enc encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (5 * c₁)) hNpow
    have h2Exp : ComputableInPolyTime (fun a : α ↦ 2 ^ ((enc a).length ^ d + d)) enc encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.unary_pow d).comp hLenU)
          (ComputableInPolyTime.const d))
    have hTerm3 : ComputableInPolyTime
        (fun a : α ↦ c₂ * (2 ^ ((enc a).length ^ d + d) + 1)) enc encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c₂)
        (ComputableInPolyTime.binary_add' h2Exp (ComputableInPolyTime.const 1))
    have hT : ComputableInPolyTime T enc encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' hTerm1 hTerm2) hTerm3)
        (ComputableInPolyTime.const 10)
    have hTSize : ComputableInPolyTime (fun a : α ↦ (T a).size) enc encUnary :=
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.natBits.comp hT)).of_enc_eq
        fun a ↦ congrArg encUnary (by simp [Nat.size_eq_bits_len])
    have h2T : ComputableInPolyTime (fun a : α ↦ 2 * T a) enc encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hT
    have hColBits : ComputableInPolyTime (fun a : α ↦ Tableau.colBits (T a)) enc encUnary :=
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.natBits.comp h2T)).of_enc_eq
        fun a ↦ congrArg encUnary (by
          change Tableau.colBits (T a) = (2 * T a).bits.length
          rw [Tableau.colBits, Nat.size_eq_bits_len])
    have hTimeBits : ComputableInPolyTime (fun a : α ↦ Tableau.timeBits (T a)) enc encUnary :=
      hTSize.of_enc_eq fun a ↦ congrArg encUnary (by simp [Tableau.timeBits])
    have hSumBits := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.const (Tableau.slotBits kT StateT)) hColBits) hTimeBits
    have hQ : ComputableInPolyTime q enc encUnary :=
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4) hSumBits).of_enc_eq
        fun _ ↦ rfl
    have hR : ComputableInPolyTime r enc encUnary :=
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hSumBits).of_enc_eq
        fun _ ↦ rfl
    have hCode := (MIP.computableInPolyTime_decoderCode tm).comp
      (hFrame.prod (hN.prod hT))
    have hBlks : ComputableInPolyTime blocks enc (encList (encList (encPair encBool encBool))) :=
      (computableInPolyTime_ehBlockSpecs k).comp (hR.prod hP)
    have hInp : ComputableInPolyTime inp enc encSuccinctDAGInput :=
      ((hQ.prod hR).prod hCode).prod ((ComputableInPolyTime.const false).prod hBlks)
    exact computableInPolyTime_succinctDAG.comp hInp
  · -- Correctness: `a ∈ A ↔ red a ∈ MCHyper2Acyclic (phiSigmaAcyclic k)`.
    have hNT : N a < 2 * T a := by
      have h1 : k + 2 < 2 ^ (k + 2).size := Nat.lt_size_self (k + 2)
      have h2 : N a < 2 ^ (k + 2).size * 2 ^ P a :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos (P a))
      have h3 : 2 ^ (k + 2).size * 2 ^ P a = 2 ^ (P a + (k + 2).size) := by
        rw [Nat.mul_comm, ← Nat.pow_add]
      have h4 : 2 ^ (P a + (k + 2).size) ≤ 2 ^ (P a + (k + 2).size + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp only [T]; omega
    have hrP : P a + 2 + (k + 2).size ≤ r a := by
      have h1 : 2 ^ (P a + (k + 2).size + 1) ≤ 2 * T a := by dsimp only [T]; omega
      have h2 : 2 * T a < 2 ^ (2 * T a).size := Nat.lt_size_self (2 * T a)
      have h3 : P a + (k + 2).size + 1 < (2 * T a).size :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (Nat.lt_of_le_of_lt h1 h2)
      change P a + 2 + (k + 2).size ≤ 2 + (_ + (2 * T a).size + _)
      omega
    have hxN : (frame (enc a)).length ≤ N a :=
      (hFrameLe a).trans (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨c, hcode, _, heval⟩ :=
      Tableau.Decoder.exists_decoder tm (frame (enc a)) (n := N a) (T := T a) hNT hxN
    have hred_eq : red a = succinctDAG (q a) (r a) c.code false (blocks a) := by
      simp [red, inp, hcode]
    have hacyc : (red a).IsAcyclic := by rw [hred_eq]; exact succinctDAG_isAcyclic _ _ _ _ _
    simp only [mem_mcHyper2Acyclic_iff, hacyc, true_and]
    rw [hred_eq]
    have hB : ∀ p ∈ ps, 2 ^ p.eval (enc a).length ≤ 2 ^ P a := fun p hp ↦
      Nat.pow_le_pow_right (by norm_num) (hP_ge a p hp)
    let W_of : List Bool → Prop := fun w ↦
      W (a, sliceBlocks (ps.map fun p ↦ 2 ^ p.eval (enc a).length)
        (List.replicate (k + 1) (2 ^ P a)) w) = true
    have hW_run : ∀ y : List Bool, y.length = (k + 2) * 2 ^ P a → frame (enc a) <+: y →
        (OutView.ofList (tm.runFrom (tm.initCfg y) (T a)).output = .one true ↔
          W_of (y.drop (2 ^ P a))) := by
      intro y hylen hpref
      have hyN : y.length = N a := hylen
      have hyl' : y.length = (ps.length + 1) * 2 ^ P a := by rw [hpsLen]; exact hylen
      have hunp := ehUnpack_eq enc ps a (P a) hB y hyl' hpref
      let wSliced := sliceBlocks (ps.map fun p ↦ 2 ^ p.eval (enc a).length)
        (List.replicate ps.length (2 ^ P a)) (y.drop (2 ^ P a))
      have hwLen : wSliced.length = (ps.map fun p ↦ 2 ^ p.eval (enc a).length).sum :=
        length_sliceBlocks_eq _ _ _ (by simp) (fun i h1 h2 ↦ by
          simp only [List.getElem_map, List.getElem_replicate]
          exact hB _ (List.getElem_mem (by simpa using h1)))
          (by rw [List.length_drop, hylen, List.sum_replicate, smul_eq_mul, hpsLen]; ring_nf; omega)
      have hTV : T_V (a, wSliced) ≤ 2 ^ ((enc a).length ^ d + d) := hTbnd a wSliced hwLen
      have htm1' : tm₁.ComputesTidilyInTimeAndSpace y (encPair enc encBits (a, wSliced))
          (c₁ * (y.length + 1) ^ d₁) (c₁ * (y.length + 1) ^ d₁) := by
        simpa [encBits, hunp, wSliced] using htm₁ y
      have hcomp := htm1'.comp (htm₂ (a, wSliced)) true
      have h1len : (encPair enc encBits (a, wSliced)).length ≤ c₁ * (y.length + 1) ^ d₁ :=
        htm1'.computesInTimeAndSpace.length_output_le
      have hrun_le : c₁ * (y.length + 1) ^ d₁ + c₂ * (T_V (a, wSliced) + 1) +
          4 * (encPair enc encBits (a, wSliced)).length + 9 ≤ T a := by
        have h2 : c₂ * (T_V (a, wSliced) + 1) ≤ c₂ * (2 ^ ((enc a).length ^ d + d) + 1) :=
          Nat.mul_le_mul_left c₂ (by omega)
        rw [hyN] at h1len ⊢
        calc c₁ * (N a + 1) ^ d₁ + c₂ * (T_V (a, wSliced) + 1) +
              4 * (encPair enc encBits (a, wSliced)).length + 9
            ≤ c₁ * (N a + 1) ^ d₁ + c₂ * (2 ^ ((enc a).length ^ d + d) + 1) +
              4 * (c₁ * (N a + 1) ^ d₁) + 9 := by
              have h4 : 4 * (encPair enc encBits (a, wSliced)).length ≤
                  4 * (c₁ * (N a + 1) ^ d₁) := Nat.mul_le_mul_left 4 h1len
              omega
          _ = 5 * c₁ * (N a + 1) ^ d₁ + c₂ * (2 ^ ((enc a).length ^ d + d) + 1) + 9 := by ring
          _ ≤ T a := by dsimp only [T]; linarith [Nat.zero_le (2 ^ (P a + (k + 2).size + 1))]
      have hrun := (hcomp.computesInTimeAndSpace.runFrom_of_le hrun_le).2
      change OutView.ofList (tm.runFrom (tm.initCfg y) (T a)).output = .one true ↔
        W (a, sliceBlocks (ps.map fun p ↦ 2 ^ p.eval (enc a).length)
          (List.replicate (k + 1) (2 ^ P a)) (y.drop (2 ^ P a))) = true
      rw [← hpsLen]
      change OutView.ofList (tm.runFrom (tm.initCfg y) (T a)).output = .one true ↔
        W (a, wSliced) = true
      rw [hrun]
      have henc : encBool (W (a, wSliced)) = [W (a, wSliced)] := rfl
      rw [henc]
      cases W (a, wSliced) <;> simp [OutView.ofList]
    let cnfA := Tableau.succinctCNF tm (frame (enc a)) (N a) (T a)
    have hqA : 1 ≤ q a := by dsimp only [q, Tableau.clauseBits]; omega
    have hlenA : cnfA.length = 2 ^ q a := Tableau.length_succinctCNF tm (frame (enc a)) (N a) (T a)
    have h3A : ∀ C ∈ cnfA, C.length = 3 := fun C hC ↦ Tableau.length_of_mem_succinctCNF tm hC
    have hvarsA : ∀ C ∈ cnfA, ∀ l ∈ C, l.1 < 2 ^ r a := fun C hC l hl ↦
      Tableau.lt_two_pow_labelBits_of_mem_vars tm hNT hxN (CNF.mem_vars.mpr ⟨C, hC, l.2, hl⟩)
    have heval_ehA := decoder_eval_to_eh (q := q a) (r := r a) c cnfA hlenA h3A fun idx hidx ↦ by
      have hget : cnfA[idx]'(hlenA.symm ▸ hidx) =
          Tableau.clauseAt tm (frame (enc a)) (N a) (T a) idx := by
        simp [cnfA, Tableau.succinctCNF]
      rw [hget]
      exact heval idx hidx
    have hInputLtA : ∀ b < k + 1, ∀ j < 2 ^ P a,
        Tableau.inputLabel ((b + 1) * 2 ^ P a + j) < 2 ^ r a := fun b hb j hj ↦
      Tableau.inputLabel_lt (k := kT) (State := StateT) (by
        have : (b + 1) * 2 ^ P a + j < N a := by
          dsimp only [N]
          have h1 : b + 1 ≤ k + 1 := by omega
          nlinarith [Nat.two_pow_pos (P a)]
        omega)
    have hPrefSatA : ∀ σ : ℕ → Bool, cnfA.eval σ = true →
        ∀ i (hi : i < (frame (enc a)).length), σ (Tableau.inputLabel i) = (frame (enc a))[i] :=
      fun σ hσ i hi ↦ eval_succinctCNF_prefix tm hNT hxN hσ i hi
    have hCnfIffA : ∀ y : List Bool, y.length = (k + 2) * 2 ^ P a → frame (enc a) <+: y →
        ((∃ σ : ℕ → Bool, cnfA.eval σ = true ∧
            ∀ i (hi : i < y.length), σ (Tableau.inputLabel i) = y[i]) ↔
          W_of (y.drop (2 ^ P a))) := by
      intro y hylen hpref
      have h1 := (exists_eval_succinctCNF_input_iff tm hNT hylen hpref).trans (hW_run y hylen hpref)
      simpa only [cnfA, N, ← hylen] using h1
    rw [altNonempty_succinctDAG_bridge hqA (hFrameLe a) hrP c cnfA hlenA h3A hvarsA heval_ehA
      hInputLtA hPrefSatA W_of hCnfIffA]
    have hV_simp : (fun w ↦ if k % 2 = 0 then W_of w else ¬W_of w) =
        fun w ↦ V (a, sliceBlocks (ps.map fun p ↦ 2 ^ p.eval (enc a).length)
          (List.replicate (k + 1) (2 ^ P a)) w) = true := by
      funext w
      by_cases hk : k % 2 = 0 <;> simp [W_of, W, hk]
    rw [hV_simp, hV a, ← hpsLen]
    exact (alternation_sliceBlocks true (ns := ps.map fun p ↦ 2 ^ p.eval (enc a).length)
      (ms := List.replicate ps.length (2 ^ P a)) (by simp)
      (fun i h1 h2 ↦ by
        simp only [List.getElem_map, List.getElem_replicate]
        exact hB _ (List.getElem_mem (by simpa using h1)))
      (fun w ↦ V (a, w) = true)).symm

/-- **Theorem `proofs:exphierarchy:complete` (`Σ_k` hardness)**: for every `k : ℕ`,
`MCHyper2Acyclic (phiSigmaAcyclic k)` is `Σ^{EXP}_{k+1}`-hard under polynomial-time many-one
reductions. -/
theorem mcHyper2Acyclic_sigmaEXPHard (k : ℕ) :
    SigmaEXPHard (k + 1) encKripke (MCHyper2Acyclic (phiSigmaAcyclic k)) := by
  intro α enc A hA
  obtain ⟨f, hf, _, hred⟩ := mcHyper2Acyclic_sigmaEXPHard_acyclic k hA
  exact ⟨f, hf, hred⟩

/-- **Theorem `proofs:exphierarchy:complete` (`Σ_k` completeness)**: for every `k : ℕ`,
`MCHyper2Acyclic (phiSigmaAcyclic k)` is `Σ^{EXP}_{k+1}`-complete under polynomial-time many-one
reductions. -/
theorem mcHyper2Acyclic_sigmaEXPComplete (k : ℕ) :
    SigmaEXPComplete (k + 1) encKripke (MCHyper2Acyclic (phiSigmaAcyclic k)) :=
  ⟨mcHyper2Acyclic_sigmaK_mem_SigmaEXP k (phiSigmaAcyclic k) (phiSigmaAcyclic_isSigmaK k),
   mcHyper2Acyclic_sigmaEXPHard k⟩

/-- **Theorem `proofs:exphierarchy:complete` (`Π_k` hardness)**: for every `k : ℕ`,
`MCHyper2Acyclic (phiPiAcyclic k)` is `Π^{EXP}_{k+1}`-hard under polynomial-time many-one
reductions. -/
theorem mcHyper2Acyclic_piEXPHard (k : ℕ) :
    PiEXPHard (k + 1) encKripke (MCHyper2Acyclic (phiPiAcyclic k)) := by
  intro α enc A hA
  have hc : Aᶜ ∈ SigmaEXP (k + 1) enc := compl_mem_SigmaEXP_iff.mpr hA
  obtain ⟨f, hf, hAc, hred⟩ := mcHyper2Acyclic_sigmaEXPHard_acyclic k hc
  refine ⟨f, hf, fun a ↦ ?_⟩
  have hredA := hred a
  simp only [Set.mem_compl_iff, mem_mcHyper2Acyclic_iff, hAc a, true_and,
    phiPiAcyclic_eq, Formula.models_iff, Formula.satisfies_dual_iff] at hredA ⊢
  tauto

/-- **Theorem `proofs:exphierarchy:complete` (`Π_k` completeness)**: for every `k : ℕ`,
`MCHyper2Acyclic (phiPiAcyclic k)` is `Π^{EXP}_{k+1}`-complete under polynomial-time many-one
reductions. -/
theorem mcHyper2Acyclic_piEXPComplete (k : ℕ) :
    PiEXPComplete (k + 1) encKripke (MCHyper2Acyclic (phiPiAcyclic k)) :=
  ⟨mcHyper2Acyclic_piK_mem_PiEXP k (phiPiAcyclic k) (phiPiAcyclic_isPiK k),
   mcHyper2Acyclic_piEXPHard k⟩

end Papers.arxiv_2601_12361
