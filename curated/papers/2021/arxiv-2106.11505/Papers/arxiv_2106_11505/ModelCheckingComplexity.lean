module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2106_11505.Logic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_11505.ModelChecking

/-!
# Model Checking Complexity Lower Bound (Theorem 3 Formalization Note)

This module formalizes the polynomial-time reduction from propositional CNF-UNSAT (coNP-complete)
to model checking of the counting temporal logic of R. Ramanujam, *Reasoning about Emergence of
Collective Memory* (`arXiv:2106.11505`, TARK 2021, Section 3.2, `main.tex:793–796`).

## Main results

- `cnfUnsat_iff_modelSatisfies` and `cnfFormula_size_le`: every CNF formula `ψ` with `s` variables
  and `m` clauses is unsatisfiable iff `cnfMemorySystem ψ` (over fixed `|N| = 3`, `|Γ| = 3`, with
  `|Q| ≤ 3(2sm + s + 3m + 5)`) satisfies the `O(log m)`-size sentence `cnfFormula (codeWidth m)`.
  Hence, for general quantified sentences, an algorithm running in time polynomial in `|M|` (or
  `|G_M|`) and singly exponential in `|φ|` would imply `coNP ⊆ P`.
-/

public section

namespace Papers.arxiv_2106_11505

/-! ### Complexity lower bound: polynomial-time reduction from CNF-UNSAT (Formalization Note) -/

section ComplexityLowerBound

/-- A propositional CNF formula over `s` Boolean variables `Fin s`: a list of clauses, where each
clause is a list of literals `(var, polarity)`. -/
abbrev CNFFormula (s : ℕ) := List (List (Fin s × Bool))

/-- Satisfiability of a CNF formula `ψ` over `s` Boolean variables. -/
def CNFSat {s : ℕ} (ψ : CNFFormula s) : Prop :=
  ∃ α : Fin s → Bool, ∀ C ∈ ψ, ∃ l ∈ C, α l.1 = l.2

/-- Whether setting variable `a` to Boolean value `b` satisfies clause `c` of `ψ`. -/
def litSatisfiesClause {s : ℕ} (ψ : CNFFormula s) (a : Fin s) (b : Bool) (c : Fin ψ.length) :
    Bool :=
  decide ((a, b) ∈ ψ[c.val])

/-- Base-3 code length `r = clog 3 (m + 1)` so `m < 3 ^ r ≤ 3 * (m + 1)`. -/
def codeWidth (m : ℕ) : ℕ :=
  max 1 (Nat.clog 3 (m + 1))

/-- Every index `c ≤ m` fits strictly below `3 ^ codeWidth m`. -/
theorem lt_three_pow_codeWidth (m : ℕ) : m < 3 ^ codeWidth m := by
  have h1 : m + 1 ≤ 3 ^ Nat.clog 3 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
  have h2 : 3 ^ Nat.clog 3 (m + 1) ≤ 3 ^ codeWidth m :=
    Nat.pow_le_pow_right (by decide) (le_max_right 1 _)
  omega

/-- The code space `3 ^ codeWidth m` is linear in `m`: at most `3 * (m + 1)`. -/
theorem three_pow_codeWidth_le (m : ℕ) : 3 ^ codeWidth m ≤ 3 * (m + 1) := by
  by_cases hm : Nat.clog 3 (m + 1) = 0
  · have hcw : codeWidth m = 1 := by simp [codeWidth, hm]
    rw [hcw]; omega
  · have hcw : codeWidth m = Nat.clog 3 (m + 1) := by simp [codeWidth]; omega
    rw [hcw]
    have hlt : 3 ^ (Nat.clog 3 (m + 1) - 1) < m + 1 := by
      have hpos : 0 < Nat.clog 3 (m + 1) := Nat.pos_of_ne_zero hm
      by_contra hge
      push Not at hge
      have hle : Nat.clog 3 (m + 1) ≤ Nat.clog 3 (m + 1) - 1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr hge
      omega
    have heq : 3 ^ Nat.clog 3 (m + 1) = 3 * 3 ^ (Nat.clog 3 (m + 1) - 1) := by
      conv_lhs => rw [show Nat.clog 3 (m + 1) = (Nat.clog 3 (m + 1) - 1) + 1 by omega, pow_succ']
    omega

/-- Vertex type of the polynomial-size DAG encoding all truth assignments of a CNF formula `ψ`
with `s` variables and `m = ψ.length` clauses. -/
inductive CNFNode (s m : ℕ) where
  /-- Decision point before choosing variable `a` (`choice ⟨s, _⟩` is after all variables). -/
  | choice (a : Fin (s + 1))
  /-- Clause-scanning node after setting variable `a` to `b`, testing clause `c`. -/
  | scan (a : Fin s) (b : Bool) (c : Fin m)
  /-- Padding chain emitting unused base-3 codes `m, m + 1, ..., 3^r - 1`. -/
  | pad (k : Fin (3 ^ codeWidth m - m))
  /-- Unique terminal sink node. -/
  | sink
  deriving DecidableEq

instance instFintypeCNFNode (s m : ℕ) : Fintype (CNFNode s m) := by
  let e : CNFNode s m ≃
      (Fin (s + 1) ⊕ (Fin s × Bool × Fin m)) ⊕ (Fin (3 ^ codeWidth m - m) ⊕ Unit) :=
    { toFun := fun
        | .choice a => Sum.inl (Sum.inl a)
        | .scan a b c => Sum.inl (Sum.inr (a, b, c))
        | .pad k => Sum.inr (Sum.inl k)
        | .sink => Sum.inr (Sum.inr ())
      invFun := fun
        | Sum.inl (Sum.inl a) => .choice a
        | Sum.inl (Sum.inr (a, b, c)) => .scan a b c
        | Sum.inr (Sum.inl k) => .pad k
        | Sum.inr (Sum.inr ()) => .sink
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with (a | ⟨a, b, c⟩) | (k | ⟨⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Exact vertex count of the CNF DAG: linear in `s · m + m` (at most `2 s m + s + 3 m + 5`). -/
theorem card_cnfNode_le (s m : ℕ) :
    Fintype.card (CNFNode s m) ≤ 2 * s * m + s + 3 * m + 5 := by
  have he : Fintype.card (CNFNode s m) =
      (s + 1) + s * 2 * m + (3 ^ codeWidth m - m) + 1 := by
    let e : CNFNode s m ≃
        (Fin (s + 1) ⊕ (Fin s × Bool × Fin m)) ⊕ (Fin (3 ^ codeWidth m - m) ⊕ Unit) :=
      { toFun := fun
          | .choice a => Sum.inl (Sum.inl a)
          | .scan a b c => Sum.inl (Sum.inr (a, b, c))
          | .pad k => Sum.inr (Sum.inl k)
          | .sink => Sum.inr (Sum.inr ())
        invFun := fun
          | Sum.inl (Sum.inl a) => .choice a
          | Sum.inl (Sum.inr (a, b, c)) => .scan a b c
          | Sum.inr (Sum.inl k) => .pad k
          | Sum.inr (Sum.inr ()) => .sink
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun x ↦ by rcases x with (a | ⟨a, b, c⟩) | (k | ⟨⟩) <;> rfl }
    rw [Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod, mul_assoc, add_assoc]
  have hpow := three_pow_codeWidth_le m
  have hmul : s * 2 * m = 2 * s * m := by ring
  rw [he, hmul]
  omega

/-- Directed edges of the CNF assignment-scanning DAG. -/
@[expose] def cnfEdge {s : ℕ} (m : ℕ) : CNFNode s m → CNFNode s m → Prop
  | .choice a, u =>
    if ha : a.val < s then
      if hm : 0 < m then
        u = .scan ⟨a.val, ha⟩ false ⟨0, hm⟩ ∨ u = .scan ⟨a.val, ha⟩ true ⟨0, hm⟩
      else
        u = .choice ⟨a.val + 1, by omega⟩
    else
      u = .pad ⟨0, Nat.sub_pos_of_lt (lt_three_pow_codeWidth m)⟩
  | .scan a b c, u =>
    if hc : c.val + 1 < m then
      u = .scan a b ⟨c.val + 1, hc⟩
    else
      u = .choice ⟨a.val + 1, by omega⟩
  | .pad k, u =>
    if hk : k.val + 1 < 3 ^ codeWidth m - m then
      u = .pad ⟨k.val + 1, hk⟩
    else
      u = .sink
  | .sink, _ => False

instance instDecidableCnfEdge {s : ℕ} (m : ℕ) : DecidableRel (cnfEdge (s := s) m) := by
  intro u v
  cases u <;> simp only [cnfEdge] <;> (try split_ifs) <;> infer_instance

/-- Base-3 code emitted at each DAG vertex: scanning `(a, b, c)` emits `c` if `(a, b)` satisfies
clause `c`, else the dummy code `m`; `pad k` emits `m + k`; `choice` and `sink` emit `m`. -/
def cnfNodeCode {s : ℕ} (ψ : CNFFormula s) : CNFNode s ψ.length → ℕ
  | .choice _ => ψ.length
  | .scan a b c => if litSatisfiesClause ψ a b c then c.val else ψ.length
  | .pad k => ψ.length + k.val
  | .sink => ψ.length

/-- Distribution `(1, 1, 1)` on `Fin 3`. -/
def dist111 : SignalDist (Fin 3) (Finset.univ : Finset (Fin 3)).card where
  count _ := 1
  sum_eq := by decide

/-- Synchronized transition moving agent `i : Fin 3` from `(i, u)` to `(i, v)`. -/
def syncChange {s m : ℕ} (u v : CNFNode s m) : StateChange (Fin 3) (Fin 3 × CNFNode s m) :=
  fun i ↦ ((i, u), (i, v))

/-- Memory system over fixed `N = Fin 3` (`|N| = 3 > 2`) and fixed `Γ = Fin 3` faithfully
simulating the CNF assignment-scanning DAG. -/
def cnfMemorySystem {s : ℕ} (ψ : CNFFormula s) :
    MemorySystem (Fin 3) (Fin 3) (Fin 3 × CNFNode s ψ.length) where
  neighbourhoods := {Finset.univ}
  neighbourhoods_nonempty := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  mem_neighbourhoods_nonempty := by
    intro I hI
    rw [Finset.mem_singleton.mp hI]
    exact ⟨0, Finset.mem_univ 0⟩
  init := fun i ↦ (i, .choice 0)
  signal := Prod.fst
  trans I :=
    if hI : I = Finset.univ then
      hI ▸ (Finset.univ.filter fun p : CNFNode s ψ.length × CNFNode s ψ.length ↦
          cnfEdge ψ.length p.1 p.2).image (fun p ↦ (dist111, syncChange p.1 p.2))
    else ∅

/-- Valuation encoding the base-3 digits of `cnfNodeCode ψ v`: proposition `k : Fin r` holds at
state `(i, v)` iff the `k`-th base-3 digit of `cnfNodeCode ψ v` equals `i.val`. -/
@[expose] def cnfVal {s : ℕ} (ψ : CNFFormula s) :
    (Fin 3 × CNFNode s ψ.length) → Fin (codeWidth ψ.length) → Prop :=
  fun q k ↦ (cnfNodeCode ψ q.2 / 3 ^ k.val) % 3 = q.1.val

instance instDecidableCnfVal {s : ℕ} (ψ : CNFFormula s) (q : Fin 3 × CNFNode s ψ.length)
    (k : Fin (codeWidth ψ.length)) : Decidable (cnfVal ψ q k) := by
  dsimp only [cnfVal]; infer_instance

/-- Conjunction `⋀_{k < n} (prop k @ var k)`. -/
def cnfMatchBody (r : ℕ) : (n : ℕ) → n ≤ r → Formula (Fin 3) (Fin 3) (Fin r) (Fin r)
  | 0, _ => .top 0
  | 1, h => .prop ⟨0, h⟩ (.var ⟨0, h⟩)
  | n + 2, h =>
    .and (.prop ⟨n + 1, h⟩ (.var ⟨n + 1, h⟩)) (cnfMatchBody r (n + 1) (by omega))

/-- Wrap a formula in `∀ x_0 ... ∀ x_{n-1}`. -/
def wrapForall (r : ℕ) :
    (n : ℕ) → n ≤ r → Formula (Fin 3) (Fin 3) (Fin r) (Fin r) →
    Formula (Fin 3) (Fin 3) (Fin r) (Fin r)
  | 0, _, φ => φ
  | n + 1, h, φ => .forallAgent ⟨n, h⟩ (wrapForall r n (by omega) φ)

/-- Logarithmic-size sentence `¬ (∀ x_0 ... ∀ x_{r-1}, ◇ (⋀_{k < r} p_k @ x_k))`. -/
def cnfFormula (r : ℕ) : Formula (Fin 3) (Fin 3) (Fin r) (Fin r) :=
  .neg (wrapForall r r le_rfl (.future (cnfMatchBody r r le_rfl)))

/-- Size bound: `(cnfFormula r).size ≤ 10 * r + 4` (linear in `r = O(log m)`). -/
theorem cnfFormula_size_le (r : ℕ) : (cnfFormula r).size ≤ 10 * r + 4 := by
  have hbody : ∀ n (hn : n ≤ r), (cnfMatchBody r n hn).size ≤ 5 * n + 1 := by
    intro n
    induction n with
    | zero => intro _; simp [cnfMatchBody]
    | succ n ih =>
      cases n with
      | zero => intro _; simp [cnfMatchBody]
      | succ n =>
        intro hn
        have hprev := ih (by omega)
        simp only [cnfMatchBody, Formula.size_and, Formula.size_prop]
        omega
  have hwrap : ∀ n (hn : n ≤ r) (φ : Formula (Fin 3) (Fin 3) (Fin r) (Fin r)),
      (wrapForall r n hn φ).size ≤ φ.size + 3 * n := by
    intro n
    induction n with
    | zero => intro _ φ; simp [wrapForall]
    | succ n ih =>
      intro hn φ
      have hprev := ih (by omega) φ
      simp only [wrapForall, Formula.size_forallAgent]
      omega
  have h1 := hbody r le_rfl
  have h2 := hwrap r le_rfl (.future (cnfMatchBody r r le_rfl))
  simp only [cnfFormula, Formula.size_neg, Formula.size_future] at h2 ⊢
  omega

/-- **Polynomial-Time Reduction from CNF-UNSAT to Model Checking (`Formalization Note`)**:
For every CNF formula `ψ` with `s` variables and `m` clauses, `ψ` is unsatisfiable iff
`cnfMemorySystem ψ` (over fixed `|N| = 3`, `|Γ| = 3`, with `|Q| ≤ 3(2sm + s + 3m + 5)`) satisfies
the `O(log m)`-size sentence `cnfFormula (codeWidth m)`. -/
theorem cnfUnsat_iff_modelSatisfies {s : ℕ} (ψ : CNFFormula s) :
    ¬ CNFSat ψ ↔
      ModelSatisfies (cnfMemorySystem ψ) (cnfVal ψ) (cnfFormula (codeWidth ψ.length)) := by
  classical
  let M := cnfMemorySystem ψ
  let r := codeWidth ψ.length
  let m := ψ.length
  have hstep_sync : ∀ (u : CNFNode s m) (I : Finset (Fin 3))
      (χ' : Config (Fin 3) (Fin 3 × CNFNode s m)),
      M.Step (fun i ↦ (i, u)) I χ' →
        (χ' = fun i ↦ (i, u)) ∨ ∃ v : CNFNode s m, cnfEdge m u v ∧ χ' = fun i ↦ (i, v) := by
    intro u I χ' ⟨hI, σ, hmem, hχ'⟩
    have hIeq : I = Finset.univ := Finset.mem_singleton.mp hI
    subst hIeq
    simp only [M, cnfMemorySystem, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨u', v⟩, hedge, _, hσ⟩
    subst hσ
    by_cases hu : u' = u
    · subst hu
      right
      refine ⟨v, hedge, ?_⟩
      rw [hχ']
      funext i
      simp [applyUpdate_apply, M, cnfMemorySystem, syncChange]
    · left
      rw [hχ']
      funext i
      simp [applyUpdate_apply, M, cnfMemorySystem, syncChange, hu]
  have hstep_fwd : ∀ (u v : CNFNode s m), cnfEdge m u v →
      M.Step (fun i ↦ (i, u)) Finset.univ (fun i ↦ (i, v)) := by
    intro u v hedge
    refine ⟨Finset.mem_singleton_self _, syncChange u v, ?_, ?_⟩
    · simp only [M, cnfMemorySystem, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      refine ⟨(u, v), hedge, ?_, rfl⟩
      ext i
      simp only [dist111, distOf_count, Finset.filter_eq', Finset.mem_univ,
        ↓reduceIte, Finset.card_singleton]
    · funext i
      simp [applyUpdate_apply, M, cnfMemorySystem, syncChange]
  -- Base-3 decoding: `decodeBase3 η = ∑ k : Fin r, (η k).val * 3 ^ k.val < 3 ^ r`.
  let decodeBase3 : (Fin r → Fin 3) → ℕ := fun η ↦ ∑ k : Fin r, (η k).val * 3 ^ k.val
  have hdigits : ∀ (n : ℕ) (k : Fin r), n < 3 ^ r →
      ((n / 3 ^ k.val) % 3) < 3 := fun n k _ ↦ Nat.mod_lt _ (by decide)
  have hbase3_roundtrip : ∀ (c : ℕ) (η : Fin r → Fin 3), c < 3 ^ r →
      ((∀ k : Fin r, (c / 3 ^ k.val) % 3 = (η k).val) ↔ c = decodeBase3 η) := by
    intro c η hc
    -- Induct on `r'`: numbers `< 3^r'` are uniquely determined by their base-3 digits.
    have haux : ∀ (r' : ℕ) (a b : ℕ), a < 3 ^ r' → b < 3 ^ r' →
        (∀ j < r', (a / 3 ^ j) % 3 = (b / 3 ^ j) % 3) → a = b := by
      intro r'
      induction r' with
      | zero => intro a b ha hb _; omega
      | succ r' ih =>
        intro a b ha hb hdig
        have h0 : a % 3 = b % 3 := by simpa using hdig 0 (Nat.zero_lt_succ r')
        have hdiv : a / 3 = b / 3 := by
          apply ih (a / 3) (b / 3) (by rw [pow_succ'] at ha; omega) (by rw [pow_succ'] at hb; omega)
          intro j hj
          have hd := hdig (j + 1) (Nat.succ_lt_succ hj)
          simp only [pow_succ', ← Nat.div_div_eq_div_mul] at hd
          exact hd
        omega
    have hdec_lt : ∀ (n : ℕ) (f : Fin n → Fin 3),
        (∑ k : Fin n, (f k).val * 3 ^ k.val) < 3 ^ n := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have h1 := ih (fun k ↦ f k.castSucc)
        have h2 : (f (Fin.last n)).val ≤ 2 := Nat.lt_succ_iff.mp (f (Fin.last n)).isLt
        have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
        have hmul : (f (Fin.last n)).val * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ h2
        simp only [Fin.val_castSucc, Fin.val_last]
        omega
    have hdec_dig : ∀ (n : ℕ) (f : Fin n → Fin 3) (j : Fin n),
        ((∑ k : Fin n, (f k).val * 3 ^ k.val) / 3 ^ j.val) % 3 = (f j).val := by
      intro n
      induction n with
      | zero => intro f j; exact Fin.elim0 j
      | succ n ih =>
        intro f j
        rw [Fin.sum_univ_succ]
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]
          have hdvd : 3 ∣ ∑ x : Fin n, (f x.succ).val * 3 ^ x.succ.val := by
            apply Finset.dvd_sum
            intro x _
            simp only [Fin.val_succ, pow_succ']
            exact dvd_mul_of_dvd_right (dvd_mul_right 3 _) _
          rcases hdvd with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
        | succ j =>
          simp only [Fin.val_succ, pow_succ', Fin.val_zero, pow_zero, mul_one]
          have hsum_eq : ∑ x : Fin n, (f x.succ).val * (3 * 3 ^ x.val) =
              3 * ∑ x : Fin n, (f x.succ).val * 3 ^ x.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
          have hdiv1 :
              ((f 0).val + ∑ x : Fin n, (f x.succ).val * (3 * 3 ^ x.val)) / (3 * 3 ^ j.val) =
              (∑ x : Fin n, (f x.succ).val * 3 ^ x.val) / 3 ^ j.val := by
            rw [← Nat.div_div_eq_div_mul]
            congr 1
            rw [hsum_eq, Nat.add_mul_div_left _ _ (by decide),
              Nat.div_eq_of_lt (f 0).isLt, zero_add]
          rw [hdiv1]
          exact ih (fun x ↦ f x.succ) j
    constructor
    · intro h
      apply haux r c (decodeBase3 η) hc (hdec_lt r η)
      intro j hj
      rw [h ⟨j, hj⟩, ← hdec_dig r η ⟨j, hj⟩]
    · rintro rfl k
      exact hdec_dig r η k
  -- `cnfMatchBody` holds at `(i ↦ (i, v))` iff `cnfNodeCode ψ v = decodeBase3 η`.
  have hbody_sat : ∀ (n : ℕ) (hn : n ≤ r) (ρ : M.MaximalHistory) (t : ℕ) (v : CNFNode s m)
      (ht : ρ.stateAt t = some (fun i ↦ (i, v))) (η : Fin r → Fin 3),
      Sat M (cnfVal ψ) η ρ t (cnfMatchBody r n hn) ↔
        ∀ k : Fin r, k.val < n → (cnfNodeCode ψ v / 3 ^ k.val) % 3 = (η k).val := by
    intro n
    induction n with
    | zero =>
      intro _ ρ t v _ η
      simp [cnfMatchBody, sat_top]
    | succ n ih =>
      cases n with
      | zero =>
        intro hn ρ t v ht η
        simp only [cnfMatchBody, sat_prop_of_stateAt ht, Term.eval_var, cnfVal]
        constructor
        · intro h k hk
          have hk0 : k = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
          simpa [hk0] using h
        · intro h; exact h ⟨0, hn⟩ (by dsimp; omega)
      | succ n =>
        intro hn ρ t v ht η
        simp only [cnfMatchBody, sat_and, sat_prop_of_stateAt ht, Term.eval_var, cnfVal]
        rw [ih (by omega) ρ t v ht η]
        constructor
        · rintro ⟨h1, h2⟩ k hk
          by_cases hlt : k.val < n + 1
          · exact h2 k hlt
          · have hkeq : k = ⟨n + 1, hn⟩ := Fin.ext (by dsimp; omega)
            simpa [hkeq] using h1
        · intro h
          exact ⟨h ⟨n + 1, hn⟩ (by dsimp; omega), fun k hk ↦ h k (by omega)⟩
  -- Semantics of `wrapForall`: quantifies over all `η : Fin r → Fin 3`!
  have hwrap_sat : ∀ (n : ℕ) (hn : n ≤ r) (ρ : M.MaximalHistory)
      (φ : Formula (Fin 3) (Fin 3) (Fin r) (Fin r)) (η : Fin r → Fin 3),
      Sat M (cnfVal ψ) η ρ 0 (wrapForall r n hn φ) ↔
        ∀ η' : Fin r → Fin 3, (∀ k : Fin r, n ≤ k.val → η' k = η k) →
          Sat M (cnfVal ψ) η' ρ 0 φ := by
    intro n
    induction n with
    | zero =>
      intro _ ρ φ η
      simp only [wrapForall]
      constructor
      · intro h η' hagree
        have heq : η' = η := funext fun k ↦ hagree k (Nat.zero_le _)
        rwa [heq]
      · intro h; exact h η fun _ _ ↦ rfl
    | succ n ih =>
      intro hn ρ φ η
      simp only [wrapForall, sat_forallAgent]
      constructor
      · intro h η' hagree
        have hsub := (ih (by omega) ρ φ (Function.update η ⟨n, hn⟩ (η' ⟨n, hn⟩))).mp
          (h (η' ⟨n, hn⟩)) η'
        apply hsub
        intro k hk
        by_cases hkn : k.val = n
        · have hkeq : k = ⟨n, hn⟩ := Fin.ext hkn
          simp [hkeq]
        · have hkne : k ≠ ⟨n, hn⟩ := fun heq ↦ hkn (congrArg Fin.val heq)
          rw [Function.update_of_ne hkne]
          exact hagree k (by omega)
      · intro h j
        rw [ih (by omega) ρ φ (Function.update η ⟨n, hn⟩ j)]
        intro η' hagree
        apply h η'
        intro k hk
        have hkne : k ≠ ⟨n, hn⟩ := fun heq ↦ by
          have hv : k.val = n := congrArg Fin.val heq
          omega
        rw [hagree k (by omega), Function.update_of_ne hkne]
  -- Every state along any maximal history of `M` is synchronized `fun i ↦ (i, v)`.
  have hhist_sync : ∀ (ρ : M.MaximalHistory) (t : ℕ) (χ : Config (Fin 3) (Fin 3 × CNFNode s m)),
      ρ.stateAt t = some χ → ∃ v : CNFNode s m, χ = fun i ↦ (i, v) := by
    intro ρ t
    induction t with
    | zero =>
      intro χ hχ
      rw [ρ.stateAt_zero, Option.some.injEq] at hχ
      exact ⟨.choice 0, hχ.symm⟩
    | succ t ih =>
      intro χ hχ
      have hv : ρ.validIdx t := ρ.validIdx_of_le (Nat.le_succ t)
        (MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some hχ)
      rcases Option.isSome_iff_exists.mp hv with ⟨χp, hχp⟩
      obtain ⟨u, rfl⟩ := ih χp hχp
      obtain ⟨I, _, hst⟩ := ρ.step_of_stateAt hχp hχ
      rcases hstep_sync u I χ hst with rfl | ⟨v, _, rfl⟩
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
  -- Every code is `< 3 ^ r`.
  have hcode_lt : ∀ v : CNFNode s m, cnfNodeCode ψ v < 3 ^ r := by
    intro v
    cases v with
    | choice _ | sink => exact lt_three_pow_codeWidth m
    | scan a b c =>
      dsimp [cnfNodeCode]
      split_ifs
      · exact lt_trans c.isLt (lt_three_pow_codeWidth m)
      · exact lt_three_pow_codeWidth m
    | pad k =>
      dsimp [cnfNodeCode]
      have hk := k.isLt
      have hlt := lt_three_pow_codeWidth m
      dsimp only [r, m] at hk hlt ⊢
      omega
  -- Now prove the equivalence!
  rw [show (¬ CNFSat ψ ↔ ModelSatisfies M (cnfVal ψ) (cnfFormula r)) ↔
      (CNFSat ψ ↔ ¬ ModelSatisfies M (cnfVal ψ) (cnfFormula r)) by
    exact ⟨fun h ↦ by tauto, fun h ↦ by tauto⟩]
  -- Unfold `¬ ModelSatisfies M (cnfVal ψ) (cnfFormula r)`.
  have hneg_mod : ¬ ModelSatisfies M (cnfVal ψ) (cnfFormula r) ↔
      ∃ ρ : M.MaximalHistory, ∀ c : ℕ, c < 3 ^ r →
        ∃ t : ℕ, ∃ v : CNFNode s m, ρ.stateAt t = some (fun i ↦ (i, v)) ∧ cnfNodeCode ψ v = c := by
    rw [modelSatisfies_iff]
    push Not
    constructor
    · rintro ⟨ρ, η, hnsat⟩
      simp only [cnfFormula, sat_neg, not_not] at hnsat
      have hall := (hwrap_sat r le_rfl ρ (.future (cnfMatchBody r r le_rfl)) η).mp hnsat
      refine ⟨ρ, fun c hc ↦ ?_⟩
      let ηc : Fin r → Fin 3 := fun k ↦ ⟨(c / 3 ^ k.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hfut := hall ηc (fun k hk ↦ absurd k.isLt (not_lt.mpr hk))
      rcases hfut with ⟨t, _, hvt, hbt⟩
      rcases Option.isSome_iff_exists.mp hvt with ⟨χ, hχ⟩
      obtain ⟨v, rfl⟩ := hhist_sync ρ t χ hχ
      have hdig := (hbody_sat r le_rfl ρ t v hχ ηc).mp hbt
      have hdec_v : cnfNodeCode ψ v = decodeBase3 ηc :=
        (hbase3_roundtrip (cnfNodeCode ψ v) ηc (hcode_lt v)).mp (fun k ↦ hdig k k.isLt)
      have hdec_c : c = decodeBase3 ηc :=
        (hbase3_roundtrip c ηc hc).mp (fun k ↦ rfl)
      exact ⟨t, v, hχ, hdec_v.trans hdec_c.symm⟩
    · rintro ⟨ρ, hcov⟩
      refine ⟨ρ, fun _ ↦ 0, ?_⟩
      simp only [cnfFormula, sat_neg, not_not]
      rw [hwrap_sat r le_rfl ρ (.future (cnfMatchBody r r le_rfl)) (fun _ ↦ 0)]
      intro η _
      have hlt : decodeBase3 η < 3 ^ r := by
        -- Reuse the `hdec_lt` fact via `hbase3_roundtrip` or direct induction.
        have : ∀ (n : ℕ) (f : Fin n → Fin 3), (∑ k : Fin n, (f k).val * 3 ^ k.val) < 3 ^ n := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro f
            rw [Fin.sum_univ_castSucc]
            have h1 := ih (fun k ↦ f k.castSucc)
            have h2 : (f (Fin.last n)).val ≤ 2 := Nat.lt_succ_iff.mp (f (Fin.last n)).isLt
            have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
            have hmul : (f (Fin.last n)).val * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ h2
            simp only [Fin.val_castSucc, Fin.val_last]
            omega
        exact this r η
      obtain ⟨t, v, hχ, hcode⟩ := hcov (decodeBase3 η) hlt
      refine ⟨t, Nat.zero_le t, MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some hχ, ?_⟩
      rw [hbody_sat r le_rfl ρ t v hχ η]
      intro k _
      exact ((hbase3_roundtrip (cnfNodeCode ψ v) η (hcode_lt v)).mpr hcode) k
  rw [hneg_mod]
  constructor
  · -- Given a satisfying assignment `α : Fin s → Bool`, build a finite maximal history through
    -- the corresponding branch of the DAG and the padding chain to `sink`!
    rintro ⟨α, hα⟩
    -- Build the explicit list of DAG vertices visited for assignment `α`.
    let segVar : Fin s → List (CNFNode s m) := fun a ↦
      .choice a.castSucc :: (List.finRange m).map (fun c ↦ .scan a (α a) c)
    let padNodes : List (CNFNode s m) :=
      (List.finRange (3 ^ r - m)).map CNFNode.pad
    let path : List (CNFNode s m) :=
      ((List.finRange s).flatMap segVar) ++ [.choice ⟨s, Nat.lt_succ_self s⟩] ++ padNodes ++ [.sink]
    have hpath_ne : path ≠ [] := by simp [path]
    -- Verify `path` starts at `choice 0`, ends at `sink`, follows `cnfEdge`, covering `c < 3^r`.
    -- Even cleaner: prove by induction on `a ≤ s` that we can reach `choice ⟨a, _⟩` visiting
    -- all `scan a' (α a') c` for `a' < a`, then follow `padNodes` to `sink`!
    have hprefix : ∀ (a : ℕ) (ha : a ≤ s),
        ∃ (L : List (CNFNode s m)), L ≠ [] ∧ L.head? = some (.choice 0) ∧
          L.getLast? = some (.choice ⟨a, Nat.lt_succ_of_le ha⟩) ∧
          (∀ (a' : Fin s), a'.val < a → ∀ c : Fin m, CNFNode.scan a' (α a') c ∈ L) ∧
          (∀ i : ℕ, (hi : i + 1 < L.length) → cnfEdge m L[i] L[i + 1]) := by
      intro a
      induction a with
      | zero =>
        intro _
        exact ⟨[.choice 0], List.cons_ne_nil _ _, rfl, rfl, fun a' h ↦ by omega,
          fun i hi ↦ by simp at hi⟩
      | succ a ih =>
        intro ha
        obtain ⟨L₁, hne1, hhd1, hlast1, hcov1, hst1⟩ := ih (by omega)
        by_cases hm0 : m = 0
        · -- Step directly from `choice a` to `choice (a + 1)`.
          let L₂ : List (CNFNode s m) := [.choice ⟨a, by omega⟩, .choice ⟨a + 1, by omega⟩]
          have hst2 : ∀ i : ℕ, (hi : i + 1 < L₂.length) → cnfEdge m L₂[i] L₂[i + 1] := by
            intro i hi
            have hi0 : i = 0 := by simp [L₂] at hi; omega
            subst hi0
            simp [L₂, cnfEdge, show a < s by omega, hm0]
          obtain ⟨hne, hhd, hlast, hA, _, hst⟩ :=
            splice_list_walk hne1 hlast1 (show L₂.head? = some (.choice ⟨a, by omega⟩) from rfl)
              hst1 hst2
          refine ⟨L₁ ++ L₂.tail, hne, hhd.trans hhd1, hlast, ?_, hst⟩
          intro a' _ c
          exact absurd c.isLt (by omega)
        · -- Step `choice a → scan a (α a) 0 → ... → scan a (α a) (m - 1) → choice (a + 1)`.
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          let af : Fin s := ⟨a, by omega⟩
          let L₂ : List (CNFNode s m) :=
            .choice ⟨a, by omega⟩ :: ((List.finRange m).map (fun c ↦ .scan af (α af) c) ++
              [.choice ⟨a + 1, by omega⟩])
          have hlen2 : L₂.length = m + 2 := by simp [L₂]
          have hget2 : ∀ j : ℕ, (hj : j < L₂.length) →
              L₂[j] = if h0 : j = 0 then .choice ⟨a, by omega⟩
                      else if hm' : j - 1 < m then .scan af (α af) ⟨j - 1, hm'⟩
                      else .choice ⟨a + 1, by omega⟩ := by
            intro j hj
            cases j with
            | zero => simp [L₂]
            | succ j =>
              simp only [L₂, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte,
                Nat.add_sub_cancel]
              by_cases hjm : j < m
              · rw [List.getElem_append_left (by simp [hjm])]
                simp [hjm]
              · rw [List.getElem_append_right (by simp; omega)]
                have hj_eq : j = m := by simp [L₂] at hj; omega
                simp [hj_eq]
          have hst2 : ∀ i : ℕ, (hi : i + 1 < L₂.length) → cnfEdge m L₂[i] L₂[i + 1] := by
            intro i hi
            rw [hget2 i (by omega), hget2 (i + 1) hi]
            by_cases hi0 : i = 0
            · subst hi0
              simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel, hmpos, cnfEdge, show a < s by omega]
              cases α af <;> simp [af]
            · by_cases him : i < m
              · have h1 : i - 1 < m := by omega
                have h2 : i - 1 + 1 < m := by omega
                simp only [hi0, h1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  Nat.add_sub_cancel, him, cnfEdge, h2]
                exact congrArg (CNFNode.scan af (α af)) (Fin.ext (by dsimp; omega))
              · have hieq : i = m := by omega
                have h1 : i - 1 < m := by omega
                have hnot : ¬ (i - 1 + 1 < m) := by omega
                simp only [hi0, h1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  Nat.add_sub_cancel, him, cnfEdge, hnot]
                rfl
          have hlast2 : L₂.getLast? = some (.choice ⟨a + 1, by omega⟩) := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
            congr 1
            have hne : ((List.finRange m).map (fun c ↦ CNFNode.scan af (α af) c) ++
                [.choice ⟨a + 1, by omega⟩]) ≠ [] :=
              List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            simp only [List.getLast_cons hne, List.getLast_append_singleton]
          obtain ⟨hne, hhd, hlast, hA, hB, hst⟩ :=
            splice_list_walk hne1 hlast1 (show L₂.head? = some (.choice ⟨a, by omega⟩) from rfl)
              hst1 hst2
          refine ⟨L₁ ++ L₂.tail, hne, hhd.trans hhd1, hlast.trans hlast2, ?_, hst⟩
          intro a' ha' c
          by_cases hlt : a'.val < a
          · exact hA _ (hcov1 a' hlt c)
          · have heqa : a' = af := by ext; dsimp [af]; omega
            subst heqa
            apply hB
            simp only [L₂, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
              true_and]
            right; left
            exact ⟨c, rfl⟩
    -- Build the suffix `choice s → pad 0 → ... → pad (3^r - m - 1) → sink`.
    let K := 3 ^ r - m
    have hKpos : 0 < K := Nat.sub_pos_of_lt (lt_three_pow_codeWidth m)
    let Lpad : List (CNFNode s m) :=
      .choice ⟨s, Nat.lt_succ_self s⟩ :: ((List.finRange K).map CNFNode.pad ++ [.sink])
    have hlen_pad : Lpad.length = K + 2 := by simp [Lpad]
    have hget_pad : ∀ j : ℕ, (hj : j < Lpad.length) →
        Lpad[j] = if h0 : j = 0 then .choice ⟨s, Nat.lt_succ_self s⟩
                  else if hK : j - 1 < K then .pad ⟨j - 1, hK⟩
                  else .sink := by
      intro j hj
      cases j with
      | zero => simp [Lpad]
      | succ j =>
        simp only [Lpad, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        by_cases hjK : j < K
        · rw [List.getElem_append_left (by simp [hjK])]
          simp [hjK]
        · rw [List.getElem_append_right (by simp; omega)]
          have hj_eq : j = K := by simp [Lpad] at hj; omega
          simp [hj_eq]
    have hst_pad : ∀ i : ℕ, (hi : i + 1 < Lpad.length) → cnfEdge m Lpad[i] Lpad[i + 1] := by
      intro i hi
      rw [hget_pad i (by omega), hget_pad (i + 1) hi]
      by_cases hi0 : i = 0
      · subst hi0
        simp [cnfEdge, hKpos, K]
      · by_cases hiK : i < K
        · have h1 : i - 1 < K := by omega
          have h2 : i - 1 + 1 < 3 ^ codeWidth m - m := by dsimp only [K, r, m] at hiK ⊢; omega
          simp only [hi0, h1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, hiK, cnfEdge, h2]
          exact congrArg CNFNode.pad (Fin.ext (by dsimp; omega))
        · have h1 : i - 1 < K := by omega
          have hnot : ¬ (i - 1 + 1 < 3 ^ codeWidth m - m) := by
            dsimp only [K, r, m] at hiK ⊢; omega
          simp [hi0, h1, hiK, cnfEdge, hnot]
    obtain ⟨Lpre, hnePre, hhdPre, hlastPre, hcovPre, hstPre⟩ := hprefix s le_rfl
    obtain ⟨hneAll, hhdAll, hlastAll, hAall, hBall, hstAll⟩ :=
      splice_list_walk hnePre hlastPre
        (show Lpad.head? = some (.choice ⟨s, Nat.lt_succ_self s⟩) from rfl) hstPre hst_pad
    let L := Lpre ++ Lpad.tail
    -- Extend `L` into an infinite maximal history by repeating `sink`: since `0 < K`,
    -- `cnfEdge m (choice s) (pad 0)` holds, so `M.trans Finset.univ` is nonempty and
    -- `(i ↦ (i, sink))` always has a self-loop.
    have hsink_loop :
        M.Step (fun i ↦ (i, CNFNode.sink)) Finset.univ (fun i ↦ (i, CNFNode.sink)) := by
      refine ⟨Finset.mem_singleton_self _, syncChange (.choice ⟨s, Nat.lt_succ_self s⟩)
        (.pad ⟨0, hKpos⟩), ?_, ?_⟩
      · simp only [M, cnfMemorySystem, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        refine ⟨(.choice ⟨s, Nat.lt_succ_self s⟩, .pad ⟨0, hKpos⟩), by simp [cnfEdge], ?_, rfl⟩
        ext i
        simp only [dist111, distOf_count, Finset.filter_eq', Finset.mem_univ,
          ↓reduceIte, Finset.card_singleton]
      · funext i
        simp [applyUpdate_apply, M, cnfMemorySystem, syncChange]
    have hL_pos : 0 < L.length := List.length_pos_iff.mpr hneAll
    have hL_hd : L[0]'hL_pos = .choice 0 := by
      have hh := hhdAll.trans hhdPre
      rw [List.head?_eq_some_iff] at hh
      rcases hh with ⟨tl, htl⟩
      simp [L, htl]
    have hL_last : L[L.length - 1]'(by omega) = .sink := by
      have hl := List.getLast?_eq_some_getLast hneAll
      have hl2 : L.getLast? = some .sink := by
        refine hlastAll.trans ?_
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
        congr 1
        have hne : ((List.finRange K).map (CNFNode.pad (s := s)) ++ [.sink]) ≠ [] :=
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        simp only [List.getLast_cons hne, List.getLast_append_singleton]
      rw [hl2] at hl
      injection hl with hl'
      rw [← List.getLast_eq_getElem hneAll]
      exact hl'.symm
    let cfg : ℕ → Config (Fin 3) (Fin 3 × CNFNode s m) := fun t ↦
      if ht : t < L.length then fun i ↦ (i, L[t]) else fun i ↦ (i, .sink)
    have hcfg_init : cfg 0 = M.init := by
      simp [cfg, hL_pos, hL_hd, M, cnfMemorySystem]
    have hcfg_step : ∀ t : ℕ, M.Step (cfg t) Finset.univ (cfg (t + 1)) := by
      intro t
      by_cases ht1 : t + 1 < L.length
      · have ht0 : t < L.length := by omega
        simp only [cfg, ht0, ht1, ↓reduceDIte]
        exact hstep_fwd L[t] L[t + 1] (hstAll t ht1)
      · by_cases ht0 : t < L.length
        · have hteq : t = L.length - 1 := by omega
          simp only [cfg, ht0, ht1, ↓reduceDIte]
          have : L[t] = .sink := by convert hL_last using 2
          rw [this]
          exact hsink_loop
        · simp only [cfg, ht0, ht1, ↓reduceDIte]
          exact hsink_loop
    let ρ : M.MaximalHistory := .infinite cfg (fun _ ↦ Finset.univ) hcfg_init hcfg_step
    refine ⟨ρ, fun c hc ↦ ?_⟩
    by_cases hcm : c < m
    · -- Clause `c` is satisfied by `α` at some literal `(a, α a) ∈ ψ[c]`!
      have hc_mem : ψ[c]'hcm ∈ ψ := List.getElem_mem hcm
      obtain ⟨⟨a, b⟩, hlab, hab_eq⟩ := hα (ψ[c]'hcm) hc_mem
      have hscan_mem : CNFNode.scan a (α a) ⟨c, hcm⟩ ∈ L :=
        hAall _ (hcovPre a a.isLt ⟨c, hcm⟩)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hscan_mem
      refine ⟨idx, .scan a (α a) ⟨c, hcm⟩, ?_, ?_⟩
      · simp [ρ, cfg, hidx, hget]
      · simp only [cnfNodeCode, litSatisfiesClause, hab_eq]
        simp [hlab]
    · -- Padding code `c = m + (c - m)`!
      have hcm_lt : c - m < K := by omega
      have hpad_mem : CNFNode.pad ⟨c - m, hcm_lt⟩ ∈ L := by
        apply hBall
        simp only [Lpad, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        right; left
        exact ⟨⟨c - m, hcm_lt⟩, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpad_mem
      refine ⟨idx, .pad ⟨c - m, hcm_lt⟩, ?_, ?_⟩
      · simp [ρ, cfg, hidx, hget]
      · simp only [cnfNodeCode]
        omega
  · -- Conversely, any maximal history covering all codes `c < 3^r` (in particular all `c < m`)
    -- determines a consistent truth assignment `α` satisfying every clause `c < m`!
    rintro ⟨ρ, hcov⟩
    -- Extract the DAG node sequence along `ρ`: every step either stays at `u` or follows `cnfEdge`.
    have hdag_step : ∀ (t : ℕ) (u v : CNFNode s m),
        ρ.stateAt t = some (fun i ↦ (i, u)) → ρ.stateAt (t + 1) = some (fun i ↦ (i, v)) →
        u = v ∨ cnfEdge m u v := by
      intro t u v h1 h2
      obtain ⟨I, _, hst⟩ := ρ.step_of_stateAt h1 h2
      rcases hstep_sync u I (fun i ↦ (i, v)) hst with heq | ⟨v', hedge, heq⟩
      · left; exact (congrFun heq 0 |> congrArg Prod.snd).symm
      · right; have hv : v = v' := congrFun heq 0 |> congrArg Prod.snd; rwa [hv]
    -- Define the topological rank of each DAG node to prove a history visits at most ONE branch `b`
    -- for each variable `a : Fin s`!
    let nodeVar : CNFNode s m → ℕ
      | .choice a => a.val
      | .scan a _ _ => a.val
      | .pad _ => s
      | .sink => s
    have hvar_mono : ∀ (u v : CNFNode s m), (u = v ∨ cnfEdge m u v) → nodeVar u ≤ nodeVar v := by
      intro u v h
      rcases h with rfl | hedge
      · exact le_rfl
      · cases u with
        | choice a =>
          dsimp [cnfEdge] at hedge
          split_ifs at hedge with ha hm
          · rcases hedge with rfl | rfl <;> simp [nodeVar]
          · subst hedge; simp [nodeVar]
          · subst hedge; simp [nodeVar]; omega
        | scan a b c =>
          dsimp [cnfEdge] at hedge
          split_ifs at hedge with hc
          · subst hedge; simp [nodeVar]
          · subst hedge; simp [nodeVar]
        | pad k =>
          dsimp [cnfEdge] at hedge
          split_ifs at hedge with hk <;> subst hedge <;> simp [nodeVar]
        | sink => exact absurd hedge id
    -- Prove that along `ρ`, if `scan a b₁ c₁` occurs at `t₁` and `scan a b₂ c₂` occurs at `t₂`,
    -- then `b₁ = b₂`!
    have hconsistent_le : ∀ (t₁ t₂ : ℕ) (a : Fin s) (b₁ b₂ : Bool) (c₁ c₂ : Fin m),
        t₁ ≤ t₂ →
        ρ.stateAt t₁ = some (fun i ↦ (i, .scan a b₁ c₁)) →
        ρ.stateAt t₂ = some (fun i ↦ (i, .scan a b₂ c₂)) →
        b₁ = b₂ := by
      intro t₁ t₂ a b₁ b₂ c₁ c₂ hle h1 h2
      -- Prove by induction on `t` from `t₁` to `t₂` that the node at `t` is `.scan a b₁ _`!
      suffices hstay : ∀ t : ℕ, t₁ ≤ t → t ≤ t₂ →
          ∃ c : Fin m, ρ.stateAt t = some (fun i ↦ (i, .scan a b₁ c)) by
        obtain ⟨c, hc⟩ := hstay t₂ hle le_rfl
        rw [h2, Option.some.injEq] at hc
        have hnode := congrArg Prod.snd (congrFun hc 0)
        cases hnode
        rfl
      intro t ht1 ht2
      induction t with
      | zero =>
        have ht10 : t₁ = 0 := by omega
        subst ht10
        exact ⟨c₁, h1⟩
      | succ t ih =>
        by_cases ht1eq : t₁ = t + 1
        · subst ht1eq; exact ⟨c₁, h1⟩
        · obtain ⟨c, hc⟩ := ih (by omega) (by omega)
          have hvt1 : ρ.validIdx (t + 1) := ρ.validIdx_of_le ht2
            (MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some h2)
          rcases Option.isSome_iff_exists.mp hvt1 with ⟨χn, hχn⟩
          obtain ⟨v, rfl⟩ := hhist_sync ρ (t + 1) χn hχn
          have hstep_v := hdag_step t (.scan a b₁ c) v hc hχn
          -- Also `nodeVar v ≤ nodeVar (.scan a b₂ c₂) = a.val` by monotonicity (`t + 1` to `t₂`).
          have hv_le : nodeVar v ≤ a.val := by
            have hmono_range : ∀ k : ℕ, t + 1 ≤ k → k ≤ t₂ →
                ∀ w : CNFNode s m, ρ.stateAt k = some (fun i ↦ (i, w)) → nodeVar v ≤ nodeVar w := by
              intro k hk1 hk2
              induction k with
              | zero => omega
              | succ k ihk =>
                intro w hw
                by_cases hkeq : t + 1 = k + 1
                · have htk : t = k := by omega
                  subst htk
                  rw [hχn, Option.some.injEq] at hw
                  have : v = w := congrArg Prod.snd (congrFun hw 0)
                  subst this; exact le_rfl
                · have hvk : ρ.validIdx k := ρ.validIdx_of_le (Nat.le_succ k)
                    (MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some hw)
                  rcases Option.isSome_iff_exists.mp hvk with ⟨χk, hχk⟩
                  obtain ⟨wk, rfl⟩ := hhist_sync ρ k χk hχk
                  exact le_trans (ihk (by omega) (by omega) wk hχk)
                    (hvar_mono wk w (hdag_step k wk w hχk hw))
            exact hmono_range t₂ ht2 le_rfl (.scan a b₂ c₂) h2
          rcases hstep_v with rfl | hedge
          · exact ⟨c, hχn⟩
          · dsimp [cnfEdge] at hedge
            split_ifs at hedge with hcm
            · subst hedge; exact ⟨⟨c.val + 1, hcm⟩, hχn⟩
            · subst hedge; simp [nodeVar] at hv_le
    -- Define `α a = true` iff `ρ` visits some `scan a true c`.
    let α : Fin s → Bool := fun a ↦
      decide (∃ t : ℕ, ∃ c : Fin m, ρ.stateAt t = some (fun i ↦ (i, .scan a true c)))
    refine ⟨α, fun C hC ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC
    have hlt_pow : idx < 3 ^ r := lt_trans hidx (lt_three_pow_codeWidth m)
    obtain ⟨t, v, hvt, hcode⟩ := hcov idx hlt_pow
    -- Only a `scan a b ⟨idx, hidx⟩` node with `litSatisfiesClause ψ a b ⟨idx, hidx⟩ = true`
    -- can emit code `idx < m`!
    cases v with
    | choice _ | sink =>
      simp [cnfNodeCode] at hcode; omega
    | pad k =>
      simp [cnfNodeCode] at hcode; omega
    | scan a b c =>
      dsimp [cnfNodeCode] at hcode
      split_ifs at hcode with hsat_lit
      · have hceq : c = ⟨idx, hidx⟩ := Fin.ext hcode
        subst hceq
        have hmem_lit : (a, b) ∈ ψ[idx]'hidx := of_decide_eq_true hsat_lit
        refine ⟨(a, b), hmem_lit, ?_⟩
        -- Show `α a = b`!
        cases b with
        | true =>
          simp only [α, decide_eq_true_eq]
          exact ⟨t, ⟨idx, hidx⟩, hvt⟩
        | false =>
          simp only [α, decide_eq_false_iff_not]
          rintro ⟨t', c', hvt'⟩
          have hbf : false = true := by
            rcases le_total t t' with hle | hle
            · exact hconsistent_le t t' a false true ⟨idx, hidx⟩ c' hle hvt hvt'
            · exact (hconsistent_le t' t a true false c' ⟨idx, hidx⟩ hle hvt' hvt).symm
          simp at hbf
      · omega

end ComplexityLowerBound

end Papers.arxiv_2106_11505
