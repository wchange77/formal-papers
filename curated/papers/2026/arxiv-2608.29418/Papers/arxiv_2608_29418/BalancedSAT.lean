module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Logics.Propositional.CNF.Compact
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Papers.arxiv_2608_29418.UnboundedBuckets

/-!
# Appendix A: Balanced SAT (Definition 2 & NP-Hardness)

Defines the Balanced SAT decision problem (Definition 2 of `arXiv:2608.29418`, `main.tex:780–784`)
and proves its NP-hardness from `Cslib.Complexity.ThreeSAT_npHard` via a polynomial-time
variable-mirroring reduction (`threeSATToBalancedSAT`) using `CNF.compact`.

## Main definitions

* `BalancedSATInstance`: CNF formula with explicit variable count `numVars`.
* `BalancedSAT`: decision language of even-variable CNF formulas admitting a satisfying assignment
  setting exactly `numVars / 2` variables to `true` (Definition 2).
* `encBalancedSAT`: canonical encoding of `BalancedSATInstance` (unary `numVars` and unary
  variable indices).
* `threeSATToBalancedSAT`: polynomial-time reduction from `ThreeSAT` to `BalancedSAT` whose output
  also satisfies `∀ c ∈ F.clauses, c.length ≤ F.numVars`.

## Main results

* `mem_balancedSAT_threeSATToBalancedSAT_iff`: exact soundness and completeness of
  `threeSATToBalancedSAT`.
* `balancedSAT_npHard`: `NPHard encBalancedSAT BalancedSAT`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Definition 2: Balanced SAT -/

/-- An instance of Balanced SAT (`main.tex:780–784`): an explicit variable count `numVars` and
a CNF formula `clauses` over variable indices `{0, ..., numVars - 1}`. -/
@[ext]
structure BalancedSATInstance where
  /-- Number of boolean variables `n` (even in valid Balanced SAT instances). -/
  numVars : ℕ
  /-- Clauses of the CNF formula `F`. -/
  clauses : CNF ℕ
  deriving DecidableEq, Repr

/-- Canonical encoding of a `BalancedSATInstance` with unary variable count and unary variable
indices (`F(x_1, ..., x_n)` lists all `n` variables explicitly). -/
def encBalancedSAT : BalancedSATInstance ↪ List Bool :=
  ⟨fun F ↦ encPair encUnary (encCNFOver encUnary) (F.numVars, F.clauses), fun a b h ↦ by
    have h' := (encPair encUnary (encCNFOver encUnary)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩
    rfl⟩

/-- **Definition 2 (Balanced SAT, `main.tex:780–784`)**: `F` has an even number of variables `n`,
all literals in `F.clauses` refer to variables `< n`, and there exists a truth assignment
satisfying `F.clauses` that sets exactly `n / 2` of `{0, ..., n - 1}` to `true`. -/
def BalancedSAT : Set BalancedSATInstance :=
  {F | Even F.numVars ∧
    (∀ c ∈ F.clauses, ∀ l ∈ c, l.1 < F.numVars) ∧
    ∃ σ : ℕ → Bool, F.clauses.eval σ = true ∧
      ((Finset.range F.numVars).filter fun v ↦ σ v = true).card = F.numVars / 2}

/-- Characterization of membership in `BalancedSAT`. -/
theorem mem_balancedSAT_iff {F : BalancedSATInstance} :
    F ∈ BalancedSAT ↔
      Even F.numVars ∧
      (∀ c ∈ F.clauses, ∀ l ∈ c, l.1 < F.numVars) ∧
      ∃ σ : ℕ → Bool, F.clauses.eval σ = true ∧
        ((Finset.range F.numVars).filter fun v ↦ σ v = true).card = F.numVars / 2 :=
  Iff.rfl

private theorem computableInPolyTime_balancedSAT_toTuple :
    ComputableInPolyTime (fun F : BalancedSATInstance ↦ (F.numVars, F.clauses))
      encBalancedSAT (encPair encUnary (encCNFOver encUnary)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Projecting `BalancedSATInstance.numVars` is polynomial-time. -/
theorem computableInPolyTime_balancedSAT_numVars :
    ComputableInPolyTime BalancedSATInstance.numVars encBalancedSAT encUnary :=
  (ComputableInPolyTime.fst encUnary (encCNFOver encUnary)).comp
    computableInPolyTime_balancedSAT_toTuple

/-- Projecting `BalancedSATInstance.clauses` is polynomial-time. -/
theorem computableInPolyTime_balancedSAT_clauses :
    ComputableInPolyTime BalancedSATInstance.clauses encBalancedSAT (encCNFOver encUnary) :=
  (ComputableInPolyTime.snd encUnary (encCNFOver encUnary)).comp
    computableInPolyTime_balancedSAT_toTuple

/-- Constructing a `BalancedSATInstance` from `(numVars, clauses)` is polynomial-time. -/
theorem computableInPolyTime_balancedSAT_mk :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ (⟨p.1, p.2⟩ : BalancedSATInstance))
      (encPair encUnary (encCNFOver encUnary)) encBalancedSAT :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-! ### Polynomial-time reduction from `ThreeSAT` to `BalancedSAT` -/

/-- Mirror clauses forcing `σ (v + i) = !σ i` for all `i < v`. -/
def mirrorClauses (v : ℕ) : CNF ℕ :=
  (List.range v).flatMap fun i ↦
    [[(i, true), (v + i, true)], [(i, false), (v + i, false)]]

/-- Equation lemma for `mirrorClauses`. -/
theorem mirrorClauses_eq (v : ℕ) :
    mirrorClauses v =
      (List.range v).flatMap fun i ↦
        [[(i, true), (v + i, true)], [(i, false), (v + i, false)]] := by
  unfold mirrorClauses; rfl

/-- Reduction from `ThreeSAT` to `BalancedSAT`: rejects clauses of length `> 3`, compacts variables
to `{0, ..., v - 1}` with `v = max φ.vars.length 3`, and pairs each variable `i` with a negated
mirror variable `v + i`. -/
def threeSATToBalancedSAT (φ : CNF ℕ) : BalancedSATInstance :=
  if φ.all fun c ↦ decide (c.length ≤ 3) then
    let v := max φ.vars.length 3
    ⟨2 * v, φ.compact ++ mirrorClauses v⟩
  else
    ⟨2, [[]]⟩

/-- Equation lemma for `threeSATToBalancedSAT`. -/
theorem threeSATToBalancedSAT_eq (φ : CNF ℕ) :
    threeSATToBalancedSAT φ =
      if φ.all fun c ↦ decide (c.length ≤ 3) then
        let v := max φ.vars.length 3
        ⟨2 * v, φ.compact ++ mirrorClauses v⟩
      else
        ⟨2, [[]]⟩ := by
  unfold threeSATToBalancedSAT; rfl

/-- Every output of `threeSATToBalancedSAT` has even `numVars`, variables `< numVars`, and every
clause of length `≤ numVars`. -/
theorem threeSATToBalancedSAT_wellFormed (φ : CNF ℕ) :
    Even (threeSATToBalancedSAT φ).numVars ∧
    (∀ c ∈ (threeSATToBalancedSAT φ).clauses, ∀ l ∈ c, l.1 < (threeSATToBalancedSAT φ).numVars) ∧
    (∀ c ∈ (threeSATToBalancedSAT φ).clauses, c.length ≤ (threeSATToBalancedSAT φ).numVars) := by
  rw [threeSATToBalancedSAT_eq]
  split_ifs with h3
  · dsimp only
    set v := max φ.vars.length 3
    have hv3 : 3 ≤ v := le_max_right _ _
    have hφlen : ∀ c ∈ φ, c.length ≤ 3 := by
      intro c hc
      exact of_decide_eq_true (List.all_eq_true.mp h3 c hc)
    refine ⟨⟨v, by ring⟩, fun c hc l hl ↦ ?_, fun c hc ↦ ?_⟩
    · rcases List.mem_append.mp hc with h1 | h2
      · have hvar : l.1 ∈ φ.compact.vars := by
          simp only [CNF.vars, List.mem_map, List.mem_flatten]
          exact ⟨l, ⟨c, h1, hl⟩, rfl⟩
        have hlt := CNF.mem_vars_compact_lt φ hvar
        have : φ.vars.length ≤ v := le_max_left _ _
        omega
      · rw [mirrorClauses_eq] at h2
        obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h2
        have hilt : i < v := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> dsimp only <;> omega
    · rcases List.mem_append.mp hc with h1 | h2
      · have hmem : c.length ∈ φ.compact.map List.length := List.mem_map.mpr ⟨c, h1, rfl⟩
        rw [CNF.map_length_compact] at hmem
        obtain ⟨d, hd, hlen⟩ := List.mem_map.mp hmem
        have := hφlen d hd
        omega
      · rw [mirrorClauses_eq] at h2
        obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> simp <;> omega
  · refine ⟨⟨1, by ring⟩, ?_, ?_⟩
    · intro c hc l hl
      simp only [List.mem_singleton] at hc; subst hc; simp at hl
    · intro c hc
      simp only [List.mem_singleton] at hc; subst hc; simp

/-- **Correctness of `threeSATToBalancedSAT`**: `φ ∈ ThreeSAT` iff
`threeSATToBalancedSAT φ ∈ BalancedSAT`. -/
theorem mem_balancedSAT_threeSATToBalancedSAT_iff (φ : CNF ℕ) :
    threeSATToBalancedSAT φ ∈ BalancedSAT ↔ φ ∈ ThreeSAT := by
  have hwf := threeSATToBalancedSAT_wellFormed φ
  rw [mem_balancedSAT_iff]
  constructor
  · rintro ⟨_, _, σ, heval, _⟩
    rw [threeSATToBalancedSAT_eq] at heval
    split_ifs at heval with h3
    · have hφlen : ∀ c ∈ φ, c.length ≤ 3 := fun c hc ↦
        of_decide_eq_true (List.all_eq_true.mp h3 c hc)
      simp only [CNF.eval_append, Bool.and_eq_true] at heval
      exact ⟨hφlen, (CNF.satisfiable_compact φ).mp ⟨σ, heval.1⟩⟩
    · simp at heval
  · rintro ⟨hφlen, hsat⟩
    have h3 : (φ.all fun c ↦ decide (c.length ≤ 3)) = true :=
      List.all_eq_true.mpr fun c hc ↦ decide_eq_true (hφlen c hc)
    refine ⟨hwf.1, hwf.2.1, ?_⟩
    rw [threeSATToBalancedSAT_eq]
    simp only [h3, ↓reduceIte]
    set v := max φ.vars.length 3
    obtain ⟨σ₀, hσ₀⟩ := (CNF.satisfiable_compact φ).mpr hsat
    let σ : ℕ → Bool := fun k ↦ if k < v then σ₀ k else !σ₀ (k - v)
    refine ⟨σ, ?_, ?_⟩
    · rw [CNF.eval_append, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [CNF.eval_congr (τ := σ₀) fun w hw ↦ ?_, hσ₀]
        have hlt : w < v := (CNF.mem_vars_compact_lt φ hw).trans_le (le_max_left _ _)
        simp [σ, hlt]
      · rw [mirrorClauses_eq, CNF.eval_flatMap_eq_true_iff]
        intro i hi
        have hilt : i < v := List.mem_range.mp hi
        have h1 : σ i = σ₀ i := by simp [σ, hilt]
        have h2 : σ (v + i) = !σ₀ i := by
          have hnot : ¬ (v + i < v) := by omega
          simp [σ, hnot]
        simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, h1, h2]
        cases σ₀ i <;> rfl
    · have hsplit : Finset.range (2 * v) =
          Finset.range v ∪ (Finset.range v).image (fun i ↦ v + i) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hk
          by_cases hkv : k < v
          · exact Or.inl hkv
          · exact Or.inr ⟨k - v, by omega, by omega⟩
        · rintro (h | ⟨i, hi, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.range v) ((Finset.range v).image (fun i ↦ v + i)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk2
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have himg : ((Finset.range v).image (fun i ↦ v + i)).filter (fun k ↦ σ k = true) =
          ((Finset.range v).filter (fun i ↦ σ₀ i = false)).image (fun i ↦ v + i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hσk⟩
          have hnot : ¬ (v + i < v) := by omega
          simp only [σ, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Bool.not_eq_true'] at hσk
          exact ⟨i, ⟨hi, hσk⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hσi⟩, rfl⟩
          have hnot : ¬ (v + i < v) := by omega
          exact ⟨⟨i, hi, rfl⟩, by simp [σ, hnot, hσi]⟩
      have hfirst : (Finset.range v).filter (fun k ↦ σ k = true) =
          (Finset.range v).filter (fun i ↦ σ₀ i = true) := by
        refine Finset.filter_congr fun i hi ↦ ?_
        simp [σ, Finset.mem_range.mp hi]
      rw [hfirst, himg, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
      have hcompl : ((Finset.range v).filter (fun i ↦ σ₀ i = true)).card +
          ((Finset.range v).filter (fun i ↦ σ₀ i = false)).card = (Finset.range v).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range v)
          (p := fun i ↦ σ₀ i = true)
        have heq : (Finset.range v).filter (fun i ↦ ¬ σ₀ i = true) =
            (Finset.range v).filter (fun i ↦ σ₀ i = false) := by
          refine Finset.filter_congr fun i _ ↦ by cases σ₀ i <;> simp
        rwa [heq] at hpart
      rw [hcompl, Finset.card_range]
      omega

/-- `threeSATToBalancedSAT` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToBalancedSAT :
    ComputableInPolyTime threeSATToBalancedSAT encCNF encBalancedSAT := by
  let encL := encPair encUnary encBool
  let encC := encClause encUnary
  let encF := encCNFOver encUnary
  have hcheck3 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3))
      encCNF encBool :=
    ComputableInPolyTime.allWith
      (ComputableInPolyTime.unary_le'
        ((ComputableInPolyTime.length_list (encPair encNat encBool)).comp'
          (ComputableInPolyTime.snd encBool (encClause encNat)))
        (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
  have hv : ComputableInPolyTime (fun φ : CNF ℕ ↦ max φ.vars.length 3) encCNF encUnary :=
    ComputableInPolyTime.unary_max.comp'
      ((CNF.computableInPolyTime_vars_length (ComputableInPolyTime.id' (encIn := encCNF))).prod
        (ComputableInPolyTime.const 3))
  have h2v : ComputableInPolyTime (fun φ : CNF ℕ ↦ 2 * max φ.vars.length 3) encCNF encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hv
  have hmirror : ComputableInPolyTime mirrorClauses encUnary encF := by
    have hrange := computableInPolyTime_listRange
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ [[(p.2, true), (p.1 + p.2, true)], [(p.2, false), (p.1 + p.2, false)]])
        (encPair encUnary encUnary) encF := by
      have hv' := ComputableInPolyTime.fst encUnary encUnary
      have hi' := ComputableInPolyTime.snd encUnary encUnary
      have hvi := ComputableInPolyTime.unary_add' hv' hi'
      have lit1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.2, true))
          (encPair encUnary encUnary) encL := hi'.prod (ComputableInPolyTime.const true)
      have lit2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.1 + p.2, true))
          (encPair encUnary encUnary) encL := hvi.prod (ComputableInPolyTime.const true)
      have lit3 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.2, false))
          (encPair encUnary encUnary) encL := hi'.prod (ComputableInPolyTime.const false)
      have lit4 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.1 + p.2, false))
          (encPair encUnary encUnary) encL := hvi.prod (ComputableInPolyTime.const false)
      have cl1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [(p.2, true), (p.1 + p.2, true)])
          (encPair encUnary encUnary) encC := by
        have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [(p.1 + p.2, true)])
            (encPair encUnary encUnary) encC :=
          ((ComputableInPolyTime.cons encL).comp'
            (lit2.prod (ComputableInPolyTime.const (encOut := encC) []))).of_enc_eq
            fun _ ↦ congrArg encC rfl
        exact ((ComputableInPolyTime.cons encL).comp' (lit1.prod h1)).of_enc_eq
          fun _ ↦ congrArg encC rfl
      have cl2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [(p.2, false), (p.1 + p.2, false)])
          (encPair encUnary encUnary) encC := by
        have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [(p.1 + p.2, false)])
            (encPair encUnary encUnary) encC :=
          ((ComputableInPolyTime.cons encL).comp'
            (lit4.prod (ComputableInPolyTime.const (encOut := encC) []))).of_enc_eq
            fun _ ↦ congrArg encC rfl
        exact ((ComputableInPolyTime.cons encL).comp' (lit3.prod h1)).of_enc_eq
          fun _ ↦ congrArg encC rfl
      have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [[(p.2, false), (p.1 + p.2, false)]])
          (encPair encUnary encUnary) encF :=
        ((ComputableInPolyTime.cons encC).comp'
          (cl2.prod (ComputableInPolyTime.const (encOut := encF) []))).of_enc_eq
          fun _ ↦ congrArg encF rfl
      exact ((ComputableInPolyTime.cons encC).comp' (cl1.prod h2)).of_enc_eq
        fun _ ↦ congrArg encF rfl
    exact (ComputableInPolyTime.flatMapWithInput
      (f := fun v i ↦ [[(i, true), (v + i, true)], [(i, false), (v + i, false)]])
      hrange hbody).of_enc_eq fun v ↦ congrArg encF (mirrorClauses_eq v)
  have hcomp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.compact) encCNF encF :=
    CNF.isPolyTime_compact encNat
  have hclauses : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.compact ++ mirrorClauses (max φ.vars.length 3)) encCNF encF :=
    (ComputableInPolyTime.listAppend encC).comp' (hcomp.prod (hmirror.comp' hv))
  have hposBranch : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (⟨2 * max φ.vars.length 3, φ.compact ++ mirrorClauses (max φ.vars.length 3)⟩ :
          BalancedSATInstance))
      encCNF encBalancedSAT :=
    computableInPolyTime_balancedSAT_mk.comp' (h2v.prod hclauses)
  exact (hcheck3.ite hposBranch (ComputableInPolyTime.const ⟨2, [[]]⟩)).of_enc_eq fun φ ↦
    congrArg encBalancedSAT (threeSATToBalancedSAT_eq φ)

/-- **Balanced SAT is NP-hard** (`main.tex:778–784`). -/
theorem balancedSAT_npHard : Cslib.Complexity.NPHard encBalancedSAT BalancedSAT :=
  ThreeSAT_npHard.trans
    ⟨threeSATToBalancedSAT, computableInPolyTime_threeSATToBalancedSAT,
      fun φ ↦ (mem_balancedSAT_threeSATToBalancedSAT_iff φ).symm⟩

end Papers.arxiv_2608_29418
