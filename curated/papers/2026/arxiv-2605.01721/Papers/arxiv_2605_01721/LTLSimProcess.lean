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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Cyclic Bit-Stream Process and Polynomial-Time LTL Combinators

This module provides polynomial-time LTL formula combinators (`ltlOr`, `ltlImp`, `ltlEventually`,
`ltlAlways`, `iterNext`, `conjLTL`, `disjLTL`) together with the cyclic bit-stream `FinProcess`
`simProcess M` used in the `PSPACE`-hardness reduction for explicit LTL model checking
(`LTLModelCheckHardness`).
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Part 1: Polynomial-Time List and LTL Formula Constructors -/

section LTLPolyTime

/-- Polynomial-time singleton list constructor. -/
lemma polyTime_singleton {α γ : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {f : γ → α} (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x => [f x]) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp
    (hf.prod (ComputableInPolyTime.const (encIn := encIn) (encOut := encList encA) []))

/-- Polynomial-time list cons combinator. -/
lemma polyTime_cons {α γ : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {f : γ → α} {g : γ → List α}
    (hf : ComputableInPolyTime f encIn encA)
    (hg : ComputableInPolyTime g encIn (encList encA)) :
    ComputableInPolyTime (fun x => f x :: g x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hf.prod hg)

/-- Polynomial-time list append combinator. -/
lemma polyTime_append {α γ : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {f g : γ → List α}
    (hf : ComputableInPolyTime f encIn (encList encA))
    (hg : ComputableInPolyTime g encIn (encList encA)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (hf.prod hg)

/-- LTL disjunction `φ₁ ∨ φ₂`. -/
def ltlOr (φ₁ φ₂ : LTLFormula ℕ) : LTLFormula ℕ :=
  .neg (.and (.neg φ₁) (.neg φ₂))

/-- LTL implication `φ₁ → φ₂`. -/
def ltlImp (φ₁ φ₂ : LTLFormula ℕ) : LTLFormula ℕ :=
  ltlOr (.neg φ₁) φ₂

/-- LTL eventually `F φ`. -/
def ltlEventually (φ : LTLFormula ℕ) : LTLFormula ℕ :=
  .until .top φ

/-- LTL always `G φ`. -/
def ltlAlways (φ : LTLFormula ℕ) : LTLFormula ℕ :=
  .neg (ltlEventually (.neg φ))

/-- Satisfaction characterization for `ltlOr`. -/
lemma sat_ltlOr_iff (σ : ωSequence (Set ℕ)) (i : ℕ) (φ₁ φ₂ : LTLFormula ℕ) :
    LTLFormula.Sat σ i (ltlOr φ₁ φ₂) ↔
      LTLFormula.Sat σ i φ₁ ∨ LTLFormula.Sat σ i φ₂ := by
  simp only [ltlOr, LTLFormula.sat_neg_iff, LTLFormula.sat_and_iff]
  tauto

/-- Satisfaction characterization for `ltlImp`. -/
lemma sat_ltlImp_iff (σ : ωSequence (Set ℕ)) (i : ℕ) (φ₁ φ₂ : LTLFormula ℕ) :
    LTLFormula.Sat σ i (ltlImp φ₁ φ₂) ↔
      (LTLFormula.Sat σ i φ₁ → LTLFormula.Sat σ i φ₂) := by
  simp only [ltlImp, sat_ltlOr_iff, LTLFormula.sat_neg_iff]
  tauto

/-- Satisfaction characterization for `ltlEventually`. -/
lemma sat_ltlEventually_iff (σ : ωSequence (Set ℕ)) (i : ℕ) (φ : LTLFormula ℕ) :
    LTLFormula.Sat σ i (ltlEventually φ) ↔ ∃ j ≥ i, LTLFormula.Sat σ j φ := by
  rw [ltlEventually, LTLFormula.sat_until_iff]
  exact ⟨fun ⟨j, hj, hφ, _⟩ => ⟨j, hj, hφ⟩,
    fun ⟨j, hj, hφ⟩ => ⟨j, hj, hφ, fun k _ _ => LTLFormula.sat_top σ k⟩⟩

/-- Satisfaction characterization for `ltlAlways`. -/
lemma sat_ltlAlways_iff (σ : ωSequence (Set ℕ)) (i : ℕ) (φ : LTLFormula ℕ) :
    LTLFormula.Sat σ i (ltlAlways φ) ↔ ∀ j ≥ i, LTLFormula.Sat σ j φ := by
  simp [ltlAlways, sat_ltlEventually_iff]

/-- Iterated `X^n φ` operator. -/
def iterNext : ℕ → LTLFormula ℕ → LTLFormula ℕ
  | 0, φ => φ
  | n + 1, φ => .next (iterNext n φ)

private lemma tokens_iterNext (n : ℕ) (φ : LTLFormula ℕ) :
    (iterNext n φ).tokens = List.replicate n (LTLKind.next, 0) ++ φ.tokens := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : (LTLFormula.next (iterNext n φ)).tokens =
        (LTLKind.next, 0) :: (iterNext n φ).tokens := rfl
    rw [iterNext, hstep, ih, List.replicate_succ, List.cons_append]

/-- Satisfaction characterization for `iterNext`. -/
lemma sat_iterNext_iff (σ : ωSequence (Set ℕ)) (i n : ℕ) (φ : LTLFormula ℕ) :
    LTLFormula.Sat σ i (iterNext n φ) ↔ LTLFormula.Sat σ (i + n) φ := by
  induction n generalizing i with
  | zero => simp [iterNext]
  | succ n ih =>
    simp only [iterNext, LTLFormula.sat_next_iff]
    rw [ih (i + 1), Nat.add_assoc, Nat.add_comm 1 n]

/-- Conjunction over a list of LTL formulas. -/
def conjLTL : List (LTLFormula ℕ) → LTLFormula ℕ
  | [] => .top
  | f :: fs => .and f (conjLTL fs)

private lemma tokens_conjLTL (fs : List (LTLFormula ℕ)) :
    (conjLTL fs).tokens =
      fs.flatMap (fun f => (LTLKind.and, 0) :: f.tokens) ++ [(LTLKind.top, 0)] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hstep : (LTLFormula.and f (conjLTL fs)).tokens =
        (LTLKind.and, 0) :: (f.tokens ++ (conjLTL fs).tokens) := rfl
    rw [conjLTL, hstep, ih, List.flatMap_cons]
    simp only [List.cons_append, List.append_assoc]

/-- Satisfaction characterization for `conjLTL`. -/
lemma sat_conjLTL_iff (σ : ωSequence (Set ℕ)) (i : ℕ) (fs : List (LTLFormula ℕ)) :
    LTLFormula.Sat σ i (conjLTL fs) ↔ ∀ f ∈ fs, LTLFormula.Sat σ i f := by
  induction fs with
  | nil => simp [conjLTL]
  | cons f fs ih =>
    simp [conjLTL, LTLFormula.sat_and_iff, ih]

/-- Disjunction over a list of LTL formulas. -/
def disjLTL : List (LTLFormula ℕ) → LTLFormula ℕ
  | [] => .neg .top
  | f :: fs => ltlOr f (disjLTL fs)

private lemma tokens_disjLTL (fs : List (LTLFormula ℕ)) :
    (disjLTL fs).tokens =
      fs.flatMap (fun f =>
        [(LTLKind.neg, 0), (LTLKind.and, 0), (LTLKind.neg, 0)] ++
          f.tokens ++ [(LTLKind.neg, 0)]) ++
        [(LTLKind.neg, 0), (LTLKind.top, 0)] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hstep : (ltlOr f (disjLTL fs)).tokens =
        [(LTLKind.neg, 0), (LTLKind.and, 0), (LTLKind.neg, 0)] ++
          f.tokens ++ ((LTLKind.neg, 0) :: (disjLTL fs).tokens) := rfl
    rw [disjLTL, hstep, ih, List.flatMap_cons]
    simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Satisfaction characterization for `disjLTL`. -/
lemma sat_disjLTL_iff (σ : ωSequence (Set ℕ)) (i : ℕ) (fs : List (LTLFormula ℕ)) :
    LTLFormula.Sat σ i (disjLTL fs) ↔ ∃ f ∈ fs, LTLFormula.Sat σ i f := by
  induction fs with
  | nil => simp [disjLTL]
  | cons f fs ih =>
    simp [disjLTL, sat_ltlOr_iff, ih]

private lemma ltl_of_tokens {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → LTLFormula ℕ} {l : γ → List (LTLKind × ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encLTLToken))
    (h : ∀ x, (f x).tokens = l x) :
    ComputableInPolyTime f encIn encLTL :=
  hl.of_enc_eq fun x => by rw [encLTL_apply, h]

/-- Polynomial-time LTL negation constructor. -/
lemma ltl_neg_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL) :
    ComputableInPolyTime (fun x => LTLFormula.neg (φ x)) encIn encLTL :=
  ltl_of_tokens (l := fun x => (LTLKind.neg, 0) :: (φ x).tokens)
    (polyTime_cons encLTLToken
      (ComputableInPolyTime.const (encOut := encLTLToken) (LTLKind.neg, 0))
      (tokens_polyTime.comp hφ))
    fun _ => rfl

/-- Polynomial-time LTL conjunction constructor. -/
lemma ltl_and_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ ψ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL)
    (hψ : ComputableInPolyTime ψ encIn encLTL) :
    ComputableInPolyTime (fun x => LTLFormula.and (φ x) (ψ x)) encIn encLTL :=
  ltl_of_tokens (l := fun x => (LTLKind.and, 0) :: ((φ x).tokens ++ (ψ x).tokens))
    (polyTime_cons encLTLToken
      (ComputableInPolyTime.const (encOut := encLTLToken) (LTLKind.and, 0))
      (polyTime_append encLTLToken (tokens_polyTime.comp hφ) (tokens_polyTime.comp hψ)))
    fun _ => rfl

/-- Polynomial-time LTL next constructor. -/
lemma ltl_next_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL) :
    ComputableInPolyTime (fun x => LTLFormula.next (φ x)) encIn encLTL :=
  ltl_of_tokens (l := fun x => (LTLKind.next, 0) :: (φ x).tokens)
    (polyTime_cons encLTLToken
      (ComputableInPolyTime.const (encOut := encLTLToken) (LTLKind.next, 0))
      (tokens_polyTime.comp hφ))
    fun _ => rfl

/-- Polynomial-time LTL until constructor. -/
lemma ltl_until_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ ψ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL)
    (hψ : ComputableInPolyTime ψ encIn encLTL) :
    ComputableInPolyTime (fun x => LTLFormula.until (φ x) (ψ x)) encIn encLTL :=
  ltl_of_tokens (l := fun x => (LTLKind.untilTok, 0) :: ((φ x).tokens ++ (ψ x).tokens))
    (polyTime_cons encLTLToken
      (ComputableInPolyTime.const (encOut := encLTLToken) (LTLKind.untilTok, 0))
      (polyTime_append encLTLToken (tokens_polyTime.comp hφ) (tokens_polyTime.comp hψ)))
    fun _ => rfl

/-- Polynomial-time LTL disjunction constructor. -/
lemma ltl_or_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ ψ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL)
    (hψ : ComputableInPolyTime ψ encIn encLTL) :
    ComputableInPolyTime (fun x => ltlOr (φ x) (ψ x)) encIn encLTL :=
  ltl_neg_polyTime (ltl_and_polyTime (ltl_neg_polyTime hφ) (ltl_neg_polyTime hψ))

/-- Polynomial-time LTL implication constructor. -/
lemma ltl_imp_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ ψ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL)
    (hψ : ComputableInPolyTime ψ encIn encLTL) :
    ComputableInPolyTime (fun x => ltlImp (φ x) (ψ x)) encIn encLTL :=
  ltl_or_polyTime (ltl_neg_polyTime hφ) hψ

/-- Polynomial-time LTL eventually constructor. -/
lemma ltl_eventually_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL) :
    ComputableInPolyTime (fun x => ltlEventually (φ x)) encIn encLTL :=
  ltl_until_polyTime (ComputableInPolyTime.const (encOut := encLTL) LTLFormula.top) hφ

/-- Polynomial-time LTL always constructor. -/
lemma ltl_always_polyTime {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → LTLFormula ℕ}
    (hφ : ComputableInPolyTime φ encIn encLTL) :
    ComputableInPolyTime (fun x => ltlAlways (φ x)) encIn encLTL :=
  ltl_neg_polyTime (ltl_eventually_polyTime (ltl_neg_polyTime hφ))

/-- Polynomial-time iterated `next` constructor. -/
lemma ltl_iterNext_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {φ : γ → LTLFormula ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encLTL) :
    ComputableInPolyTime (fun x => iterNext (n x) (φ x)) encIn encLTL :=
  ltl_of_tokens
    (l := fun x => List.replicate (n x) (LTLKind.next, 0) ++ (φ x).tokens)
    (polyTime_append encLTLToken
      (ComputableInPolyTime.replicate hn
        (ComputableInPolyTime.const (encOut := encLTLToken) (LTLKind.next, 0)))
      (tokens_polyTime.comp hφ))
    fun x => tokens_iterNext (n x) (φ x)

/-- Polynomial-time LTL list conjunction constructor. -/
lemma ltl_conj_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {fs : γ → List (LTLFormula ℕ)}
    (hfs : ComputableInPolyTime fs encIn (encList encLTL)) :
    ComputableInPolyTime (fun x => conjLTL (fs x)) encIn encLTL := by
  refine ltl_of_tokens
    (l := fun x =>
      (fs x).flatMap (fun f => (LTLKind.and, 0) :: f.tokens) ++ [(LTLKind.top, 0)])
    ?_ (fun x => tokens_conjLTL (fs x))
  have hflat : ComputableInPolyTime
      (fun x => (fs x).flatMap (fun f => (LTLKind.and, 0) :: f.tokens))
      encIn (encList encLTLToken) := by
    refine ComputableInPolyTime.flatMapWithInput hfs ?_
    exact polyTime_cons encLTLToken
      (ComputableInPolyTime.const (encOut := encLTLToken) (LTLKind.and, 0))
      (tokens_polyTime.comp (ComputableInPolyTime.snd encIn encLTL))
  exact polyTime_append encLTLToken hflat
    (ComputableInPolyTime.const (encOut := encList encLTLToken) [(LTLKind.top, 0)])

/-- Polynomial-time LTL list disjunction constructor. -/
lemma ltl_disj_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {fs : γ → List (LTLFormula ℕ)}
    (hfs : ComputableInPolyTime fs encIn (encList encLTL)) :
    ComputableInPolyTime (fun x => disjLTL (fs x)) encIn encLTL := by
  refine ltl_of_tokens
    (l := fun x =>
      (fs x).flatMap (fun f =>
        [(LTLKind.neg, 0), (LTLKind.and, 0), (LTLKind.neg, 0)] ++
          f.tokens ++ [(LTLKind.neg, 0)]) ++
        [(LTLKind.neg, 0), (LTLKind.top, 0)])
    ?_ (fun x => tokens_disjLTL (fs x))
  have hflat : ComputableInPolyTime
      (fun x => (fs x).flatMap (fun f =>
        [(LTLKind.neg, 0), (LTLKind.and, 0), (LTLKind.neg, 0)] ++
          f.tokens ++ [(LTLKind.neg, 0)]))
      encIn (encList encLTLToken) := by
    refine ComputableInPolyTime.flatMapWithInput hfs ?_
    have hpre := ComputableInPolyTime.const
      (encIn := encPair encIn encLTL) (encOut := encList encLTLToken)
      [(LTLKind.neg, 0), (LTLKind.and, 0), (LTLKind.neg, 0)]
    have hsuf := ComputableInPolyTime.const
      (encIn := encPair encIn encLTL) (encOut := encList encLTLToken) [(LTLKind.neg, 0)]
    have htok := tokens_polyTime.comp (ComputableInPolyTime.snd encIn encLTL)
    exact polyTime_append encLTLToken (polyTime_append encLTLToken hpre htok) hsuf
  exact polyTime_append encLTLToken hflat
    (ComputableInPolyTime.const (encOut := encList encLTLToken)
      [(LTLKind.neg, 0), (LTLKind.top, 0)])

end LTLPolyTime

/-! ### Part 2: Cyclic Bit-Stream `FinProcess` -/

section SimProcess

private def simLabels (M : ℕ) : List (List ℕ) :=
  (List.range M).flatMap
    (fun i => [if i == 0 then [0] else [], if i == 0 then [0, 1] else [1]]) ++ [[]]

private def simTransitions (M : ℕ) : List (ℕ × Option ℕ × ℕ) :=
  if M == 0 then []
  else
    [(2 * M, (none : Option ℕ), 0), (2 * M, (none : Option ℕ), 1)] ++
      (List.range M).flatMap fun i =>
        let nxt := if i + 1 == M then 0 else i + 1
        [ (2 * i, none, 2 * nxt),
          (2 * i, none, 2 * nxt + 1),
          (2 * i + 1, none, 2 * nxt),
          (2 * i + 1, none, 2 * nxt + 1) ]

/-- Cyclic bit-stream `FinProcess` of round length `M`. -/
def simProcess (M : ℕ) : FinProcess where
  init := 2 * M
  inputs := []
  outputs := []
  labels := simLabels M
  transitions := simTransitions M

private lemma length_simLabels (M : ℕ) : (simLabels M).length = 2 * M + 1 := by
  simp only [simLabels, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

private lemma simLabels_getElem (M i : ℕ) (hi : i < M) (b : Bool) :
    (simLabels M)[2 * i + b.toNat]'(by
      rw [length_simLabels]
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      omega) =
      (if b then
        (if i == 0 then [0, 1] else [1])
       else
        (if i == 0 then [0] else [])) := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hgen : ∀ (n i : ℕ) (hn : i < n),
      ((List.range n).flatMap fun j =>
        [if j == 0 then [0] else [], if j == 0 then [0, 1] else [1]])[2 * i + b.toNat]'(by
          simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
            List.length_range, List.sum_replicate, smul_eq_mul]
          omega) =
      (if b then
        (if i == 0 then [0, 1] else [1])
       else
        (if i == 0 then [0] else [])) := by
    intro n
    induction n with
    | zero => intro _ hn; cases hn
    | succ n ih =>
      intro i hn
      let f : ℕ → List (List ℕ) := fun j =>
        [if j == 0 then [0] else [], if j == 0 then [0, 1] else [1]]
      have hstep : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
        simp [List.range_succ]
      change ((List.range (n + 1)).flatMap f)[2 * i + b.toNat]'_ = _
      simp only [hstep]
      have hlen : ((List.range n).flatMap f).length = 2 * n := by
        simp only [f, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.length_range, List.sum_replicate, smul_eq_mul]
        omega
      by_cases hil : i < n
      · rw [List.getElem_append_left (by omega)]
        exact ih i hil
      · have hieq : i = n := by omega
        subst hieq
        have heq_idx : 2 * i + b.toNat - ((List.range i).flatMap f).length = b.toNat := by omega
        rw [List.getElem_append_right (by omega)]
        simp only [heq_idx]
        cases b <;> simp [f]
  have hlen1 : ((List.range M).flatMap fun j =>
      [if j == 0 then [0] else [], if j == 0 then [0, 1] else [1]]).length = 2 * M := by
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.length_range, List.sum_replicate, smul_eq_mul]
    omega
  unfold simLabels
  rw [List.getElem_append_left (by omega)]
  exact hgen M i hi

private lemma simProcess_transitions (M : ℕ) : (simProcess M).transitions = simTransitions M := rfl

private lemma simProcess_labels_getElem_eq {M i : ℕ} (s : Fin (simProcess M).labels.length)
    (hi : s.val = i) (hlt : i < (simLabels M).length) :
    (simProcess M).labels[s] = (simLabels M)[i]'hlt := by
  subst hi
  rfl

/-- `simProcess M` is well-formed whenever `0 < M`. -/
lemma simProcess_wellFormed {M : ℕ} (hM : 0 < M) : (simProcess M).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [simProcess, length_simLabels]
    omega
  · simp [simProcess]
  · intro t ht
    simp only [simProcess, simTransitions, beq_iff_eq, show M ≠ 0 by omega, ↓reduceIte,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at ht
    simp only [simProcess, length_simLabels]
    rcases ht with (rfl | rfl) | ⟨i, hi, hmem⟩
    · dsimp only; refine ⟨by omega, by omega, fun _ h => by cases h⟩
    · dsimp only; refine ⟨by omega, by omega, fun _ h => by cases h⟩
    · rcases hmem with rfl | rfl | rfl | rfl <;>
        · dsimp only; split_ifs <;> refine ⟨by omega, by omega, fun _ h => by cases h⟩

private lemma simLabels_polyTime :
    ComputableInPolyTime simLabels encUnary (encList (encList encNat)) := by
  unfold simLabels
  have hflat : ComputableInPolyTime
      (fun M : ℕ => (List.range M).flatMap fun i =>
        [if i == 0 then [0] else [], if i == 0 then [0, 1] else [1]])
      encUnary (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    have hi := ComputableInPolyTime.snd encUnary encUnary
    have h0 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 == 0)
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.unary_beq hi (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hl1 : ComputableInPolyTime
        (fun p : ℕ × ℕ => if p.2 == 0 then [0] else [])
        (encPair encUnary encUnary) (encList encNat) :=
      ComputableInPolyTime.ite h0
        (ComputableInPolyTime.const (encOut := encList encNat) [0])
        (ComputableInPolyTime.const (encOut := encList encNat) ([] : List ℕ))
    have hl2 : ComputableInPolyTime
        (fun p : ℕ × ℕ => if p.2 == 0 then [0, 1] else [1])
        (encPair encUnary encUnary) (encList encNat) :=
      ComputableInPolyTime.ite h0
        (ComputableInPolyTime.const (encOut := encList encNat) [0, 1])
        (ComputableInPolyTime.const (encOut := encList encNat) [1])
    exact polyTime_cons (encList encNat) hl1 (polyTime_singleton (encList encNat) hl2)
  exact polyTime_append (encList encNat) hflat
    (ComputableInPolyTime.const (encOut := encList (encList encNat)) [[]])

private abbrev SimTrEnc : ℕ × Option ℕ × ℕ ↪ List Bool :=
  encPair encNat (encPair (encOption encNat) encNat)

private def simCellTr (p : ℕ × ℕ) : List (ℕ × Option ℕ × ℕ) :=
  let nxt := if p.2 + 1 == p.1 then 0 else p.2 + 1
  [ (2 * p.2, none, 2 * nxt),
    (2 * p.2, none, 2 * nxt + 1),
    (2 * p.2 + 1, none, 2 * nxt),
    (2 * p.2 + 1, none, 2 * nxt + 1) ]

private lemma simCellTr_polyTime :
    ComputableInPolyTime simCellTr (encPair encUnary encUnary) (encList SimTrEnc) := by
  have hM := ComputableInPolyTime.fst encUnary encUnary
  have hi := ComputableInPolyTime.snd encUnary encUnary
  have hi1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hnxt_un : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 + 1 == p.1 then 0 else p.2 + 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hi1 hM)
      (ComputableInPolyTime.const (encOut := encUnary) 0) hi1
  have hibin := ComputableInPolyTime.unary_to_binary.comp hi
  have hnxtbin := ComputableInPolyTime.unary_to_binary.comp hnxt_un
  have h2i := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encOut := encNat) 2) hibin
  have h2i1 := ComputableInPolyTime.binary_add' h2i
    (ComputableInPolyTime.const (encOut := encNat) 1)
  have h2n := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encOut := encNat) 2) hnxtbin
  have h2n1 := ComputableInPolyTime.binary_add' h2n
    (ComputableInPolyTime.const (encOut := encNat) 1)
  have hnone := ComputableInPolyTime.const
    (encIn := encPair encUnary encUnary) (encOut := encOption encNat) (none : Option ℕ)
  have ht1 := h2i.prod (hnone.prod h2n)
  have ht2 := h2i.prod (hnone.prod h2n1)
  have ht3 := h2i1.prod (hnone.prod h2n)
  have ht4 := h2i1.prod (hnone.prod h2n1)
  have c1 := polyTime_cons SimTrEnc ht1
    (polyTime_cons SimTrEnc ht2
      (polyTime_cons SimTrEnc ht3 (polyTime_singleton SimTrEnc ht4)))
  change ComputableInPolyTime (fun p => simCellTr p) (encPair encUnary encUnary) (encList SimTrEnc)
  unfold simCellTr
  exact c1

private lemma simTransitions_polyTime :
    ComputableInPolyTime simTransitions encUnary (encList SimTrEnc) := by
  have hM0 : ComputableInPolyTime (fun M : ℕ => M == 0) encUnary encBool :=
    ComputableInPolyTime.unary_beq ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hMbin : ComputableInPolyTime (fun M : ℕ => M) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have h2M : ComputableInPolyTime (fun M : ℕ => 2 * M) encUnary encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 2) hMbin
  have hinitTr : ComputableInPolyTime
      (fun M : ℕ => [(2 * M, (none : Option ℕ), 0), (2 * M, (none : Option ℕ), 1)])
      encUnary (encList SimTrEnc) := by
    have ht0 : ComputableInPolyTime (fun M : ℕ => (2 * M, (none : Option ℕ), 0))
        encUnary SimTrEnc :=
      h2M.prod
        ((ComputableInPolyTime.const (encOut := encOption encNat) (none : Option ℕ)).prod
          (ComputableInPolyTime.const (encOut := encNat) 0))
    have ht1 : ComputableInPolyTime (fun M : ℕ => (2 * M, (none : Option ℕ), 1))
        encUnary SimTrEnc :=
      h2M.prod
        ((ComputableInPolyTime.const (encOut := encOption encNat) (none : Option ℕ)).prod
          (ComputableInPolyTime.const (encOut := encNat) 1))
    exact polyTime_cons SimTrEnc ht0 (polyTime_singleton SimTrEnc ht1)
  have hloop : ComputableInPolyTime
      (fun M : ℕ => (List.range M).flatMap fun i => simCellTr (M, i))
      encUnary (encList SimTrEnc) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range simCellTr_polyTime
  unfold simTransitions
  exact ComputableInPolyTime.ite hM0 (ComputableInPolyTime.const (encOut := encList SimTrEnc) [])
    (polyTime_append SimTrEnc hinitTr hloop)

/-- Constructing `simProcess` in unary is polynomial-time. -/
lemma simProcess_polyTime :
    ComputableInPolyTime simProcess encUnary encFinProcess := by
  have hinit := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encOut := encNat) 2) ComputableInPolyTime.unary_to_binary
  exact encFinProcess_mk_polyTime hinit
    (ComputableInPolyTime.const (encOut := encList encNat) [])
    (ComputableInPolyTime.const (encOut := encList encNat) [])
    simLabels_polyTime simTransitions_polyTime

private lemma simProcess_run_step {M : ℕ} (hM : 0 < M)
    {ss : ωSequence (Fin (simProcess M).labels.length)} {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess M).toProcess (simProcess_wellFormed hM)).Run ss αs) (k : ℕ) :
    (ss (k + 1)).val / 2 = k % M := by
  induction k with
  | zero =>
    have htr := hrun.tr 0
    rw [FinProcess.toProcess_tr_iff, simProcess_transitions] at htr
    have hs0 : (ss 0).val = 2 * M := by
      have := hrun.init_eq
      rw [FinProcess.toProcess_init] at this
      exact congrArg Fin.val this
    simp only [simTransitions, beq_iff_eq, show M ≠ 0 by omega, ↓reduceIte,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range, Prod.mk.injEq] at htr
    rw [hs0] at htr
    rcases htr with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨i, hi, hmem⟩
    · simp [h, Nat.zero_mod]
    · simp [h, Nat.zero_mod]
    · exfalso
      rcases hmem with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  | succ k ih =>
    have htr := hrun.tr (k + 1)
    rw [FinProcess.toProcess_tr_iff, simProcess_transitions] at htr
    have hk_mod : k % M < M := Nat.mod_lt k hM
    have hdiv : (ss (k + 1)).val = 2 * (k % M) + (ss (k + 1)).val % 2 := by
      rw [← ih]
      exact (Nat.div_add_mod (ss (k + 1)).val 2).symm
    simp only [simTransitions, beq_iff_eq, show M ≠ 0 by omega, ↓reduceIte,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range, Prod.mk.injEq] at htr
    have hs_lt2M : (ss (k + 1)).val < 2 * M := by
      have hmod2 : (ss (k + 1)).val % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    rcases htr with (⟨h, _, _⟩ | ⟨h, _, _⟩) | ⟨i, hi, hmem⟩
    · omega
    · omega
    · have hi_eq : i = k % M := by
        rcases hmem with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
      subst hi_eq
      have hnxt : (if k % M + 1 = M then 0 else k % M + 1) = (k + 1) % M := by
        by_cases hM1 : M = 1
        · subst hM1; simp [Nat.mod_one]
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
          split_ifs with heq
          · have : k % M + 1 = M := by omega
            rw [this, Nat.mod_self]
          · have : k % M + 1 < M := by omega
            exact (Nat.mod_eq_of_lt this).symm
      rcases hmem with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        · rw [h, hnxt]; omega

/-- Characterization of atom `0` (round boundary marker) along any run of `simProcess M`. -/
lemma simProcess_atom0_iff {M : ℕ} (hM : 0 < M)
    {ss : ωSequence (Fin (simProcess M).labels.length)} {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess M).toProcess (simProcess_wellFormed hM)).Run ss αs) (n : ℕ) :
    0 ∈ ((simProcess M).toProcess (simProcess_wellFormed hM)).labelTrace ss n ↔
      ∃ t : ℕ, n = 1 + t * M := by
  rw [Process.labelTrace_apply, FinProcess.toProcess_label, Set.mem_ofPred_eq]
  cases n with
  | zero =>
    have hs0 : (ss 0).val = 2 * M := by
      have := hrun.init_eq
      rw [FinProcess.toProcess_init] at this
      exact congrArg Fin.val this
    have hlt0 : 2 * M < (simLabels M).length := by rw [length_simLabels]; omega
    have hlbl : (simProcess M).labels[ss 0] = [] := by
      rw [simProcess_labels_getElem_eq (ss 0) hs0 hlt0]
      have hlen : ((List.range M).flatMap fun i =>
          [if i == 0 then [0] else [], if i == 0 then [0, 1] else [1]]).length = 2 * M := by
        simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.length_range, List.sum_replicate, smul_eq_mul]
        omega
      simp only [simLabels]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
    rw [hlbl]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨t, ht⟩
    omega
  | succ k =>
    have hdiv := simProcess_run_step hM hrun k
    have hk_lt : k % M < M := Nat.mod_lt k hM
    have hs_eq : (ss (k + 1)).val = 2 * (k % M) + ((ss (k + 1)).val % 2) := by
      rw [← hdiv]
      exact (Nat.div_add_mod (ss (k + 1)).val 2).symm
    have hmod_cases : (ss (k + 1)).val % 2 = 0 ∨ (ss (k + 1)).val % 2 = 1 := by omega
    have hlbl : (simProcess M).labels[ss (k + 1)] =
        (if decide ((ss (k + 1)).val % 2 = 1) then
          (if k % M == 0 then [0, 1] else [1])
         else
          (if k % M == 0 then [0] else [])) := by
      rcases hmod_cases with hm | hm
      · have heq : (ss (k + 1)).val = 2 * (k % M) + false.toNat := by simpa [hm] using hs_eq
        have hlt1 : 2 * (k % M) + false.toNat < (simLabels M).length := by
          rw [length_simLabels]; simp; omega
        rw [simProcess_labels_getElem_eq (ss (k + 1)) heq hlt1]
        simp only [hm, show ¬ ((0 : ℕ) = 1) by decide, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        have hget := simLabels_getElem M (k % M) hk_lt false
        simp only [Bool.false_eq_true, ↓reduceIte] at hget
        exact hget
      · have heq : (ss (k + 1)).val = 2 * (k % M) + true.toNat := by simpa [hm] using hs_eq
        have hlt1 : 2 * (k % M) + true.toNat < (simLabels M).length := by
          rw [length_simLabels]; simp; omega
        rw [simProcess_labels_getElem_eq (ss (k + 1)) heq hlt1]
        simp only [hm, decide_true, ↓reduceIte]
        have hget := simLabels_getElem M (k % M) hk_lt true
        simp only [↓reduceIte] at hget
        exact hget
    rw [hlbl]
    constructor
    · intro hmem
      have hkm : k % M = 0 := by
        by_contra hne
        have hbeq : (k % M == 0) = false := beq_false_of_ne hne
        rw [hbeq] at hmem
        cases hmod2 : decide ((ss (k + 1)).val % 2 = 1) <;> simp [hmod2] at hmem
      refine ⟨k / M, ?_⟩
      have hdm := Nat.div_add_mod k M
      rw [hkm, Nat.add_zero, Nat.mul_comm] at hdm
      omega
    · rintro ⟨t, ht⟩
      have hk : k = t * M := by omega
      have hkm : (k % M == 0) = true := by simp [hk]
      simp only [hkm, ↓reduceIte]
      split_ifs <;> simp

/-- Characterization of atom `1` (the emitted bit) along any run of `simProcess M`. -/
lemma simProcess_atom1_iff {M : ℕ} (hM : 0 < M)
    {ss : ωSequence (Fin (simProcess M).labels.length)} {αs : ωSequence (Option ℕ)}
    (hrun : ((simProcess M).toProcess (simProcess_wellFormed hM)).Run ss αs) (k : ℕ) :
    1 ∈ ((simProcess M).toProcess (simProcess_wellFormed hM)).labelTrace ss (k + 1) ↔
      (ss (k + 1)).val % 2 = 1 := by
  rw [Process.labelTrace_apply, FinProcess.toProcess_label, Set.mem_ofPred_eq]
  have hdiv := simProcess_run_step hM hrun k
  have hk_lt : k % M < M := Nat.mod_lt k hM
  have hs_eq : (ss (k + 1)).val = 2 * (k % M) + ((ss (k + 1)).val % 2) := by
    rw [← hdiv]
    exact (Nat.div_add_mod (ss (k + 1)).val 2).symm
  rcases (by omega : (ss (k + 1)).val % 2 = 0 ∨ (ss (k + 1)).val % 2 = 1) with hm | hm
  · have heq : (ss (k + 1)).val = 2 * (k % M) + false.toNat := by simpa [hm] using hs_eq
    have hlt1 : 2 * (k % M) + false.toNat < (simLabels M).length := by
      rw [length_simLabels]; simp; omega
    have hlbl : (simProcess M).labels[ss (k + 1)] =
        (if k % M == 0 then [0] else []) := by
      rw [simProcess_labels_getElem_eq (ss (k + 1)) heq hlt1]
      have hget := simLabels_getElem M (k % M) hk_lt false
      simp only [Bool.false_eq_true, ↓reduceIte] at hget
      exact hget
    rw [hlbl]
    simp only [hm, show ¬ ((0 : ℕ) = 1) by decide, iff_false]
    split_ifs <;> simp
  · have heq : (ss (k + 1)).val = 2 * (k % M) + true.toNat := by simpa [hm] using hs_eq
    have hlt1 : 2 * (k % M) + true.toNat < (simLabels M).length := by
      rw [length_simLabels]; simp; omega
    have hlbl : (simProcess M).labels[ss (k + 1)] =
        (if k % M == 0 then [0, 1] else [1]) := by
      rw [simProcess_labels_getElem_eq (ss (k + 1)) heq hlt1]
      have hget := simLabels_getElem M (k % M) hk_lt true
      simp only [↓reduceIte] at hget
      exact hget
    rw [hlbl]
    simp only [hm, iff_true]
    split_ifs <;> simp

/-- Construct the run of `simProcess M` realizing an arbitrary bit stream `bits : ℕ → Bool`. -/
def mkSimRun {M : ℕ} (hM : 0 < M) (bits : ℕ → Bool) :
    ωSequence (Fin (simProcess M).labels.length) :=
  ⟨fun k => match k with
    | 0 => ⟨2 * M, by simp [simProcess, length_simLabels]⟩
    | k + 1 => ⟨2 * (k % M) + (bits k).toNat, by
        simp only [simProcess, length_simLabels]
        have := Nat.mod_lt k hM
        cases bits k <;> simp <;> omega⟩⟩

/-- Every bit stream `bits` induces a valid run of `simProcess M`. -/
lemma mkSimRun_valid {M : ℕ} (hM : 0 < M) (bits : ℕ → Bool) :
    ((simProcess M).toProcess (simProcess_wellFormed hM)).Run
      (mkSimRun hM bits) ⟨fun _ => none⟩ := by
  refine Process.Run.mk ?_ fun k => ?_
  · rw [FinProcess.toProcess_init]
    rfl
  · rw [FinProcess.toProcess_tr_iff, simProcess_transitions]
    cases k with
    | zero =>
      simp only [simTransitions, beq_iff_eq, show M ≠ 0 by omega, ↓reduceIte,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range, mkSimRun]
      left
      cases h0 : bits 0 <;> simp [h0, Nat.zero_mod]
    | succ k =>
      simp only [simTransitions, beq_iff_eq, show M ≠ 0 by omega, ↓reduceIte,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range]
      right
      have hk_mod : k % M < M := Nat.mod_lt k hM
      refine ⟨k % M, hk_mod, ?_⟩
      have hnxt : (if k % M + 1 = M then 0 else k % M + 1) = (k + 1) % M := by
        by_cases hM1 : M = 1
        · subst hM1; simp [Nat.mod_one]
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
          split_ifs with heq
          · have : k % M + 1 = M := by omega
            rw [this, Nat.mod_self]
          · have : k % M + 1 < M := by omega
            exact (Nat.mod_eq_of_lt this).symm
      dsimp only [mkSimRun]
      rw [hnxt]
      cases hbk : bits k <;> cases hbk1 : bits (k + 1) <;> simp [hbk, hbk1]

/-- The run `mkSimRun hM bits` emits atom `1` at step `k + 1` iff `bits k = true`. -/
lemma mkSimRun_bit {M : ℕ} (hM : 0 < M) (bits : ℕ → Bool) (k : ℕ) :
    (1 ∈ ((simProcess M).toProcess (simProcess_wellFormed hM)).labelTrace
      (mkSimRun hM bits) (k + 1)) ↔ bits k = true := by
  rw [simProcess_atom1_iff hM (mkSimRun_valid hM bits) k]
  simp only [mkSimRun]
  cases h : bits k <;> simp [h]

end SimProcess

end Papers.arxiv_2605_01721
