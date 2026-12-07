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

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Classes.PH
public import Papers.arxiv_2601_12361.AcyclicUpper
public import Papers.arxiv_2601_12361.HierarchyTreeUpper
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BoundedSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Exponential Hierarchy and Upper Bounds for Acyclic Structures (Section 6)

This module defines the levels `Σ^{EXP}_k`, `Π^{EXP}_k`, and the exponential hierarchy `EXPH` via
alternating deterministic exponential-time verifiers over exponential-length certificate blocks,
proves their foundational properties (`Σ^{EXP}_0 = EXP`, complementation, `EXPH ⊆ EXPSPACE`), and
establishes the upper bounds of Section 6 of `arXiv:2601.12361`:

* **Corollary `proofs:exphierarchy:lowerbound`** (`main.tex:793-799`):
  `MC[Σ_k-Hyper²LTL, acyclic] ∈ Σ^{EXP}_{k+1}` and `MC[Π_k-Hyper²LTL, acyclic] ∈ Π^{EXP}_{k+1}`.
* **Corollary `proofs:exphierarchy:expspace`** (`main.tex:801-803`):
  `MC[Hyper²LTL, acyclic] ∈ EXPSPACE` (data complexity).

## Main definitions

* `IsExpAlternatingVerifier`: alternating verifier over exponential-length witness blocks.
* `SigmaEXP`, `PiEXP`, `EXPH`: levels and union of the exponential hierarchy.
* `SigmaEXPHard`, `SigmaEXPComplete`, `PiEXPHard`, `PiEXPComplete`: polynomial-time hardness and
  completeness for `Σ^{EXP}_k` and `Π^{EXP}_k`.
* `sliceBlocks`: block-wise prefix extraction used to pad alternating witness lengths.

## Main results

* `SigmaEXP_zero`: `Σ^{EXP}_0 = EXP`.
* `compl_mem_PiEXP_iff`, `compl_mem_SigmaEXP_iff`: duality between `Σ^{EXP}_k` and `Π^{EXP}_k`.
* `SigmaEXP_subset_EXPSPACE`, `PiEXP_subset_EXPSPACE`, `EXPH_subset_EXPSPACE`: containment of
  every level of the exponential hierarchy in `EXPSPACE`.
* `mcHyper2Acyclic_sigmaK_mem_SigmaEXP`, `mcHyper2Acyclic_piK_mem_PiEXP`:
  **Corollary `proofs:exphierarchy:lowerbound`**.
* `mcHyper2Acyclic_mem_EXPSPACE`: **Corollary `proofs:exphierarchy:expspace`**.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### The Exponential Hierarchy (`Σ^{EXP}_k`, `Π^{EXP}_k`, `EXPH`) -/

/-- `V` verifies `A` through alternating quantifiers over exponential-length certificates whose
lengths are `2 ^ p.eval |enc a|` for `p ∈ ps`, starting with `∃` if `q = true` and with `∀` if
`q = false`. -/
@[expose]
def IsExpAlternatingVerifier {α : Type} (enc : α ↪ List Bool) (q : Bool)
    (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, a ∈ A ↔
    Alternation q (ps.map fun p ↦ 2 ^ p.eval (enc a).length) fun w ↦ V (a, w) = true

/-- Negating an exponential alternating verifier flips the quantifiers for the complement. -/
theorem IsExpAlternatingVerifier.compl {α : Type} {enc : α ↪ List Bool} {q : Bool}
    {ps : List (Polynomial ℕ)} {V : α × List Bool → Bool} {A : Set α}
    (h : IsExpAlternatingVerifier enc q ps V A) :
    IsExpAlternatingVerifier enc (!q) ps (fun x ↦ !V x) Aᶜ := fun a ↦ by
  rw [Set.mem_compl_iff, h a, not_alternation]
  exact alternation_congr fun w ↦ by simp

/-- The level `Σ^{EXP}_k` of the exponential hierarchy: problems verified in deterministic
exponential time through `k` alternating blocks of exponential-length certificates, starting with
an existential block. -/
@[expose]
def SigmaEXP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  { A | ∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool) (d : ℕ)
        (T : α × List Bool → ℕ),
      ps.length = k ∧
      ComputableInO V (encPair enc encBits) encBool T T ∧
      (∀ a w, w.length = (ps.map fun p ↦ 2 ^ p.eval (enc a).length).sum →
        T (a, w) ≤ 2 ^ ((enc a).length ^ d + d)) ∧
      IsExpAlternatingVerifier enc true ps V A }

/-- Membership characterization for `SigmaEXP`. -/
theorem mem_SigmaEXP_iff {k : ℕ} {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ SigmaEXP k enc ↔
      ∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool) (d : ℕ)
        (T : α × List Bool → ℕ),
      ps.length = k ∧
      ComputableInO V (encPair enc encBits) encBool T T ∧
      (∀ a w, w.length = (ps.map fun p ↦ 2 ^ p.eval (enc a).length).sum →
        T (a, w) ≤ 2 ^ ((enc a).length ^ d + d)) ∧
      IsExpAlternatingVerifier enc true ps V A := Iff.rfl

/-- The level `Π^{EXP}_k` of the exponential hierarchy: problems verified in deterministic
exponential time through `k` alternating blocks of exponential-length certificates, starting with
a universal block. -/
@[expose]
def PiEXP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  { A | ∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool) (d : ℕ)
        (T : α × List Bool → ℕ),
      ps.length = k ∧
      ComputableInO V (encPair enc encBits) encBool T T ∧
      (∀ a w, w.length = (ps.map fun p ↦ 2 ^ p.eval (enc a).length).sum →
        T (a, w) ≤ 2 ^ ((enc a).length ^ d + d)) ∧
      IsExpAlternatingVerifier enc false ps V A }

/-- The exponential hierarchy `EXPH = ⋃ k, Σ^{EXP}_k`. -/
@[expose]
def EXPH {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, SigmaEXP k enc

/-- Every problem in `Σ^{EXP}_k`, under any encoding, reduces to `B` in polynomial time. -/
abbrev SigmaEXPHard {β : Type} (k : ℕ) (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard (fun {α} ↦ SigmaEXP (α := α) k) encB B

/-- `B` is in `Σ^{EXP}_k` and every problem in `Σ^{EXP}_k` reduces to it in polynomial time. -/
abbrev SigmaEXPComplete {β : Type} (k : ℕ) (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete (fun {α} ↦ SigmaEXP (α := α) k) encB B

/-- Every problem in `Π^{EXP}_k`, under any encoding, reduces to `B` in polynomial time. -/
abbrev PiEXPHard {β : Type} (k : ℕ) (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard (fun {α} ↦ PiEXP (α := α) k) encB B

/-- `B` is in `Π^{EXP}_k` and every problem in `Π^{EXP}_k` reduces to it in polynomial time. -/
abbrev PiEXPComplete {β : Type} (k : ℕ) (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete (fun {α} ↦ PiEXP (α := α) k) encB B

/-! ### Arithmetic Helpers for Exponential Bounds -/

private theorem poly_eval_le_const_mul_pow (p : Polynomial ℕ) :
    ∃ c e : ℕ, ∀ n, p.eval n ≤ c * (n + 1) ^ e := by
  refine ⟨p.eval 1 + 1, p.natDegree, fun n ↦ ?_⟩
  have h1 : p.eval n ≤ p.eval (n + 1) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) i)
  have h2 : p.eval (n + 1) ≤ (p.eval 1) * (n + 1) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
  exact h1.trans (h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

private theorem pow_add_le_pow_add_succ (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    n ^ a + a ≤ n ^ (b + 1) + (b + 1) := by
  cases n with
  | zero =>
    cases a with
    | zero =>
      simp only [Nat.zero_pow (Nat.succ_pos b), pow_zero]
      omega
    | succ a' =>
      simp only [Nat.zero_pow (Nat.succ_pos a'), Nat.zero_pow (Nat.succ_pos b)]
      omega
  | succ m =>
    have hpow : (m + 1) ^ a ≤ (m + 1) ^ (b + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
    omega

private theorem le_pow_add_succ (n : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    n ≤ n ^ (b + 1) + (b + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have hpow : m + 1 ≤ (m + 1) ^ (b + 1) := Nat.le_self_pow (by omega) (m + 1)
    omega

private theorem mul_pow_le_two_pow_poly (C D d : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, C * (2 ^ (n ^ d + d) + 1) ^ D ≤ 2 ^ (n ^ e + e) := by
  let e := d + 1 + D * (d + 2) + C + 2
  refine ⟨e, fun n ↦ ?_⟩
  have hC : C ≤ 2 ^ C := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hbase : 2 ^ (n ^ d + d) + 1 ≤ 2 ^ (n ^ d + d + 1) := by
    rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n ^ d + d); omega
  have hpow : (2 ^ (n ^ d + d) + 1) ^ D ≤ 2 ^ (D * (n ^ d + d + 1)) := by
    calc (2 ^ (n ^ d + d) + 1) ^ D
        ≤ (2 ^ (n ^ d + d + 1)) ^ D := Nat.pow_le_pow_left hbase D
      _ = 2 ^ (D * (n ^ d + d + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hDnd : D * n ^ d ≤ n ^ e + D := by
    cases n with
    | zero => cases d <;> simp
    | succ m =>
      by_cases hm : m = 0
      · subst hm; simp
      · have h2 : 2 ≤ m + 1 := by omega
        have hDle : D ≤ (m + 1) ^ (D + 1) :=
          (Nat.lt_two_pow_self (n := D)).le.trans
            ((Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_succ D)).trans
              (Nat.pow_le_pow_left h2 (D + 1)))
        have hmul : D * (m + 1) ^ d ≤ (m + 1) ^ (D + 1 + d) := by
          rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hDle
        have hpow' : (m + 1) ^ (D + 1 + d) ≤ (m + 1) ^ e :=
          Nat.pow_le_pow_right (Nat.succ_pos m) (by dsimp only [e]; nlinarith)
        exact (hmul.trans hpow').trans (Nat.le_add_right _ _)
  calc C * (2 ^ (n ^ d + d) + 1) ^ D
      ≤ 2 ^ C * 2 ^ (D * (n ^ d + d + 1)) := Nat.mul_le_mul hC hpow
    _ = 2 ^ (C + D * (n ^ d + d + 1)) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ (n ^ e + e) := Nat.pow_le_pow_right (by norm_num) (by
        have hmul : D * (n ^ d + d + 1) = D * n ^ d + D * (d + 1) := by ring
        have hDle : D + D * (d + 1) = D * (d + 2) := by ring
        have heq : e = d + 1 + D * (d + 2) + C + 2 := rfl
        omega)

private theorem poly_eval_le_pow_add (p : Polynomial ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, p.eval n ≤ n ^ d + d := by
  obtain ⟨c, e, hce⟩ := poly_eval_le_const_mul_pow p
  let M := c * 2 ^ e
  let d := M + e + 2
  refine ⟨d, fun n ↦ ?_⟩
  have hpe := hce n
  by_cases hn : n < 2
  · have h1 : (n + 1) ^ e ≤ 2 ^ e := Nat.pow_le_pow_left (by omega) e
    have h2 : c * (n + 1) ^ e ≤ M := Nat.mul_le_mul_left c h1
    omega
  · have hn2 : 2 ≤ n := by omega
    have h1 : (n + 1) ^ e ≤ 2 ^ e * n ^ e := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) e
    have hMle : M ≤ n ^ M :=
      (Nat.lt_two_pow_self (n := M)).le.trans (Nat.pow_le_pow_left hn2 M)
    have hmul : c * (n + 1) ^ e ≤ n ^ (M + e) := by
      calc c * (n + 1) ^ e
          ≤ c * (2 ^ e * n ^ e) := Nat.mul_le_mul_left c h1
        _ = M * n ^ e := by rw [← Nat.mul_assoc]
        _ ≤ n ^ M * n ^ e := Nat.mul_le_mul_right _ hMle
        _ = n ^ (M + e) := (Nat.pow_add n M e).symm
    have hpow : n ^ (M + e) ≤ n ^ d :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem sum_two_pow_poly_le (ps : List (Polynomial ℕ)) :
    ∃ d : ℕ, ∀ n : ℕ, (ps.map fun p ↦ 2 ^ p.eval n).sum ≤ 2 ^ (n ^ d + d) := by
  induction ps with
  | nil => exact ⟨0, fun _ ↦ by simp⟩
  | cons p ps ih =>
    obtain ⟨d₁, hd₁⟩ := ih
    obtain ⟨d₂, hd₂⟩ := poly_eval_le_pow_add p
    let b := max d₁ d₂ + 1
    let d := b + 1
    refine ⟨d, fun n ↦ ?_⟩
    have h1 : n ^ d₁ + d₁ ≤ n ^ (b + 1) + (b + 1) - 1 := by
      have := pow_add_le_pow_add_succ n (show d₁ ≤ max d₁ d₂ by omega)
      have := pow_add_le_pow_add_succ n (show max d₁ d₂ + 1 ≤ b by omega)
      have hb1 : n ^ d₁ + d₁ ≤ n ^ b + b := by
        simpa [b] using pow_add_le_pow_add_succ n (show d₁ ≤ max d₁ d₂ by omega)
      have hbd : n ^ b + b ≤ n ^ (b + 1) + (b + 1) - 1 := by
        cases n with
        | zero =>
          have hb0 : 0 ^ b = 0 := Nat.zero_pow (by omega)
          have hb1 : 0 ^ (b + 1) = 0 := Nat.zero_pow (Nat.succ_pos b)
          omega
        | succ m =>
          have hpow : (m + 1) ^ b ≤ (m + 1) ^ (b + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ b)
          omega
      omega
    have h2 : n ^ d₂ + d₂ ≤ n ^ (b + 1) + (b + 1) - 1 := by
      have hb2 : n ^ d₂ + d₂ ≤ n ^ b + b := by
        simpa [b] using pow_add_le_pow_add_succ n (show d₂ ≤ max d₁ d₂ by omega)
      have hbd : n ^ b + b ≤ n ^ (b + 1) + (b + 1) - 1 := by
        cases n with
        | zero =>
          have hb0 : 0 ^ b = 0 := Nat.zero_pow (by omega)
          have hb1 : 0 ^ (b + 1) = 0 := Nat.zero_pow (Nat.succ_pos b)
          omega
        | succ m =>
          have hpow : (m + 1) ^ b ≤ (m + 1) ^ (b + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ b)
          omega
      omega
    set E := n ^ d + d - 1
    have hE : E + 1 = n ^ d + d := by omega
    simp only [List.map_cons, List.sum_cons]
    calc 2 ^ p.eval n + (ps.map fun q ↦ 2 ^ q.eval n).sum
        ≤ 2 ^ (n ^ d₂ + d₂) + 2 ^ (n ^ d₁ + d₁) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (hd₂ n)) (hd₁ n)
      _ ≤ 2 ^ E + 2 ^ E :=
          Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) h2)
            (Nat.pow_le_pow_right (by norm_num) h1)
      _ = 2 ^ (E + 1) := by rw [← two_mul, pow_succ']
      _ = 2 ^ (n ^ d + d) := by rw [hE]

/-! ### Basic Properties: `Σ^{EXP}_0 = EXP`, Duality, and `EXPH ⊆ EXPSPACE` -/

private theorem computableInO_bool_not {α : Type} {enc : α ↪ List Bool}
    {f : α → Bool} {T S : α → ℕ} (hf : ComputableInO f enc encBool T S) :
    ∃ C : ℕ, ComputableInO (fun a ↦ !f a) enc encBool
      (fun a ↦ T a + C) (fun a ↦ S a + C) := by
  obtain ⟨Tn, Sn, hTn, hSn, hnot⟩ := ComputableInPolyTime.bool_not.exists_computableInO
  refine ⟨Tn true + Tn false + Sn true + Sn false,
    (hnot.comp hf).mono_le (fun a ↦ ?_) (fun a ↦ ?_)⟩
  · cases f a <;> omega
  · cases f a <;> omega

/-- `Σ^{EXP}_0` coincides with `EXP`. -/
theorem SigmaEXP_zero {α : Type} (enc : α ↪ List Bool) :
    SigmaEXP 0 enc = EXP enc := by
  ext A
  constructor
  · rintro ⟨ps, V, d, T, hlen, hVO, hTbnd, hV⟩
    obtain rfl := List.length_eq_zero_iff.mp hlen
    have hPair : ComputableInPolyTime (fun a : α ↦ (a, ([] : List Bool)))
        enc (encPair enc encBits) :=
      ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [])
    obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := hPair.exists_computableInO
    obtain ⟨cp, dp, hcp⟩ := (hTp.add hSp).exists_le
    have hcomp := hVO.comp hpO
    have hdec : A = { a | (V ∘ fun a ↦ (a, [])) a = true } := by
      ext a
      simpa [IsExpAlternatingVerifier] using hV a
    rw [hdec]
    refine DTIME_two_pow_subset_EXP
      (h := fun n ↦ (cp + 1) * (n + 1) ^ dp + (n ^ d + d) + 2)
      (by fun_prop) ?_
    refine setOf_mem_DTIME_of_computableInO hcomp fun a ↦ ?_
    have h1 := hcp a
    have h2 : Tp a ≤ cp * ((enc a).length + 1) ^ dp := by omega
    have h3 : T (a, []) ≤ 2 ^ ((enc a).length ^ d + d) := hTbnd a [] rfl
    set n := (enc a).length
    set M := (cp + 1) * (n + 1) ^ dp + (n ^ d + d)
    have hle1 : cp * (n + 1) ^ dp ≤ 2 ^ M := by
      have : cp * (n + 1) ^ dp ≤ M := by
        have : cp * (n + 1) ^ dp ≤ (cp + 1) * (n + 1) ^ dp :=
          Nat.mul_le_mul_right _ (Nat.le_succ cp)
        omega
      exact this.trans (Nat.lt_two_pow_self.le)
    have hle2 : 2 ^ (n ^ d + d) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
    calc Tp a + T (a, [])
        ≤ 2 ^ M + 2 ^ M := Nat.add_le_add (h2.trans hle1) (h3.trans hle2)
      _ = 2 ^ (M + 1) := by rw [← two_mul, pow_succ']
      _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro hA
    obtain ⟨k, hk⟩ := mem_EXP_iff.mp hA
    have hind := computableInO_indicator_of_mem_DTIME hk
    have hfst := ComputableInO.fst enc encBits
    have hcomp := hind.comp hfst
    refine ⟨[], fun p ↦ MultiTapeTM.indicator A p.1, max k 2 + 2,
      fun p ↦ (encPair enc encBits p).length + 2 ^ (enc p.1).length ^ k, rfl, hcomp, ?_, ?_⟩
    · intro a w hw
      have hnil : w = [] := List.length_eq_zero_iff.mp hw
      subst hnil
      simp only [length_encPair, encBits_apply, List.length_nil, Nat.add_zero]
      set n := (enc a).length
      have h1 : 2 * n + 1 ≤ 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n)
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      have h2 : n + 2 ≤ n ^ (max k 2 + 2) + (max k 2 + 2) - 1 := by
        cases n with
        | zero =>
          simp only [Nat.zero_pow (Nat.succ_pos (max k 2 + 1))]
          omega
        | succ m =>
          have hpow : m + 1 ≤ (m + 1) ^ (max k 2 + 2) := Nat.le_self_pow (by omega) (m + 1)
          omega
      have h3 : n ^ k ≤ n ^ (max k 2 + 2) + (max k 2 + 2) - 1 := by
        cases n with
        | zero =>
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Nat.zero_pow (Nat.succ_pos k'),
              Nat.zero_pow (Nat.succ_pos (max (k' + 1) 2 + 1))]
            omega
        | succ m =>
          have hpow : (m + 1) ^ k ≤ (m + 1) ^ (max k 2 + 2) :=
            Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
          omega
      set E := n ^ (max k 2 + 2) + (max k 2 + 2) - 1
      have hE : E + 1 = n ^ (max k 2 + 2) + (max k 2 + 2) := by omega
      calc 2 * n + 1 + 2 ^ n ^ k
          ≤ 2 ^ E + 2 ^ E := Nat.add_le_add
            (h1.trans (Nat.pow_le_pow_right (by norm_num) h2))
            (Nat.pow_le_pow_right (by norm_num) h3)
        _ = 2 ^ (E + 1) := by rw [← two_mul, pow_succ']
        _ = 2 ^ (n ^ (max k 2 + 2) + (max k 2 + 2)) := by rw [hE]
    · intro a
      simp only [List.map_nil, alternation_nil]
      by_cases ha : a ∈ A <;> simp [MultiTapeTM.indicator, ha]

/-- Complementation sends `Σ^{EXP}_k` to `Π^{EXP}_k`. -/
theorem compl_mem_PiEXP_iff {α : Type} {enc : α ↪ List Bool} {k : ℕ} {A : Set α} :
    Aᶜ ∈ PiEXP k enc ↔ A ∈ SigmaEXP k enc := by
  constructor
  · rintro ⟨ps, V, d, T, hlen, hVO, hTbnd, hV⟩
    obtain ⟨C, hnot⟩ := computableInO_bool_not hVO
    obtain ⟨e, he⟩ := mul_pow_le_two_pow_poly (C + 2) 1 d
    refine ⟨ps, fun x ↦ !V x, e, fun x ↦ T x + C, hlen, hnot, fun a w hw ↦ ?_, ?_⟩
    · have h1 := hTbnd a w hw
      have h2 := he (enc a).length
      simp only [pow_one] at h2
      have hle : T (a, w) + C ≤ (C + 2) * (2 ^ ((enc a).length ^ d + d) + 1) := by
        have := Nat.one_le_two_pow (n := (enc a).length ^ d + d)
        nlinarith
      exact hle.trans h2
    · have hc := hV.compl
      simpa using hc
  · rintro ⟨ps, V, d, T, hlen, hVO, hTbnd, hV⟩
    obtain ⟨C, hnot⟩ := computableInO_bool_not hVO
    obtain ⟨e, he⟩ := mul_pow_le_two_pow_poly (C + 2) 1 d
    refine ⟨ps, fun x ↦ !V x, e, fun x ↦ T x + C, hlen, hnot, fun a w hw ↦ ?_, hV.compl⟩
    have h1 := hTbnd a w hw
    have h2 := he (enc a).length
    simp only [pow_one] at h2
    have hle : T (a, w) + C ≤ (C + 2) * (2 ^ ((enc a).length ^ d + d) + 1) := by
      have := Nat.one_le_two_pow (n := (enc a).length ^ d + d)
      nlinarith
    exact hle.trans h2

/-- Complementation sends `Π^{EXP}_k` to `Σ^{EXP}_k`. -/
theorem compl_mem_SigmaEXP_iff {α : Type} {enc : α ↪ List Bool} {k : ℕ} {A : Set α} :
    Aᶜ ∈ SigmaEXP k enc ↔ A ∈ PiEXP k enc := by
  rw [← compl_mem_PiEXP_iff, compl_compl]

/-! ### `EXPH ⊆ EXPSPACE` via Streamed Bounded Search -/

private theorem exists_expSpace_alternation {α : Type} {enc : α ↪ List Bool}
    (ps : List (Polynomial ℕ)) :
    ∀ (q : Bool) (prefPs : List (Polynomial ℕ)) (V : α × List Bool → Bool)
      (TV SV : α × List Bool → ℕ) (d : ℕ),
      ComputableInO V (encPair enc encBits) encBool TV SV →
      (∀ a w, w.length = (prefPs.map fun p ↦ 2 ^ p.eval (enc a).length).sum +
          (ps.map fun p ↦ 2 ^ p.eval (enc a).length).sum →
        SV (a, w) ≤ 2 ^ ((enc a).length ^ d + d)) →
      ∃ (W : α × List Bool → Bool) (TW SW : α × List Bool → ℕ) (d' : ℕ),
        ComputableInO W (encPair enc encBits) encBool TW SW ∧
        (∀ a pref, pref.length = (prefPs.map fun p ↦ 2 ^ p.eval (enc a).length).sum →
          SW (a, pref) ≤ 2 ^ ((enc a).length ^ d' + d')) ∧
        ∀ a pref, (W (a, pref) = true ↔
          Alternation q (ps.map fun p ↦ 2 ^ p.eval (enc a).length)
            fun rest ↦ V (a, pref ++ rest) = true) := by
  induction ps with
  | nil =>
    intro q prefPs V TV SV d hVO hSV
    refine ⟨V, TV, SV, d, hVO, fun a pref hpref ↦ hSV a pref (by simpa using hpref),
      fun a pref ↦ by simp⟩
  | cons p₀ ps' ih =>
    intro q prefPs V TV SV d hVO hSV
    have hSV' : ∀ a w, w.length = ((p₀ :: prefPs).map fun p ↦ 2 ^ p.eval (enc a).length).sum +
        (ps'.map fun p ↦ 2 ^ p.eval (enc a).length).sum →
        SV (a, w) ≤ 2 ^ ((enc a).length ^ d + d) := by
      intro a w hw
      refine hSV a w ?_
      simp only [List.map_cons, List.sum_cons] at hw ⊢
      omega
    obtain ⟨W', TW', SW', d₁, hW'O, hSW', hW'spec⟩ := ih (!q) (p₀ :: prefPs) V TV SV d hVO hSV'
    -- Define `test ((a, pref), u) := if q then W' (a, pref ++ u) else !W' (a, pref ++ u)`.
    have hAppendP : ComputableInPolyTime
        (fun x : (α × List Bool) × List Bool ↦ (x.1.1, x.1.2 ++ x.2))
        (encPair (encPair enc encBits) encBits) (encPair enc encBits) := by
      have hOuter := ComputableInPolyTime.fst (encPair enc encBits) encBits
      have hU := ComputableInPolyTime.snd (encPair enc encBits) encBits
      have hA := (ComputableInPolyTime.fst enc encBits).comp hOuter
      have hPref := (ComputableInPolyTime.snd enc encBits).comp hOuter
      exact hA.prod (ComputableInPolyTime.bitsAppend hPref hU)
    obtain ⟨Ta, Sa, hTa, hSa, haO⟩ := hAppendP.exists_computableInO
    obtain ⟨ca, da, hca⟩ := hSa.exists_le
    let Wq : α × List Bool → Bool := fun x ↦ if q then W' x else !W' x
    obtain ⟨Cn, hWqO⟩ : ∃ Cn, ComputableInO Wq (encPair enc encBits) encBool
        (fun x ↦ TW' x + Cn) (fun x ↦ SW' x + Cn) := by
      cases q
      · obtain ⟨C, hC⟩ := computableInO_bool_not hW'O
        exact ⟨C, hC⟩
      · exact ⟨0, hW'O.mono_le (fun _ ↦ by omega) (fun _ ↦ by omega)⟩
    let test : (α × List Bool) × List Bool → Bool := Wq ∘ fun x ↦ (x.1.1, x.1.2 ++ x.2)
    have hTestO := hWqO.comp haO
    let Tmax : (α × List Bool) × ℕ → ℕ := fun p ↦
      listMax (fun u ↦ Ta (p.1, u) + (TW' (p.1.1, p.1.2 ++ u) + Cn)) (Cslib.BitString.enumList p.2)
    let Smax : (α × List Bool) × ℕ → ℕ := fun p ↦
      listMax (fun u ↦ Sa (p.1, u) + (SW' (p.1.1, p.1.2 ++ u) + Cn)) (Cslib.BitString.enumList p.2)
    obtain ⟨overhead, hOver, hSearchO⟩ := ComputableInO.exists_bits hTestO (T := Tmax) (S := Smax)
      (fun p u hu ↦ le_listMax (f := fun u ↦ Ta (p.1, u) + (TW' (p.1.1, p.1.2 ++ u) + Cn))
        (Cslib.BitString.mem_enumList.mpr hu))
      (fun p u hu ↦ le_listMax (f := fun u ↦ Sa (p.1, u) + (SW' (p.1.1, p.1.2 ++ u) + Cn))
        (Cslib.BitString.mem_enumList.mpr hu))
    obtain ⟨co, do_, hco⟩ := hOver.exists_le
    -- Compute `((a, pref), 2 ^ p₀.eval |enc a|)` from `(a, pref)`.
    have hP0 : ComputableInPolyTime (fun a : α ↦ p₀.eval (enc a).length) enc encUnary :=
      (ComputableInPolyTime.unary_eval p₀).comp (ComputableInPolyTime.encoding_length enc)
    obtain ⟨C2, hTwoPow⟩ := hP0.exists_computableInO_unary_two_pow
    have hFstO := ComputableInO.fst enc encBits
    have hLenO := hTwoPow.comp hFstO
    have hIdO : ComputableInO (fun x : α × List Bool ↦ x)
        (encPair enc encBits) (encPair enc encBits)
        (fun x ↦ (encPair enc encBits x).length) (fun x ↦ (encPair enc encBits x).length) :=
      ComputableInO.of_eq fun _ ↦ rfl
    have hArgO := hIdO.prod hLenO
    have hRawO := hSearchO.comp hArgO
    let Wraw : α × List Bool → Bool :=
      (fun p : (α × List Bool) × ℕ ↦ (Cslib.BitString.enumList p.2).any fun u ↦ test (p.1, u)) ∘
        fun x ↦ (x, 2 ^ p₀.eval (enc x.1).length)
    let W : α × List Bool → Bool := fun x ↦ if q then Wraw x else !Wraw x
    obtain ⟨Cw, hWO⟩ : ∃ Cw, ComputableInO W (encPair enc encBits) encBool
        (fun x ↦ ((encPair enc encBits x).length +
            ((encPair enc encBits x).length +
              (C2 * 2 ^ (enc x.1).length + 4 ^ p₀.eval (enc x.1).length))) +
          (2 ^ 2 ^ p₀.eval (enc x.1).length + 1) *
            (overhead (x, 2 ^ p₀.eval (enc x.1).length) +
              Tmax (x, 2 ^ p₀.eval (enc x.1).length)) + Cw)
        (fun x ↦ ((encPair enc encBits x).length +
            ((encPair enc encBits x).length +
              (C2 * 2 ^ (enc x.1).length + 2 ^ p₀.eval (enc x.1).length))) +
          (overhead (x, 2 ^ p₀.eval (enc x.1).length) +
            Smax (x, 2 ^ p₀.eval (enc x.1).length)) + Cw) := by
      cases q
      · obtain ⟨C, hC⟩ := computableInO_bool_not hRawO
        exact ⟨C, hC.mono_le (fun _ ↦ by dsimp only [Function.comp_apply]; omega)
          (fun _ ↦ by dsimp only [Function.comp_apply]; omega)⟩
      · exact ⟨0, hRawO.mono_le (fun _ ↦ by dsimp only [Function.comp_apply]; omega)
          (fun _ ↦ by dsimp only [Function.comp_apply]; omega)⟩
    -- Bound the space on `(a, pref)` with `pref.length = prefSum a`.
    obtain ⟨dPref, hdPref⟩ := sum_two_pow_poly_le prefPs
    obtain ⟨dP0, hdP0⟩ := sum_two_pow_poly_le [p₀]
    let dBase := max (max d₁ (max dPref dP0)) 2 + 1
    obtain ⟨d', hd'⟩ := mul_pow_le_two_pow_poly
      (20 + C2 + Cn + Cw + ca * 16 ^ da + co * 16 ^ do_) (max da do_ + 1) dBase
    refine ⟨W, _, _, d', hWO, fun a pref hpref ↦ ?_, fun a pref ↦ ?_⟩
    · set n := (enc a).length
      have hPrefLe : pref.length ≤ 2 ^ (n ^ dBase + dBase) := by
        rw [hpref]
        exact (hdPref n).trans (Nat.pow_le_pow_right (by norm_num)
          (pow_add_le_pow_add_succ n (by omega)))
      have hP0Le : 2 ^ p₀.eval n ≤ 2 ^ (n ^ dBase + dBase) := by
        have h := hdP0 n
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
        exact h.trans (Nat.pow_le_pow_right (by norm_num)
          (pow_add_le_pow_add_succ n (by omega)))
      have h2nLe : 2 ^ n ≤ 2 ^ (n ^ dBase + dBase) :=
        Nat.pow_le_pow_right (by norm_num) (le_pow_add_succ n (by omega))
      have hnLe : n ≤ 2 ^ (n ^ dBase + dBase) :=
        (Nat.lt_two_pow_self (n := n)).le.trans h2nLe
      have hD1Le : 2 ^ (n ^ d₁ + d₁) ≤ 2 ^ (n ^ dBase + dBase) :=
        Nat.pow_le_pow_right (by norm_num) (pow_add_le_pow_add_succ n (by omega))
      set B := 2 ^ (n ^ dBase + dBase)
      have hB1 : 1 ≤ B := Nat.one_le_two_pow
      have hPairLen : (encPair enc encBits (a, pref)).length ≤ 4 * B := by
        simp only [length_encPair, encBits_apply]
        omega
      have hOverArg : (encPair (encPair enc encBits) encUnary
          ((a, pref), 2 ^ p₀.eval n)).length + 1 ≤ 16 * (B + 1) := by
        simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        omega
      have hOverBnd : overhead ((a, pref), 2 ^ p₀.eval n) ≤ co * 16 ^ do_ * (B + 1) ^ do_ := by
        calc overhead ((a, pref), 2 ^ p₀.eval n)
            ≤ co * ((encPair (encPair enc encBits) encUnary
                ((a, pref), 2 ^ p₀.eval n)).length + 1) ^ do_ := hco _
          _ ≤ co * (16 * (B + 1)) ^ do_ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hOverArg _)
          _ = co * 16 ^ do_ * (B + 1) ^ do_ := by rw [Nat.mul_pow, Nat.mul_assoc]
      have hSmaxBnd : Smax ((a, pref), 2 ^ p₀.eval n) ≤
          ca * 16 ^ da * (B + 1) ^ da + (B + Cn) := by
        refine listMax_le fun u hu ↦ ?_
        have hulen : u.length = 2 ^ p₀.eval n := Cslib.BitString.mem_enumList.mp hu
        have hSaArg : (encPair (encPair enc encBits) encBits ((a, pref), u)).length + 1 ≤
            16 * (B + 1) := by
          simp only [length_encPair, encBits_apply, hulen]
          omega
        have hSaBnd : Sa ((a, pref), u) ≤ ca * 16 ^ da * (B + 1) ^ da := by
          calc Sa ((a, pref), u)
              ≤ ca * ((encPair (encPair enc encBits) encBits ((a, pref), u)).length + 1) ^ da :=
                hca _
            _ ≤ ca * (16 * (B + 1)) ^ da := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSaArg _)
            _ = ca * 16 ^ da * (B + 1) ^ da := by rw [Nat.mul_pow, Nat.mul_assoc]
        have hSW'u : SW' (a, pref ++ u) ≤ B := by
          have hlen' : (pref ++ u).length =
              ((p₀ :: prefPs).map fun p ↦ 2 ^ p.eval n).sum := by
            simp only [List.length_append, hpref, hulen, List.map_cons, List.sum_cons]
            omega
          exact (hSW' a (pref ++ u) hlen').trans hD1Le
        dsimp only
        omega
      set E := max da do_ + 1
      have hPowDa : (B + 1) ^ da ≤ (B + 1) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hPowDo : (B + 1) ^ do_ ≤ (B + 1) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hBLeP : B ≤ (B + 1) ^ E :=
        (Nat.le_succ B).trans (Nat.le_self_pow (by omega) (B + 1))
      have h1LeP : 1 ≤ (B + 1) ^ E := Nat.one_le_pow E (B + 1) (by omega)
      have hTotal : ((encPair enc encBits (a, pref)).length +
            ((encPair enc encBits (a, pref)).length +
              (C2 * 2 ^ n + 2 ^ p₀.eval n))) +
          (overhead ((a, pref), 2 ^ p₀.eval n) + Smax ((a, pref), 2 ^ p₀.eval n)) + Cw ≤
          (20 + C2 + Cn + Cw + ca * 16 ^ da + co * 16 ^ do_) * (B + 1) ^ E := by
        have h1 : ca * 16 ^ da * (B + 1) ^ da ≤ ca * 16 ^ da * (B + 1) ^ E :=
          Nat.mul_le_mul_left _ hPowDa
        have h2 : co * 16 ^ do_ * (B + 1) ^ do_ ≤ co * 16 ^ do_ * (B + 1) ^ E :=
          Nat.mul_le_mul_left _ hPowDo
        have h3 : C2 * 2 ^ n ≤ C2 * (B + 1) ^ E :=
          Nat.mul_le_mul_left _ (h2nLe.trans hBLeP)
        have h4 : Cn ≤ Cn * (B + 1) ^ E := Nat.le_mul_of_pos_right _ h1LeP
        have h5 : Cw ≤ Cw * (B + 1) ^ E := Nat.le_mul_of_pos_right _ h1LeP
        nlinarith
      exact hTotal.trans (hd' n)
    · cases q
      · simp only [W, Wraw, test, Wq, Function.comp_apply, Bool.false_eq_true, ↓reduceIte,
          Bool.not_eq_true', List.any_eq_false, Cslib.BitString.mem_enumList,
          Bool.not_eq_false, List.map_cons, alternation_false_cons]
        refine forall₂_congr fun u hu ↦ ?_
        rw [hW'spec a (pref ++ u)]
        exact alternation_congr fun rest ↦ by rw [List.append_assoc]
      · simp only [W, Wraw, test, Wq, Function.comp_apply, ↓reduceIte,
          List.any_eq_true, Cslib.BitString.mem_enumList, List.map_cons, alternation_true_cons]
        refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
        rw [hW'spec a (pref ++ u)]
        exact alternation_congr fun rest ↦ by rw [List.append_assoc]

/-- Every level `Σ^{EXP}_k` of the exponential hierarchy is contained in `EXPSPACE`. -/
theorem SigmaEXP_subset_EXPSPACE {α : Type} {enc : α ↪ List Bool} (k : ℕ) :
    SigmaEXP k enc ⊆ EXPSPACE enc := by
  intro A ⟨ps, V, d, T, _, hVO, hTbnd, hV⟩
  obtain ⟨W, TW, SW, d', hWO, hSW, hWspec⟩ :=
    exists_expSpace_alternation ps true [] V T T d hVO (fun a w hw ↦ hTbnd a w (by simpa using hw))
  have hPair : ComputableInPolyTime (fun a : α ↦ (a, ([] : List Bool)))
      enc (encPair enc encBits) :=
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [])
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := hPair.exists_computableInO
  obtain ⟨cp, dp, hcp⟩ := hSp.exists_le
  have hcomp := hWO.comp hpO
  have hdec : A = { a | (W ∘ fun a ↦ (a, [])) a = true } := by
    ext a
    simp only [Set.mem_ofPred_eq, Function.comp_apply, hWspec a [], List.nil_append]
    exact hV a
  rw [hdec]
  refine DSPACE_two_pow_subset_EXPSPACE
    (h := fun n ↦ (cp + 1) * (n + 1) ^ dp + (n ^ d' + d') + 2) (by fun_prop) ?_
  refine setOf_mem_DSPACE_of_computableInO hcomp fun a ↦ ?_
  have h1 := hcp a
  have h2 := hSW a [] rfl
  set n := (enc a).length
  set M := (cp + 1) * (n + 1) ^ dp + (n ^ d' + d')
  have hle1 : cp * (n + 1) ^ dp ≤ 2 ^ M := by
    have : cp * (n + 1) ^ dp ≤ M := by
      have := Nat.mul_le_mul_right ((n + 1) ^ dp) (show cp ≤ cp + 1 by omega)
      omega
    exact this.trans (Nat.lt_two_pow_self.le)
  have hle2 : 2 ^ (n ^ d' + d') ≤ 2 ^ M :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  calc Sp a + SW (a, [])
      ≤ 2 ^ M + 2 ^ M := Nat.add_le_add (h1.trans hle1) (h2.trans hle2)
    _ = 2 ^ (M + 1) := by rw [← two_mul, pow_succ']
    _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Every level `Π^{EXP}_k` of the exponential hierarchy is contained in `EXPSPACE`. -/
theorem PiEXP_subset_EXPSPACE {α : Type} {enc : α ↪ List Bool} (k : ℕ) :
    PiEXP k enc ⊆ EXPSPACE enc := fun A hA ↦ by
  have hc : Aᶜ ∈ EXPSPACE enc := SigmaEXP_subset_EXPSPACE k (compl_mem_SigmaEXP_iff.mpr hA)
  simpa using compl_mem_EXPSPACE hc

/-- The entire exponential hierarchy `EXPH` is contained in `EXPSPACE`. -/
theorem EXPH_subset_EXPSPACE {α : Type} {enc : α ↪ List Bool} :
    EXPH enc ⊆ EXPSPACE enc := by
  rintro A hA
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hA
  exact SigmaEXP_subset_EXPSPACE k hk

/-! ### Block-Wise Prefix Slicing for Witness Padding -/

/-- Given target lengths `ns` and container block lengths `ms`, extract the first `ns[i]` bits from
each `ms[i]`-bit block of `w` and concatenate them. -/
@[expose]
def sliceBlocks : List ℕ → List ℕ → List Bool → List Bool
  | [], _, _ => []
  | _, [], _ => []
  | n :: ns, m :: ms, w => w.take n ++ sliceBlocks ns ms (w.drop m)

/-- Base case of `sliceBlocks` with empty target block lengths. -/
theorem sliceBlocks_nil_left (ms : List ℕ) (w : List Bool) : sliceBlocks [] ms w = [] := rfl

/-- Base case of `sliceBlocks` with empty source block lengths. -/
theorem sliceBlocks_nil_right (ns : List ℕ) (w : List Bool) : sliceBlocks ns [] w = [] := by
  cases ns <;> rfl

/-- Cons equation of `sliceBlocks`. -/
theorem sliceBlocks_cons_cons (n : ℕ) (ns : List ℕ) (m : ℕ) (ms : List ℕ) (w : List Bool) :
    sliceBlocks (n :: ns) (m :: ms) w = w.take n ++ sliceBlocks ns ms (w.drop m) := rfl

/-- Padding each alternating witness block from length `ns[i]` to `ms[i] ≥ ns[i]` preserves
alternating quantification via `sliceBlocks`. -/
theorem alternation_sliceBlocks (q : Bool) :
    ∀ {ns ms : List ℕ},
      ns.length = ms.length →
      (∀ i (h1 : i < ns.length) (h2 : i < ms.length), ns[i] ≤ ms[i]) →
      ∀ P : List Bool → Prop,
        Alternation q ms (fun w ↦ P (sliceBlocks ns ms w)) ↔ Alternation q ns P := by
  intro ns
  induction ns generalizing q with
  | nil =>
    intro ms hlen _ P
    obtain rfl := List.length_eq_zero_iff.mp hlen.symm
    simp [sliceBlocks]
  | cons n ns ih =>
    intro ms hlen hle P
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      have hlen' : ns.length = ms.length := by simpa using hlen
      have hnm : n ≤ m := hle 0 (by simp) (by simp)
      have hle' : ∀ i (h1 : i < ns.length) (h2 : i < ms.length), ns[i] ≤ ms[i] := fun i h1 h2 ↦
        hle (i + 1) (by simpa using h1) (by simpa using h2)
      have hstep : ∀ (u rest : List Bool), u.length = m →
          sliceBlocks (n :: ns) (m :: ms) (u ++ rest) = u.take n ++ sliceBlocks ns ms rest := by
        intro u rest hu
        simp only [sliceBlocks]
        rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
          List.drop_of_length_le (by omega), List.nil_append]
      cases q
      · simp only [alternation_false_cons]
        constructor
        · intro h u₀ hu₀
          have h1 := h (u₀ ++ List.replicate (m - n) false) (by simp [hu₀, hnm])
          have hcongr : Alternation true ms
              (fun rest ↦ P (sliceBlocks (n :: ns) (m :: ms)
                ((u₀ ++ List.replicate (m - n) false) ++ rest))) ↔
              Alternation true ms (fun rest ↦ P (u₀ ++ sliceBlocks ns ms rest)) :=
            alternation_congr fun rest ↦ by
              rw [hstep _ rest (by simp [hu₀, hnm]),
                List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega)]
          exact (ih true hlen' hle' (fun s ↦ P (u₀ ++ s))).mp (hcongr.mp h1)
        · intro h u hu
          have h1 := h (u.take n) (by simp [hu, hnm])
          have h2 := (ih true hlen' hle' (fun s ↦ P (u.take n ++ s))).mpr h1
          exact (alternation_congr fun rest ↦ by rw [hstep u rest hu]).mpr h2
      · simp only [alternation_true_cons]
        constructor
        · rintro ⟨u, hu, h⟩
          refine ⟨u.take n, by simp [hu, hnm], ?_⟩
          have hcongr := (alternation_congr fun rest ↦ by rw [hstep u rest hu]).mp h
          exact (ih false hlen' hle' (fun s ↦ P (u.take n ++ s))).mp hcongr
        · rintro ⟨u₀, hu₀, h⟩
          refine ⟨u₀ ++ List.replicate (m - n) false, by simp [hu₀, hnm], ?_⟩
          have h2 := (ih false hlen' hle' (fun s ↦ P (u₀ ++ s))).mpr h
          refine (alternation_congr fun rest ↦ ?_).mp h2
          rw [hstep _ rest (by simp [hu₀, hnm]),
            List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]

private theorem computableInPolyTime_sliceBlocks {γ : Type} {encG : γ ↪ List Bool}
    (ns ms : List (γ → ℕ))
    (hns : ∀ f ∈ ns, ComputableInPolyTime f encG encUnary)
    (hms : ∀ f ∈ ms, ComputableInPolyTime f encG encUnary)
    {w : γ → List Bool} (hw : ComputableInPolyTime w encG encBits) :
    ComputableInPolyTime
      (fun x ↦ sliceBlocks (ns.map (· x)) (ms.map (· x)) (w x)) encG encBits := by
  induction ns generalizing ms w with
  | nil =>
    simpa [sliceBlocks] using ComputableInPolyTime.const ([] : List Bool)
  | cons fn ns ih =>
    cases ms with
    | nil =>
      simpa [sliceBlocks] using ComputableInPolyTime.const ([] : List Bool)
    | cons fm ms =>
      have hTake := ComputableInPolyTime.bitsTakeWithInput hw (hns fn List.mem_cons_self)
      have hDrop := ComputableInPolyTime.bitsDropWithInput hw (hms fm List.mem_cons_self)
      have hTail := ih ms (fun f hf ↦ hns f (List.mem_cons_of_mem _ hf))
        (fun f hf ↦ hms f (List.mem_cons_of_mem _ hf)) hDrop
      exact (ComputableInPolyTime.bitsAppend hTake hTail).of_enc_eq fun x ↦ by
        simp [sliceBlocks]

/-! ### Corollaries `proofs:exphierarchy:lowerbound` and `proofs:exphierarchy:expspace` -/

private theorem mcHyper2Acyclic_mem_SigmaEXP_of_finModelSat {k : ℕ} {φ : Formula}
    (hfin : finModelSat φ ∈ SigmaP k encFinModelState) :
    MCHyper2Acyclic φ ∈ SigmaEXP k encKripke := by
  obtain ⟨ps, V, hpsLen, hVpoly, hVspec⟩ := hfin
  -- Polynomial bound on `|encFinModelState (extractAcyclicTracesBounded K B, [], [])|`.
  have hStatePoly : ComputableInPolyTime
      (fun p : KripkeStructure × ℕ ↦ (extractAcyclicTracesBounded p.1 p.2, [], []))
      (encPair encKripke encUnary) encFinModelState :=
    computableInPolyTime_extractAcyclicTracesBounded.prod
      ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const []))
  obtain ⟨cS, dS, hcS⟩ := hStatePoly.polyBounded_length.exists_le
  -- Bound `|encFinModelState (extractAcyclicTracesBounded K B, [], [])| ≤ 2 ^ (c1 * L + c0)`
  -- whenever `B = 2 ^ L` and `(encKripke K).length ≤ L`.
  let c1 : ℕ := dS + 1
  let c0 : ℕ := cS + 3 * dS + 2
  have hStateBnd : ∀ (K : KripkeStructure) (L : ℕ), (encKripke K).length ≤ L →
      (encFinModelState (extractAcyclicTracesBounded K (2 ^ L), [], [])).length ≤
        2 ^ (c1 * L + c0) := by
    intro K L hKL
    have hlen : (encPair encKripke encUnary (K, 2 ^ L)).length + 1 ≤ 8 * 2 ^ L := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      have hKL2 : (encKripke K).length ≤ 2 ^ L := hKL.trans (Nat.lt_two_pow_self.le)
      have := Nat.one_le_two_pow (n := L)
      omega
    have hcS2 : cS ≤ 2 ^ cS := Nat.lt_two_pow_self.le
    calc (encFinModelState (extractAcyclicTracesBounded K (2 ^ L), [], [])).length
        ≤ cS * ((encPair encKripke encUnary (K, 2 ^ L)).length + 1) ^ dS := hcS (K, 2 ^ L)
      _ ≤ 2 ^ cS * (8 * 2 ^ L) ^ dS := Nat.mul_le_mul hcS2 (Nat.pow_le_pow_left hlen dS)
      _ = 2 ^ cS * (2 ^ (3 * dS) * 2 ^ (dS * L)) := by
          rw [Nat.mul_pow, show (8 : ℕ) = 2 ^ 3 by rfl, ← Nat.pow_mul, ← Nat.pow_mul,
            Nat.mul_comm L dS]
      _ = 2 ^ (dS * L + (cS + 3 * dS)) := by rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
      _ ≤ 2 ^ (c1 * L + c0) := Nat.pow_le_pow_right (by norm_num) (by
          dsimp only [c1, c0]; nlinarith)
  -- For each `p ∈ ps`, choose a polynomial `liftPoly p` so `p.eval (2 ^ (c1 * n + c0)) ≤ 2 ^ q n`.
  let liftPoly (p : Polynomial ℕ) : Polynomial ℕ :=
    let e := p.natDegree
    let c := p.eval 1 + 1
    Polynomial.C (e * c1 + 1) * Polynomial.X + Polynomial.C (c + e * (c0 + 1) + 2)
  let qs : List (Polynomial ℕ) := ps.map liftPoly
  let nuPoly : Polynomial ℕ := qs.sum + Polynomial.X + 1
  have hLiftBnd : ∀ (p : Polynomial ℕ) (n M : ℕ), M ≤ 2 ^ (c1 * n + c0) →
      p.eval M ≤ 2 ^ (liftPoly p).eval n := by
    intro p n M hM
    have hp1 : p.eval M ≤ (p.eval 1 + 1) * (M + 1) ^ p.natDegree := by
      have h1 : p.eval M ≤ p.eval (M + 1) := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        exact Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ M) i)
      have h2 : p.eval (M + 1) ≤ (p.eval 1) * (M + 1) ^ p.natDegree := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [one_pow, mul_one]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos M) (by omega))
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hM1 : M + 1 ≤ 2 ^ (c1 * n + c0 + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := c1 * n + c0); omega
    have hc2 : p.eval 1 + 1 ≤ 2 ^ (p.eval 1 + 1) := Nat.lt_two_pow_self.le
    calc p.eval M
        ≤ (p.eval 1 + 1) * (M + 1) ^ p.natDegree := hp1
      _ ≤ 2 ^ (p.eval 1 + 1) * (2 ^ (c1 * n + c0 + 1)) ^ p.natDegree :=
          Nat.mul_le_mul hc2 (Nat.pow_le_pow_left hM1 _)
      _ = 2 ^ (p.eval 1 + 1 + p.natDegree * (c1 * n + c0 + 1)) := by
          rw [← Nat.pow_mul, Nat.mul_comm (c1 * n + c0 + 1), ← Nat.pow_add]
      _ ≤ 2 ^ (liftPoly p).eval n := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          simp only [liftPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          nlinarith
  have hqLeNu : ∀ q ∈ qs, ∀ n, q.eval n ≤ nuPoly.eval n := by
    intro q hq n
    have hsum : ∀ (ls : List (Polynomial ℕ)), q ∈ ls → q.eval n ≤ ls.sum.eval n := by
      intro ls hqls
      induction ls with
      | nil => simp at hqls
      | cons r rs ih =>
        simp only [List.sum_cons, Polynomial.eval_add]
        rcases List.mem_cons.mp hqls with rfl | hrs
        · exact Nat.le_add_right _ _
        · exact (ih hrs).trans (Nat.le_add_left _ _)
    have h1 := hsum qs hq
    simp only [nuPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  -- Define padded poly-time verifier `Ψ : ((KripkeStructure × List Bool) × ℕ) → Bool`.
  let capPow (r : Polynomial ℕ) (x : (KripkeStructure × List Bool) × ℕ) : ℕ :=
    Cslib.BitString.boundedBinaryValue x.2 (encNat (2 ^ r.eval (encKripke x.1.1).length)).reverse
  have hCapPow_eq : ∀ (r : Polynomial ℕ) (x : (KripkeStructure × List Bool) × ℕ),
      capPow r x = min x.2 (2 ^ r.eval (encKripke x.1.1).length) := by
    intro r x
    simp only [capPow, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  let stateOf (x : (KripkeStructure × List Bool) × ℕ) : FinModelState :=
    (extractAcyclicTracesBounded x.1.1 (capPow Polynomial.X x), [], [])
  let Ψ (x : (KripkeStructure × List Bool) × ℕ) : Bool :=
    let s := stateOf x
    let ns := ps.map fun p ↦ p.eval (encFinModelState s).length
    let ms := qs.map fun q ↦ capPow q x
    isAcyclicBool x.1.1 && V (s, sliceBlocks ns ms x.1.2)
  have hΨPoly : ComputableInPolyTime Ψ
      (encPair (encPair encKripke encBits) encUnary) encBool := by
    have hPair := ComputableInPolyTime.fst (encPair encKripke encBits) encUnary
    have hB := ComputableInPolyTime.snd (encPair encKripke encBits) encUnary
    have hK := (ComputableInPolyTime.fst encKripke encBits).comp hPair
    have hW := (ComputableInPolyTime.snd encKripke encBits).comp hPair
    have hKLen := (ComputableInPolyTime.encoding_length encKripke).comp hK
    have hCapPoly : ∀ r : Polynomial ℕ, ComputableInPolyTime (capPow r)
        (encPair (encPair encKripke encBits) encUnary) encUnary := fun r ↦ by
      have hExp := (ComputableInPolyTime.unary_eval r).comp hKLen
      have hBin := ComputableInPolyTime.binary_two_pow.comp hExp
      have hBits := (ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        hBin
      exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hB
        (ComputableInPolyTime.bitsReverse.comp hBits)
    have hState : ComputableInPolyTime stateOf
        (encPair (encPair encKripke encBits) encUnary) encFinModelState :=
      (hStatePoly.comp (hK.prod (hCapPoly Polynomial.X))).of_enc_eq fun _ ↦ rfl
    have hSLen := (ComputableInPolyTime.encoding_length encFinModelState).comp hState
    have hSlice := computableInPolyTime_sliceBlocks
      (ps.map fun p x ↦ p.eval (encFinModelState (stateOf x)).length)
      (qs.map fun q x ↦ capPow q x)
      (fun f hf ↦ by
        rcases List.mem_map.mp hf with ⟨p, _, rfl⟩
        exact (ComputableInPolyTime.unary_eval p).comp hSLen)
      (fun f hf ↦ by
        rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
        exact hCapPoly q)
      hW
    have hSliceEq : ComputableInPolyTime
        (fun x ↦ sliceBlocks (ps.map fun p ↦ p.eval (encFinModelState (stateOf x)).length)
          (qs.map fun q ↦ capPow q x) x.1.2)
        (encPair (encPair encKripke encBits) encUnary) encBits :=
      hSlice.of_enc_eq fun x ↦ by simp [List.map_map, Function.comp_def]
    have hEvalV := hVpoly.comp (hState.prod hSliceEq)
    have hAcyc := computableInPolyTime_isAcyclicBool.comp hK
    exact (ComputableInPolyTime.bool_and' hAcyc hEvalV).of_enc_eq fun _ ↦ rfl
  have hNuPoly : ComputableInPolyTime
      (fun p : KripkeStructure × List Bool ↦ nuPoly.eval (encKripke p.1).length)
      (encPair encKripke encBits) encUnary :=
    (ComputableInPolyTime.unary_eval nuPoly).comp
      ((ComputableInPolyTime.encoding_length encKripke).comp
        (ComputableInPolyTime.fst encKripke encBits))
  obtain ⟨C, D, hVexpO⟩ := hΨPoly.exists_computableInO_pad hNuPoly
  -- Bound the time/space of `V_exp` on valid-length witnesses.
  obtain ⟨dSum, hdSum⟩ := sum_two_pow_poly_le qs
  obtain ⟨dNu, hdNu⟩ := sum_two_pow_poly_le [nuPoly]
  let dBase := max (max dSum dNu) 2 + 1
  obtain ⟨dFinal, hdFinal⟩ := mul_pow_le_two_pow_poly (C * 8 ^ D) (2 * D) dBase
  refine ⟨qs, fun p ↦ Ψ (p, 2 ^ nuPoly.eval (encKripke p.1).length), dFinal,
    fun p ↦ C * 2 ^ (D * nuPoly.eval (encKripke p.1).length) *
      ((encPair encKripke encBits p).length + 1) ^ D,
    by simp [qs, hpsLen], hVexpO, ?_, ?_⟩
  · intro K w hw
    set n := (encKripke K).length
    have hSumLe : w.length ≤ 2 ^ (n ^ dBase + dBase) := by
      rw [hw]
      exact (hdSum n).trans (Nat.pow_le_pow_right (by norm_num)
        (pow_add_le_pow_add_succ n (by omega)))
    have hNuLe : 2 ^ nuPoly.eval n ≤ 2 ^ (n ^ dBase + dBase) := by
      have h := hdNu n
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
      exact h.trans (Nat.pow_le_pow_right (by norm_num)
        (pow_add_le_pow_add_succ n (by omega)))
    have hnLe : n ≤ 2 ^ (n ^ dBase + dBase) :=
      (Nat.lt_two_pow_self (n := n)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (le_pow_add_succ n (by omega)))
    set B := 2 ^ (n ^ dBase + dBase)
    have hPairLen : (encPair encKripke encBits (K, w)).length + 1 ≤ 8 * (B + 1) := by
      simp only [length_encPair, encBits_apply]
      omega
    have hPow1 : 2 ^ (D * nuPoly.eval n) ≤ (B + 1) ^ D := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left (hNuLe.trans (Nat.le_succ B)) D
    have hPow2 : ((encPair encKripke encBits (K, w)).length + 1) ^ D ≤ 8 ^ D * (B + 1) ^ D := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hPairLen D
    calc C * 2 ^ (D * nuPoly.eval n) * ((encPair encKripke encBits (K, w)).length + 1) ^ D
        ≤ C * (B + 1) ^ D * (8 ^ D * (B + 1) ^ D) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C hPow1) hPow2
      _ = C * 8 ^ D * (B + 1) ^ (2 * D) := by
          rw [show 2 * D = D + D by omega, Nat.pow_add]; ring
      _ ≤ 2 ^ (n ^ dFinal + dFinal) := hdFinal n
  · intro K
    set n := (encKripke K).length
    have hNuGeN : n ≤ nuPoly.eval n := by
      simp only [nuPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    have hCapX : capPow Polynomial.X ((K, []), 2 ^ nuPoly.eval n) = 2 ^ n := by
      rw [hCapPow_eq, Polynomial.eval_X]
      exact Nat.min_eq_right (Nat.pow_le_pow_right (by norm_num) hNuGeN)
    have hCapX_w : ∀ w, capPow Polynomial.X ((K, w), 2 ^ nuPoly.eval n) = 2 ^ n := fun w ↦ by
      rw [hCapPow_eq, Polynomial.eval_X]
      exact Nat.min_eq_right (Nat.pow_le_pow_right (by norm_num) hNuGeN)
    have hCapQ_w : ∀ q ∈ qs, ∀ w, capPow q ((K, w), 2 ^ nuPoly.eval n) = 2 ^ q.eval n :=
      fun q hq w ↦ by
        rw [hCapPow_eq]
        exact Nat.min_eq_right (Nat.pow_le_pow_right (by norm_num) (hqLeNu q hq n))
    let sK : FinModelState := (extractAcyclicTracesBounded K (2 ^ n), [], [])
    have hsK : ∀ w, stateOf ((K, w), 2 ^ nuPoly.eval n) = sK := fun w ↦ by
      simp [stateOf, sK, hCapX_w w]
    have hms_eq : ∀ w, qs.map (fun q ↦ capPow q ((K, w), 2 ^ nuPoly.eval n)) =
        qs.map (fun q ↦ 2 ^ q.eval n) := fun w ↦
      List.map_congr_left fun q hq ↦ hCapQ_w q hq w
    by_cases hA : K.IsAcyclic
    · have hAbool : isAcyclicBool K = true := (isAcyclicBool_eq_true_iff K).mpr hA
      have hTrEq : extractAcyclicTracesBounded K (2 ^ n) = extractAcyclicTraces K :=
        extractAcyclicTracesBounded_eq_of_acyclic hA
          (Nat.pow_le_pow_right (by norm_num) (numStates_le_length_encKripke K))
      have hcongr : Alternation true (qs.map fun q ↦ 2 ^ q.eval n)
            (fun w ↦ Ψ ((K, w), 2 ^ nuPoly.eval n) = true) ↔
          Alternation true (qs.map fun q ↦ 2 ^ q.eval n)
            (fun w ↦ V (sK, sliceBlocks (ps.map fun p ↦ p.eval (encFinModelState sK).length)
              (qs.map fun q ↦ 2 ^ q.eval n) w) = true) :=
        alternation_congr fun w ↦ by
          simp only [Ψ, hsK w, hms_eq w, hAbool, Bool.true_and]
      rw [hcongr]
      have hSliceIff := alternation_sliceBlocks true
        (ns := ps.map fun p ↦ p.eval (encFinModelState sK).length)
        (ms := qs.map fun q ↦ 2 ^ q.eval n)
        (by simp [qs])
        (fun i h1 h2 ↦ by
          simp only [List.getElem_map, qs]
          exact hLiftBnd (ps[i]'(by simpa using h1)) n (encFinModelState sK).length
            (hStateBnd K n le_rfl))
        (fun w ↦ V (sK, w) = true)
      rw [hSliceIff, ← hVspec sK]
      simp only [mem_mcHyper2Acyclic_iff, mem_finModelSat_iff, sK, hTrEq, Formula.models_iff, hA,
        true_and]
      have htr : finTraceSet (extractAcyclicTraces K) = K.traces :=
        (acyclic_traces_eq_extract hA).symm
      have henv : envOfFin (finTracesEnv (extractAcyclicTraces K) []) = Formula.emptyTraceEnv := by
        funext π t
        simp [finTracesEnv_nil, envOfFin_nil_apply, Formula.emptyTraceEnv_apply]
      have hset0 : setEnvOfFin (extractAcyclicTraces K) [] =
          Formula.initSetEnv (finTraceSet (extractAcyclicTraces K)) :=
        setEnvOfFin_nil (extractAcyclicTraces K)
      rw [htr, hset0, htr, henv]
    · have hAbool : isAcyclicBool K = false := by
        cases h : isAcyclicBool K
        · rfl
        · exact absurd ((isAcyclicBool_eq_true_iff K).mp h) hA
      have hfalse : ∀ w, Ψ ((K, w), 2 ^ nuPoly.eval n) ≠ true := fun w ↦ by
        simp [Ψ, hAbool]
      have hnotAlt : ¬ Alternation true (qs.map fun q ↦ 2 ^ q.eval n)
          (fun w ↦ Ψ ((K, w), 2 ^ nuPoly.eval n) = true) := by
        intro h
        have hfalse' : Alternation true (qs.map fun q ↦ 2 ^ q.eval n) (fun _ ↦ False) :=
          h.mono fun w hw ↦ hfalse w hw
        exact (alternation_const (q := true) (ns := qs.map fun q ↦ 2 ^ q.eval n)
          (p := False)).mp hfalse'
      simp only [mem_mcHyper2Acyclic_iff, hA, false_and, false_iff]
      exact hnotAlt

/-- **Corollary `proofs:exphierarchy:lowerbound` (`Σ_k` case, `main.tex:793-799`)**:
`MC[Σ_k-Hyper²LTL, acyclic]` is in `Σ^{EXP}_{k+1}`. -/
theorem mcHyper2Acyclic_sigmaK_mem_SigmaEXP (k : ℕ) (φ : Formula) (hφ : φ.IsSigmaK k) :
    MCHyper2Acyclic φ ∈ SigmaEXP (k + 1) encKripke :=
  mcHyper2Acyclic_mem_SigmaEXP_of_finModelSat (finModelSat_sigmaK_mem_SigmaP k φ hφ)

/-- **Corollary `proofs:exphierarchy:lowerbound` (`Π_k` case, `main.tex:793-799`)**:
`MC[Π_k-Hyper²LTL, acyclic]` is in `Π^{EXP}_{k+1}`. -/
theorem mcHyper2Acyclic_piK_mem_PiEXP (k : ℕ) (φ : Formula) (hφ : φ.IsPiK k) :
    MCHyper2Acyclic φ ∈ PiEXP (k + 1) encKripke := by
  have hdual : MCHyper2Acyclic φ.dual ∈ SigmaEXP (k + 1) encKripke :=
    mcHyper2Acyclic_sigmaK_mem_SigmaEXP k φ.dual ((Formula.isSigmaK_dual_iff k φ).mpr hφ)
  obtain ⟨ps, V, d, T, hlen, hVO, hTbnd, hV⟩ := hdual
  -- `K ∈ MCHyper2Acyclic φ ↔ K.IsAcyclic ∧ K ∉ MCHyper2Acyclic φ.dual`,
  -- which equals `Alternation false (qs) (fun w ↦ isAcyclicBool K && !V (K, w) = true)`.
  have hAcycO : ComputableInPolyTime (fun p : KripkeStructure × List Bool ↦ isAcyclicBool p.1)
      (encPair encKripke encBits) encBool :=
    computableInPolyTime_isAcyclicBool.comp (ComputableInPolyTime.fst encKripke encBits)
  obtain ⟨Ta, Sa, hTa, hSa, haO⟩ := hAcycO.exists_computableInO
  obtain ⟨ca, da, hca⟩ := (hTa.add hSa).exists_le
  obtain ⟨Cn, hNotV⟩ := computableInO_bool_not hVO
  have hPairO := haO.prod hNotV
  obtain ⟨Tand, Sand, hTand, hSand, handO⟩ :=
    ComputableInPolyTime.bool_and.exists_computableInO
  have hCombO := handO.comp hPairO
  let Cband := Tand (true, true) + Tand (true, false) + Tand (false, true) + Tand (false, false) +
    Sand (true, true) + Sand (true, false) + Sand (false, true) + Sand (false, false)
  let V' : KripkeStructure × List Bool → Bool := fun p ↦ isAcyclicBool p.1 && !V p
  have hV'O : ComputableInO V' (encPair encKripke encBits) encBool
      (fun p ↦ (Ta p + (T p + Cn)) + Cband)
      (fun p ↦ (Sa p + (T p + Cn)) + Cband) := by
    refine hCombO.mono_le (fun p ↦ ?_) (fun p ↦ ?_)
    · cases isAcyclicBool p.1 <;> cases V p <;>
        simp only [Bool.not_true, Bool.not_false, Cband] <;> omega
    · cases isAcyclicBool p.1 <;> cases V p <;>
        simp only [Bool.not_true, Bool.not_false, Cband] <;> omega
  obtain ⟨dSum, hdSum⟩ := sum_two_pow_poly_le ps
  let dBase := max (max d dSum) 2 + 1
  obtain ⟨dFinal, hdFinal⟩ := mul_pow_le_two_pow_poly
    (ca * 8 ^ da + Cn + Cband + 4) (da + 1) dBase
  refine ⟨ps, V', dFinal, fun p ↦ (Ta p + Sa p + (T p + Cn)) + Cband, hlen,
    hV'O.mono_le (fun _ ↦ by omega) (fun _ ↦ by omega), ?_, ?_⟩
  · intro K w hw
    set n := (encKripke K).length
    have hSumLe : w.length ≤ 2 ^ (n ^ dBase + dBase) := by
      rw [hw]
      exact (hdSum n).trans (Nat.pow_le_pow_right (by norm_num)
        (pow_add_le_pow_add_succ n (by omega)))
    have hnLe : n ≤ 2 ^ (n ^ dBase + dBase) :=
      (Nat.lt_two_pow_self (n := n)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (le_pow_add_succ n (by omega)))
    have hTd : T (K, w) ≤ 2 ^ (n ^ dBase + dBase) :=
      (hTbnd K w hw).trans (Nat.pow_le_pow_right (by norm_num)
        (pow_add_le_pow_add_succ n (by omega)))
    set B := 2 ^ (n ^ dBase + dBase)
    have hPairLen : (encPair encKripke encBits (K, w)).length + 1 ≤ 8 * (B + 1) := by
      simp only [length_encPair, encBits_apply]
      omega
    have hTaSa : Ta (K, w) + Sa (K, w) ≤ ca * 8 ^ da * (B + 1) ^ da := by
      calc Ta (K, w) + Sa (K, w)
          ≤ ca * ((encPair encKripke encBits (K, w)).length + 1) ^ da := hca (K, w)
        _ ≤ ca * (8 * (B + 1)) ^ da := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPairLen da)
        _ = ca * 8 ^ da * (B + 1) ^ da := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hPowDa : (B + 1) ^ da ≤ (B + 1) ^ (da + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ da)
    have hBLe : B ≤ (B + 1) ^ (da + 1) :=
      (Nat.le_succ B).trans (Nat.le_self_pow (by omega) (B + 1))
    have h1Le : 1 ≤ (B + 1) ^ (da + 1) := Nat.one_le_pow _ _ (by omega)
    have hTot : (Ta (K, w) + Sa (K, w) + (T (K, w) + Cn)) + Cband ≤
        (ca * 8 ^ da + Cn + Cband + 4) * (B + 1) ^ (da + 1) := by
      have h1 : ca * 8 ^ da * (B + 1) ^ da ≤ ca * 8 ^ da * (B + 1) ^ (da + 1) :=
        Nat.mul_le_mul_left _ hPowDa
      have h2 : Cn ≤ Cn * (B + 1) ^ (da + 1) := Nat.le_mul_of_pos_right _ h1Le
      have h3 : Cband ≤ Cband * (B + 1) ^ (da + 1) := Nat.le_mul_of_pos_right _ h1Le
      nlinarith
    exact hTot.trans (hdFinal n)
  · intro K
    by_cases hA : K.IsAcyclic
    · have hAbool : isAcyclicBool K = true := (isAcyclicBool_eq_true_iff K).mpr hA
      have hDualIff := mcHyper2Acyclic_dual_iff φ hA
      rw [show (K ∈ MCHyper2Acyclic φ) ↔ (K ∉ MCHyper2Acyclic φ.dual) from
        ⟨fun h h' ↦ hDualIff.mp h' h, fun h ↦ by
          by_contra h'
          exact h (hDualIff.mpr h')⟩]
      rw [hV K, not_alternation]
      exact alternation_congr fun w ↦ by simp [V', hAbool]
    · have hAbool : isAcyclicBool K = false := by
        cases h : isAcyclicBool K
        · rfl
        · exact absurd ((isAcyclicBool_eq_true_iff K).mp h) hA
      have hfalse : ∀ w, V' (K, w) ≠ true := fun w ↦ by simp [V', hAbool]
      have hnotAlt : ¬ Alternation false (ps.map fun p ↦ 2 ^ p.eval (encKripke K).length)
          (fun w ↦ V' (K, w) = true) := by
        intro h
        exact (alternation_const (q := false)
          (ns := ps.map fun p ↦ 2 ^ p.eval (encKripke K).length) (p := False)).mp
          (h.mono fun w hw ↦ hfalse w hw)
      simp only [mem_mcHyper2Acyclic_iff, hA, false_and, false_iff]
      exact hnotAlt

/-- Every Hyper²LTL formula's acyclic model checking problem lies in `EXPH`. -/
theorem mcHyper2Acyclic_mem_EXPH (φ : Formula) :
    MCHyper2Acyclic φ ∈ EXPH encKripke :=
  Set.mem_iUnion.mpr ⟨φ.soAlternations + 2,
    mcHyper2Acyclic_mem_SigmaEXP_of_finModelSat (finModelSat_mem_SigmaP φ)⟩

/-- **Corollary `proofs:exphierarchy:expspace` (`main.tex:801-803`)**: for every Hyper²LTL formula
`φ`, `MCHyper2Acyclic φ ∈ EXPSPACE` (data complexity). -/
theorem mcHyper2Acyclic_mem_EXPSPACE (φ : Formula) :
    MCHyper2Acyclic φ ∈ EXPSPACE encKripke :=
  EXPH_subset_EXPSPACE (mcHyper2Acyclic_mem_EXPH φ)

end Papers.arxiv_2601_12361
