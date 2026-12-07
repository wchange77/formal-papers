module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayder Tirmazi, Sam Markelon, Allison
   Bishop, Michael Mitzenmacher, "Context Compaction Theory", arXiv:2608.01326,
   https://arxiv.org/abs/2608.01326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.InformationTheory.Coding.UniquelyDecodable
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Context Compaction Games and Algorithm Classes (`arXiv:2608.01326`, Section 3)

This module formalizes the core game-theoretic definitions of Tirmazi, Markelon, Bishop, and
Mitzenmacher, *"Context Compaction Theory"* (`arXiv:2608.01326`, Section 3):

- **Definition 1 (`def:game`)**: `ContextSelectionGame`, `SelectionStrategy`, and
  `RandSelectionStrategy` (selecting a subset `S ⊆ X` within additive size budget `B`).
- **Definition 2 (`def:regimes`)**: `QueryRegime` (stochastic query regime under a joint
  distribution `μ` vs. oblivious adversary worst-case regime), together with regime dominance
  (`minGenBudgetStochastic_le_oblivious`, `minSelectBudgetStochastic_le_oblivious`).
- **Definition 3 (`def:gen-game`)**: `ContextGenerationGame`, `BoundedWord`, `GenAlgorithm`,
  `RandGenAlgorithm`, and minimum generation budgets `minGenBudgetStochastic`,
  `minGenBudgetOblivious`, and `minGenBudget`.
- **Selection subclass `SELECT ⊆ GEN` (Section 3.1–3.2)**: `SelectAlgorithm`,
  `RandSelectAlgorithm`, `ItemEncoding` (lossless uniquely decodable / prefix-free per-item
  binary coding), and the exact budget-preserving embedding `SelectAlgorithm.toGenAlgorithm`
  proving `minGenBudget ≤ minSelectBudget` in both query regimes.
-/

public section

namespace Papers.arxiv_2608_01326

open scoped BigOperators ENNReal

universe u v w r

/-! ### Bounded-length messages `α^{\le B}` -/

/-- A message over alphabet `α` of length at most `B`, modeling `Σ^{\le B}` in Definitions 3
and 4 (`def:gen-game`, `def:induced-comm`). -/
@[ext]
structure BoundedWord (α : Type u) (B : ℕ) where
  /-- The underlying list of symbols. -/
  toList : List α
  /-- The length constraint `toList.length ≤ B`. -/
  length_le : toList.length ≤ B

namespace BoundedWord

variable {α : Type u} {B B₁ B₂ : ℕ}

instance [DecidableEq α] : DecidableEq (BoundedWord α B) :=
  fun w₁ w₂ => decidable_of_iff (w₁.toList = w₂.toList) BoundedWord.ext_iff.symm

/-- The empty message `[]` of length `0 ≤ B`. -/
def nil : BoundedWord α B :=
  ⟨[], Nat.zero_le B⟩

@[simp] theorem toList_nil : (nil (α := α) (B := B)).toList = [] := by rfl

instance : Inhabited (BoundedWord α B) := ⟨nil⟩

/-- Construct a `BoundedWord` from a fixed-length vector `Fin n → α` with `n ≤ B`. -/
def ofFn {n : ℕ} (v : Fin n → α) (hn : n ≤ B) : BoundedWord α B :=
  ⟨List.ofFn v, by simpa only [List.length_ofFn] using hn⟩

@[simp] theorem toList_ofFn {n : ℕ} (v : Fin n → α) (hn : n ≤ B) :
    (ofFn v hn).toList = List.ofFn v := by rfl

/-- Embed a word of length at most `B₁` into words of length at most `B₂` when `B₁ ≤ B₂`. -/
def weaken (h : B₁ ≤ B₂) (w : BoundedWord α B₁) : BoundedWord α B₂ :=
  ⟨w.toList, w.length_le.trans h⟩

@[simp] theorem toList_weaken (h : B₁ ≤ B₂) (w : BoundedWord α B₁) :
    (w.weaken h).toList = w.toList := by rfl

/-- Equivalence between `BoundedWord α B` and the sigma type of length `k ≤ B` together with
a `k`-tuple of symbols from `α`. -/
def equivSigma (α : Type u) (B : ℕ) :
    BoundedWord α B ≃ Σ k : Fin (B + 1), (Fin k.1 → α) where
  toFun w := ⟨⟨w.toList.length, Nat.lt_succ_of_le w.length_le⟩, fun i => w.toList.get i⟩
  invFun p := ⟨List.ofFn p.2, by simpa only [List.length_ofFn] using Nat.le_of_lt_succ p.1.2⟩
  left_inv w := by
    ext1
    exact List.ofFn_get w.toList
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, v⟩
    dsimp only
    have hlen : (List.ofFn v).length = k := List.length_ofFn
    refine Sigma.ext (Fin.ext hlen) ?_
    refine Function.hfunext (congrArg Fin hlen) fun i j hij => ?_
    have hval : (i : ℕ) = (j : ℕ) := (Fin.heq_ext_iff hlen).mp hij
    simp only [List.get_eq_getElem, List.getElem_ofFn, heq_eq_eq]
    congr 1
    exact Fin.ext hval

instance [Fintype α] : Fintype (BoundedWord α B) :=
  Fintype.ofEquiv (Σ k : Fin (B + 1), (Fin k.1 → α)) (equivSigma α B).symm

/-- Exact cardinality of `BoundedWord α B` for a finite alphabet `α`. -/
theorem card_eq_sum [Fintype α] (B : ℕ) :
    Fintype.card (BoundedWord α B) = ∑ k : Fin (B + 1), (Fintype.card α) ^ k.1 := by
  rw [Fintype.card_congr (equivSigma α B), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin]

/-- Exact cardinality of binary words of length at most `B`: `|{0, 1}^{≤ B}| = 2^(B + 1) - 1`. -/
theorem card_bool (B : ℕ) : Fintype.card (BoundedWord Bool B) = 2 ^ (B + 1) - 1 := by
  rw [card_eq_sum]
  simp only [Fintype.card_bool]
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpow : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
    have hpow2 : 2 ^ (B + 2) = 2 ^ (B + 1) + 2 ^ (B + 1) := by
      rw [pow_succ, mul_two]
    omega

/-- Binary words of length at most `B` have strictly fewer than `2 ^ (B + 1)` elements. -/
theorem card_bool_lt (B : ℕ) : Fintype.card (BoundedWord Bool B) < 2 ^ (B + 1) := by
  rw [card_bool]
  have hpow : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
  omega

end BoundedWord

/-! ### Query regimes (Definition 2, `def:regimes`) -/

/-- The two query regimes of Definition 2 (`def:regimes`). In the stochastic regime, the item
universe and query are drawn jointly from a known distribution `μ`. In the oblivious adversary
regime, the adversary chooses a worst-case pair `(X, q)` without observing the compacted context. -/
inductive QueryRegime (Ctx : Type u) (Query : Type v) where
  /-- Stochastic query regime with joint input distribution `μ`. -/
  | stochastic (μ : PMF (Ctx × Query))
  /-- Oblivious adversary query regime (worst-case over inputs). -/
  | oblivious

/-! ### Context Selection Game (Definition 1, `def:game`) -/

/-- An instance of the Context Selection Game (Definition 1, `def:game`): an item domain `Item`
with positive item sizes `size x > 0`, positive budget `budget > 0`, and `[0, 1]`-valued score
`val X q S` for an adversarially fixed item universe `X`, query `q`, and retained subset `S`. -/
@[ext]
structure ContextSelectionGame (Item : Type u) (Query : Type v) where
  /-- Positive size `s(x) > 0` of each item. -/
  size : Item → ℝ
  /-- Every item has strictly positive size. -/
  size_pos : ∀ x, 0 < size x
  /-- Positive retention budget `B > 0`. -/
  budget : ℝ
  /-- The budget is strictly positive. -/
  budget_pos : 0 < budget
  /-- Value function `v_q(S) ∈ [0, 1]` for item universe `X`, query `q`, and retained subset `S`.
  -/
  val : Finset Item → Query → Finset Item → ℝ
  /-- Nonnegativity of `val`. -/
  val_nonneg : ∀ X q S, 0 ≤ val X q S
  /-- Upper bound `val ≤ 1`. -/
  val_le_one : ∀ X q S, val X q S ≤ 1

namespace ContextSelectionGame

variable {Item : Type u} {Query : Type v}

/-- The error incurred by retaining subset `S` on context `X` and query `q`:
`err(S, q) = 1 - v_q(S)` (Definition 1, `def:game`). -/
def err (G : ContextSelectionGame Item Query) (X : Finset Item) (q : Query)
    (S : Finset Item) : ℝ :=
  1 - G.val X q S

theorem err_eq (G : ContextSelectionGame Item Query) (X : Finset Item) (q : Query)
    (S : Finset Item) : G.err X q S = 1 - G.val X q S := by rfl

theorem err_nonneg (G : ContextSelectionGame Item Query) (X : Finset Item) (q : Query)
    (S : Finset Item) : 0 ≤ G.err X q S := by
  unfold err
  linarith [G.val_le_one X q S]

theorem err_le_one (G : ContextSelectionGame Item Query) (X : Finset Item) (q : Query)
    (S : Finset Item) : G.err X q S ≤ 1 := by
  unfold err
  linarith [G.val_nonneg X q S]

/-- A deterministic strategy for the selector in a Context Selection Game (Definition 1): given
an item universe `X`, retain a subset `select X ⊆ X` whose additive size is at most `G.budget`. -/
@[ext]
structure SelectionStrategy (G : ContextSelectionGame Item Query) where
  /-- Subset retained by the selector. -/
  select : Finset Item → Finset Item
  /-- Only items present in `X` may be retained. -/
  subset : ∀ X, select X ⊆ X
  /-- Additive size budget constraint `∑ x ∈ select X, s(x) ≤ B`. -/
  size_le : ∀ X, ∑ x ∈ select X, G.size x ≤ G.budget

/-- A randomized selector strategy for a Context Selection Game: a distribution over deterministic
selector strategies. -/
abbrev RandSelectionStrategy (G : ContextSelectionGame Item Query) : Type u :=
  PMF (SelectionStrategy G)

/-- Expected error of a randomized selector strategy on input `(X, q)`. -/
noncomputable def expectedErrorAt (G : ContextSelectionGame Item Query)
    (strat : RandSelectionStrategy G) (X : Finset Item) (q : Query) : ℝ :=
  ∑' s : SelectionStrategy G, (strat s).toReal * G.err X q (s.select X)

/-- Expected error of a randomized selector strategy in the stochastic query regime under `μ`. -/
noncomputable def expectedErrorStochastic (G : ContextSelectionGame Item Query)
    (μ : PMF (Finset Item × Query)) (strat : RandSelectionStrategy G) : ℝ :=
  ∑' p : Finset Item × Query, (μ p).toReal * G.expectedErrorAt strat p.1 p.2

end ContextSelectionGame

/-! ### Helper lemmas for expectations of `[0, 1]`-bounded scores over `PMF` -/

/-- Pushforward of a discrete probability distribution `p : PMF α` along `e : α → β`, defined
directly via `PMF.bind` and `PMF.pure`. -/
noncomputable def pmfPush {α : Type u} {β : Type v} (p : PMF α) (e : α → β) : PMF β :=
  p.bind (fun a => PMF.pure (e a))

private theorem pmf_summable_toReal {α : Type*} (p : PMF α) : Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private theorem pmf_tsum_toReal {α : Type*} (p : PMF α) : (∑' a, (p a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private theorem pmf_summable_mul_of_bdd {α : Type*} (p : PMF α) {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    Summable fun a => (p a).toReal * f a :=
  (pmf_summable_toReal p).of_nonneg_of_le
    (fun a => mul_nonneg ENNReal.toReal_nonneg (hf0 a))
    (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 a))

/-- Nonnegativity of the `PMF` expectation of a nonnegative score. -/
theorem pmf_tsum_mul_nonneg {α : Type*} (p : PMF α) {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) :
    0 ≤ ∑' a, (p a).toReal * f a :=
  tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (hf0 a)

/-- A pointwise upper bound `f a ≤ c` on a `[0, 1]`-bounded score transfers to its `PMF`
expectation. -/
theorem pmf_tsum_mul_le_of_le {α : Type*} (p : PMF α) {f : α → ℝ} {c : ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) (hfc : ∀ a, f a ≤ c) :
    (∑' a, (p a).toReal * f a) ≤ c := by
  have h1 : Summable fun a => (p a).toReal * f a := pmf_summable_mul_of_bdd p hf0 hf1
  have h2 : Summable fun a => (p a).toReal * c := (pmf_summable_toReal p).mul_right c
  calc ∑' a, (p a).toReal * f a
      ≤ ∑' a, (p a).toReal * c :=
        h1.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hfc a) ENNReal.toReal_nonneg) h2
    _ = (∑' a, (p a).toReal) * c := tsum_mul_right
    _ = c := by rw [pmf_tsum_toReal, one_mul]

/-- The `PMF` expectation of a `[0, 1]`-bounded score is at most `1`. -/
theorem pmf_tsum_mul_le_one {α : Type*} (p : PMF α) {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    (∑' a, (p a).toReal * f a) ≤ 1 :=
  pmf_tsum_mul_le_of_le p hf0 hf1 hf1

/-- Expectation of `f` under a point-mass distribution `PMF.pure a` equals `f a`. -/
theorem pmf_tsum_mul_pure {α : Type*} (a : α) (f : α → ℝ) :
    (∑' x, (PMF.pure a x).toReal * f x) = f a := by
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [PMF.pure_apply, hx]

/-- Change of variables for expectations of `[0, 1]`-bounded scores under `pmfPush`. -/
theorem pmf_tsum_mul_push {α β : Type*} (p : PMF α) (e : α → β) {f : β → ℝ}
    (hf0 : ∀ b, 0 ≤ f b) :
    (∑' b, (pmfPush p e b).toReal * f b) = ∑' a, (p a).toReal * f (e a) := by
  have hL : (∑' b, (pmfPush p e b).toReal * f b) =
      (∑' b, pmfPush p e b * ENNReal.ofReal (f b)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun b =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ b) ENNReal.ofReal_ne_top]
    refine tsum_congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 b)]
  have hR : (∑' a, (p a).toReal * f (e a)) =
      (∑' a, p a * ENNReal.ofReal (f (e a))).toReal := by
    rw [ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ a) ENNReal.ofReal_ne_top]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 (e a))]
  rw [hL, hR]
  congr 1
  simp only [pmfPush, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  simp only [mul_assoc]
  rw [tsum_eq_single (e a)]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- Fubini/Tonelli exchange for double `PMF` expectations of `[0, 1]`-bounded scores. -/
theorem pmf_tsum_tsum_comm {α β : Type*} (p : PMF α) (q : PMF β) {f : α → β → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b) (hf1 : ∀ a b, f a b ≤ 1) :
    (∑' a, (p a).toReal * ∑' b, (q b).toReal * f a b) =
      ∑' b, (q b).toReal * ∑' a, (p a).toReal * f a b := by
  have hinnerL (a : α) : (∑' b, (q b).toReal * f a b) =
      (∑' b, q b * ENNReal.ofReal (f a b)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun b =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ b) ENNReal.ofReal_ne_top]
    refine tsum_congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 a b)]
  have hinnerL_ne_top (a : α) : (∑' b, q b * ENNReal.ofReal (f a b)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' b, q b * ENNReal.ofReal (f a b)
        ≤ ∑' b, q b * 1 :=
          tsum_le_tsum fun b => mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hf1 a b)) (q b)
      _ = 1 := by simp [q.tsum_coe]
  have hinnerR (b : β) : (∑' a, (p a).toReal * f a b) =
      (∑' a, p a * ENNReal.ofReal (f a b)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ a) ENNReal.ofReal_ne_top]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 a b)]
  have hinnerR_ne_top (b : β) : (∑' a, p a * ENNReal.ofReal (f a b)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' a, p a * ENNReal.ofReal (f a b)
        ≤ ∑' a, p a * 1 :=
          tsum_le_tsum fun a => mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hf1 a b)) (p a)
      _ = 1 := by simp [p.tsum_coe]
  have hL : (∑' a, (p a).toReal * ∑' b, (q b).toReal * f a b) =
      (∑' a, p a * ∑' b, q b * ENNReal.ofReal (f a b)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ a) (hinnerL_ne_top a)]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, hinnerL a]
  have hR : (∑' b, (q b).toReal * ∑' a, (p a).toReal * f a b) =
      (∑' b, q b * ∑' a, p a * ENNReal.ofReal (f a b)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun b =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (hinnerR_ne_top b)]
    refine tsum_congr fun b => ?_
    rw [ENNReal.toReal_mul, hinnerR b]
  rw [hL, hR]
  congr 1
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  ring

/-- Averaging lemma for `PMF`: if the expected value of a `[0, 1]`-bounded score `f` under `p`
is at most `ε`, then some `a ∈ p.support` achieves `f a ≤ ε`. -/
theorem pmf_exists_le_of_tsum_mul_le {α : Type*} (p : PMF α) {f : α → ℝ} {ε : ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) (hle : (∑' a, (p a).toReal * f a) ≤ ε) :
    ∃ a ∈ p.support, f a ≤ ε := by
  by_contra h
  push Not at h
  have hlt : ε < ∑' a, (p a).toReal * f a := by
    have hsum1 : Summable fun a => (p a).toReal * ε := (pmf_summable_toReal p).mul_right ε
    have hsum2 : Summable fun a => (p a).toReal * f a := pmf_summable_mul_of_bdd p hf0 hf1
    have hpt : ∀ a, (p a).toReal * ε ≤ (p a).toReal * f a := by
      intro a
      by_cases ha : a ∈ p.support
      · exact mul_le_mul_of_nonneg_left (h a ha).le ENNReal.toReal_nonneg
      · have hp0 : p a = 0 := (PMF.apply_eq_zero_iff p a).mpr ha
        simp [hp0]
    obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    have hpos : 0 < (p a₀).toReal :=
      ENNReal.toReal_pos (Function.mem_support.mp ha₀) (PMF.apply_ne_top p a₀)
    have hstrict : (p a₀).toReal * ε < (p a₀).toReal * f a₀ :=
      mul_lt_mul_of_pos_left (h a₀ ha₀) hpos
    have hlt' : (∑' a, (p a).toReal * ε) < ∑' a, (p a).toReal * f a :=
      hsum1.tsum_lt_tsum (i := a₀) hpt hstrict hsum2
    rwa [tsum_mul_right, pmf_tsum_toReal, one_mul] at hlt'
  linarith

/-- Equivalence of `PMF` types induced by an equivalence `e : α ≃ β` via `pmfPush`. -/
noncomputable def pmfEquivOfEquiv {α : Type u} {β : Type v} (e : α ≃ β) : PMF α ≃ PMF β where
  toFun p := pmfPush p e
  invFun q := pmfPush q e.symm
  left_inv p := by
    simp only [pmfPush, PMF.bind_bind, PMF.pure_bind, Equiv.symm_apply_apply, PMF.bind_pure]
  right_inv q := by
    simp only [pmfPush, PMF.bind_bind, PMF.pure_bind, Equiv.apply_symm_apply, PMF.bind_pure]

theorem pmfEquivOfEquiv_apply {α : Type u} {β : Type v} (e : α ≃ β) (p : PMF α) :
    pmfEquivOfEquiv e p = pmfPush p e := by rfl

/-- Zero-expectation support lemma: if a `[0, 1]`-bounded score `f` has `PMF` expectation at
most `0` under `p`, then `f a = 0` for every `a ∈ p.support`. -/
theorem pmf_eq_zero_of_tsum_mul_le_zero {α : Type*} (p : PMF α) {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) (hle : (∑' a, (p a).toReal * f a) ≤ 0)
    {a : α} (ha : a ∈ p.support) : f a = 0 := by
  have hsum := pmf_summable_mul_of_bdd p hf0 hf1
  have hterm : (p a).toReal * f a ≤ ∑' x, (p x).toReal * f x :=
    hsum.le_tsum a fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf0 x)
  have hpos : 0 < (p a).toReal :=
    ENNReal.toReal_pos (Function.mem_support.mp ha) (PMF.apply_ne_top p a)
  have hmul : (p a).toReal * f a ≤ 0 := hterm.trans hle
  have hle0 : f a ≤ 0 := by nlinarith
  exact le_antisymm hle0 (hf0 a)

/-! ### Context Generation Game (Definition 3, `def:gen-game`) -/

/-- A Context Generation Game (Definition 3, `def:gen-game`) over context space `Ctx`, query
space `Query`, and output space `Out`. The value function `val X q a ∈ [0, 1]` scores candidate
answer `a` on context `X` and query `q`. -/
@[ext]
structure ContextGenerationGame (Ctx : Type u) (Query : Type v) (Out : Type w) where
  /-- Value function `v_q(a) ∈ [0, 1]` for context `X`, query `q`, and output `a`. -/
  val : Ctx → Query → Out → ℝ
  /-- Nonnegativity of `val`. -/
  val_nonneg : ∀ X q a, 0 ≤ val X q a
  /-- Upper bound `val ≤ 1`. -/
  val_le_one : ∀ X q a, val X q a ≤ 1

/-- Every Context Selection Game (Definition 1) is a Context Generation Game with output space
`Finset Item` (Section 3.2). -/
def ContextSelectionGame.toGenerationGame {Item : Type u} {Query : Type v}
    (G : ContextSelectionGame Item Query) :
    ContextGenerationGame (Finset Item) Query (Finset Item) where
  val := G.val
  val_nonneg := G.val_nonneg
  val_le_one := G.val_le_one

/-- A deterministic `GEN` algorithm (condenser–interpreter pair) of budget `B` over alphabet `α`
for a Context Generation Game (Definition 3, `def:gen-game`). -/
@[ext]
structure GenAlgorithm (Ctx : Type u) (Query : Type v) (Out : Type w)
    (α : Type r) (B : ℕ) where
  /-- Condenser mapping the item universe to a message in `α^{\le B}`. -/
  cond : Ctx → BoundedWord α B
  /-- Interpreter mapping the compacted message and a query to an answer in `Out`. -/
  interp : BoundedWord α B → Query → Out

namespace GenAlgorithm

variable {Ctx : Type u} {Query : Type v} {Out : Type w} {α : Type r} {B : ℕ}

/-- The output `Int(Cond(X), q)` produced by a deterministic `GEN` algorithm on `(X, q)`. -/
def eval (alg : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) : Out :=
  alg.interp (alg.cond X) q

theorem eval_eq (alg : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    alg.eval X q = alg.interp (alg.cond X) q := by rfl

@[simp] theorem eval_mk (cond : Ctx → BoundedWord α B)
    (interp : BoundedWord α B → Query → Out) (X : Ctx) (q : Query) :
    (GenAlgorithm.mk cond interp).eval X q = interp (cond X) q := by rfl

/-- Embed a deterministic `GEN` algorithm of budget `B₁` into a larger budget `B₂ ≥ B₁` with
identical outputs on all inputs. -/
def weaken {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) (alg : GenAlgorithm Ctx Query Out α B₁) :
    GenAlgorithm Ctx Query Out α B₂ where
  cond X := (alg.cond X).weaken h
  interp m q :=
    if hm : m.toList.length ≤ B₁ then alg.interp ⟨m.toList, hm⟩ q
    else alg.interp BoundedWord.nil q

@[simp] theorem eval_weaken {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) (alg : GenAlgorithm Ctx Query Out α B₁)
    (X : Ctx) (q : Query) : (alg.weaken h).eval X q = alg.eval X q := by
  simp only [eval_eq, weaken, BoundedWord.toList_weaken, (alg.cond X).length_le, ↓reduceDIte]

end GenAlgorithm

/-- A randomized `GEN` algorithm of budget `B` over alphabet `α`: a distribution over
deterministic condenser–interpreter pairs (proof of Theorem 1, `thm:gen-equiv`). -/
abbrev RandGenAlgorithm (Ctx : Type u) (Query : Type v) (Out : Type w)
    (α : Type r) (B : ℕ) : Type (max u v w r) :=
  PMF (GenAlgorithm Ctx Query Out α B)

namespace ContextGenerationGame

variable {Ctx : Type u} {Query : Type v} {Out : Type w} {α : Type r} {B : ℕ}

/-- The error `1 - v_q(a)` of output `a` on context `X` and query `q`. -/
def err (G : ContextGenerationGame Ctx Query Out) (X : Ctx) (q : Query) (a : Out) : ℝ :=
  1 - G.val X q a

theorem err_eq (G : ContextGenerationGame Ctx Query Out) (X : Ctx) (q : Query) (a : Out) :
    G.err X q a = 1 - G.val X q a := by rfl

theorem err_nonneg (G : ContextGenerationGame Ctx Query Out) (X : Ctx) (q : Query) (a : Out) :
    0 ≤ G.err X q a := by
  unfold err
  linarith [G.val_le_one X q a]

theorem err_le_one (G : ContextGenerationGame Ctx Query Out) (X : Ctx) (q : Query) (a : Out) :
    G.err X q a ≤ 1 := by
  unfold err
  linarith [G.val_nonneg X q a]

/-- Deterministic error of a `GEN` algorithm `alg` on input `(X, q)`. -/
def detError (G : ContextGenerationGame Ctx Query Out)
    (alg : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) : ℝ :=
  G.err X q (alg.eval X q)

theorem detError_eq (G : ContextGenerationGame Ctx Query Out)
    (alg : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    G.detError alg X q = G.err X q (alg.eval X q) := by rfl

theorem detError_nonneg (G : ContextGenerationGame Ctx Query Out)
    (alg : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    0 ≤ G.detError alg X q :=
  G.err_nonneg X q (alg.eval X q)

theorem detError_le_one (G : ContextGenerationGame Ctx Query Out)
    (alg : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    G.detError alg X q ≤ 1 :=
  G.err_le_one X q (alg.eval X q)

/-- Expected error of a randomized `GEN` algorithm on a fixed input `(X, q)`, averaged over the
algorithm's internal randomness. -/
noncomputable def expectedErrorAt (G : ContextGenerationGame Ctx Query Out)
    (alg : RandGenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) : ℝ :=
  ∑' g, (alg g).toReal * G.detError g X q

theorem expectedErrorAt_eq (G : ContextGenerationGame Ctx Query Out)
    (alg : RandGenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    G.expectedErrorAt alg X q = ∑' g, (alg g).toReal * G.detError g X q := by rfl

theorem expectedErrorAt_nonneg (G : ContextGenerationGame Ctx Query Out)
    (alg : RandGenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    0 ≤ G.expectedErrorAt alg X q :=
  pmf_tsum_mul_nonneg alg fun g => G.detError_nonneg g X q

theorem expectedErrorAt_le_one (G : ContextGenerationGame Ctx Query Out)
    (alg : RandGenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    G.expectedErrorAt alg X q ≤ 1 :=
  pmf_tsum_mul_le_one alg (fun g => G.detError_nonneg g X q) (fun g => G.detError_le_one g X q)

@[simp] theorem expectedErrorAt_pure (G : ContextGenerationGame Ctx Query Out)
    (alg : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    G.expectedErrorAt (PMF.pure alg) X q = G.detError alg X q :=
  pmf_tsum_mul_pure alg fun g => G.detError g X q

/-- Expected error of a randomized `GEN` algorithm in the stochastic query regime under input
distribution `μ`, averaged over both `(X, q) ~ μ` and internal randomness. -/
noncomputable def expectedErrorStochastic (G : ContextGenerationGame Ctx Query Out)
    (μ : PMF (Ctx × Query)) (alg : RandGenAlgorithm Ctx Query Out α B) : ℝ :=
  ∑' p : Ctx × Query, (μ p).toReal * G.expectedErrorAt alg p.1 p.2

theorem expectedErrorStochastic_eq (G : ContextGenerationGame Ctx Query Out)
    (μ : PMF (Ctx × Query)) (alg : RandGenAlgorithm Ctx Query Out α B) :
    G.expectedErrorStochastic μ alg =
      ∑' p : Ctx × Query, (μ p).toReal * G.expectedErrorAt alg p.1 p.2 := by rfl

theorem expectedErrorStochastic_nonneg (G : ContextGenerationGame Ctx Query Out)
    (μ : PMF (Ctx × Query)) (alg : RandGenAlgorithm Ctx Query Out α B) :
    0 ≤ G.expectedErrorStochastic μ alg :=
  pmf_tsum_mul_nonneg μ fun p => G.expectedErrorAt_nonneg alg p.1 p.2

theorem expectedErrorStochastic_le_one (G : ContextGenerationGame Ctx Query Out)
    (μ : PMF (Ctx × Query)) (alg : RandGenAlgorithm Ctx Query Out α B) :
    G.expectedErrorStochastic μ alg ≤ 1 :=
  pmf_tsum_mul_le_one μ (fun p => G.expectedErrorAt_nonneg alg p.1 p.2)
    (fun p => G.expectedErrorAt_le_one alg p.1 p.2)

/-- Fubini exchange for stochastic expected error: averaging over inputs `(X, q) ~ μ` then coins
equals averaging over coins then inputs. -/
theorem expectedErrorStochastic_eq_tsum_alg (G : ContextGenerationGame Ctx Query Out)
    (μ : PMF (Ctx × Query)) (alg : RandGenAlgorithm Ctx Query Out α B) :
    G.expectedErrorStochastic μ alg =
      ∑' g, (alg g).toReal * ∑' p : Ctx × Query, (μ p).toReal * G.detError g p.1 p.2 :=
  pmf_tsum_tsum_comm μ alg (fun p g => G.detError_nonneg g p.1 p.2)
    (fun p g => G.detError_le_one g p.1 p.2)

/-- If a randomized `GEN` algorithm achieves expected error at most `ε` on every input `(X, q)`,
then its expected error under every distribution `μ` is at most `ε`. -/
theorem expectedErrorStochastic_le_of_oblivious (G : ContextGenerationGame Ctx Query Out)
    (μ : PMF (Ctx × Query)) (alg : RandGenAlgorithm Ctx Query Out α B) {ε : ℝ}
    (h : ∀ X q, G.expectedErrorAt alg X q ≤ ε) :
    G.expectedErrorStochastic μ alg ≤ ε :=
  pmf_tsum_mul_le_of_le μ (fun p => G.expectedErrorAt_nonneg alg p.1 p.2)
    (fun p => G.expectedErrorAt_le_one alg p.1 p.2) (fun p => h p.1 p.2)

/-- Minimum budget (in `ℕ∞`, with `⊤` if infeasible) at which some randomized `GEN` algorithm
over alphabet `α` achieves expected error `≤ ε` in the stochastic query regime under `μ`. -/
noncomputable def minGenBudgetStochastic (G : ContextGenerationGame Ctx Query Out) (α : Type r)
    (μ : PMF (Ctx × Query)) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ alg : RandGenAlgorithm Ctx Query Out α B,
      G.expectedErrorStochastic μ alg ≤ ε), (B : ℕ∞)

/-- Minimum budget (in `ℕ∞`, with `⊤` if infeasible) at which some randomized `GEN` algorithm
over alphabet `α` achieves expected error `≤ ε` on every input `(X, q)` (oblivious adversary
regime). -/
noncomputable def minGenBudgetOblivious (G : ContextGenerationGame Ctx Query Out) (α : Type r)
    (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ alg : RandGenAlgorithm Ctx Query Out α B,
      ∀ X q, G.expectedErrorAt alg X q ≤ ε), (B : ℕ∞)

/-- Minimum `GEN` budget over alphabet `α` at target error `ε` in the specified `QueryRegime`. -/
noncomputable def minGenBudget (G : ContextGenerationGame Ctx Query Out) (α : Type r)
    (regime : QueryRegime Ctx Query) (ε : ℝ) : ℕ∞ :=
  match regime with
  | .stochastic μ => G.minGenBudgetStochastic α μ ε
  | .oblivious => G.minGenBudgetOblivious α ε

@[simp] theorem minGenBudget_stochastic (G : ContextGenerationGame Ctx Query Out) (α : Type r)
    (μ : PMF (Ctx × Query)) (ε : ℝ) :
    G.minGenBudget α (.stochastic μ) ε = G.minGenBudgetStochastic α μ ε := by rfl

@[simp] theorem minGenBudget_oblivious (G : ContextGenerationGame Ctx Query Out) (α : Type r)
    (ε : ℝ) :
    G.minGenBudget α .oblivious ε = G.minGenBudgetOblivious α ε := by rfl

theorem minGenBudgetStochastic_le_of_exists (G : ContextGenerationGame Ctx Query Out)
    {μ : PMF (Ctx × Query)} {ε : ℝ} {B : ℕ}
    (h : ∃ alg : RandGenAlgorithm Ctx Query Out α B, G.expectedErrorStochastic μ alg ≤ ε) :
    G.minGenBudgetStochastic α μ ε ≤ B :=
  iInf₂_le B h

theorem minGenBudgetOblivious_le_of_exists (G : ContextGenerationGame Ctx Query Out)
    {ε : ℝ} {B : ℕ}
    (h : ∃ alg : RandGenAlgorithm Ctx Query Out α B, ∀ X q, G.expectedErrorAt alg X q ≤ ε) :
    G.minGenBudgetOblivious α ε ≤ B :=
  iInf₂_le B h

theorem le_minGenBudgetStochastic_iff {G : ContextGenerationGame Ctx Query Out}
    {μ : PMF (Ctx × Query)} {ε : ℝ} {k : ℕ∞} :
    k ≤ G.minGenBudgetStochastic α μ ε ↔
      ∀ (B : ℕ) (alg : RandGenAlgorithm Ctx Query Out α B),
        G.expectedErrorStochastic μ alg ≤ ε → k ≤ B := by
  simp only [minGenBudgetStochastic, le_iInf_iff, exists_imp]

theorem le_minGenBudgetOblivious_iff {G : ContextGenerationGame Ctx Query Out}
    {ε : ℝ} {k : ℕ∞} :
    k ≤ G.minGenBudgetOblivious α ε ↔
      ∀ (B : ℕ) (alg : RandGenAlgorithm Ctx Query Out α B),
        (∀ X q, G.expectedErrorAt alg X q ≤ ε) → k ≤ B := by
  simp only [minGenBudgetOblivious, le_iInf_iff, exists_imp]

theorem minGenBudgetOblivious_le_natCast_iff {G : ContextGenerationGame Ctx Query Out}
    {ε : ℝ} {B : ℕ} :
    G.minGenBudgetOblivious α ε ≤ B ↔
      ∃ alg : RandGenAlgorithm Ctx Query Out α B, ∀ X q, G.expectedErrorAt alg X q ≤ ε := by
  constructor
  · intro h
    rw [minGenBudgetOblivious, ENat.iInf_le_natCast_iff] at h
    obtain ⟨B', hB'⟩ := h
    rw [ENat.iInf_le_natCast_iff] at hB'
    obtain ⟨⟨alg, halg⟩, hle⟩ := hB'
    have hle' : B' ≤ B := by exact_mod_cast hle
    refine ⟨pmfPush alg (GenAlgorithm.weaken hle'), fun X q => ?_⟩
    rw [expectedErrorAt_eq, pmf_tsum_mul_push alg (GenAlgorithm.weaken hle')
      (fun g => G.detError_nonneg g X q)]
    have hpt : ∀ g : GenAlgorithm Ctx Query Out α B',
        G.detError (g.weaken hle') X q = G.detError g X q := by
      intro g
      simp only [detError_eq, GenAlgorithm.eval_weaken]
    simpa only [hpt, ← expectedErrorAt_eq] using halg X q
  · exact G.minGenBudgetOblivious_le_of_exists

theorem minGenBudgetStochastic_le_natCast_iff {G : ContextGenerationGame Ctx Query Out}
    {μ : PMF (Ctx × Query)} {ε : ℝ} {B : ℕ} :
    G.minGenBudgetStochastic α μ ε ≤ B ↔
      ∃ alg : RandGenAlgorithm Ctx Query Out α B, G.expectedErrorStochastic μ alg ≤ ε := by
  constructor
  · intro h
    rw [minGenBudgetStochastic, ENat.iInf_le_natCast_iff] at h
    obtain ⟨B', hB'⟩ := h
    rw [ENat.iInf_le_natCast_iff] at hB'
    obtain ⟨⟨alg, halg⟩, hle⟩ := hB'
    have hle' : B' ≤ B := by exact_mod_cast hle
    refine ⟨pmfPush alg (GenAlgorithm.weaken hle'), ?_⟩
    have hpt : ∀ X q,
        G.expectedErrorAt (pmfPush alg (GenAlgorithm.weaken hle')) X q =
          G.expectedErrorAt alg X q := by
      intro X q
      rw [expectedErrorAt_eq, pmf_tsum_mul_push alg (GenAlgorithm.weaken hle')
        (fun g => G.detError_nonneg g X q)]
      refine tsum_congr fun g => ?_
      simp only [detError_eq, GenAlgorithm.eval_weaken]
    simpa only [expectedErrorStochastic_eq, hpt] using halg
  · exact G.minGenBudgetStochastic_le_of_exists

/-- Regime dominance for `GEN` (Section 3.1): for every input distribution `μ` and target error
`ε`, the minimum `GEN` budget in the stochastic regime is at most the minimum `GEN` budget in
the oblivious adversary regime. -/
theorem minGenBudgetStochastic_le_oblivious (G : ContextGenerationGame Ctx Query Out)
    (α : Type r) (μ : PMF (Ctx × Query)) (ε : ℝ) :
    G.minGenBudgetStochastic α μ ε ≤ G.minGenBudgetOblivious α ε := by
  refine le_minGenBudgetOblivious_iff.mpr fun B alg halg => ?_
  exact G.minGenBudgetStochastic_le_of_exists
    ⟨alg, G.expectedErrorStochastic_le_of_oblivious μ alg halg⟩

/-- Averaging (Yao easy direction) in the stochastic regime: if a randomized `GEN` algorithm
achieves expected error `≤ ε` under `μ`, then some deterministic `GEN` algorithm in its support
also achieves expected error `≤ ε` under `μ`. -/
theorem exists_det_stochastic_le (G : ContextGenerationGame Ctx Query Out)
    {μ : PMF (Ctx × Query)} {ε : ℝ} {alg : RandGenAlgorithm Ctx Query Out α B}
    (halg : G.expectedErrorStochastic μ alg ≤ ε) :
    ∃ g ∈ alg.support, G.expectedErrorStochastic μ (PMF.pure g) ≤ ε := by
  rw [G.expectedErrorStochastic_eq_tsum_alg] at halg
  obtain ⟨g, hg, hle⟩ := pmf_exists_le_of_tsum_mul_le alg
    (fun g => pmf_tsum_mul_nonneg μ fun p => G.detError_nonneg g p.1 p.2)
    (fun g => pmf_tsum_mul_le_one μ (fun p => G.detError_nonneg g p.1 p.2)
      (fun p => G.detError_le_one g p.1 p.2)) halg
  refine ⟨g, hg, ?_⟩
  simpa only [expectedErrorStochastic, expectedErrorAt_pure] using hle

end ContextGenerationGame

/-! ### The `SELECT` algorithm class (Sections 3.1–3.2, 4.2) -/

/-- A deterministic `SELECT` algorithm of bit budget `B` for item universes `X : Finset Item`
with item size function `size : Item → ℕ` (Sections 3.1–3.2, Corollary 2). The selector retains
an unordered subset `select X ⊆ X` of additive size at most `B`, and the interpreter answers
queries using only that retained subset and the query. -/
@[ext]
structure SelectAlgorithm (Item : Type u) (Query : Type v) (Out : Type w)
    (size : Item → ℕ) (B : ℕ) where
  /-- Unordered subset of `X` retained by the selector. -/
  select : Finset Item → Finset Item
  /-- The retained subset must lie inside `X`. -/
  subset : ∀ X, select X ⊆ X
  /-- Additive size constraint `∑ x ∈ select X, size x ≤ B`. -/
  size_le : ∀ X, ∑ x ∈ select X, size x ≤ B
  /-- Interpreter mapping the unordered retained subset and query to an output. -/
  interp : Finset Item → Query → Out

namespace SelectAlgorithm

variable {Item : Type u} {Query : Type v} {Out : Type w} {size : Item → ℕ} {B : ℕ}

/-- Output produced by a deterministic `SELECT` algorithm on `(X, q)`. -/
def eval (alg : SelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) : Out :=
  alg.interp (alg.select X) q

theorem eval_eq (alg : SelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    alg.eval X q = alg.interp (alg.select X) q := by rfl

@[simp] theorem eval_mk (select : Finset Item → Finset Item) (subset : ∀ X, select X ⊆ X)
    (size_le : ∀ X, ∑ x ∈ select X, size x ≤ B) (interp : Finset Item → Query → Out)
    (X : Finset Item) (q : Query) :
    (SelectAlgorithm.mk select subset size_le interp).eval X q = interp (select X) q := by rfl

/-- Embed a deterministic `SELECT` algorithm of budget `B₁` into a larger budget `B₂ ≥ B₁`. -/
def weaken {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) (alg : SelectAlgorithm Item Query Out size B₁) :
    SelectAlgorithm Item Query Out size B₂ where
  select := alg.select
  subset := alg.subset
  size_le X := (alg.size_le X).trans h
  interp := alg.interp

@[simp] theorem eval_weaken {B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    (alg : SelectAlgorithm Item Query Out size B₁) (X : Finset Item) (q : Query) :
    (alg.weaken h).eval X q = alg.eval X q := by rfl

end SelectAlgorithm

/-- A randomized `SELECT` algorithm of budget `B`: a distribution over deterministic `SELECT`
algorithms. -/
abbrev RandSelectAlgorithm (Item : Type u) (Query : Type v) (Out : Type w)
    (size : Item → ℕ) (B : ℕ) : Type (max u v w) :=
  PMF (SelectAlgorithm Item Query Out size B)

namespace ContextGenerationGame

variable {Item : Type u} {Query : Type v} {Out : Type w} {size : Item → ℕ} {B : ℕ}

/-- Deterministic error of a `SELECT` algorithm on `(X, q)`. -/
def selectDetError (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : SelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) : ℝ :=
  G.err X q (alg.eval X q)

theorem selectDetError_eq (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : SelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    G.selectDetError alg X q = G.err X q (alg.eval X q) := by rfl

theorem selectDetError_nonneg (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : SelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    0 ≤ G.selectDetError alg X q :=
  G.err_nonneg X q (alg.eval X q)

theorem selectDetError_le_one (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : SelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    G.selectDetError alg X q ≤ 1 :=
  G.err_le_one X q (alg.eval X q)

/-- Expected error of a randomized `SELECT` algorithm on input `(X, q)`. -/
noncomputable def selectExpectedErrorAt (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : RandSelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) : ℝ :=
  ∑' a, (alg a).toReal * G.selectDetError a X q

theorem selectExpectedErrorAt_eq (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : RandSelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    G.selectExpectedErrorAt alg X q = ∑' a, (alg a).toReal * G.selectDetError a X q := by rfl

theorem selectExpectedErrorAt_nonneg (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : RandSelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    0 ≤ G.selectExpectedErrorAt alg X q :=
  pmf_tsum_mul_nonneg alg fun a => G.selectDetError_nonneg a X q

theorem selectExpectedErrorAt_le_one (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : RandSelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    G.selectExpectedErrorAt alg X q ≤ 1 :=
  pmf_tsum_mul_le_one alg (fun a => G.selectDetError_nonneg a X q)
    (fun a => G.selectDetError_le_one a X q)

@[simp] theorem selectExpectedErrorAt_pure (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : SelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    G.selectExpectedErrorAt (PMF.pure alg) X q = G.selectDetError alg X q :=
  pmf_tsum_mul_pure alg fun a => G.selectDetError a X q

/-- Expected error of a randomized `SELECT` algorithm in the stochastic query regime under `μ`. -/
noncomputable def selectExpectedErrorStochastic (G : ContextGenerationGame (Finset Item) Query Out)
    (μ : PMF (Finset Item × Query)) (alg : RandSelectAlgorithm Item Query Out size B) : ℝ :=
  ∑' p : Finset Item × Query, (μ p).toReal * G.selectExpectedErrorAt alg p.1 p.2

theorem selectExpectedErrorStochastic_eq (G : ContextGenerationGame (Finset Item) Query Out)
    (μ : PMF (Finset Item × Query)) (alg : RandSelectAlgorithm Item Query Out size B) :
    G.selectExpectedErrorStochastic μ alg =
      ∑' p : Finset Item × Query, (μ p).toReal * G.selectExpectedErrorAt alg p.1 p.2 := by rfl

theorem selectExpectedErrorStochastic_le_of_oblivious
    (G : ContextGenerationGame (Finset Item) Query Out)
    (μ : PMF (Finset Item × Query)) (alg : RandSelectAlgorithm Item Query Out size B) {ε : ℝ}
    (h : ∀ X q, G.selectExpectedErrorAt alg X q ≤ ε) :
    G.selectExpectedErrorStochastic μ alg ≤ ε :=
  pmf_tsum_mul_le_of_le μ (fun p => G.selectExpectedErrorAt_nonneg alg p.1 p.2)
    (fun p => G.selectExpectedErrorAt_le_one alg p.1 p.2) (fun p => h p.1 p.2)

/-- Minimum budget (in `ℕ∞`) for a randomized `SELECT` algorithm to achieve expected error `≤ ε`
under input distribution `μ`. -/
noncomputable def minSelectBudgetStochastic (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (μ : PMF (Finset Item × Query)) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ alg : RandSelectAlgorithm Item Query Out size B,
      G.selectExpectedErrorStochastic μ alg ≤ ε), (B : ℕ∞)

/-- Minimum budget (in `ℕ∞`) for a randomized `SELECT` algorithm to achieve expected error `≤ ε`
on every input `(X, q)` (oblivious adversary regime). -/
noncomputable def minSelectBudgetOblivious (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ alg : RandSelectAlgorithm Item Query Out size B,
      ∀ X q, G.selectExpectedErrorAt alg X q ≤ ε), (B : ℕ∞)

/-- Minimum `SELECT` budget at target error `ε` in the specified `QueryRegime`. -/
noncomputable def minSelectBudget (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (regime : QueryRegime (Finset Item) Query) (ε : ℝ) : ℕ∞ :=
  match regime with
  | .stochastic μ => G.minSelectBudgetStochastic size μ ε
  | .oblivious => G.minSelectBudgetOblivious size ε

theorem minSelectBudgetStochastic_le_of_exists
    (G : ContextGenerationGame (Finset Item) Query Out)
    {size : Item → ℕ} {μ : PMF (Finset Item × Query)} {ε : ℝ} {B : ℕ}
    (h : ∃ alg : RandSelectAlgorithm Item Query Out size B,
      G.selectExpectedErrorStochastic μ alg ≤ ε) :
    G.minSelectBudgetStochastic size μ ε ≤ B :=
  iInf₂_le B h

theorem minSelectBudgetOblivious_le_of_exists
    (G : ContextGenerationGame (Finset Item) Query Out)
    {size : Item → ℕ} {ε : ℝ} {B : ℕ}
    (h : ∃ alg : RandSelectAlgorithm Item Query Out size B,
      ∀ X q, G.selectExpectedErrorAt alg X q ≤ ε) :
    G.minSelectBudgetOblivious size ε ≤ B :=
  iInf₂_le B h

theorem le_minSelectBudgetStochastic_iff {G : ContextGenerationGame (Finset Item) Query Out}
    {size : Item → ℕ} {μ : PMF (Finset Item × Query)} {ε : ℝ} {k : ℕ∞} :
    k ≤ G.minSelectBudgetStochastic size μ ε ↔
      ∀ (B : ℕ) (alg : RandSelectAlgorithm Item Query Out size B),
        G.selectExpectedErrorStochastic μ alg ≤ ε → k ≤ B := by
  simp only [minSelectBudgetStochastic, le_iInf_iff, exists_imp]

theorem le_minSelectBudgetOblivious_iff {G : ContextGenerationGame (Finset Item) Query Out}
    {size : Item → ℕ} {ε : ℝ} {k : ℕ∞} :
    k ≤ G.minSelectBudgetOblivious size ε ↔
      ∀ (B : ℕ) (alg : RandSelectAlgorithm Item Query Out size B),
        (∀ X q, G.selectExpectedErrorAt alg X q ≤ ε) → k ≤ B := by
  simp only [minSelectBudgetOblivious, le_iInf_iff, exists_imp]

/-- Regime dominance for `SELECT` (Section 3.1): for every input distribution `μ` and target
error `ε`, the minimum `SELECT` budget in the stochastic regime is at most the minimum `SELECT`
budget in the oblivious adversary regime. -/
theorem minSelectBudgetStochastic_le_oblivious
    (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (μ : PMF (Finset Item × Query)) (ε : ℝ) :
    G.minSelectBudgetStochastic size μ ε ≤ G.minSelectBudgetOblivious size ε := by
  refine le_minSelectBudgetOblivious_iff.mpr fun B alg halg => ?_
  exact G.minSelectBudgetStochastic_le_of_exists
    ⟨alg, G.selectExpectedErrorStochastic_le_of_oblivious μ alg halg⟩

end ContextGenerationGame

/-! ### Lossless item encodings and `SELECT ⊆ GEN` (Sections 3.1–3.2) -/

/-- A lossless binary encoding of individual items whose codewords are uniquely decodable
(`InformationTheory.IsUniquelyDecodable`), formalizing the per-item lossless compression model
with additive subset size `∑ x ∈ S, size x` (Section 3.1). -/
structure ItemEncoding (Item : Type u) where
  /-- Binary codeword of each item. -/
  encode : Item → List Bool
  /-- Distinct items receive distinct codewords. -/
  injective : Function.Injective encode
  /-- The set of codewords is uniquely decodable. -/
  uniquelyDecodable : InformationTheory.IsUniquelyDecodable (Set.range encode)

namespace ItemEncoding

variable {Item : Type u}

/-- Construct an `ItemEncoding` from an injective prefix-free binary code with nonempty codewords.
-/
def ofPrefixFree (encode : Item → List Bool) (hinj : Function.Injective encode)
    (hpf : InformationTheory.IsPrefixFree (Set.range encode))
    (hne : ∀ x, encode x ≠ []) : ItemEncoding Item where
  encode := encode
  injective := hinj
  uniquelyDecodable := hpf.isUniquelyDecodable fun ⟨x, hx⟩ => hne x hx

/-- Construct an `ItemEncoding` from an injective fixed-length `k`-bit code with `0 < k`. -/
def ofFixedLength {k : ℕ} (hk : 0 < k) (encode : Item → List Bool)
    (hinj : Function.Injective encode) (hlen : ∀ x, (encode x).length = k) :
    ItemEncoding Item :=
  ofPrefixFree encode hinj
    (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hpre
      exact hpre.eq_of_length (by rw [hlen x, hlen y]))
    (fun x hx => by
      have h0 : (encode x).length = 0 := by simp [hx]
      have hk' := hlen x
      omega)

/-- The bit size `s(x)` of item `x` under `enc`. -/
def size (enc : ItemEncoding Item) (x : Item) : ℕ :=
  (enc.encode x).length

theorem size_eq (enc : ItemEncoding Item) (x : Item) : enc.size x = (enc.encode x).length := by rfl

@[simp] theorem encode_ofFixedLength {k : ℕ} (hk : 0 < k) (encode : Item → List Bool)
    (hinj : Function.Injective encode) (hlen : ∀ x, (encode x).length = k) :
    (ofFixedLength hk encode hinj hlen).encode = encode := by rfl

/-- Every item has strictly positive size under a uniquely decodable encoding. -/
theorem size_pos (enc : ItemEncoding Item) (x : Item) : 0 < enc.size x := by
  rw [size, List.length_pos_iff]
  intro h
  exact enc.uniquelyDecodable.epsilon_notMem ⟨x, h⟩

/-- Canonical bit-string encoding of an unordered finite subset `S : Finset Item`, obtained by
sorting `S` in lexicographic order of codewords and concatenating `enc.encode x`. -/
def encodeSubset (enc : ItemEncoding Item) (S : Finset Item) : List Bool :=
  let _ : LinearOrder Item := LinearOrder.lift' enc.encode enc.injective
  ((S.sort (· ≤ ·)).map enc.encode).flatten

/-- The encoded subset length equals the additive sum of item sizes `∑ x ∈ S, s(x)`. -/
theorem length_encodeSubset (enc : ItemEncoding Item) (S : Finset Item) :
    (enc.encodeSubset S).length = ∑ x ∈ S, enc.size x := by
  let _ : LinearOrder Item := LinearOrder.lift' enc.encode enc.injective
  change (((S.sort (· ≤ ·)).map enc.encode).flatten).length = ∑ x ∈ S, (enc.encode x).length
  rw [List.length_flatten, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- `encodeSubset` is injective on `Finset Item`: the unordered subset `S` is uniquely recovered
from its bit string. -/
theorem encodeSubset_injective (enc : ItemEncoding Item) :
    Function.Injective enc.encodeSubset := by
  intro S₁ S₂ h
  let _ : LinearOrder Item := LinearOrder.lift' enc.encode enc.injective
  let T := {L : List (List Bool) // ∀ c ∈ L, c ∈ Set.range enc.encode}
  let L₁ : T := ⟨(S₁.sort (· ≤ ·)).map enc.encode, fun c hc => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨x, rfl⟩⟩
  let L₂ : T := ⟨(S₂.sort (· ≤ ·)).map enc.encode, fun c hc => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨x, rfl⟩⟩
  have hsub : L₁ = L₂ := enc.uniquelyDecodable.flatten_injective h
  have hmap : (S₁.sort (· ≤ ·)).map enc.encode = (S₂.sort (· ≤ ·)).map enc.encode :=
    congrArg Subtype.val hsub
  have hsort : S₁.sort (· ≤ ·) = S₂.sort (· ≤ ·) :=
    List.map_injective_iff.mpr enc.injective hmap
  ext x
  rw [← Finset.mem_sort (r := (· ≤ ·)), hsort, Finset.mem_sort]

/-- Left inverse decoding a subset bit string back to the unordered finite subset `S`. -/
noncomputable def decodeSubset (enc : ItemEncoding Item) : List Bool → Finset Item :=
  Function.invFun enc.encodeSubset

@[simp] theorem decodeSubset_encodeSubset (enc : ItemEncoding Item) (S : Finset Item) :
    enc.decodeSubset (enc.encodeSubset S) = S :=
  Function.leftInverse_invFun enc.encodeSubset_injective S

end ItemEncoding

namespace SelectAlgorithm

variable {Item : Type u} {Query : Type v} {Out : Type w} {B : ℕ}

/-- Embed any deterministic `SELECT` algorithm of budget `B` into a deterministic `GEN` algorithm
of the exact same bit budget `B`, using a lossless item encoding `enc` (`SELECT ⊆ GEN`,
Section 3.2). -/
noncomputable def toGenAlgorithm (enc : ItemEncoding Item)
    (alg : SelectAlgorithm Item Query Out enc.size B) :
    GenAlgorithm (Finset Item) Query Out Bool B where
  cond X := ⟨enc.encodeSubset (alg.select X), by
    rw [enc.length_encodeSubset]
    exact alg.size_le X⟩
  interp m q := alg.interp (enc.decodeSubset m.toList) q

@[simp] theorem eval_toGenAlgorithm (enc : ItemEncoding Item)
    (alg : SelectAlgorithm Item Query Out enc.size B) (X : Finset Item) (q : Query) :
    (alg.toGenAlgorithm enc).eval X q = alg.eval X q := by
  simp only [GenAlgorithm.eval, toGenAlgorithm, enc.decodeSubset_encodeSubset, eval]

end SelectAlgorithm

namespace ContextGenerationGame

variable {Item : Type u} {Query : Type v} {Out : Type w}

/-- `SELECT ⊆ GEN` in the stochastic query regime (Section 3.2): for any lossless item encoding
`enc`, the minimum `GEN` bit budget at error `ε` under `μ` is at most the minimum `SELECT`
budget. -/
theorem minGenBudgetStochastic_le_minSelectBudgetStochastic
    (G : ContextGenerationGame (Finset Item) Query Out) (enc : ItemEncoding Item)
    (μ : PMF (Finset Item × Query)) (ε : ℝ) :
    G.minGenBudgetStochastic Bool μ ε ≤ G.minSelectBudgetStochastic enc.size μ ε := by
  refine le_minSelectBudgetStochastic_iff.mpr fun B alg halg => ?_
  refine G.minGenBudgetStochastic_le_of_exists
    ⟨pmfPush alg (SelectAlgorithm.toGenAlgorithm enc), ?_⟩
  have hpt : ∀ X q,
      G.expectedErrorAt (pmfPush alg (SelectAlgorithm.toGenAlgorithm enc)) X q =
        G.selectExpectedErrorAt alg X q := by
    intro X q
    unfold expectedErrorAt selectExpectedErrorAt
    rw [pmf_tsum_mul_push alg (SelectAlgorithm.toGenAlgorithm enc)
      (fun g => G.detError_nonneg g X q)]
    refine tsum_congr fun a => ?_
    simp only [detError, selectDetError, SelectAlgorithm.eval_toGenAlgorithm]
  simpa only [expectedErrorStochastic, selectExpectedErrorStochastic, hpt] using halg

/-- `SELECT ⊆ GEN` in the oblivious adversary regime (Section 3.2): for any lossless item
encoding `enc`, the minimum `GEN` bit budget at worst-case error `ε` is at most the minimum
`SELECT` budget. -/
theorem minGenBudgetOblivious_le_minSelectBudgetOblivious
    (G : ContextGenerationGame (Finset Item) Query Out) (enc : ItemEncoding Item) (ε : ℝ) :
    G.minGenBudgetOblivious Bool ε ≤ G.minSelectBudgetOblivious enc.size ε := by
  refine le_minSelectBudgetOblivious_iff.mpr fun B alg halg => ?_
  refine G.minGenBudgetOblivious_le_of_exists
    ⟨pmfPush alg (SelectAlgorithm.toGenAlgorithm enc), fun X q => ?_⟩
  have hpt :
      G.expectedErrorAt (pmfPush alg (SelectAlgorithm.toGenAlgorithm enc)) X q =
        G.selectExpectedErrorAt alg X q := by
    unfold expectedErrorAt selectExpectedErrorAt
    rw [pmf_tsum_mul_push alg (SelectAlgorithm.toGenAlgorithm enc)
      (fun g => G.detError_nonneg g X q)]
    refine tsum_congr fun a => ?_
    simp only [detError, selectDetError, SelectAlgorithm.eval_toGenAlgorithm]
  rw [hpt]
  exact halg X q

end ContextGenerationGame

end Papers.arxiv_2608_01326
