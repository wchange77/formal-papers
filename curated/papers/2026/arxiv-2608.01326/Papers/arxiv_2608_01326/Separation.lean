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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2608_01326.Communication
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict Separation `SELECT ⊂neq GEN`, Applications, and Non-Vacuity (`arXiv:2608.01326`,
Section 4.2, Section 5, and Appendix A)

This module formalizes the strict separation theorem and analytical applications of Tirmazi,
Markelon, Bishop, and Mitzenmacher, *"Context Compaction Theory"* (`arXiv:2608.01326`):

- **Theorem 3 (`prop:select-gen-gap`, Selection `⊂neq` Generation)**: for every integer `k ≥ 2`
  and `n = 2^k`, we construct the `n`-item domain `Fin (2^k)` with fixed-length `k`-bit
  lossless encoding `finBitEncoding k` (so `s(x) = k = log₂ n`), single query `Unit`, and exact
  recovery game `separationGame k`. We prove:
  1. `separationGenAlgorithm k` achieves zero error with budget `n` bits, and in fact
     `minGenBudgetOblivious_separationGame : (separationGame k).minGenBudgetOblivious Bool 0 = n`.
  2. Every deterministic or randomized `SELECT` algorithm achieving zero error requires budget
     `B ≥ n * k = n * log₂ n > n` (`le_budget_of_randSelect_zero_error`,
     `minSelectBudgetOblivious_separationGame`).
  3. The combined statement `select_strictly_weaker_than_gen` and its existential form
     `exists_select_gen_gap` match Theorem 3 verbatim, together with the full-support stochastic
     version `le_budget_of_randSelect_stochastic_zero_error`.
- **Section 5 applications**: exact set disjointness / set membership counting lower bound
  `exact_disjointness_budget_lower_bound` (with `mul_logb_div_le_logb_choose`), and the
  idealized Bloom-filter disjointness error bound `bloom_disjointness_false_positive_bound`.
- **Appendix A analytical curve inequality**: `info_lower_bound_lt_bloom_curve`.
- **Intended-domain joint non-vacuity witnesses**: `nonvacuity_contextSelectionGame`,
  `nonvacuity_separation_k2`, and `nonvacuity_stochastic_regime`.
-/

public section

namespace Papers.arxiv_2608_01326

open scoped BigOperators ENNReal

/-! ### Fixed-length `k`-bit encoding of `Fin (2 ^ k)` -/

/-- The fixed-length `k`-bit binary representation of an element `x : Fin (2 ^ k)`. -/
def finToBits (k : ℕ) (x : Fin (2 ^ k)) : List Bool :=
  List.ofFn fun i : Fin k => x.1.testBit i.1

theorem length_finToBits (k : ℕ) (x : Fin (2 ^ k)) : (finToBits k x).length = k := by
  simp only [finToBits, List.length_ofFn]

theorem finToBits_injective (k : ℕ) : Function.Injective (finToBits k) := by
  intro x y h
  have hfn : (fun i : Fin k => x.1.testBit i.1) = (fun i : Fin k => y.1.testBit i.1) :=
    List.ofFn_injective h
  ext1
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < k
  · exact congrFun hfn ⟨i, hi⟩
  · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le y.2 hpow)]

/-- Lossless prefix-free fixed-length `k`-bit `ItemEncoding` on `Fin (2 ^ k)` for `0 < k`,
realizing uniform item size `s(x) = k = log₂ (2 ^ k)`. -/
def finBitEncoding (k : ℕ) (hk : 0 < k) : ItemEncoding (Fin (2 ^ k)) :=
  ItemEncoding.ofFixedLength hk (finToBits k) (finToBits_injective k) (length_finToBits k)

@[simp] theorem finBitEncoding_size (k : ℕ) (hk : 0 < k) (x : Fin (2 ^ k)) :
    (finBitEncoding k hk).size x = k := by
  rw [ItemEncoding.size_eq, finBitEncoding, ItemEncoding.encode_ofFixedLength]
  exact length_finToBits k x

/-! ### Separation game construction for Theorem 3 (`prop:select-gen-gap`) -/

/-- The exact subset recovery game on `Y = Fin (2 ^ k)` with a single query `Unit` (proof of
Theorem 3, `prop:select-gen-gap`): the adversary fixes an arbitrary subset `X ⊆ Y`, and an
answer `a ⊆ Y` is correct (`val = 1`, `err = 0`) if and only if `a = X`. -/
def separationGame (k : ℕ) :
    ContextGenerationGame (Finset (Fin (2 ^ k))) Unit (Finset (Fin (2 ^ k))) where
  val X _ a := if a = X then 1 else 0
  val_nonneg X _ a := by split_ifs <;> norm_num
  val_le_one X _ a := by split_ifs <;> norm_num

theorem separationGame_err_eq_zero_iff (k : ℕ) (X a : Finset (Fin (2 ^ k))) :
    (separationGame k).err X () a = 0 ↔ a = X := by
  rw [ContextGenerationGame.err_eq]
  change 1 - (if a = X then (1 : ℝ) else 0) = 0 ↔ a = X
  by_cases h : a = X <;> simp [h]

/-- The `2^k`-bit indicator-vector `GEN` algorithm for `separationGame k` (upper bound in
Theorem 3): the condenser sends the `2^k`-bit characteristic vector of `X`, and the interpreter
reconstructs `X` with zero error. -/
def separationGenAlgorithm (k : ℕ) :
    GenAlgorithm (Finset (Fin (2 ^ k))) Unit (Finset (Fin (2 ^ k))) Bool (2 ^ k) where
  cond X := BoundedWord.ofFn (fun i : Fin (2 ^ k) => decide (i ∈ X)) le_rfl
  interp m _ := Finset.univ.filter fun i : Fin (2 ^ k) => m.toList[i.1]? = some true

theorem separationGenAlgorithm_eval (k : ℕ) (X : Finset (Fin (2 ^ k))) :
    (separationGenAlgorithm k).eval X () = X := by
  rw [GenAlgorithm.eval_eq]
  change Finset.univ.filter (fun i : Fin (2 ^ k) =>
    (BoundedWord.ofFn (fun j : Fin (2 ^ k) => decide (j ∈ X)) le_rfl).toList[i.1]? = some true) = X
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BoundedWord.toList_ofFn,
    List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq, decide_eq_true_eq]

/-- `separationGenAlgorithm k` achieves zero deterministic error on every subset `X ⊆ Y`. -/
theorem separationGenAlgorithm_detError (k : ℕ) (X : Finset (Fin (2 ^ k))) :
    (separationGame k).detError (separationGenAlgorithm k) X () = 0 := by
  rw [ContextGenerationGame.detError_eq, separationGame_err_eq_zero_iff]
  exact separationGenAlgorithm_eval k X

/-- Upper bound in Theorem 3: `separationGame k` admits a zero-error `GEN` algorithm of budget
`2 ^ k` bits. -/
theorem minGenBudgetOblivious_separationGame_le (k : ℕ) :
    (separationGame k).minGenBudgetOblivious Bool 0 ≤ 2 ^ k := by
  refine (separationGame k).minGenBudgetOblivious_le_of_exists
    ⟨PMF.pure (separationGenAlgorithm k), fun X q => ?_⟩
  cases q
  rw [ContextGenerationGame.expectedErrorAt_pure, separationGenAlgorithm_detError]

/-- Tight lower bound for `GEN` on `separationGame k`: any zero-error randomized `GEN` algorithm
requires at least `2 ^ k` bits, even with variable-length binary messages `{0, 1}^{≤ B}`. -/
theorem le_minGenBudgetOblivious_separationGame (k : ℕ) :
    ((2 ^ k : ℕ) : ℕ∞) ≤ (separationGame k).minGenBudgetOblivious Bool 0 := by
  refine ContextGenerationGame.le_minGenBudgetOblivious_iff.mpr fun B alg halg => ?_
  obtain ⟨g, hg⟩ := alg.support_nonempty
  have hinv : Function.LeftInverse (fun m => g.interp m ()) g.cond := by
    intro X
    have herr0 : (separationGame k).detError g X () = 0 :=
      pmf_eq_zero_of_tsum_mul_le_zero alg
        (fun g' => (separationGame k).detError_nonneg g' X ())
        (fun g' => (separationGame k).detError_le_one g' X ())
        (by rw [← ContextGenerationGame.expectedErrorAt_eq]; exact halg X ()) hg
    rw [ContextGenerationGame.detError_eq, separationGame_err_eq_zero_iff,
      GenAlgorithm.eval_eq] at herr0
    exact herr0
  have hcard : Fintype.card (Finset (Fin (2 ^ k))) ≤ Fintype.card (BoundedWord Bool B) :=
    Fintype.card_le_of_injective g.cond hinv.injective
  rw [Fintype.card_finset, Fintype.card_fin, BoundedWord.card_bool] at hcard
  have hlt : 2 ^ (2 ^ k) < 2 ^ (B + 1) := by
    have hpos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
    omega
  have hexp : 2 ^ k < B + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  exact_mod_cast (show 2 ^ k ≤ B by omega)

/-- Exact minimum `GEN` bit budget for `separationGame k` at zero error is `2 ^ k`. -/
theorem minGenBudgetOblivious_separationGame (k : ℕ) :
    (separationGame k).minGenBudgetOblivious Bool 0 = 2 ^ k :=
  le_antisymm (minGenBudgetOblivious_separationGame_le k)
    (le_minGenBudgetOblivious_separationGame k)

/-! ### Lower bound for `SELECT` on `separationGame k` (Theorem 3) -/

/-- Deterministic `SELECT` lower bound (proof of Theorem 3, `prop:select-gen-gap`): every
deterministic `SELECT` algorithm answering `separationGame k` with zero error under uniform item
size `k` retains all `2 ^ k` items on input `Y = Finset.univ` and hence requires budget
`B ≥ 2 ^ k * k`. -/
theorem le_budget_of_select_zero_error (k B : ℕ)
    (alg : SelectAlgorithm (Fin (2 ^ k)) Unit (Finset (Fin (2 ^ k))) (fun _ => k) B)
    (hzero : ∀ X, (separationGame k).selectDetError alg X () = 0) :
    2 ^ k * k ≤ B := by
  have hleft : Function.LeftInverse (fun S => alg.interp S ()) alg.select := by
    intro X
    have hX := hzero X
    rw [ContextGenerationGame.selectDetError_eq, separationGame_err_eq_zero_iff,
      SelectAlgorithm.eval_eq] at hX
    exact hX
  have hsurj : Function.Surjective alg.select :=
    Finite.surjective_of_injective hleft.injective
  obtain ⟨Xstar, hXstar⟩ := hsurj Finset.univ
  have hXstar_univ : Xstar = Finset.univ :=
    Finset.eq_univ_of_forall fun y => alg.subset Xstar (hXstar ▸ Finset.mem_univ y)
  have hselect_univ : alg.select Finset.univ = Finset.univ := hXstar_univ ▸ hXstar
  have hcost : ∑ _x ∈ alg.select Finset.univ, k = 2 ^ k * k := by
    rw [hselect_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hcost ▸ alg.size_le Finset.univ

/-- Randomized `SELECT` lower bound (proof of Theorem 3, `prop:select-gen-gap`): every
randomized `SELECT` algorithm answering `separationGame k` with zero error on every subset
`X ⊆ Y` requires budget `B ≥ 2 ^ k * k`. -/
theorem le_budget_of_randSelect_zero_error (k B : ℕ)
    (alg : RandSelectAlgorithm (Fin (2 ^ k)) Unit (Finset (Fin (2 ^ k))) (fun _ => k) B)
    (hzero : ∀ X, (separationGame k).selectExpectedErrorAt alg X () ≤ 0) :
    2 ^ k * k ≤ B := by
  obtain ⟨a, ha⟩ := alg.support_nonempty
  refine le_budget_of_select_zero_error k B a fun X => ?_
  exact pmf_eq_zero_of_tsum_mul_le_zero alg
    (fun a' => (separationGame k).selectDetError_nonneg a' X ())
    (fun a' => (separationGame k).selectDetError_le_one a' X ())
    (by rw [← ContextGenerationGame.selectExpectedErrorAt_eq]; exact hzero X) ha

/-- Stochastic-regime zero-error `SELECT` lower bound on `separationGame k`: under any
full-support distribution `μ` on `Finset (Fin (2 ^ k)) × Unit`, every zero-error randomized
`SELECT` algorithm still requires budget `B ≥ 2 ^ k * k`. -/
theorem le_budget_of_randSelect_stochastic_zero_error (k B : ℕ)
    (μ : PMF (Finset (Fin (2 ^ k)) × Unit))
    (hsupp : ∀ X : Finset (Fin (2 ^ k)), (X, ()) ∈ μ.support)
    (alg : RandSelectAlgorithm (Fin (2 ^ k)) Unit (Finset (Fin (2 ^ k))) (fun _ => k) B)
    (hzero : (separationGame k).selectExpectedErrorStochastic μ alg ≤ 0) :
    2 ^ k * k ≤ B := by
  refine le_budget_of_randSelect_zero_error k B alg fun X => ?_
  rw [ContextGenerationGame.selectExpectedErrorStochastic_eq] at hzero
  have hX := pmf_eq_zero_of_tsum_mul_le_zero μ
    (fun pq => (separationGame k).selectExpectedErrorAt_nonneg alg pq.1 pq.2)
    (fun pq => (separationGame k).selectExpectedErrorAt_le_one alg pq.1 pq.2)
    hzero (hsupp X)
  exact hX.le

/-- Exact minimum `SELECT` bit budget for `separationGame k` at zero error is `2 ^ k * k`. -/
theorem minSelectBudgetOblivious_separationGame (k : ℕ) :
    (separationGame k).minSelectBudgetOblivious (fun _ => k) 0 = 2 ^ k * k := by
  refine le_antisymm ?_ ?_
  · let trivialSelect :
        SelectAlgorithm (Fin (2 ^ k)) Unit (Finset (Fin (2 ^ k))) (fun _ => k) (2 ^ k * k) :=
      { select := fun X => X
        subset := fun _ => Finset.Subset.refl _
        size_le := fun X => by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right k (by simpa using X.card_le_univ)
        interp := fun S _ => S }
    refine (separationGame k).minSelectBudgetOblivious_le_of_exists
      ⟨PMF.pure trivialSelect, fun X q => ?_⟩
    cases q
    rw [ContextGenerationGame.selectExpectedErrorAt_pure,
      ContextGenerationGame.selectDetError_eq]
    have hev : trivialSelect.eval X () = X := by
      rw [SelectAlgorithm.eval_eq]
    rw [hev, (separationGame_err_eq_zero_iff k X X).mpr rfl]
  · refine ContextGenerationGame.le_minSelectBudgetOblivious_iff.mpr fun B alg halg => ?_
    exact_mod_cast le_budget_of_randSelect_zero_error k B alg (fun X => halg X ())

/-- **Theorem 3 (`prop:select-gen-gap`, Selection `⊂neq` Generation)**: for every integer
`k ≥ 2` and `n = 2 ^ k`, on the `n`-item domain `Fin (2 ^ k)` with prefix-free `k`-bit item
encoding `finBitEncoding k` (size `k = log₂ n` per item) and single query `()`, `separationGame k`
satisfies:
1. `separationGenAlgorithm k` answers the query with zero error using budget `n` bits (and the
   minimum `GEN` budget is exactly `n`),
2. every randomized (and hence every deterministic) `SELECT` algorithm answering the query with
   zero error requires budget `B ≥ n * k` bits (and the minimum `SELECT` budget is exactly
   `n * k`),
3. `(n * k : ℝ) = (n : ℝ) * Real.logb 2 n` and `n < n * k`. -/
theorem select_strictly_weaker_than_gen {k : ℕ} (hk : 2 ≤ k) :
    (∀ X : Finset (Fin (2 ^ k)),
        (separationGame k).detError (separationGenAlgorithm k) X () = 0) ∧
      (∀ (B : ℕ)
          (alg : RandSelectAlgorithm (Fin (2 ^ k)) Unit (Finset (Fin (2 ^ k)))
            (finBitEncoding k (by omega)).size B),
        (∀ X : Finset (Fin (2 ^ k)), (separationGame k).selectExpectedErrorAt alg X () ≤ 0) →
          2 ^ k * k ≤ B) ∧
      (separationGame k).minGenBudgetOblivious Bool 0 = 2 ^ k ∧
      (separationGame k).minSelectBudgetOblivious (finBitEncoding k (by omega)).size 0 =
        2 ^ k * k ∧
      ((2 ^ k * k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * Real.logb 2 ((2 ^ k : ℕ) : ℝ) ∧
      2 ^ k < 2 ^ k * k := by
  have hkpos : 0 < k := by omega
  have henc_size : (finBitEncoding k hkpos).size = fun _ => k :=
    funext fun x => finBitEncoding_size k hkpos x
  refine ⟨separationGenAlgorithm_detError k, ?_, minGenBudgetOblivious_separationGame k, ?_, ?_, ?_⟩
  · suffices ∀ (sz : Fin (2 ^ k) → ℕ), sz = (fun _ => k) →
        ∀ (B : ℕ) (alg : RandSelectAlgorithm (Fin (2 ^ k)) Unit (Finset (Fin (2 ^ k))) sz B),
          (∀ X : Finset (Fin (2 ^ k)), (separationGame k).selectExpectedErrorAt alg X () ≤ 0) →
            2 ^ k * k ≤ B from
      this _ henc_size
    rintro _ rfl B alg halg
    exact le_budget_of_randSelect_zero_error k B alg halg
  · rw [henc_size]
    exact minSelectBudgetOblivious_separationGame k
  · push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  · have hn : 0 < 2 ^ k := Nat.two_pow_pos k
    nlinarith

/-- Existential statement matching Theorem 3 (`prop:select-gen-gap`) verbatim: for every `k ≥ 2`
and `n = 2 ^ k`, there exist an `n`-element item type `Y` with lossless `k`-bit item encoding
and a single-query Context Generation Game `G` where some `GEN` algorithm achieves zero error
at budget `n` bits while every zero-error randomized `SELECT` algorithm requires budget at least
`n * k = n * log₂ n > n` bits. -/
theorem exists_select_gen_gap {k : ℕ} (hk : 2 ≤ k) :
    ∃ (Y : Type) (_ : Fintype Y) (enc : ItemEncoding Y)
      (G : ContextGenerationGame (Finset Y) Unit (Finset Y)),
      Fintype.card Y = 2 ^ k ∧
      (∀ y : Y, enc.size y = k) ∧
      (∃ g : GenAlgorithm (Finset Y) Unit (Finset Y) Bool (2 ^ k),
        ∀ X : Finset Y, G.detError g X () = 0) ∧
      (∀ (B : ℕ) (alg : RandSelectAlgorithm Y Unit (Finset Y) enc.size B),
        (∀ X : Finset Y, G.selectExpectedErrorAt alg X () ≤ 0) → 2 ^ k * k ≤ B) ∧
      ((2 ^ k * k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * Real.logb 2 ((2 ^ k : ℕ) : ℝ) ∧
      2 ^ k < 2 ^ k * k := by
  have hkpos : 0 < k := by omega
  have hmain := select_strictly_weaker_than_gen hk
  refine ⟨Fin (2 ^ k), inferInstance, finBitEncoding k hkpos, separationGame k,
    Fintype.card_fin (2 ^ k), finBitEncoding_size k hkpos,
    ⟨separationGenAlgorithm k, hmain.1⟩, hmain.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-! ### Section 5 applications: Exact set disjointness / membership & Bloom filter tradeoff -/

section DiscussionApplications

/-- Exact set disjointness Context Generation Game on `N`-element dependency sets `S ⊆ U`
against arbitrary CVE sets `T ⊆ U` (Section 5, `main.tex:791`). -/
def setDisjointnessGame (U : Type*) [DecidableEq U] (N : ℕ) :
    ContextGenerationGame {S : Finset U // S.card = N} (Finset U) Bool where
  val S T b := if b = decide (Disjoint S.1 T) then 1 else 0
  val_nonneg _ _ _ := by split_ifs <;> norm_num
  val_le_one _ _ _ := by split_ifs <;> norm_num

/-- Elementary binomial lower bound `(M / N) ^ N ≤ C(M, N)` for `N ≤ M` (used in Section 5,
`main.tex:791`, citing Carter et al. 1978). -/
theorem div_pow_le_choose {M N : ℕ} (hNM : N ≤ M) :
    ((M : ℝ) / (N : ℝ)) ^ N ≤ (M.choose N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hnat : M ^ N ≤ M.choose N * N ^ N := by
      have hdesc : M ^ N * N.factorial ≤ M.descFactorial N * N ^ N := by
        clear hNpos
        induction N generalizing M with
        | zero => simp
        | succ n ih =>
          rcases M with _ | m
          · omega
          · have hnm : n ≤ m := Nat.le_of_succ_le_succ hNM
            have hstep := ih hnm
            rw [Nat.succ_descFactorial_succ, Nat.factorial_succ]
            have h1 : (m + 1) ^ (n + 1) * ((n + 1) * n.factorial) =
                (m + 1) * (n + 1) * ((m + 1) ^ n * n.factorial) := by
              rw [pow_succ]; ring
            have h2 : (m + 1) * m.descFactorial n * (n + 1) ^ (n + 1) =
                (m + 1) * (n + 1) * (m.descFactorial n * (n + 1) ^ n) := by
              rw [pow_succ]; ring
            rw [h1, h2]
            refine Nat.mul_le_mul_left _ ?_
            have hmul : (m + 1) ^ n * n ^ n ≤ (n + 1) ^ n * m ^ n := by
              rw [← Nat.mul_pow, ← Nat.mul_pow]
              refine Nat.pow_le_pow_left ?_ n
              nlinarith
            have h3 : ((m + 1) ^ n * n.factorial) * n ^ n ≤
                (m.descFactorial n * (n + 1) ^ n) * n ^ n := by
              calc ((m + 1) ^ n * n.factorial) * n ^ n
                  = ((m + 1) ^ n * n ^ n) * n.factorial := by ring
                _ ≤ ((n + 1) ^ n * m ^ n) * n.factorial := Nat.mul_le_mul_right _ hmul
                _ = (n + 1) ^ n * (m ^ n * n.factorial) := by ring
                _ ≤ (n + 1) ^ n * (m.descFactorial n * n ^ n) :=
                    Nat.mul_le_mul_left _ hstep
                _ = (m.descFactorial n * (n + 1) ^ n) * n ^ n := by ring
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos hn)
      have hfac : M.descFactorial N = M.choose N * N.factorial :=
        (Nat.descFactorial_eq_factorial_mul_choose M N).trans (mul_comm _ _)
      rw [hfac] at hdesc
      have hdesc' : M ^ N * N.factorial ≤ (M.choose N * N ^ N) * N.factorial := by
        calc M ^ N * N.factorial ≤ M.choose N * N.factorial * N ^ N := hdesc
          _ = (M.choose N * N ^ N) * N.factorial := by ring
      exact Nat.le_of_mul_le_mul_right hdesc' (Nat.factorial_pos N)
    rw [div_pow, div_le_iff₀ (pow_pos (by exact_mod_cast hNpos) N)]
    exact_mod_cast hnat

/-- Base-2 logarithmic form of `div_pow_le_choose` (Section 5, `main.tex:791`):
`N * log₂ (M / N) ≤ log₂ C(M, N)` for `1 ≤ N ≤ M`. -/
theorem mul_logb_div_le_logb_choose {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (N : ℝ) * Real.logb 2 ((M : ℝ) / (N : ℝ)) ≤ Real.logb 2 (M.choose N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hNM)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos (div_pos hMpos hNpos) N) (div_pow_le_choose hNM)
  simpa only [Real.logb_pow] using h

/-- **Exact set disjointness lower bound (Section 5, `main.tex:791`)**: any randomized `GEN`
algorithm of budget `B` bits answering exact set disjointness on `N`-element subsets of a finite
universe `U` with zero error must determine `S` uniquely from its compacted context (tested via
singleton queries `T = {x}`), forcing `C(|U|, N) ≤ 2^(B + 1) - 1` and hence
`N * log₂ (|U| / N) ≤ log₂ C(|U|, N) < B + 1` (for `1 ≤ N ≤ |U|`). -/
theorem exact_disjointness_budget_lower_bound {U : Type*} [Fintype U] [DecidableEq U]
    {N B : ℕ} (hN : 1 ≤ N) (hNU : N ≤ Fintype.card U)
    (alg : RandGenAlgorithm {S : Finset U // S.card = N} (Finset U) Bool Bool B)
    (hzero : ∀ S T, (setDisjointnessGame U N).expectedErrorAt alg S T ≤ 0) :
    (Fintype.card U).choose N ≤ 2 ^ (B + 1) - 1 ∧
      (N : ℝ) * Real.logb 2 ((Fintype.card U : ℝ) / (N : ℝ)) < (B : ℝ) + 1 := by
  obtain ⟨g, hg⟩ := alg.support_nonempty
  have hcond_inj : Function.Injective g.cond := by
    intro S₁ S₂ hcond
    ext x
    have hpt (S : {S : Finset U // S.card = N}) :
        g.eval S {x} = decide (Disjoint S.1 {x}) := by
      have herr0 : (setDisjointnessGame U N).detError g S {x} = 0 :=
        pmf_eq_zero_of_tsum_mul_le_zero alg
          (fun g' => (setDisjointnessGame U N).detError_nonneg g' S {x})
          (fun g' => (setDisjointnessGame U N).detError_le_one g' S {x})
          (by rw [← ContextGenerationGame.expectedErrorAt_eq]; exact hzero S {x}) hg
      rw [ContextGenerationGame.detError_eq, ContextGenerationGame.err_eq] at herr0
      change 1 - (if g.eval S {x} = decide (Disjoint S.1 {x}) then (1 : ℝ) else 0) = 0 at herr0
      by_cases h : g.eval S {x} = decide (Disjoint S.1 {x})
      · exact h
      · simp only [h, ↓reduceIte, sub_zero, one_ne_zero] at herr0
    have heq_eval : g.eval S₁ {x} = g.eval S₂ {x} := by
      rw [GenAlgorithm.eval_eq, GenAlgorithm.eval_eq, hcond]
    have hdisj : Disjoint S₁.1 {x} ↔ Disjoint S₂.1 {x} := by
      have hdec : decide (Disjoint S₁.1 {x}) = decide (Disjoint S₂.1 {x}) := by
        rw [← hpt S₁, ← hpt S₂, heq_eval]
      exact decide_eq_decide.mp hdec
    simpa only [Finset.disjoint_singleton_right, not_iff_not] using hdisj
  have hcard_sub : Fintype.card {S : Finset U // S.card = N} = (Fintype.card U).choose N := by
    let e : {S : Finset U // S.card = N} ≃
        {S : Finset U // S ∈ Finset.powersetCard N (Finset.univ : Finset U)} :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  have hcard : (Fintype.card U).choose N ≤ 2 ^ (B + 1) - 1 := by
    rw [← hcard_sub, ← BoundedWord.card_bool]
    exact Fintype.card_le_of_injective g.cond hcond_inj
  refine ⟨hcard, ?_⟩
  have hlt_pow : ((Fintype.card U).choose N : ℝ) < (2 : ℝ) ^ (B + 1) := by
    have hpow : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
    exact_mod_cast (show (Fintype.card U).choose N < 2 ^ (B + 1) by omega)
  have hpos_ch : (0 : ℝ) < ((Fintype.card U).choose N : ℝ) := by
    exact_mod_cast Nat.choose_pos hNU
  have hlog : Real.logb 2 ((Fintype.card U).choose N : ℝ) < (B : ℝ) + 1 := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos_ch hlt_pow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlt
    simpa only [Nat.cast_add, Nat.cast_one] using hlt
  exact lt_of_le_of_lt (mul_logb_div_le_logb_choose hN hNU) hlog

/-- **Idealized Bloom-filter set-disjointness bound (Section 5, `main.tex:793`)**: if a false
positive rate `ε < 1` satisfies `1 - (1 - ε) ^ t ≤ δ` for `δ < 1`, then
`ε * t ≤ log (1 / (1 - δ))`. -/
theorem bloom_disjointness_false_positive_bound {ε δ : ℝ} {t : ℕ}
    (hε1 : ε < 1) (hδ1 : δ < 1)
    (herr : 1 - (1 - ε) ^ t ≤ δ) :
    ε * (t : ℝ) ≤ Real.log (1 / (1 - δ)) := by
  have h1mε : 0 < 1 - ε := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  have hstep1 : 1 - ε ≤ Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have hstep2 : (1 - ε) ^ t ≤ Real.exp (-(ε * (t : ℝ))) := by
    calc (1 - ε) ^ t ≤ (Real.exp (-ε)) ^ t := pow_le_pow_left₀ h1mε.le hstep1 t
      _ = Real.exp ((t : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) t).symm
      _ = Real.exp (-(ε * (t : ℝ))) := by ring_nf
  have hstep3 : 1 - δ ≤ Real.exp (-(ε * (t : ℝ))) := le_trans (by linarith) hstep2
  have hlog : Real.log (1 - δ) ≤ -(ε * (t : ℝ)) := by
    have h := Real.log_le_log h1mδ hstep3
    rwa [Real.log_exp] at h
  rw [one_div, Real.log_inv]
  linarith

/-- **Appendix A analytical curve ordering (`main.tex:851–858`)**: for positive bit budget `B`
and set size `N`, the information-theoretic approximate membership lower bound
`(1 / 2) * 2 ^ (-B / N)` lies strictly below the idealized Bloom filter curve
`(1 / 2) * exp (-(ln 2)^2 * B / N)`, which lies strictly below the random-guess baseline `1 / 2`.
-/
theorem info_lower_bound_lt_bloom_curve {B N : ℝ} (hB : 0 < B) (hN : 0 < N) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(B / N)) <
        (1 / 2 : ℝ) * Real.exp (-((Real.log 2) ^ 2 * B / N)) ∧
      (1 / 2 : ℝ) * Real.exp (-((Real.log 2) ^ 2 * B / N)) < 1 / 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2e
    rwa [Real.log_exp] at h
  have hBN : 0 < B / N := div_pos hB hN
  have hexp_eq : (2 : ℝ) ^ (-(B / N)) = Real.exp (-(Real.log 2 * (B / N))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hsq_lt : (Real.log 2) ^ 2 < Real.log 2 := by nlinarith
  have h1 : (2 : ℝ) ^ (-(B / N)) < Real.exp (-((Real.log 2) ^ 2 * B / N)) := by
    rw [hexp_eq, Real.exp_lt_exp]
    have hmul : (Real.log 2) ^ 2 * (B / N) < Real.log 2 * (B / N) :=
      mul_lt_mul_of_pos_right hsq_lt hBN
    have hrew : (Real.log 2) ^ 2 * B / N = (Real.log 2) ^ 2 * (B / N) := by ring
    linarith
  have h2 : Real.exp (-((Real.log 2) ^ 2 * B / N)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < (Real.log 2) ^ 2 * B / N := by positivity
    linarith
  constructor <;> linarith

end DiscussionApplications

/-! ### Intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `ContextSelectionGame` (Definition 1): a 4-item game with
positive item sizes `2`, positive budget `4`, and a concrete `SelectionStrategy` attaining
positive score `1` on a non-empty subset and strictly smaller score `0` on `∅`. -/
theorem nonvacuity_contextSelectionGame :
    ∃ (G : ContextSelectionGame (Fin 4) (Fin 4)) (s : G.SelectionStrategy),
      G.val Finset.univ 0 (s.select Finset.univ) = 1 ∧
      G.err Finset.univ 0 (s.select Finset.univ) = 0 ∧
      G.val Finset.univ 0 ∅ = 0 := by
  let G : ContextSelectionGame (Fin 4) (Fin 4) :=
    { size := fun _ => 2
      size_pos := fun _ => by norm_num
      budget := 4
      budget_pos := by norm_num
      val := fun _ q S => if q ∈ S then 1 else 0
      val_nonneg := fun _ _ _ => by split_ifs <;> norm_num
      val_le_one := fun _ _ _ => by split_ifs <;> norm_num }
  let s : G.SelectionStrategy :=
    { select := fun X => if (0 : Fin 4) ∈ X then {0} else ∅
      subset := fun X => by
        split_ifs with h
        · exact Finset.singleton_subset_iff.mpr h
        · exact Finset.empty_subset X
      size_le := fun X => by
        split_ifs
        · norm_num [G]
        · norm_num [G] }
  refine ⟨G, s, ?_, ?_, ?_⟩
  · simp [G, s]
  · rw [ContextSelectionGame.err_eq]
    simp [G, s]
  · simp [G]

/-- Joint non-vacuity witness for Theorems 1, 3, and Corollary 2 at `k = 2` (`n = 4` items,
item size `2` bits, exact `GEN` budget `4`, exact `SELECT` budget `8`, matching one-way and
subset-encoding communication complexities). -/
theorem nonvacuity_separation_k2 :
    (separationGame 2).minGenBudgetOblivious Bool 0 = 4 ∧
      (separationGame 2).inducedProblem.complexity Bool 0 = 4 ∧
      (separationGame 2).minSelectBudgetOblivious (finBitEncoding 2 (by norm_num)).size 0 = 8 ∧
      (separationGame 2).inducedProblem.subsetEncodingComplexity
        (finBitEncoding 2 (by norm_num)).size 0 = 8 := by
  have h := select_strictly_weaker_than_gen (k := 2) (by norm_num)
  have hgen : (separationGame 2).minGenBudgetOblivious Bool 0 = 4 :=
    h.2.2.1.trans (by norm_num)
  have hsel : (separationGame 2).minSelectBudgetOblivious (finBitEncoding 2 (by norm_num)).size 0 =
      8 := by
    have hsel' : (separationGame 2).minSelectBudgetOblivious
        (finBitEncoding 2 (by norm_num)).size 0 = ((2 ^ 2 * 2 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h.2.2.2.1
    exact hsel'.trans (by norm_num)
  refine ⟨hgen, ?_, hsel, ?_⟩
  · rw [← gen_equiv_oneWay_oblivious]
    exact hgen
  · rw [← select_equiv_subsetEncoding_oblivious]
    exact hsel

/-- Joint non-vacuity witness in the stochastic query regime: a non-degenerate distribution
`μ` supported on two distinct contexts `(∅, ())` and `(Finset.univ, ())` with equal mass `1 / 2`,
witnessing Theorem 1 Property 1 and Corollary 2 with finite non-trivial optimal budget `1` bit. -/
theorem nonvacuity_stochastic_regime :
    ∃ μ : PMF (Finset (Fin 4) × Unit),
      μ (∅, ()) ≠ 0 ∧
      μ (Finset.univ, ()) ≠ 0 ∧
      (separationGame 2).minGenBudgetStochastic Bool μ 0 =
        (separationGame 2).inducedProblem.distributionalComplexity Bool μ 0 ∧
      (separationGame 2).minGenBudgetStochastic Bool μ 0 ≤ 1 := by
  let f : Finset (Fin 4) × Unit → ℝ≥0∞ :=
    fun p => if p = (∅, ()) ∨ p = (Finset.univ, ()) then (1 / 2 : ℝ≥0∞) else 0
  let μ : PMF (Finset (Fin 4) × Unit) :=
    ⟨f, by
      have hne : ((∅ : Finset (Fin 4)), ()) ≠ (Finset.univ, ()) := by
        intro h
        have hfst : (∅ : Finset (Fin 4)) = Finset.univ := congrArg Prod.fst h
        have h0 : (0 : Fin 4) ∈ (∅ : Finset (Fin 4)) := by
          rw [hfst]
          exact Finset.mem_univ 0
        exact Finset.notMem_empty 0 h0
      have hfin : HasSum f
          (∑ p ∈ ({(∅, ()), (Finset.univ, ())} : Finset (Finset (Fin 4) × Unit)), f p) :=
        hasSum_sum_of_ne_finset_zero fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [f, hp.1, hp.2]
      rw [Finset.sum_pair hne] at hfin
      have hsum : f (∅, ()) + f (Finset.univ, ()) = 1 := by
        simp only [f, true_or, or_true, ↓reduceIte, ENNReal.add_halves]
      rwa [hsum] at hfin⟩
  have hμ_apply (p : Finset (Fin 4) × Unit) : μ p = f p := rfl
  have hμ1 : μ (∅, ()) ≠ 0 := by
    rw [hμ_apply]
    simp [f]
  have hμ2 : μ (Finset.univ, ()) ≠ 0 := by
    rw [hμ_apply]
    simp [f]
  refine ⟨μ, hμ1, hμ2, gen_equiv_oneWay_stochastic (separationGame 2) Bool μ 0, ?_⟩
  let g1 : GenAlgorithm (Finset (Fin 4)) Unit (Finset (Fin 4)) Bool 1 :=
    { cond := fun X => if X = ∅ then BoundedWord.nil else ⟨[true], by simp⟩
      interp := fun m _ => if m.toList = [] then ∅ else Finset.univ }
  refine (separationGame 2).minGenBudgetStochastic_le_of_exists ⟨PMF.pure g1, ?_⟩
  rw [ContextGenerationGame.expectedErrorStochastic_eq]
  have hterm : ∀ p : Finset (Fin 4) × Unit,
      (μ p).toReal * (separationGame 2).expectedErrorAt (PMF.pure g1) p.1 p.2 = 0 := by
    intro p
    rcases p with ⟨X, ⟨⟩⟩
    by_cases h1 : X = ∅
    · subst h1
      rw [ContextGenerationGame.expectedErrorAt_pure, ContextGenerationGame.detError_eq]
      have hev : g1.eval ∅ () = ∅ := by simp [GenAlgorithm.eval_eq, g1]
      rw [hev, (separationGame_err_eq_zero_iff 2 ∅ ∅).mpr rfl, mul_zero]
    · by_cases h2 : X = Finset.univ
      · subst h2
        rw [ContextGenerationGame.expectedErrorAt_pure, ContextGenerationGame.detError_eq]
        have hev : g1.eval Finset.univ () = Finset.univ := by simp [GenAlgorithm.eval_eq, g1, h1]
        rw [hev, (separationGame_err_eq_zero_iff 2 Finset.univ Finset.univ).mpr rfl, mul_zero]
      · have hμ0 : μ (X, ()) = 0 := by
          rw [hμ_apply]
          simp [f, h1, h2]
        simp [hμ0]
  simp only [hterm, tsum_zero, le_refl]

end NonVacuityWitnesses

end Papers.arxiv_2608_01326
