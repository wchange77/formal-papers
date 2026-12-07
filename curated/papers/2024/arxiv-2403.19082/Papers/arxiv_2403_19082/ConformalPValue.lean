module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Balinsky, A. D. Balinsky, "Enhancing
   Conformal Prediction Using E-Test Statistics", arXiv:2403.19082 (v1),
   https://arxiv.org/abs/2403.19082v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.FiniteExtendability
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Standard Conformal Prediction Lemma and E-Test Markov Inequality

This module formalizes Section 1 (*Introduction*) of A. A. Balinsky and A. D. Balinsky,
*Enhancing Conformal Prediction Using E-Test Statistics* (`arXiv:2403.19082v1`):

1. **Finite exchangeability and joint distribution invariance** (lines 48–51):
   equivalence between `TauCeti.Probability.ExchangeableAt μ L (n + 1)` and permutation invariance
   of the joint tuple distribution `(L_1, …, L_{n+1}) =^d (L_{σ(1)}, …, L_{σ(n+1)})` via
   `ProbabilityTheory.IdentDistrib` and `ProbabilityTheory.IsSymmetricTupleLaw`.
2. **Conformal rank statistic and empirical p-value** (lines 56–66):
   `tupleRankCount`, `conformalRankCountAt`, `conformalRankCount`, `conformalPValueAt`, and
   `conformalPValue`, together with deterministic rank-sum bounds, permutation equivariance,
   coordinatewise identical distribution under `ExchangeableAt`, and **Lemma 1**
   (`\label{CP_lemma}`, `measure_conformalPValue_gt_ge`): for exchangeable random variables
   $L_1, \ldots, L_{n+1}$ and every $\epsilon \in [0, 1]$,
   $$P\left\{\frac{U}{n + 1} > \epsilon\right\} \ge 1 - \epsilon.$$
3. **E-test statistics and Markov's inequality** (lines 70–80):
   `IsETestStatistic`, `measure_ge_inv_le_of_integral_le_one`, and the explicit $\alpha = 0.05$
   ($1 / \alpha = 20$) specialization `measure_ge_twenty_le_of_integral_le_one`.

## Main declarations

* `Papers.arxiv_2403_19082.identDistrib_perm_of_exchangeableAt`
* `Papers.arxiv_2403_19082.exchangeableAt_iff_forall_identDistrib_perm`
* `Papers.arxiv_2403_19082.tupleRankCount`
* `Papers.arxiv_2403_19082.conformalRankCountAt`, `Papers.arxiv_2403_19082.conformalRankCount`
* `Papers.arxiv_2403_19082.conformalPValueAt`, `Papers.arxiv_2403_19082.conformalPValue`
* `Papers.arxiv_2403_19082.identDistrib_conformalRankCountAt`
* `Papers.arxiv_2403_19082.identDistrib_conformalPValueAt`
* `Papers.arxiv_2403_19082.measure_conformalPValue_gt_ge`
* `Papers.arxiv_2403_19082.measure_conformalPValue_gt_ge_of_exchangeable`
* `Papers.arxiv_2403_19082.IsETestStatistic`
* `Papers.arxiv_2403_19082.measure_ge_inv_le_of_integral_le_one`
* `Papers.arxiv_2403_19082.measure_ge_twenty_le_of_integral_le_one`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_19082

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

variable {Ω α : Type*}

/-! ### 1. Exchangeability of Finite Tuples (Section 1, lines 48–51) -/

section Exchangeability

/-- The finite tuple map `ω ↦ (L_0(ω), …, L_n(ω))` taking values in `Fin (n + 1) → α`. -/
def prefixTuple (L : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Fin (n + 1) → α :=
  fun i => L i.val ω

@[simp]
theorem prefixTuple_apply (L : ℕ → Ω → α) (n : ℕ) (ω : Ω) (i : Fin (n + 1)) :
    prefixTuple L n ω i = L i.val ω :=
  rfl

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- Under `ExchangeableAt μ L (n + 1)`, the permuted tuple `(L_{σ(1)}, …, L_{σ(n+1)})` has the same
joint distribution as `(L_1, …, L_{n+1})` (Section 1, unnumbered display, lines 50–51). -/
theorem identDistrib_perm_of_exchangeableAt {μ : Measure Ω} {L : ℕ → Ω → α} {n : ℕ}
    (hL : ExchangeableAt μ L (n + 1)) (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    IdentDistrib (fun ω (i : Fin (n + 1)) => L (σ i).val ω) (prefixTuple L n) μ μ where
  aemeasurable_fst := AEMeasurable.of_eval fun i => hmeas (σ i)
  aemeasurable_snd := AEMeasurable.of_eval fun i => hmeas i
  map_eq := by
    have hpref : prefixTuple L n = fun ω (i : Fin (n + 1)) => L i.val ω := rfl
    rw [hpref, ← blockLaw_def, ← blockLaw_def, ← prefixLaw_def]
    exact hL.permute σ

/-- Finite exchangeability `ExchangeableAt μ L (n + 1)` of a measurable tuple is equivalent to
joint distribution invariance `(L_{σ(1)}, …, L_{σ(n+1)}) =^d (L_1, …, L_{n+1})` for all
permutations `σ : Equiv.Perm (Fin (n + 1))` (Section 1, lines 48–51). -/
theorem exchangeableAt_iff_forall_identDistrib_perm {μ : Measure Ω} {L : ℕ → Ω → α} {n : ℕ}
    (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ) :
    ExchangeableAt μ L (n + 1) ↔
      ∀ σ : Equiv.Perm (Fin (n + 1)),
        IdentDistrib (fun ω (i : Fin (n + 1)) => L (σ i).val ω) (prefixTuple L n) μ μ := by
  refine ⟨fun hL σ => identDistrib_perm_of_exchangeableAt hL hmeas σ, fun h σ => ?_⟩
  rw [prefixLaw_def, blockLaw_def, blockLaw_def]
  exact (h σ).map_eq

end Exchangeability

/-! ### 2. Deterministic Rank Count Combinatorics for Lemma 1 -/

section DeterministicRank

/-- For a tuple `x : Fin (n + 1) → ℝ` and coordinate `k : Fin (n + 1)`, `tupleRankCount x k` is
the number of coordinates `i ∈ Fin (n + 1)` such that `x i ≥ x k`:
$$u_k(x) = \#\{i \in \{1, \ldots, n + 1\} : x_i \ge x_k\}.$$ -/
def tupleRankCount {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 1) => x k ≤ x i).card

theorem tupleRankCount_def {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tupleRankCount x k = (Finset.univ.filter fun i : Fin (n + 1) => x k ≤ x i).card :=
  rfl

/-- Every coordinate `k` compares against itself (`x k ≤ x k`), so `1 ≤ tupleRankCount x k`. -/
theorem one_le_tupleRankCount {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    1 ≤ tupleRankCount x k := by
  refine Finset.card_pos.mpr ⟨k, ?_⟩
  simp

/-- The rank count `tupleRankCount x k` never exceeds the tuple length `n + 1`. -/
theorem tupleRankCount_le {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tupleRankCount x k ≤ n + 1 := by
  rw [tupleRankCount_def]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) (fun i => x k ≤ x i)).trans_eq
    (by simp)

/-- Normalized rank ratio `u_k(x) / (n + 1)` on a deterministic tuple `x : Fin (n + 1) → ℝ`. -/
def tuplePValue {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  (tupleRankCount x k : ℝ) / ((n : ℝ) + 1)

theorem tuplePValue_def {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tuplePValue x k = (tupleRankCount x k : ℝ) / ((n : ℝ) + 1) :=
  rfl

theorem tuplePValue_pos {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    0 < tuplePValue x k := by
  rw [tuplePValue]
  positivity [one_le_tupleRankCount x k]

theorem tuplePValue_le_one {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tuplePValue x k ≤ 1 := by
  rw [tuplePValue, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast tupleRankCount_le x k

/-- Permuting the tuple `x` by `σ` permutes the rank counts equivariantly:
`tupleRankCount (x ∘ σ) k = tupleRankCount x (σ k)`. -/
@[simp]
theorem tupleRankCount_comp_perm {n : ℕ} (x : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    tupleRankCount (fun i => x (σ i)) k = tupleRankCount x (σ k) := by
  simp only [tupleRankCount]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hj ⊢
    exact hj

@[simp]
theorem tuplePValue_comp_perm {n : ℕ} (x : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    tuplePValue (fun i => x (σ i)) k = tuplePValue x (σ k) := by
  simp [tuplePValue]

/-- Swapping coordinate `k` with `Fin.last n` maps the last-coordinate rank count to the `k`-th
coordinate rank count. -/
theorem tupleRankCount_swap_last {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tupleRankCount (fun i => x (Equiv.swap k (Fin.last n) i)) (Fin.last n) =
      tupleRankCount x k := by
  rw [tupleRankCount_comp_perm, Equiv.swap_apply_right]

theorem tuplePValue_swap_last {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tuplePValue (fun i => x (Equiv.swap k (Fin.last n) i)) (Fin.last n) =
      tuplePValue x k := by
  rw [tuplePValue_comp_perm, Equiv.swap_apply_right]

/-- For every tuple `x : Fin (n + 1) → ℝ` and threshold `ε ≥ 0`, the number of coordinates
`k ∈ Fin (n + 1)` with `tuplePValue x k ≤ ε` is at most `(n + 1) * ε`.
Proof: if the set `T` of such coordinates is nonempty, let `k₀ ∈ T` minimize `x` on `T`; then every
`i ∈ T` satisfies `x k₀ ≤ x i`, so `T.card ≤ tupleRankCount x k₀ ≤ (n + 1) * ε`. -/
theorem card_filter_tuplePValue_le_le {n : ℕ} (x : Fin (n + 1) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Finset.univ.filter fun k : Fin (n + 1) => tuplePValue x k ≤ ε).card : ℕ) : ℝ) ≤
      ((n : ℝ) + 1) * ε := by
  set T : Finset (Fin (n + 1)) := Finset.univ.filter fun k : Fin (n + 1) => tuplePValue x k ≤ ε
  by_cases hT : T.Nonempty
  · obtain ⟨k₀, hk₀T, hk₀_min⟩ := T.exists_min_image x hT
    have hsub : T ⊆ Finset.univ.filter fun i : Fin (n + 1) => x k₀ ≤ x i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk₀_min i hi
    have hcard_nat : T.card ≤ tupleRankCount x k₀ := Finset.card_le_card hsub
    have hcard_real : (T.card : ℝ) ≤ (tupleRankCount x k₀ : ℝ) := by exact_mod_cast hcard_nat
    have hk₀_le : tuplePValue x k₀ ≤ ε := (Finset.mem_filter.mp hk₀T).2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hrank_le : (tupleRankCount x k₀ : ℝ) ≤ ((n : ℝ) + 1) * ε := by
      rw [tuplePValue, div_le_iff₀ hpos] at hk₀_le
      linarith
    exact hcard_real.trans hrank_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.cast_zero]
    positivity

/-- For every tuple `x : Fin (n + 1) → ℝ` and every `ε ∈ [0, 1]`, at least `(n + 1) * (1 - ε)`
coordinates `k ∈ Fin (n + 1)` satisfy `tuplePValue x k > ε`. -/
theorem card_filter_tuplePValue_gt_ge {n : ℕ} (x : Fin (n + 1) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((n : ℝ) + 1) * (1 - ε) ≤
      (((Finset.univ.filter fun k : Fin (n + 1) => ε < tuplePValue x k).card : ℕ) : ℝ) := by
  have hpart :
      (Finset.univ.filter fun k : Fin (n + 1) => ε < tuplePValue x k).card +
        (Finset.univ.filter fun k : Fin (n + 1) => tuplePValue x k ≤ ε).card = n + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun k => ε < tuplePValue x k)
    simpa [not_lt] using h
  have hpart_real :
      (((Finset.univ.filter fun k : Fin (n + 1) => ε < tuplePValue x k).card : ℕ) : ℝ) +
        (((Finset.univ.filter fun k : Fin (n + 1) => tuplePValue x k ≤ ε).card : ℕ) : ℝ) =
          (n : ℝ) + 1 := by
    exact_mod_cast hpart
  have hle := card_filter_tuplePValue_le_le x hε
  linarith

/-- Measurability of `tupleRankCount · k` on `(Fin (n + 1) → ℝ)`. -/
theorem measurable_tupleRankCount {n : ℕ} (k : Fin (n + 1)) :
    Measurable fun x : Fin (n + 1) → ℝ => tupleRankCount x k := by
  classical
  have h_eq :
      (fun x : Fin (n + 1) → ℝ => tupleRankCount x k) =
        fun x => ∑ i : Fin (n + 1), if x k ≤ x i then 1 else 0 := by
    funext x
    rw [tupleRankCount_def, Finset.card_filter]
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact isClosed_le (continuous_apply k) (continuous_apply i) |>.measurableSet

/-- Measurability of `tuplePValue · k` on `(Fin (n + 1) → ℝ)`. -/
theorem measurable_tuplePValue {n : ℕ} (k : Fin (n + 1)) :
    Measurable fun x : Fin (n + 1) → ℝ => tuplePValue x k := by
  unfold tuplePValue
  exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_tupleRankCount k)).div_const _

end DeterministicRank

/-! ### 3. Conformal Rank Statistic $U$ and Proof of Lemma 1 -/

section ConformalLemma

/-- Coordinate-indexed conformal rank count
$$U_k(\omega) = \#\{i \in \{1, \ldots, n + 1\} : L_i(\omega) \ge L_k(\omega)\}.$$ -/
def conformalRankCountAt (L : ℕ → Ω → ℝ) (n : ℕ) (k : Fin (n + 1)) (ω : Ω) : ℕ :=
  tupleRankCount (prefixTuple L n ω) k

/-- The conformal rank statistic $U$ of Lemma 1 (`\label{CP_lemma}`, Section 1, line 59):
$$U(\omega) = \#\{i \in \{1, \ldots, n + 1\} : L_i(\omega) \ge L_{n+1}(\omega)\}.$$ -/
def conformalRankCount (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  conformalRankCountAt L n (Fin.last n) ω

theorem conformalRankCount_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    conformalRankCount L n ω =
      (Finset.univ.filter fun i : Fin (n + 1) => L n ω ≤ L i.val ω).card :=
  rfl

/-- Coordinate-indexed empirical conformal p-value $U_k(\omega) / (n + 1)$. -/
def conformalPValueAt (L : ℕ → Ω → ℝ) (n : ℕ) (k : Fin (n + 1)) (ω : Ω) : ℝ :=
  tuplePValue (prefixTuple L n ω) k

/-- Empirical conformal p-value $U(\omega) / (n + 1)$ of Lemma 1 (`\label{CP_lemma}`, line 63). -/
def conformalPValue (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  conformalPValueAt L n (Fin.last n) ω

theorem conformalPValue_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    conformalPValue L n ω = (conformalRankCount L n ω : ℝ) / ((n : ℝ) + 1) :=
  rfl

@[simp]
theorem conformalRankCountAt_last (L : ℕ → Ω → ℝ) (n : ℕ) :
    conformalRankCountAt L n (Fin.last n) = conformalRankCount L n :=
  rfl

@[simp]
theorem conformalPValueAt_last (L : ℕ → Ω → ℝ) (n : ℕ) :
    conformalPValueAt L n (Fin.last n) = conformalPValue L n :=
  rfl

theorem one_le_conformalRankCount (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    1 ≤ conformalRankCount L n ω :=
  one_le_tupleRankCount (prefixTuple L n ω) (Fin.last n)

theorem conformalRankCount_le (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    conformalRankCount L n ω ≤ n + 1 :=
  tupleRankCount_le (prefixTuple L n ω) (Fin.last n)

theorem conformalPValue_pos (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 < conformalPValue L n ω :=
  tuplePValue_pos (prefixTuple L n ω) (Fin.last n)

theorem conformalPValue_le_one (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    conformalPValue L n ω ≤ 1 :=
  tuplePValue_le_one (prefixTuple L n ω) (Fin.last n)

variable [MeasurableSpace Ω]

theorem aemeasurable_conformalRankCountAt {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ) (k : Fin (n + 1)) :
    AEMeasurable (conformalRankCountAt L n k) μ :=
  (measurable_tupleRankCount k).comp_aemeasurable (AEMeasurable.of_eval hmeas)

theorem aemeasurable_conformalPValueAt {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ) (k : Fin (n + 1)) :
    AEMeasurable (conformalPValueAt L n k) μ :=
  (measurable_tuplePValue k).comp_aemeasurable (AEMeasurable.of_eval hmeas)

theorem aemeasurable_conformalPValue {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ) :
    AEMeasurable (conformalPValue L n) μ :=
  aemeasurable_conformalPValueAt hmeas (Fin.last n)

/-- Under `ExchangeableAt μ L (n + 1)`, every coordinate rank statistic `conformalRankCountAt L n k`
is identically distributed with `conformalRankCount L n`. -/
theorem identDistrib_conformalRankCountAt {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hL : ExchangeableAt μ L (n + 1)) (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ)
    (k : Fin (n + 1)) :
    IdentDistrib (conformalRankCountAt L n k) (conformalRankCount L n) μ μ := by
  have hperm := identDistrib_perm_of_exchangeableAt hL hmeas (Equiv.swap k (Fin.last n))
  have hcomp := hperm.comp (measurable_tupleRankCount (Fin.last n))
  have hfst :
      ((fun x : Fin (n + 1) → ℝ => tupleRankCount x (Fin.last n)) ∘
        fun ω (i : Fin (n + 1)) => L (Equiv.swap k (Fin.last n) i).val ω) =
        conformalRankCountAt L n k := by
    funext ω
    exact tupleRankCount_swap_last (prefixTuple L n ω) k
  have hsnd :
      ((fun x : Fin (n + 1) → ℝ => tupleRankCount x (Fin.last n)) ∘ prefixTuple L n) =
        conformalRankCount L n :=
    rfl
  rwa [hfst, hsnd] at hcomp

/-- Under `ExchangeableAt μ L (n + 1)`, every coordinate p-value `conformalPValueAt L n k` is
identically distributed with `conformalPValue L n`. -/
theorem identDistrib_conformalPValueAt {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hL : ExchangeableAt μ L (n + 1)) (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ)
    (k : Fin (n + 1)) :
    IdentDistrib (conformalPValueAt L n k) (conformalPValue L n) μ μ := by
  have hperm := identDistrib_perm_of_exchangeableAt hL hmeas (Equiv.swap k (Fin.last n))
  have hcomp := hperm.comp (measurable_tuplePValue (Fin.last n))
  have hfst :
      ((fun x : Fin (n + 1) → ℝ => tuplePValue x (Fin.last n)) ∘
        fun ω (i : Fin (n + 1)) => L (Equiv.swap k (Fin.last n) i).val ω) =
        conformalPValueAt L n k := by
    funext ω
    exact tuplePValue_swap_last (prefixTuple L n ω) k
  have hsnd :
      ((fun x : Fin (n + 1) → ℝ => tuplePValue x (Fin.last n)) ∘ prefixTuple L n) =
        conformalPValue L n :=
    rfl
  rwa [hfst, hsnd] at hcomp

/-- Under `ExchangeableAt μ L (n + 1)`, the tail probability `P{U_k / (n + 1) > ε}` is independent
of the coordinate `k`. -/
theorem measureReal_conformalPValueAt_gt_eq {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hL : ExchangeableAt μ L (n + 1)) (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ)
    (k : Fin (n + 1)) (ε : ℝ) :
    μ.real {ω | ε < conformalPValueAt L n k ω} =
      μ.real {ω | ε < conformalPValue L n ω} := by
  have hid := identDistrib_conformalPValueAt hL hmeas k
  have hm : MeasurableSet (Set.Ioi ε) := measurableSet_Ioi
  have hμ_eq :
      μ ((conformalPValueAt L n k) ⁻¹' Set.Ioi ε) =
        μ ((conformalPValue L n) ⁻¹' Set.Ioi ε) :=
    hid.measure_mem_eq hm
  exact congrArg ENNReal.toReal hμ_eq

/-- **Lemma 1** (`\label{CP_lemma}`, Section 1, lines 56–66):
Suppose $L_1, \ldots, L_{n+1}$ are exchangeable random variables and
$U = \#\{i \in \{1, \ldots, n+1\} : L_i \ge L_{n+1}\}$. Then for all $\epsilon \in [0, 1]$,
$$P\left\{\frac{U}{n + 1} > \epsilon\right\} \ge 1 - \epsilon.$$ -/
theorem measure_conformalPValue_gt_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (_hε₁ : ε ≤ 1) :
    1 - ε ≤ μ.real {ω | ε < conformalPValue L n ω} := by
  classical
  let ind (k : Fin (n + 1)) (ω : Ω) : ℝ :=
    if ε < conformalPValueAt L n k ω then 1 else 0
  have hind_eq (k : Fin (n + 1)) :
      ind k = Set.indicator {ω | ε < conformalPValueAt L n k ω} (fun _ => (1 : ℝ)) := by
    funext ω
    simp [ind, Set.indicator_apply]
  have hnull (k : Fin (n + 1)) :
      NullMeasurableSet {ω | ε < conformalPValueAt L n k ω} μ :=
    (aemeasurable_conformalPValueAt hmeas k).nullMeasurable measurableSet_Ioi
  have hint (k : Fin (n + 1)) : Integrable (ind k) μ := by
    rw [hind_eq k]
    exact (integrable_const (1 : ℝ)).indicator₀ (hnull k)
  have hint_val (k : Fin (n + 1)) :
      ∫ ω, ind k ω ∂μ = μ.real {ω | ε < conformalPValue L n ω} := by
    rw [hind_eq k, integral_indicator₀ (hnull k), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_conformalPValueAt_gt_eq hL hmeas k ε]
  have hsum_int :
      ∫ ω, (∑ k : Fin (n + 1), ind k ω) ∂μ =
        ((n : ℝ) + 1) * μ.real {ω | ε < conformalPValue L n ω} := by
    rw [integral_finsetSum Finset.univ (fun k _ => hint k)]
    simp [hint_val, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpt (ω : Ω) :
      ((n : ℝ) + 1) * (1 - ε) ≤ ∑ k : Fin (n + 1), ind k ω := by
    have hsum_card :
        (∑ k : Fin (n + 1), ind k ω) =
          (((Finset.univ.filter fun k : Fin (n + 1) =>
            ε < tuplePValue (prefixTuple L n ω) k).card : ℕ) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [ind, conformalPValueAt]
      split_ifs with h <;> simp [h]
    rw [hsum_card]
    exact card_filter_tuplePValue_gt_ge (prefixTuple L n ω) hε₀
  have hint_le :
      ((n : ℝ) + 1) * (1 - ε) ≤ ∫ ω, (∑ k : Fin (n + 1), ind k ω) ∂μ := by
    have hconst :
        ∫ _ : Ω, ((n : ℝ) + 1) * (1 - ε) ∂μ = ((n : ℝ) + 1) * (1 - ε) := by
      simp
    rw [← hconst]
    exact integral_mono (integrable_const _)
      (integrable_finsetSum Finset.univ fun k _ => hint k) hpt
  rw [hsum_int] at hint_le
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact le_of_mul_le_mul_left hint_le hpos

/-- Infinite-sequence specialization of **Lemma 1**: if `L : ℕ → Ω → ℝ` is an
exchangeable sequence (`TauCeti.Probability.Exchangeable μ L`), then
$P\{U / (n + 1) > \epsilon\} \ge 1 - \epsilon$ for all $\epsilon \in [0, 1]$. -/
theorem measure_conformalPValue_gt_ge_of_exchangeable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} (hL : Exchangeable μ L) (hmeas : ∀ i, AEMeasurable (L i) μ)
    (n : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    1 - ε ≤ μ.real {ω | ε < conformalPValue L n ω} :=
  measure_conformalPValue_gt_ge (hL.exchangeableAt (n + 1)) (fun i => hmeas i.val) hε₀ hε₁

end ConformalLemma

/-! ### 4. E-Test Statistics and Markov's Inequality (Section 1, lines 70–80) -/

section ETestMarkov

variable [MeasurableSpace Ω]

/-- A real-valued random variable `E : Ω → ℝ` is an **e-test statistic** (or e-variable) under `μ`
if it is almost everywhere non-negative, integrable, and has expectation $\mathbf{E}[E] \le 1$
(Section 1, lines 74–75). -/
structure IsETestStatistic (μ : Measure Ω) (E : Ω → ℝ) : Prop where
  nonneg_ae : 0 ≤ᵐ[μ] E
  integrable : Integrable E μ
  integral_le_one : ∫ ω, E ω ∂μ ≤ 1

/-- **Markov's inequality for e-test statistics** (Section 1, unnumbered display, lines 74–79):
if $E$ is a non-negative integrable random variable with $\mathbf{E}(E) \le 1$, then for every
$\alpha > 0$,
$$P(E \ge 1 / \alpha) \le \alpha.$$ -/
theorem measure_ge_inv_le_of_integral_le_one {μ : Measure Ω} {E : Ω → ℝ}
    (hE_nonneg : 0 ≤ᵐ[μ] E) (hE_int : Integrable E μ) (hE_le : ∫ ω, E ω ∂μ ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    μ.real {ω | 1 / α ≤ E ω} ≤ α := by
  have hmarkov : (1 / α) * μ.real {ω | 1 / α ≤ E ω} ≤ ∫ ω, E ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hE_nonneg hE_int (1 / α)
  have h1 : (1 / α) * μ.real {ω | 1 / α ≤ E ω} ≤ 1 := hmarkov.trans hE_le
  have h2 := mul_le_mul_of_nonneg_left h1 hα.le
  rwa [← mul_assoc, mul_one_div_cancel hα.ne', one_mul, mul_one] at h2

/-- Dot-notation Markov bound for an `IsETestStatistic`: $P(E \ge 1 / \alpha) \le \alpha$ for all
$\alpha > 0$. -/
theorem IsETestStatistic.measure_ge_inv_le {μ : Measure Ω} {E : Ω → ℝ}
    (hE : IsETestStatistic μ E) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | 1 / α ≤ E ω} ≤ α :=
  measure_ge_inv_le_of_integral_le_one hE.nonneg_ae hE.integrable hE.integral_le_one hα

/-- Numerical example from Section 1 (line 79): if $E$ is a non-negative random variable with
$\mathbf{E}(E) \le 1$ and $\alpha = 0.05 = 1 / 20$, then the event $E \ge 20$ has probability at
most $0.05 = 5\%$. -/
theorem measure_ge_twenty_le_of_integral_le_one {μ : Measure Ω} {E : Ω → ℝ}
    (hE_nonneg : 0 ≤ᵐ[μ] E) (hE_int : Integrable E μ) (hE_le : ∫ ω, E ω ∂μ ≤ 1) :
    μ.real {ω | 20 ≤ E ω} ≤ (5 : ℝ) / 100 := by
  have h := measure_ge_inv_le_of_integral_le_one hE_nonneg hE_int hE_le
    (α := (5 : ℝ) / 100) (by norm_num)
  have h20 : (1 : ℝ) / ((5 : ℝ) / 100) = 20 := by norm_num
  rwa [h20] at h

end ETestMarkov

end Papers.arxiv_2403_19082
