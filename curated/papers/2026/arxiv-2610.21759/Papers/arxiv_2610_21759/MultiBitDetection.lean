module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Meng He, Chuan Huang, Hengtao He,
   Shenghui Song, Jun Zhang, Khaled B. Letaief, "Model-Driven Deep Learning for Distributed
   Detection with Low-Bit Quantization", arXiv:2610.21759 (v1),
   https://arxiv.org/abs/2610.21759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2610_21759.TreeQuantizer

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card

/-!
# Multi-Bit Multinomial MAPDEP, Bhattacharyya Surrogate, and Analytical MAP Detector

Formalizes Section IV.A–B (`sec:multi_bit`, `subsec:multibit_detector`) and Appendix E
(`append:th_multibit_mean_fusion`) of *Model-Driven Deep Learning for Distributed Detection with
Low-Bit Quantization* (`arXiv:2610.21759v1`).

## Main declarations

* `Papers.«arxiv-2610.21759».countSimplex`, `Papers.«arxiv-2610.21759».card_countSimplex`:
  the count-vector simplex $\mathcal{N} = \{\mathbf{n} \in \mathbb{N}^L \mid \sum_l n_l = K\}$ and
  its combinatorial cardinality $|\mathcal{N}| = \binom{K + L - 1}{L - 1}$.
* `Papers.«arxiv-2610.21759».multinomialLikelihood`, `Papers.«arxiv-2610.21759».levelCountVec`,
  `Papers.«arxiv-2610.21759».card_levelCountVec_fiber`,
  `Papers.«arxiv-2610.21759».multibitMapdep`,
  `Papers.«arxiv-2610.21759».mapdep_multibit_eq_count_sum`:
  multinomial likelihood (`\eqref{eq:likelihood_multi}`), exact fiber cardinality of sensor level
  count vectors, and reduction of the joint $K$-sensor MAPDEP to a sum over $\mathcal{N}$
  (`\eqref{eq:multi_bit_MAPDEP}`).
* `Papers.«arxiv-2610.21759».multibitMapdep_le_chernoff`,
  `Papers.«arxiv-2610.21759».multibitMapdep_le_bhattacharyya`:
  general Chernoff upper bound (`\eqref{eq:chernoff_general_multi}`) and closed-form
  Bhattacharyya surrogate bound (`\eqref{eq:multibit_loss}`).
* `Papers.«arxiv-2610.21759».oneHotVec`, `Papers.«arxiv-2610.21759».codewordOneHotVec`,
  `Papers.«arxiv-2610.21759».meanOneHotVec`, `Papers.«arxiv-2610.21759».meanOneHotMAPDEP`,
  `Papers.«arxiv-2610.21759».multibit_mean_fusion_opt`:
  one-hot encoding (`\eqref{eq:one_hot_encoding}`), mean one-hot statistic $\bar{\mathbf{v}}$, and
  Theorem 2 (`th:multibit_mean_fusion`, `\eqref{eq:multi_bit_error_prob}`) showing that mean
  one-hot fusion preserves the exact minimum detection error probability.
* `Papers.«arxiv-2610.21759».multibitMapPosterior`,
  `Papers.«arxiv-2610.21759».multibitMapPosterior_eq_bayes`,
  `Papers.«arxiv-2610.21759».multibitLogPosteriorOdds`,
  `Papers.«arxiv-2610.21759».multibitLogPosteriorOddsMean`,
  `Papers.«arxiv-2610.21759».multibitLogPosteriorOdds_nonneg_iff`,
  `Papers.«arxiv-2610.21759».multibitAnalyticalMapRule`:
  simplified analytical MAP posterior (`\eqref{eq:multibit_MAP_posterior}`), log-posterior odds
  (`\eqref{eq:multibit_analytical_MAP_LLR}`), and equivalence of the analytical log-odds detector
  (`\eqref{eq:multibit_analytical_MAP_rule}`) with the exact MAP decision rule.

## Source correspondence

* `\label{eq:likelihood_multi}`: `Papers.«arxiv-2610.21759».multinomialLikelihood`.
* `\label{eq:multi_bit_MAPDEP}`: `Papers.«arxiv-2610.21759».multibitMapdep`,
  `Papers.«arxiv-2610.21759».mapdep_multibit_eq_count_sum`.
* `\label{eq:chernoff_general_multi}`: `Papers.«arxiv-2610.21759».multibitMapdep_le_chernoff`.
* `\label{eq:bhatt_bound_multi_step1}` & `\label{eq:multibit_loss}`:
  `Papers.«arxiv-2610.21759».multibitMapdep_le_bhattacharyya`.
* `\label{eq:one_hot_encoding}`: `Papers.«arxiv-2610.21759».oneHotVec`,
  `Papers.«arxiv-2610.21759».codewordOneHotVec`, `Papers.«arxiv-2610.21759».meanOneHotVec`.
* `\label{th:multibit_mean_fusion}` & `\label{eq:multi_bit_error_prob}`:
  `Papers.«arxiv-2610.21759».multibit_mean_fusion_opt`.
* `\label{eq:multibit_MAP_posterior}`: `Papers.«arxiv-2610.21759».multibitMapPosterior`,
  `Papers.«arxiv-2610.21759».multibitMapPosterior_eq_bayes`.
* `\label{eq:multibit_analytical_MAP_LLR}` & `\label{eq:multibit_analytical_MAP_rule}`:
  `Papers.«arxiv-2610.21759».multibitLogPosteriorOdds`,
  `Papers.«arxiv-2610.21759».multibitLogPosteriorOddsMean`,
  `Papers.«arxiv-2610.21759».multibitLogPosteriorOdds_nonneg_iff`,
  `Papers.«arxiv-2610.21759».multibitAnalyticalMapRule`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2610_21759

/-! ### Count-vector simplex, multinomial likelihood, and multi-bit MAPDEP -/

section CountSimplexAndMultinomial

/-- Simplex $\mathcal{N} = \{\mathbf{n} \in \mathbb{N}^L \mid \sum_{l=0}^{L-1} n_l = K\}$ of
valid quantization-level count vectors for `K` sensors and `L` levels (`Section IV.A`). -/
def countSimplex (L K : ℕ) : Finset (Fin L → ℕ) :=
  Finset.piAntidiag Finset.univ K

@[simp]
lemma mem_countSimplex {L K : ℕ} {n : Fin L → ℕ} :
    n ∈ countSimplex L K ↔ ∑ l : Fin L, n l = K := by
  simp [countSimplex]

/-- Cardinality of the count-vector simplex (`Section IV.A`):
$|\mathcal{N}| = \binom{K + L - 1}{L - 1}$ for $L \ge 1$. -/
theorem card_countSimplex {L K : ℕ} (hL : 0 < L) :
    (countSimplex L K).card = Nat.choose (K + L - 1) (L - 1) := by
  rw [countSimplex, ← Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin L)) K,
    Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hle : K ≤ L + K - 1 := by omega
  have hsub : L + K - 1 - K = L - 1 := by omega
  have hcomm : L + K - 1 = K + L - 1 := by omega
  rw [← Nat.choose_symm hle, hsub, hcomm]

/-- Multinomial likelihood $p(\mathbf{n} \mid H_i) = \frac{K!}{\prod_{l=0}^{L-1} n_l!}
\prod_{l=0}^{L-1} \gamma_l(H_i)^{n_l}$ of observing count vector `n` under marginal PMF `γ`
(`\eqref{eq:likelihood_multi}`). -/
def multinomialLikelihood {L : ℕ} (_K : ℕ) (γ : Fin L → ℝ) (n : Fin L → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ l) ^ (n l)

lemma multinomialLikelihood_def {L : ℕ} (K : ℕ) (γ : Fin L → ℝ) (n : Fin L → ℕ) :
    multinomialLikelihood K γ n =
      (Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ l) ^ (n l) :=
  rfl

lemma multinomialLikelihood_nonneg {L : ℕ} (K : ℕ) {γ : Fin L → ℝ} (hγ : ∀ l, 0 ≤ γ l)
    (n : Fin L → ℕ) : 0 ≤ multinomialLikelihood K γ n :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hγ l) _)

lemma multinomialLikelihood_pos {L : ℕ} (K : ℕ) {γ : Fin L → ℝ} (hγ : ∀ l, 0 < γ l)
    (n : Fin L → ℕ) : 0 < multinomialLikelihood K γ n :=
  mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))
    (Finset.prod_pos fun l _ ↦ pow_pos (hγ l) _)

/-- Normalization of the multinomial distribution over the count-vector simplex: if `γ` is a
probability vector, then $\sum_{\mathbf{n} \in \mathcal{N}} p(\mathbf{n} \mid H_i) = 1$. -/
theorem sum_multinomialLikelihood_eq_one {L K : ℕ} {γ : Fin L → ℝ} (hγ : IsProbVec γ) :
    ∑ n ∈ countSimplex L K, multinomialLikelihood K γ n = 1 := by
  simp only [countSimplex, multinomialLikelihood]
  rw [← Finset.sum_pow_eq_sum_piAntidiag Finset.univ γ K, hγ.2, one_pow]

/-- Count vector $\mathbf{n}(\mathbf{B}) \in \mathbb{N}^L$ recording the number of sensors
outputting each quantization level `l : Fin L` in a `K`-sensor tuple `B : Fin K → Fin L`. -/
def levelCountVec {L K : ℕ} (B : Fin K → Fin L) (l : Fin L) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ B k = l).card

lemma levelCountVec_def {L K : ℕ} (B : Fin K → Fin L) (l : Fin L) :
    levelCountVec B l = (Finset.univ.filter fun k : Fin K ↦ B k = l).card :=
  rfl

/-- Every sensor level tuple `B : Fin K → Fin L` induces a count vector in `countSimplex L K`. -/
theorem levelCountVec_mem_countSimplex {L K : ℕ} (B : Fin K → Fin L) :
    levelCountVec B ∈ countSimplex L K := by
  rw [mem_countSimplex]
  have h := Finset.card_eq_sum_card_fiberwise (f := B) (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin L))) (fun k _ ↦ Finset.mem_univ (B k))
  simpa [levelCountVec] using h.symm

/-- Factorization of the conditionally i.i.d. joint message probability in terms of the count
vector (`Appendix E`): $p(\mathbf{B} \mid H_i) = \prod_{l=0}^{L-1} \gamma_l(H_i)^{n_l}$. -/
theorem iidProbVec_eq_prod_pow {L K : ℕ} (γ : Fin L → ℝ) (B : Fin K → Fin L) :
    iidProbVec K γ B = ∏ l : Fin L, (γ l) ^ (levelCountVec B l) := by
  rw [iidProbVec_def, ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin L))) (g := B) (fun k _ ↦ Finset.mem_univ (B k))
    (fun k ↦ γ (B k))]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hconst :
      ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ B k = l), γ (B k) =
        ∏ _k ∈ Finset.univ.filter (fun k : Fin K ↦ B k = l), γ l :=
    Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hconst, Finset.prod_const, levelCountVec]

private lemma levelCountVec_cons {L m : ℕ} (l₀ : Fin L) (B' : Fin m → Fin L) (l : Fin L) :
    levelCountVec (Fin.cons l₀ B') l = (if l₀ = l then 1 else 0) + levelCountVec B' l := by
  simp only [levelCountVec, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma update_dec_mem_countSimplex {L m : ℕ} {n : Fin L → ℕ}
    (hn : n ∈ countSimplex L (m + 1)) {l₀ : Fin L} (hl₀ : 1 ≤ n l₀) :
    Function.update n l₀ (n l₀ - 1) ∈ countSimplex L m := by
  rw [mem_countSimplex] at hn ⊢
  have hsum := Finset.add_sum_erase Finset.univ (Function.update n l₀ (n l₀ - 1))
    (Finset.mem_univ l₀)
  have herase :
      ∑ l ∈ Finset.univ.erase l₀, Function.update n l₀ (n l₀ - 1) l =
        ∑ l ∈ Finset.univ.erase l₀, n l :=
    Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ n
  have hsum_orig := Finset.add_sum_erase Finset.univ n (Finset.mem_univ l₀)
  rw [Function.update_self, herase] at hsum
  omega

private lemma sum_multinomial_update_dec {L m : ℕ} {n : Fin L → ℕ}
    (hn : n ∈ countSimplex L (m + 1)) :
    ∑ l₀ ∈ Finset.univ.filter (fun l : Fin L ↦ 1 ≤ n l),
        Nat.multinomial Finset.univ (Function.update n l₀ (n l₀ - 1)) =
      Nat.multinomial Finset.univ n := by
  rw [mem_countSimplex] at hn
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun l _ ↦ Nat.factorial_pos (n l))
  rw [Nat.multinomial_spec, hn, Finset.mul_sum]
  have hterm :
      ∀ l₀ ∈ Finset.univ.filter (fun l : Fin L ↦ 1 ≤ n l),
        (∏ l : Fin L, Nat.factorial (n l)) *
            Nat.multinomial Finset.univ (Function.update n l₀ (n l₀ - 1)) =
          n l₀ * m.factorial := by
    intro l₀ hl₀
    have hge : 1 ≤ n l₀ := (Finset.mem_filter.mp hl₀).2
    have hsplit_prod :
        ∏ l : Fin L, Nat.factorial (n l) =
          n l₀ * ∏ l : Fin L, Nat.factorial (Function.update n l₀ (n l₀ - 1) l) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), Function.update_self]
      have herase :
          ∏ l ∈ Finset.univ.erase l₀, Nat.factorial (n l) =
            ∏ l ∈ Finset.univ.erase l₀, Nat.factorial (Function.update n l₀ (n l₀ - 1) l) :=
        Finset.prod_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n l₀ ≠ 0)
      have hfac : Nat.factorial (n l₀) = n l₀ * Nat.factorial (n l₀ - 1) := by
        rw [hd, Nat.factorial_succ, Nat.succ_sub_one]
      rw [herase, hfac, mul_assoc]
    have hmem_upd := update_dec_mem_countSimplex (mem_countSimplex.mpr hn) hge
    rw [mem_countSimplex] at hmem_upd
    rw [hsplit_prod, mul_assoc, Nat.multinomial_spec, hmem_upd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hsum_filter :
      ∑ l₀ ∈ Finset.univ.filter (fun l : Fin L ↦ 1 ≤ n l), n l₀ = ∑ l₀ : Fin L, n l₀ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l₀ _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    omega
  rw [hsum_filter, hn]

/-- Exact fiber cardinality (`Appendix E`): for every count vector $\mathbf{n} \in \mathcal{N}$,
the number of sensor message tuples $\mathbf{B} \in \{0, \dots, L-1\}^K$ with count vector
$\mathbf{n}$ equals the multinomial coefficient $\frac{K!}{\prod_{l=0}^{L-1} n_l!}$. -/
theorem card_levelCountVec_fiber {L K : ℕ} {n : Fin L → ℕ} (hn : n ∈ countSimplex L K) :
    ((Finset.univ : Finset (Fin K → Fin L)).filter fun B ↦ levelCountVec B = n).card =
      Nat.multinomial Finset.univ n := by
  induction K generalizing n with
  | zero =>
    rw [mem_countSimplex, Finset.sum_eq_zero_iff] at hn
    have hn0 : ∀ l : Fin L, n l = 0 := fun l ↦ hn l (Finset.mem_univ l)
    have hfilter :
        (Finset.univ : Finset (Fin 0 → Fin L)).filter (fun B ↦ levelCountVec B = n) =
          Finset.univ := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      ext l
      simp [levelCountVec, hn0 l]
    rw [hfilter, Finset.card_univ]
    simp [Nat.multinomial, hn0]
  | succ m ih =>
    let e := Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin L
    have hcard_equiv :
        ((Finset.univ : Finset (Fin (m + 1) → Fin L)).filter fun B ↦ levelCountVec B = n).card =
          ((Finset.univ : Finset (Fin L × (Fin m → Fin L))).filter
            fun p ↦ levelCountVec (Fin.cons p.1 p.2) = n).card := by
      refine Finset.card_bij (fun B _ ↦ e.symm B)
        (fun B hB ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
        change levelCountVec (e (e.symm B)) = n
        rw [Equiv.apply_symm_apply]
        exact hB
      · refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [hcard_equiv]
    have hpred :
        ∀ p : Fin L × (Fin m → Fin L),
          levelCountVec (Fin.cons p.1 p.2) = n ↔
            1 ≤ n p.1 ∧ levelCountVec p.2 = Function.update n p.1 (n p.1 - 1) := by
      intro p
      refine ⟨fun h ↦ ?_, fun ⟨hge, hupd⟩ ↦ funext fun l ↦ ?_⟩
      · have h0 := congrFun h p.1
        rw [levelCountVec_cons, ite_eq_left rfl] at h0
        refine ⟨by omega, funext fun l ↦ ?_⟩
        have hl := congrFun h l
        rw [levelCountVec_cons] at hl
        by_cases hll₀ : l = p.1
        · subst hll₀; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hll₀]
          rw [ite_eq_right (Ne.symm hll₀), zero_add] at hl
          exact hl
      · rw [levelCountVec_cons, hupd]
        by_cases hll₀ : l = p.1
        · subst hll₀; rw [ite_eq_left rfl, Function.update_self]; omega
        · rw [ite_eq_right (Ne.symm hll₀), zero_add, Function.update_of_ne hll₀]
    let validL : Finset (Fin L) := Finset.univ.filter fun l₀ ↦ 1 ≤ n l₀
    let fiberOf : Fin L → Finset (Fin L × (Fin m → Fin L)) := fun l₀ ↦
      ((Finset.univ : Finset (Fin m → Fin L)).filter
        fun B' ↦ levelCountVec B' = Function.update n l₀ (n l₀ - 1)).map
        ⟨fun B' ↦ (l₀, B'), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hdecomp :
        (Finset.univ : Finset (Fin L × (Fin m → Fin L))).filter
            (fun p ↦ levelCountVec (Fin.cons p.1 p.2) = n) =
          validL.biUnion fiberOf := by
      ext ⟨l₀, B'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred, Finset.mem_biUnion,
        validL, fiberOf, Finset.mem_map]
      exact ⟨fun ⟨hge, hupd⟩ ↦ ⟨l₀, hge, B', hupd, rfl⟩,
        fun ⟨_, hge, _, hupd, hp⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact ⟨hge, hupd⟩⟩
    have hdisj : (validL : Set (Fin L)).PairwiseDisjoint fiberOf := by
      intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro p hp₁ hp₂
      simp only [fiberOf, Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h2⟩ := hp₂
      exact hne (Prod.mk.inj h2).1.symm
    rw [hdecomp, Finset.card_biUnion hdisj]
    have hfiber_card :
        ∀ l₀ ∈ validL,
          (fiberOf l₀).card = Nat.multinomial Finset.univ (Function.update n l₀ (n l₀ - 1)) := by
      intro l₀ hl₀
      simp only [fiberOf, Finset.card_map]
      exact ih (update_dec_mem_countSimplex hn (Finset.mem_filter.mp hl₀).2)
    rw [Finset.sum_congr rfl hfiber_card, sum_multinomial_update_dec hn]

/-- Multi-bit MAP detection error probability $P_E^{\mathrm{Multi}}$ evaluated over the
count-vector simplex $\mathcal{N}$ (`\eqref{eq:multi_bit_MAPDEP}`). -/
def multibitMapdep (L K : ℕ) (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ) : ℝ :=
  ∑ n ∈ countSimplex L K,
    min (π₀ * multinomialLikelihood K γ₀ n) (π₁ * multinomialLikelihood K γ₁ n)

lemma multibitMapdep_def (L K : ℕ) (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ) :
    multibitMapdep L K π₀ π₁ γ₀ γ₁ =
      ∑ n ∈ countSimplex L K,
        min (π₀ * multinomialLikelihood K γ₀ n) (π₁ * multinomialLikelihood K γ₁ n) :=
  rfl

/-- Exact reduction of the joint $K$-sensor MAPDEP under conditionally i.i.d. multi-bit
quantization to the count-vector simplex sum (`\eqref{eq:multi_bit_MAPDEP}`). -/
theorem mapdep_multibit_eq_count_sum {L K : ℕ} (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ) :
    mapDetectionErrorProb π₀ π₁ (iidProbVec K γ₀) (iidProbVec K γ₁) =
      multibitMapdep L K π₀ π₁ γ₀ γ₁ := by
  rw [mapDetectionErrorProb_def, multibitMapdep,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := countSimplex L K)
      (g := levelCountVec) (fun B _ ↦ levelCountVec_mem_countSimplex B)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hconst :
      ∑ B ∈ Finset.univ.filter (fun B : Fin K → Fin L ↦ levelCountVec B = n),
          min (π₀ * iidProbVec K γ₀ B) (π₁ * iidProbVec K γ₁ B) =
        ∑ _B ∈ Finset.univ.filter (fun B : Fin K → Fin L ↦ levelCountVec B = n),
          min (π₀ * ∏ l : Fin L, (γ₀ l) ^ (n l)) (π₁ * ∏ l : Fin L, (γ₁ l) ^ (n l)) := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [iidProbVec_eq_prod_pow, iidProbVec_eq_prod_pow, (Finset.mem_filter.mp hB).2]
  rw [hconst, Finset.sum_const, card_levelCountVec_fiber hn, nsmul_eq_mul]
  simp only [multinomialLikelihood, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), ← mul_assoc,
    mul_comm (Nat.multinomial Finset.univ n : ℝ)]

end CountSimplexAndMultinomial

/-! ### Chernoff and Bhattacharyya upper-bound surrogates -/

section ChernoffAndBhattacharyya

private lemma min_le_rpow_mul_rpow {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    min a b ≤ a ^ lam * b ^ (1 - lam) := by
  by_cases h0 : lam = 0
  · subst h0; simp [min_le_right a b]
  by_cases h1 : lam = 1
  · subst h1; simp [min_le_left a b]
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne hlam1 h1)
  by_cases ha0 : a = 0
  · subst ha0; rw [min_eq_left hb, Real.zero_rpow (ne_of_gt hlam_pos), zero_mul]
  by_cases hb0 : b = 0
  · subst hb0; rw [min_eq_right ha, Real.zero_rpow (ne_of_gt h1lam_pos), mul_zero]
  let m := min a b
  have hm_pos : 0 < m := lt_min (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0))
  calc min a b
      = m ^ (1 : ℝ) := (Real.rpow_one m).symm
    _ = m ^ (lam + (1 - lam)) := by ring_nf
    _ = m ^ lam * m ^ (1 - lam) := Real.rpow_add hm_pos lam (1 - lam)
    _ ≤ a ^ lam * b ^ (1 - lam) :=
        mul_le_mul (Real.rpow_le_rpow (le_of_lt hm_pos) (min_le_left a b) hlam0)
          (Real.rpow_le_rpow (le_of_lt hm_pos) (min_le_right a b) (le_of_lt h1lam_pos))
          (Real.rpow_nonneg (le_of_lt hm_pos) _) (Real.rpow_nonneg ha _)

/-- General Chernoff upper bound on the multi-bit MAPDEP for any $\lambda \in [0, 1]$
(`\eqref{eq:chernoff_general_multi}`). -/
theorem multibitMapdep_le_chernoff {L K : ℕ} {π₀ π₁ : ℝ} (hπ₀ : 0 ≤ π₀) (hπ₁ : 0 ≤ π₁)
    {γ₀ γ₁ : Fin L → ℝ} (hγ₀ : ∀ l, 0 ≤ γ₀ l) (hγ₁ : ∀ l, 0 ≤ γ₁ l)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    multibitMapdep L K π₀ π₁ γ₀ γ₁ ≤
      π₀ ^ lam * π₁ ^ (1 - lam) *
        ∑ n ∈ countSimplex L K,
          (multinomialLikelihood K γ₀ n) ^ lam * (multinomialLikelihood K γ₁ n) ^ (1 - lam) := by
  rw [multibitMapdep, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hl₀ := multinomialLikelihood_nonneg K hγ₀ n
  have hl₁ := multinomialLikelihood_nonneg K hγ₁ n
  calc min (π₀ * multinomialLikelihood K γ₀ n) (π₁ * multinomialLikelihood K γ₁ n)
      ≤ (π₀ * multinomialLikelihood K γ₀ n) ^ lam *
          (π₁ * multinomialLikelihood K γ₁ n) ^ (1 - lam) :=
        min_le_rpow_mul_rpow (mul_nonneg hπ₀ hl₀) (mul_nonneg hπ₁ hl₁) hlam.1 hlam.2
    _ = π₀ ^ lam * π₁ ^ (1 - lam) *
          ((multinomialLikelihood K γ₀ n) ^ lam * (multinomialLikelihood K γ₁ n) ^ (1 - lam)) := by
        rw [Real.mul_rpow hπ₀ hl₀, Real.mul_rpow hπ₁ hl₁]; ring

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih, pow_succ]

private lemma sqrt_multinomialLikelihood_mul {L K : ℕ} {γ₀ γ₁ : Fin L → ℝ}
    (hγ₀ : ∀ l, 0 ≤ γ₀ l) (hγ₁ : ∀ l, 0 ≤ γ₁ l) (n : Fin L → ℕ) :
    Real.sqrt (multinomialLikelihood K γ₀ n) * Real.sqrt (multinomialLikelihood K γ₁ n) =
      (Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (Real.sqrt (γ₀ l * γ₁ l)) ^ (n l) := by
  have hc : 0 ≤ (Nat.multinomial Finset.univ n : ℝ) := Nat.cast_nonneg _
  rw [multinomialLikelihood, multinomialLikelihood, Real.sqrt_mul hc, Real.sqrt_mul hc,
    mul_mul_mul_comm, Real.mul_self_sqrt hc,
    ← Real.sqrt_mul (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hγ₀ l) _),
    ← Finset.prod_mul_distrib]
  have hprod : ∏ l : Fin L, (γ₀ l) ^ (n l) * (γ₁ l) ^ (n l) =
      ∏ l : Fin L, (γ₀ l * γ₁ l) ^ (n l) :=
    Finset.prod_congr rfl fun l _ ↦ (mul_pow _ _ _).symm
  rw [hprod, Real.sqrt_prod Finset.univ fun l _ ↦ pow_nonneg (mul_nonneg (hγ₀ l) (hγ₁ l)) _]
  congr 1
  exact Finset.prod_congr rfl fun l _ ↦ sqrt_pow_nonneg (mul_nonneg (hγ₀ l) (hγ₁ l)) (n l)

/-- Closed-form Bhattacharyya upper bound on the multi-bit MAPDEP (`\eqref{eq:multibit_loss}`):
$P_E^{\mathrm{Multi}} \le \sqrt{\pi_0 \pi_1} \left(\sum_{l=0}^{L-1} \sqrt{\gamma_l(H_0)
\gamma_l(H_1)}\right)^K$. -/
theorem multibitMapdep_le_bhattacharyya {L K : ℕ} {π₀ π₁ : ℝ} (hπ₀ : 0 ≤ π₀) (hπ₁ : 0 ≤ π₁)
    {γ₀ γ₁ : Fin L → ℝ} (hγ₀ : ∀ l, 0 ≤ γ₀ l) (hγ₁ : ∀ l, 0 ≤ γ₁ l) :
    multibitMapdep L K π₀ π₁ γ₀ γ₁ ≤
      Real.sqrt (π₀ * π₁) * (∑ l : Fin L, Real.sqrt (γ₀ l * γ₁ l)) ^ K := by
  have hchernoff := multibitMapdep_le_chernoff (K := K) hπ₀ hπ₁ hγ₀ hγ₁
    (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hπ₀] at hchernoff
  have hsum :
      ∑ n ∈ countSimplex L K,
          (multinomialLikelihood K γ₀ n) ^ (1 / 2 : ℝ) *
            (multinomialLikelihood K γ₁ n) ^ (1 / 2 : ℝ) =
        (∑ l : Fin L, Real.sqrt (γ₀ l * γ₁ l)) ^ K := by
    simp only [← Real.sqrt_eq_rpow, sqrt_multinomialLikelihood_mul hγ₀ hγ₁, countSimplex]
    rw [← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun l ↦ Real.sqrt (γ₀ l * γ₁ l)) K]
  rwa [hsum] at hchernoff

end ChernoffAndBhattacharyya

/-! ### One-hot encoding, mean one-hot fusion, and Theorem 2 -/

section MeanOneHotFusion

/-- Standard one-hot basis vector $\mathbf{e}_l \in \mathbb{R}^L$ with `1` at coordinate `l` and `0`
elsewhere (`\eqref{eq:one_hot_encoding}`). -/
def oneHotVec {L : ℕ} (l : Fin L) (j : Fin L) : ℝ :=
  if j = l then 1 else 0

@[simp]
lemma oneHotVec_apply {L : ℕ} (l j : Fin L) :
    oneHotVec l j = if j = l then 1 else 0 :=
  rfl

/-- One-hot encoding $\mathbf{v}_k \in \mathbb{R}^{2^M}$ of the $k$-th sensor's $M$-bit binary
codeword via its decimal quantization level index (`\eqref{eq:one_hot_encoding}`). -/
def codewordOneHotVec {M K : ℕ} (C : Fin K → Fin M → Fin 2) (k : Fin K) :
    Fin (2 ^ M) → ℝ :=
  oneHotVec (codewordToIndex (C k))

/-- Mean one-hot vector $\bar{\mathbf{v}} = \frac{1}{K} \sum_{k=1}^K \mathbf{v}_k \in
\mathbb{R}^{2^M}$ computed at the fusion center from a collection `C` of `K` binary codewords. -/
noncomputable def meanOneHotVec {M K : ℕ} (C : Fin K → Fin M → Fin 2) (l : Fin (2 ^ M)) : ℝ :=
  (∑ k : Fin K, codewordOneHotVec C k l) / K

/-- Mean one-hot vector $\bar{\mathbf{v}} = \frac{1}{K} \sum_{k=1}^K \mathbf{e}_{b_k} \in
\mathbb{R}^L$ associated with a `K`-tuple of quantization level indices `B : Fin K → Fin L`. -/
noncomputable def levelMeanOneHotVec {L K : ℕ} (B : Fin K → Fin L) (l : Fin L) : ℝ :=
  (∑ k : Fin K, oneHotVec (B k) l) / K

lemma levelMeanOneHotVec_apply {L K : ℕ} (B : Fin K → Fin L) (l : Fin L) :
    levelMeanOneHotVec B l = (levelCountVec B l : ℝ) / K := by
  simp only [levelMeanOneHotVec, oneHotVec, levelCountVec, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : B k = l
  · simp [h]
  · simp [h, Ne.symm h]

lemma meanOneHotVec_eq_levelMeanOneHotVec {M K : ℕ} (C : Fin K → Fin M → Fin 2) :
    meanOneHotVec C = levelMeanOneHotVec (fun k ↦ codewordToIndex (C k)) :=
  rfl

/-- Sufficiency equivalence (`Appendix E`): for $K \ge 1$, two sensor level tuples yield the same
mean one-hot vector $\bar{\mathbf{v}}$ if and only if they have the same count vector
$\mathbf{n}$. -/
theorem levelMeanOneHotVec_eq_iff {L K : ℕ} (hK : 0 < K) (B B' : Fin K → Fin L) :
    levelMeanOneHotVec B = levelMeanOneHotVec B' ↔ levelCountVec B = levelCountVec B' := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp only [funext_iff, levelMeanOneHotVec_apply, div_left_inj₀ hKne, Nat.cast_inj]

/-- Finite set of all realizable mean one-hot vectors $\bar{\mathbf{v}} \in \mathbb{R}^{2^M}$ for
`K` sensors and `M`-bit codewords. -/
noncomputable def meanOneHotSupport (M K : ℕ) : Finset (Fin (2 ^ M) → ℝ) :=
  Finset.univ.image (meanOneHotVec (M := M) (K := K))

/-- Class-conditional probability $p(\bar{\mathbf{v}} \mid H_i)$ induced on the mean one-hot
statistic by conditionally i.i.d. $M$-bit sensor messages (`\eqref{eq:multi_bit_error_prob}`). -/
noncomputable def meanOneHotCondProb {M K : ℕ} (γ : Fin (2 ^ M) → ℝ)
    (vbar : Fin (2 ^ M) → ℝ) : ℝ :=
  ∑ C ∈ Finset.univ.filter (fun C : Fin K → Fin M → Fin 2 ↦ meanOneHotVec C = vbar),
    iidProbVec K γ (fun k ↦ codewordToIndex (C k))

/-- Minimum MAP detection error probability $P_E(H, \bar{\mathbf{v}})$ achievable by any fusion
rule operating solely on the mean one-hot vector $\bar{\mathbf{v}}$
(`\eqref{eq:multi_bit_error_prob}`). -/
noncomputable def meanOneHotMAPDEP (M K : ℕ) (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin (2 ^ M) → ℝ) : ℝ :=
  mapDetectionErrorProb π₀ π₁
    (fun v : meanOneHotSupport M K ↦ meanOneHotCondProb (K := K) γ₀ v.1)
    (fun v : meanOneHotSupport M K ↦ meanOneHotCondProb (K := K) γ₁ v.1)

lemma meanOneHotMAPDEP_eq_sum {M K : ℕ} (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin (2 ^ M) → ℝ) :
    meanOneHotMAPDEP M K π₀ π₁ γ₀ γ₁ =
      ∑ vbar ∈ meanOneHotSupport M K,
        min (π₀ * meanOneHotCondProb (K := K) γ₀ vbar)
          (π₁ * meanOneHotCondProb (K := K) γ₁ vbar) := by
  rw [meanOneHotMAPDEP, mapDetectionErrorProb_def]
  exact Finset.sum_coe_sort (meanOneHotSupport M K) fun vbar ↦
    min (π₀ * meanOneHotCondProb (K := K) γ₀ vbar)
      (π₁ * meanOneHotCondProb (K := K) γ₁ vbar)

private lemma meanOneHotCondProb_of_count {M K : ℕ} (hK : 0 < K) (γ : Fin (2 ^ M) → ℝ)
    {n : Fin (2 ^ M) → ℕ} (hn : n ∈ countSimplex (2 ^ M) K) :
    meanOneHotCondProb (K := K) γ (fun l ↦ (n l : ℝ) / K) = multinomialLikelihood K γ n := by
  let eC : (Fin K → Fin M → Fin 2) ≃ (Fin K → Fin (2 ^ M)) :=
    Equiv.piCongrRight fun _ ↦ codewordEquivIndex M
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hfilter :
      ∀ C : Fin K → Fin M → Fin 2,
        meanOneHotVec C = (fun l ↦ (n l : ℝ) / K) ↔ levelCountVec (eC C) = n := by
    intro C
    simp only [funext_iff, meanOneHotVec_eq_levelMeanOneHotVec, levelMeanOneHotVec_apply,
      div_left_inj₀ hKne, Nat.cast_inj]
    rfl
  rw [meanOneHotCondProb]
  have hsum :
      ∑ C ∈ Finset.univ.filter (fun C : Fin K → Fin M → Fin 2 ↦ meanOneHotVec C =
          fun l ↦ (n l : ℝ) / K),
          iidProbVec K γ (fun k ↦ codewordToIndex (C k)) =
        ∑ B ∈ Finset.univ.filter (fun B : Fin K → Fin (2 ^ M) ↦ levelCountVec B = n),
          iidProbVec K γ B := by
    refine Finset.sum_bij (fun C _ ↦ eC C)
      (fun C hC ↦ by simpa [hfilter] using hC) (fun _ _ _ _ h ↦ eC.injective h)
      (fun B hB ↦ ⟨eC.symm B, by simpa [hfilter] using hB, eC.apply_symm_apply B⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  have hconst :
      ∑ B ∈ Finset.univ.filter (fun B : Fin K → Fin (2 ^ M) ↦ levelCountVec B = n),
          iidProbVec K γ B =
        ∑ _B ∈ Finset.univ.filter (fun B : Fin K → Fin (2 ^ M) ↦ levelCountVec B = n),
          ∏ l : Fin (2 ^ M), (γ l) ^ (n l) :=
    Finset.sum_congr rfl fun B hB ↦ by
      rw [iidProbVec_eq_prod_pow, (Finset.mem_filter.mp hB).2]
  rw [hconst, Finset.sum_const, card_levelCountVec_fiber hn, nsmul_eq_mul, multinomialLikelihood]

/-- **Theorem 2 (`th:multibit_mean_fusion`, `\eqref{eq:multi_bit_error_prob}`, `Appendix E`)**:
Under conditionally i.i.d. $M$-bit quantized sensor observations with $K \ge 1$, fusion using the
mean one-hot vector $\bar{\mathbf{v}} = \frac{1}{K} \sum_{k=1}^K \mathbf{v}_k$ achieves the exact
same minimum MAP detection error probability as fusion using the full collection of binary
codewords $\mathbf{B} = [\mathbf{b}_1, \dots, \mathbf{b}_K]^T$, and both equal
$P_E^{\mathrm{Multi}}$. -/
theorem multibit_mean_fusion_opt {M K : ℕ} (hK : 0 < K) (π₀ π₁ : ℝ)
    (γ₀ γ₁ : Fin (2 ^ M) → ℝ) :
    mapDetectionErrorProb π₀ π₁
        (fun C : Fin K → Fin M → Fin 2 ↦ iidProbVec K γ₀ (fun k ↦ codewordToIndex (C k)))
        (fun C : Fin K → Fin M → Fin 2 ↦ iidProbVec K γ₁ (fun k ↦ codewordToIndex (C k))) =
      meanOneHotMAPDEP M K π₀ π₁ γ₀ γ₁ ∧
    meanOneHotMAPDEP M K π₀ π₁ γ₀ γ₁ =
      multibitMapdep (2 ^ M) K π₀ π₁ γ₀ γ₁ := by
  let eC : (Fin K → Fin M → Fin 2) ≃ (Fin K → Fin (2 ^ M)) :=
    Equiv.piCongrRight fun _ ↦ codewordEquivIndex M
  have hfull :
      mapDetectionErrorProb π₀ π₁
          (fun C : Fin K → Fin M → Fin 2 ↦ iidProbVec K γ₀ (fun k ↦ codewordToIndex (C k)))
          (fun C : Fin K → Fin M → Fin 2 ↦ iidProbVec K γ₁ (fun k ↦ codewordToIndex (C k))) =
        multibitMapdep (2 ^ M) K π₀ π₁ γ₀ γ₁ := by
    have hsum_eq :
        mapDetectionErrorProb π₀ π₁
            (fun C : Fin K → Fin M → Fin 2 ↦ iidProbVec K γ₀ (fun k ↦ codewordToIndex (C k)))
            (fun C : Fin K → Fin M → Fin 2 ↦ iidProbVec K γ₁ (fun k ↦ codewordToIndex (C k))) =
          ∑ u : Fin K → Fin M → Fin 2,
            min (π₀ * iidProbVec K γ₀ (eC u)) (π₁ * iidProbVec K γ₁ (eC u)) := rfl
    have hcomp :
        ∑ u : Fin K → Fin M → Fin 2,
            min (π₀ * iidProbVec K γ₀ (eC u)) (π₁ * iidProbVec K γ₁ (eC u)) =
          mapDetectionErrorProb π₀ π₁ (iidProbVec K γ₀) (iidProbVec K γ₁) :=
      eC.sum_comp fun B ↦ min (π₀ * iidProbVec K γ₀ B) (π₁ * iidProbVec K γ₁ B)
    rw [hsum_eq, hcomp]
    exact mapdep_multibit_eq_count_sum π₀ π₁ γ₀ γ₁
  let toMean : (Fin (2 ^ M) → ℕ) → (Fin (2 ^ M) → ℝ) := fun n l ↦ (n l : ℝ) / K
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have htoMean_inj : Function.Injective toMean := fun _ _ h ↦
    funext fun l ↦ Nat.cast_inj.mp ((div_left_inj₀ hKne).mp (congrFun h l))
  have hsupp : meanOneHotSupport M K = (countSimplex (2 ^ M) K).image toMean := by
    ext vbar
    simp only [meanOneHotSupport, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, rfl⟩
      refine ⟨levelCountVec (eC C), levelCountVec_mem_countSimplex _, funext fun l ↦ ?_⟩
      have hcount : levelCountVec (eC C) l =
          levelCountVec (fun k ↦ codewordToIndex (C k)) l := rfl
      simp [toMean, meanOneHotVec_eq_levelMeanOneHotVec, levelMeanOneHotVec_apply, hcount]
    · rintro ⟨n, hn, rfl⟩
      have hne : ((Finset.univ : Finset (Fin K → Fin (2 ^ M))).filter
          fun B ↦ levelCountVec B = n).Nonempty := by
        rw [← Finset.card_pos, card_levelCountVec_fiber hn]
        exact Nat.multinomial_pos _ _
      obtain ⟨B, hB⟩ := hne
      refine ⟨eC.symm B, funext fun l ↦ ?_⟩
      have hBn : levelCountVec B = n := (Finset.mem_filter.mp hB).2
      have heq : (fun k ↦ codewordToIndex (eC.symm B k)) = B :=
        funext fun k ↦ by change eC (eC.symm B) k = B k; rw [Equiv.apply_symm_apply]
      simp only [meanOneHotVec_eq_levelMeanOneHotVec, levelMeanOneHotVec_apply, toMean, heq, hBn]
  have hmean :
      meanOneHotMAPDEP M K π₀ π₁ γ₀ γ₁ = multibitMapdep (2 ^ M) K π₀ π₁ γ₀ γ₁ := by
    rw [meanOneHotMAPDEP_eq_sum, hsupp, Finset.sum_image (fun _ _ _ _ h ↦ htoMean_inj h),
      multibitMapdep]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [meanOneHotCondProb_of_count hK γ₀ hn, meanOneHotCondProb_of_count hK γ₁ hn]
  exact ⟨hfull.trans hmean.symm, hmean⟩

end MeanOneHotFusion

/-! ### Analytical multi-bit MAP posterior and log-posterior odds detector -/

section AnalyticalMapDetector

/-- Simplified analytical MAP posterior $p(H_i \mid \mathbf{n})$ after cancelling the common
multinomial coefficient (`\eqref{eq:multibit_MAP_posterior}`). -/
noncomputable def multibitMapPosterior {L : ℕ} (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ) (i : Fin 2)
    (n : Fin L → ℕ) : ℝ :=
  let w₀ := π₀ * ∏ l : Fin L, (γ₀ l) ^ (n l)
  let w₁ := π₁ * ∏ l : Fin L, (γ₁ l) ^ (n l)
  (if i = 0 then w₀ else w₁) / (w₀ + w₁)

/-- Exact Bayes posterior identity (`\eqref{eq:multibit_MAP_posterior}`): the multinomial
coefficient in $p(\mathbf{n} \mid H_i)$ cancels between numerator and denominator. -/
theorem multibitMapPosterior_eq_bayes {L : ℕ} (K : ℕ) (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ)
    (i : Fin 2) (n : Fin L → ℕ) :
    (if i = 0 then π₀ * multinomialLikelihood K γ₀ n
      else π₁ * multinomialLikelihood K γ₁ n) /
      (π₀ * multinomialLikelihood K γ₀ n + π₁ * multinomialLikelihood K γ₁ n) =
    multibitMapPosterior π₀ π₁ γ₀ γ₁ i n := by
  have hc_ne : (Nat.multinomial Finset.univ n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos _ _))
  simp only [multinomialLikelihood, multibitMapPosterior]
  have hnum :
      (if i = 0 then π₀ * ((Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ₀ l) ^ (n l))
        else π₁ * ((Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ₁ l) ^ (n l))) =
      (Nat.multinomial Finset.univ n : ℝ) *
        (if i = 0 then π₀ * ∏ l : Fin L, (γ₀ l) ^ (n l)
          else π₁ * ∏ l : Fin L, (γ₁ l) ^ (n l)) := by
    split_ifs <;> ring
  have hden :
      π₀ * ((Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ₀ l) ^ (n l)) +
        π₁ * ((Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ₁ l) ^ (n l)) =
      (Nat.multinomial Finset.univ n : ℝ) *
        (π₀ * ∏ l : Fin L, (γ₀ l) ^ (n l) + π₁ * ∏ l : Fin L, (γ₁ l) ^ (n l)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc_ne]

/-- Analytical multi-bit log-posterior odds $\Lambda(\mathbf{n}) = \log(\pi_1 / \pi_0) +
\sum_{l=0}^{L-1} n_l \log(\gamma_l(H_1) / \gamma_l(H_0))$
(`\eqref{eq:multibit_analytical_MAP_LLR}`). -/
noncomputable def multibitLogPosteriorOdds {L : ℕ} (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ)
    (n : Fin L → ℕ) : ℝ :=
  Real.log (π₁ / π₀) + ∑ l : Fin L, (n l : ℝ) * Real.log (γ₁ l / γ₀ l)

/-- Mean-one-hot form of the analytical multi-bit log-posterior odds
$\log(\pi_1 / \pi_0) + K \sum_{l=0}^{L-1} [\bar{\mathbf{v}}]_l \log(\gamma_l(H_1) / \gamma_l(H_0))$
(`\eqref{eq:multibit_analytical_MAP_LLR}`). -/
noncomputable def multibitLogPosteriorOddsMean {L : ℕ} (K : ℕ) (π₀ π₁ : ℝ)
    (γ₀ γ₁ : Fin L → ℝ) (vbar : Fin L → ℝ) : ℝ :=
  Real.log (π₁ / π₀) + (K : ℝ) * ∑ l : Fin L, vbar l * Real.log (γ₁ l / γ₀ l)

/-- Equivalence between the count-vector and mean-one-hot forms of the analytical log-posterior
odds for $K \ge 1$ (`\eqref{eq:multibit_analytical_MAP_LLR}`). -/
theorem multibitLogPosteriorOdds_eq_mean {L K : ℕ} (hK : 0 < K) (π₀ π₁ : ℝ)
    (γ₀ γ₁ : Fin L → ℝ) (B : Fin K → Fin L) :
    multibitLogPosteriorOdds π₀ π₁ γ₀ γ₁ (levelCountVec B) =
      multibitLogPosteriorOddsMean K π₀ π₁ γ₀ γ₁ (levelMeanOneHotVec B) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp only [multibitLogPosteriorOdds, multibitLogPosteriorOddsMean, levelMeanOneHotVec_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  field_simp [hKne]

/-- Log-likelihood ratio identity (`\eqref{eq:multibit_analytical_MAP_LLR}`): for strictly positive
priors and conditional level probabilities, $\log \frac{\pi_1 p(\mathbf{n} \mid H_1)}{\pi_0
p(\mathbf{n} \mid H_0)} = \Lambda(\mathbf{n})$. -/
theorem log_multinomialRatio_eq_multibitLogPosteriorOdds {L : ℕ} (K : ℕ) {π₀ π₁ : ℝ}
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) {γ₀ γ₁ : Fin L → ℝ}
    (hγ₀ : ∀ l, 0 < γ₀ l) (hγ₁ : ∀ l, 0 < γ₁ l) (n : Fin L → ℕ) :
    Real.log ((π₁ * multinomialLikelihood K γ₁ n) / (π₀ * multinomialLikelihood K γ₀ n)) =
      multibitLogPosteriorOdds π₀ π₁ γ₀ γ₁ n := by
  have hc_ne : (Nat.multinomial Finset.univ n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos _ _))
  have hratio :
      (π₁ * multinomialLikelihood K γ₁ n) / (π₀ * multinomialLikelihood K γ₀ n) =
        (π₁ / π₀) * ∏ l : Fin L, (γ₁ l / γ₀ l) ^ (n l) := by
    simp only [multinomialLikelihood]
    have h1 :
        π₁ * ((Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ₁ l) ^ (n l)) =
          (Nat.multinomial Finset.univ n : ℝ) * (π₁ * ∏ l : Fin L, (γ₁ l) ^ (n l)) := by ring
    have h0 :
        π₀ * ((Nat.multinomial Finset.univ n : ℝ) * ∏ l : Fin L, (γ₀ l) ^ (n l)) =
          (Nat.multinomial Finset.univ n : ℝ) * (π₀ * ∏ l : Fin L, (γ₀ l) ^ (n l)) := by ring
    rw [h1, h0, mul_div_mul_left _ _ hc_ne, mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun l _ ↦ (div_pow _ _ _).symm
  rw [hratio, Real.log_mul (ne_of_gt (div_pos hπ₁ hπ₀))
      (ne_of_gt (Finset.prod_pos fun l _ ↦ pow_pos (div_pos (hγ₁ l) (hγ₀ l)) _)),
    Real.log_prod fun l _ ↦ ne_of_gt (pow_pos (div_pos (hγ₁ l) (hγ₀ l)) _)]
  simp only [Real.log_pow, multibitLogPosteriorOdds]

/-- Threshold equivalence (`\eqref{eq:multibit_analytical_MAP_rule}`): for strictly positive priors
and conditional level probabilities, $\Lambda(\mathbf{n}) \ge 0$ if and only if
$\pi_0 p(\mathbf{n} \mid H_0) \le \pi_1 p(\mathbf{n} \mid H_1)$. -/
theorem multibitLogPosteriorOdds_nonneg_iff {L : ℕ} (K : ℕ) {π₀ π₁ : ℝ}
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) {γ₀ γ₁ : Fin L → ℝ}
    (hγ₀ : ∀ l, 0 < γ₀ l) (hγ₁ : ∀ l, 0 < γ₁ l) (n : Fin L → ℕ) :
    0 ≤ multibitLogPosteriorOdds π₀ π₁ γ₀ γ₁ n ↔
      π₀ * multinomialLikelihood K γ₀ n ≤ π₁ * multinomialLikelihood K γ₁ n := by
  have hl₀ : 0 < π₀ * multinomialLikelihood K γ₀ n :=
    mul_pos hπ₀ (multinomialLikelihood_pos K hγ₀ n)
  have hl₁ : 0 < π₁ * multinomialLikelihood K γ₁ n :=
    mul_pos hπ₁ (multinomialLikelihood_pos K hγ₁ n)
  rw [← log_multinomialRatio_eq_multibitLogPosteriorOdds K hπ₀ hπ₁ hγ₀ hγ₁ n,
    Real.log_nonneg_iff (div_pos hl₁ hl₀), one_le_div hl₀]

/-- Analytical multi-bit MAP decision rule $\hat{H}_{\mathrm{MAP}}(\mathbf{n})$ deciding $H_1$
(`1`) when $\Lambda(\mathbf{n}) \ge 0$ and $H_0$ (`0`) when $\Lambda(\mathbf{n}) < 0$
(`\eqref{eq:multibit_analytical_MAP_rule}`). -/
noncomputable def multibitAnalyticalMapRule {L : ℕ} (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ)
    (n : Fin L → ℕ) : Fin 2 :=
  if 0 ≤ multibitLogPosteriorOdds π₀ π₁ γ₀ γ₁ n then 1 else 0

/-- Exact agreement between the analytical log-posterior odds detector and `mapDecisionRule` on
count vectors (`\eqref{eq:multibit_analytical_MAP_rule}`). -/
theorem multibitAnalyticalMapRule_eq_mapDecisionRule {L : ℕ} (K : ℕ) {π₀ π₁ : ℝ}
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) {γ₀ γ₁ : Fin L → ℝ}
    (hγ₀ : ∀ l, 0 < γ₀ l) (hγ₁ : ∀ l, 0 < γ₁ l) (n : Fin L → ℕ) :
    multibitAnalyticalMapRule π₀ π₁ γ₀ γ₁ n =
      mapDecisionRule π₀ π₁ (multinomialLikelihood K γ₀) (multinomialLikelihood K γ₁) n := by
  have hmap :
      mapDecisionRule π₀ π₁ (multinomialLikelihood K γ₀) (multinomialLikelihood K γ₁) n =
        if π₁ * multinomialLikelihood K γ₁ n < π₀ * multinomialLikelihood K γ₀ n
        then 0 else 1 := rfl
  rw [multibitAnalyticalMapRule, hmap]
  by_cases h : 0 ≤ multibitLogPosteriorOdds π₀ π₁ γ₀ γ₁ n
  · have hle := (multibitLogPosteriorOdds_nonneg_iff K hπ₀ hπ₁ hγ₀ hγ₁ n).mp h
    rw [ite_eq_left h, ite_eq_right (not_lt.mpr hle)]
  · have hlt := lt_of_not_ge ((multibitLogPosteriorOdds_nonneg_iff K hπ₀ hπ₁ hγ₀ hγ₁ n).not.mp h)
    rw [ite_eq_right h, ite_eq_left hlt]

end AnalyticalMapDetector

end Papers.arxiv_2610_21759
