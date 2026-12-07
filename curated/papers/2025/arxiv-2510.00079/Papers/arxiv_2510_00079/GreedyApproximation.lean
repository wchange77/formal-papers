module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Huang, "Directed Information
   $γ$-covering: An Information-Theoretic Framework for Context Engineering", arXiv:2510.00079
   (v1), https://arxiv.org/abs/2510.00079v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy Approximation Guarantees and Static Top-$k$ Lower Bounds

Formalizes the combinatorial optimization guarantees of Section 3.3 of Hai Huang, *"Directed
Information $\gamma$-covering: An Information-Theoretic Framework for Context Engineering"*
(`arXiv:2510.00079v1`), proving Algorithm 1 (`alg:g-cover`), Theorem 3.4 (`thm:greedy`), and
Proposition 3.1 (`prop:static`):

- **General polymatroid budgeted maximization (`greedyMaxSeq_approx_one_sub_exp_inv`)**: for any
  real polymatroid rank function `f : Finset ι → ℝ` (`IsPolymatroidFn f`), iterative greedy
  selection `greedyMaxSeq f` achieves the Nemhauser–Wolsey–Fisher `(1 - 1/e)` approximation
  `(1 - Real.exp (-1)) * f SStar ≤ f (greedyMaxSeq f k)` against every `SStar` with
  `SStar.card ≤ k`.
- **Unconstrained set cover (`greedySetCoverStop_card_le_one_add_log`)**: specializing marginal
  returns to `cardSetCoverFn cov` recovers Algorithm 1's criterion
  `|cov i ∩ (U₀ \ S.biUnion cov)|`, and stopping at the minimal step covering `U₀` yields the
  Johnson–Chvátal harmonic bound `(greedySetCoverStop cov).card ≤ H_{|U₀|} * SStar.card` and, for
  nonempty `U₀`, `(1 + Real.log |U₀|) * SStar.card` (with empty-ground helpers
  `greedySetCoverStop_eq_empty_of_biUnion_eq_empty` and
  `greedySetCoverStop_card_eq_zero_of_biUnion_eq_empty`).
- **Static greedy `1/k` lower bound and tightness (`prop:static`)**: any static top-`k` subset
  (`IsStaticTopK cov k S`) guarantees `(1 / k) * cardSetCoverFn cov SStar ≤ cardSetCoverFn cov S`,
  which is exact with ties (`exists_staticTopK_tight_ratio`) and arbitrarily tight even without
  ties (`exists_staticTopK_strict_gap_lt`).

## Main declarations

- `Papers.arxiv_2510_00079.greedySelectMax`, `Papers.arxiv_2510_00079.greedyMaxSeq`
- `Papers.arxiv_2510_00079.greedyMaxSeq_sub_le_pow`,
  `Papers.arxiv_2510_00079.greedyMaxSeq_approx_one_sub_exp_inv`,
  `Papers.arxiv_2510_00079.cardSetCoverFn_greedyMaxSeq_approx_one_sub_exp_inv`
- `Papers.arxiv_2510_00079.marginalReturn_cardSetCoverFn_eq_inter_uncovered`,
  `Papers.arxiv_2510_00079.greedySetCoverStop`,
  `Papers.arxiv_2510_00079.greedySetCoverStop_covers`,
  `Papers.arxiv_2510_00079.greedySetCoverStop_eq_empty_of_biUnion_eq_empty`,
  `Papers.arxiv_2510_00079.greedySetCoverStop_card_eq_zero_of_biUnion_eq_empty`,
  `Papers.arxiv_2510_00079.greedySetCoverStop_card_le_harmonic`,
  `Papers.arxiv_2510_00079.greedySetCoverStop_card_le_one_add_log`,
  `Papers.arxiv_2510_00079.exists_nontrivial_greedySetCover_approx`
- `Papers.arxiv_2510_00079.IsStaticTopK`, `Papers.arxiv_2510_00079.exists_isStaticTopK`,
  `Papers.arxiv_2510_00079.staticTopK_ge_div_card`,
  `Papers.arxiv_2510_00079.exists_staticTopK_tight_ratio`,
  `Papers.arxiv_2510_00079.exists_staticTopK_strict_gap_lt`
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2510_00079

/-! ### 1. General Polymatroid Budgeted Maximization (Theorem 3.4, `(1 - 1/e)` bound) -/

section PolymatroidGreedy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single greedy selection step: chooses an element of `Finset.univ \ S` maximizing
`marginalReturn f e S`, or `Classical.arbitrary ι` when `Finset.univ \ S` is empty. -/
def greedySelectMax [Nonempty ι] (f : Finset ι → ℝ) (S : Finset ι) : ι :=
  if h : (Finset.univ \ S).Nonempty then
    Classical.choose
      (Finset.exists_max_image (Finset.univ \ S) (fun e ↦ marginalReturn f e S) h)
  else
    Classical.arbitrary ι

/-- Definitional characterization of `greedySelectMax`. -/
theorem greedySelectMax_def [Nonempty ι] (f : Finset ι → ℝ) (S : Finset ι) :
    greedySelectMax f S =
      if h : (Finset.univ \ S).Nonempty then
        Classical.choose
          (Finset.exists_max_image (Finset.univ \ S) (fun e ↦ marginalReturn f e S) h)
      else
        Classical.arbitrary ι := by rfl

/-- When `Finset.univ \ S` is nonempty, `greedySelectMax f S` lies in `Finset.univ \ S`. -/
theorem greedySelectMax_mem_sdiff [Nonempty ι] (f : Finset ι → ℝ) {S : Finset ι}
    (h : (Finset.univ \ S).Nonempty) :
    greedySelectMax f S ∈ Finset.univ \ S := by
  rw [greedySelectMax_def, dite_eq_left h]
  exact (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ \ S) (fun e ↦ marginalReturn f e S) h)).1

/-- When `Finset.univ \ S` is nonempty, `greedySelectMax f S` is not in `S`. -/
theorem greedySelectMax_notMem [Nonempty ι] (f : Finset ι → ℝ) {S : Finset ι}
    (h : (Finset.univ \ S).Nonempty) :
    greedySelectMax f S ∉ S :=
  (Finset.mem_sdiff.mp (greedySelectMax_mem_sdiff f h)).2

/-- Every element `e ∉ S` has marginal return at most that of `greedySelectMax f S`. -/
theorem marginalReturn_le_greedySelectMax [Nonempty ι] (f : Finset ι → ℝ) {S : Finset ι}
    {e : ι} (he : e ∉ S) :
    marginalReturn f e S ≤ marginalReturn f (greedySelectMax f S) S := by
  have he_sdiff : e ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
  have h : (Finset.univ \ S).Nonempty := ⟨e, he_sdiff⟩
  rw [greedySelectMax_def, dite_eq_left h]
  exact (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ \ S) (fun x ↦ marginalReturn f x S) h)).2 e he_sdiff

/-- Greedy prefix sequence `greedyMaxSeq f t`: starts at `∅` and at each step inserts
`greedySelectMax f (greedyMaxSeq f t)` whenever `Finset.univ \ greedyMaxSeq f t` is nonempty. -/
def greedyMaxSeq (f : Finset ι → ℝ) : ℕ → Finset ι
  | 0 => ∅
  | t + 1 =>
    let S := greedyMaxSeq f t
    if h : (Finset.univ \ S).Nonempty then
      let _ : Nonempty ι := ⟨h.choose⟩
      insert (greedySelectMax f S) S
    else
      S

/-- At step `0`, the greedy sequence is empty. -/
@[simp] theorem greedyMaxSeq_zero (f : Finset ι → ℝ) :
    greedyMaxSeq f 0 = ∅ := by rfl

/-- At a non-saturated step, `greedyMaxSeq f (t + 1)` inserts `greedySelectMax f`. -/
theorem greedyMaxSeq_succ_of_nonempty [Nonempty ι] (f : Finset ι → ℝ) {t : ℕ}
    (h : (Finset.univ \ greedyMaxSeq f t).Nonempty) :
    greedyMaxSeq f (t + 1) = insert (greedySelectMax f (greedyMaxSeq f t)) (greedyMaxSeq f t) := by
  rw [greedyMaxSeq, dite_eq_left h]

/-- At a saturated step, `greedyMaxSeq f (t + 1)` remains unchanged. -/
theorem greedyMaxSeq_succ_of_not_nonempty (f : Finset ι → ℝ) {t : ℕ}
    (h : ¬ (Finset.univ \ greedyMaxSeq f t).Nonempty) :
    greedyMaxSeq f (t + 1) = greedyMaxSeq f t := by
  rw [greedyMaxSeq, dite_eq_right h]

/-- Each step of the greedy sequence contains the previous step. -/
theorem greedyMaxSeq_subset_succ (f : Finset ι → ℝ) (t : ℕ) :
    greedyMaxSeq f t ⊆ greedyMaxSeq f (t + 1) := by
  by_cases h : (Finset.univ \ greedyMaxSeq f t).Nonempty
  · let _ : Nonempty ι := ⟨h.choose⟩
    rw [greedyMaxSeq_succ_of_nonempty f h]
    exact Finset.subset_insert _ _
  · rw [greedyMaxSeq_succ_of_not_nonempty f h]

/-- The greedy sequence is monotone with respect to `t`. -/
theorem greedyMaxSeq_mono (f : Finset ι → ℝ) : Monotone (greedyMaxSeq f) :=
  monotone_nat_of_le_succ (greedyMaxSeq_subset_succ f)

/-- Cardinality of the greedy set at step `t`:
`(greedyMaxSeq f t).card = min t (Fintype.card ι)`. -/
theorem greedyMaxSeq_card (f : Finset ι → ℝ) (t : ℕ) :
    (greedyMaxSeq f t).card = min t (Fintype.card ι) := by
  induction t with
  | zero => simp
  | succ t ih =>
    set S := greedyMaxSeq f t
    have hcard_le : S.card ≤ Fintype.card ι := S.card_le_univ
    by_cases h : (Finset.univ \ S).Nonempty
    · let _ : Nonempty ι := ⟨h.choose⟩
      have hne_sdiff : (Finset.univ \ S).card ≠ 0 := Finset.card_ne_zero.mpr h
      have hsdiff_card : (Finset.univ \ S).card = Fintype.card ι - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      have hlt : S.card < Fintype.card ι := by omega
      have ht_lt : t < Fintype.card ι := by omega
      have hSt : S.card = t := by omega
      rw [greedyMaxSeq_succ_of_nonempty f h,
        Finset.card_insert_of_notMem (greedySelectMax_notMem f h), hSt]
      omega
    · have huniv_sub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp h)
      have hS_univ : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ huniv_sub (by simp)
      have hS_card : S.card = Fintype.card ι := by rw [hS_univ, Finset.card_univ]
      have hcard_le_t : Fintype.card ι ≤ t := by omega
      rw [greedyMaxSeq_succ_of_not_nonempty f h, hS_card]
      omega

/-- Once `Fintype.card ι ≤ t`, the greedy sequence has exhausted `Finset.univ`. -/
theorem greedyMaxSeq_eq_univ_of_le (f : Finset ι → ℝ) {t : ℕ} (ht : Fintype.card ι ≤ t) :
    greedyMaxSeq f t = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [greedyMaxSeq_card, min_eq_right ht]

omit [Fintype ι] in
private lemma isPolymatroidFn_union_sub_le_sum {f : Finset ι → ℝ} (hf : IsPolymatroidFn f)
    (S D : Finset ι) :
    f (S ∪ D) - f S ≤ ∑ e ∈ D, marginalReturn f e S := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D' he ih =>
    rw [Finset.union_insert, Finset.sum_insert he]
    have hmr := hf.marginalReturn_le_of_subset (S := S) (T := S ∪ D') Finset.subset_union_left e
    rw [marginalReturn_def] at hmr
    linarith

omit [Fintype ι] in
private lemma isPolymatroidFn_sub_le_sum_sdiff {f : Finset ι → ℝ} (hf : IsPolymatroidFn f)
    (S T : Finset ι) :
    f T - f S ≤ ∑ e ∈ T \ S, marginalReturn f e S := by
  have hmono : f T ≤ f (S ∪ (T \ S)) := by
    rw [Finset.union_sdiff_self_eq_union]
    exact hf.monotone Finset.subset_union_right
  exact (sub_le_sub_right hmono (f S)).trans (isPolymatroidFn_union_sub_le_sum hf S (T \ S))

/-- **Polymatroid greedy increment bound**: for any polymatroid rank function `f`,
any `SStar` with `SStar.card ≤ k`, and any step `t`, the remaining gap `f SStar - f S_t` is at
most `k` times the next greedy increment `f S_{t+1} - f S_t`. -/
theorem greedyMaxSeq_sub_le_mul_diff {f : Finset ι → ℝ} (hf : IsPolymatroidFn f)
    {SStar : Finset ι} {k : ℕ} (hcard : SStar.card ≤ k) (t : ℕ) :
    f SStar - f (greedyMaxSeq f t) ≤
      (k : ℝ) * (f (greedyMaxSeq f (t + 1)) - f (greedyMaxSeq f t)) := by
  set S := greedyMaxSeq f t
  have hstep_nonneg : 0 ≤ f (greedyMaxSeq f (t + 1)) - f S :=
    sub_nonneg.mpr (hf.monotone (greedyMaxSeq_subset_succ f t))
  by_cases hne : (SStar \ S).Nonempty
  · have huniv_ne : (Finset.univ \ S).Nonempty := by
      rcases hne with ⟨e, he⟩
      exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, (Finset.mem_sdiff.mp he).2⟩⟩
    let _ : Nonempty ι := ⟨hne.choose⟩
    have hsucc : greedyMaxSeq f (t + 1) = insert (greedySelectMax f S) S :=
      greedyMaxSeq_succ_of_nonempty f huniv_ne
    have hdiff_eq : f (greedyMaxSeq f (t + 1)) - f S =
        marginalReturn f (greedySelectMax f S) S := by
      rw [hsucc, marginalReturn_def]
    have hsum_le : ∑ e ∈ SStar \ S, marginalReturn f e S ≤
        ((SStar \ S).card : ℝ) * (f (greedyMaxSeq f (t + 1)) - f S) := by
      rw [hdiff_eq, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun e he ↦ ?_
      exact marginalReturn_le_greedySelectMax f (Finset.mem_sdiff.mp he).2
    have hcard_le : ((SStar \ S).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hcard
    calc
      f SStar - f S ≤ ∑ e ∈ SStar \ S, marginalReturn f e S :=
        isPolymatroidFn_sub_le_sum_sdiff hf S SStar
      _ ≤ ((SStar \ S).card : ℝ) * (f (greedyMaxSeq f (t + 1)) - f S) := hsum_le
      _ ≤ (k : ℝ) * (f (greedyMaxSeq f (t + 1)) - f S) :=
        mul_le_mul_of_nonneg_right hcard_le hstep_nonneg
  · have hsub : SStar ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hle0 : f SStar - f S ≤ 0 := sub_nonpos.mpr (hf.monotone hsub)
    exact hle0.trans (mul_nonneg (Nat.cast_nonneg k) hstep_nonneg)

/-- **Geometric decay of greedy residual**: for any polymatroid rank function `f` and
`SStar.card ≤ k`, `f SStar - f (greedyMaxSeq f t) ≤ (1 - 1 / k) ^ t * f SStar`. -/
theorem greedyMaxSeq_sub_le_pow {f : Finset ι → ℝ} (hf : IsPolymatroidFn f)
    {SStar : Finset ι} {k : ℕ} (hcard : SStar.card ≤ k) (t : ℕ) :
    f SStar - f (greedyMaxSeq f t) ≤ (1 - 1 / (k : ℝ)) ^ t * f SStar := by
  by_cases hk0 : k = 0
  · subst hk0
    have hS0 : SStar = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [hS0, hf.map_empty]
    simp only [Nat.cast_zero, div_zero, sub_zero, one_pow, mul_zero, zero_sub, neg_nonpos]
    exact hf.nonneg (greedyMaxSeq f t)
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hbase_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ hk_ge_one (Nat.cast_nonneg k))
    induction t with
    | zero =>
      rw [greedyMaxSeq_zero, hf.map_empty, pow_zero, one_mul, sub_zero]
    | succ t ih =>
      have hinc := greedyMaxSeq_sub_le_mul_diff hf hcard t
      have hmul : (k : ℝ) * (f SStar - f (greedyMaxSeq f (t + 1))) ≤
          ((k : ℝ) - 1) * (f SStar - f (greedyMaxSeq f t)) := by linarith
      have hstep : f SStar - f (greedyMaxSeq f (t + 1)) ≤
          (1 - 1 / (k : ℝ)) * (f SStar - f (greedyMaxSeq f t)) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hdiv : ((k : ℝ) - 1) / (k : ℝ) = 1 - 1 / (k : ℝ) := by field_simp
        rw [← hdiv, div_mul_eq_mul_div, le_div_iff₀ hk_pos]
        linarith
      calc
        f SStar - f (greedyMaxSeq f (t + 1))
            ≤ (1 - 1 / (k : ℝ)) * (f SStar - f (greedyMaxSeq f t)) := hstep
        _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ t * f SStar) :=
            mul_le_mul_of_nonneg_left ih hbase_nonneg
        _ = (1 - 1 / (k : ℝ)) ^ (t + 1) * f SStar := by rw [pow_succ', mul_assoc]

/-- **Theorem 3.4 (`thm:greedy`, budgeted `(1 - 1/e)` approximation)**: for any polymatroid
rank function `f`, any budget `k : ℕ`, and any `SStar` with `SStar.card ≤ k`,
`(1 - Real.exp (-1)) * f SStar ≤ f (greedyMaxSeq f k)`. -/
theorem greedyMaxSeq_approx_one_sub_exp_inv {f : Finset ι → ℝ} (hf : IsPolymatroidFn f)
    {SStar : Finset ι} {k : ℕ} (hcard : SStar.card ≤ k) :
    (1 - Real.exp (-1)) * f SStar ≤ f (greedyMaxSeq f k) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hS0 : SStar = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [hS0, hf.map_empty, mul_zero, greedyMaxSeq_zero, hf.map_empty]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hpow := greedyMaxSeq_sub_le_pow hf hcard k
    have hexp : (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg hk1
    have hprod : (1 - 1 / (k : ℝ)) ^ k * f SStar ≤ Real.exp (-1) * f SStar :=
      mul_le_mul_of_nonneg_right hexp (hf.nonneg SStar)
    linarith

/-- Specialization of `greedyMaxSeq_approx_one_sub_exp_inv` to the set-cover objective
`cardSetCoverFn cov` (Theorem 3.4, budgeted variant). -/
theorem cardSetCoverFn_greedyMaxSeq_approx_one_sub_exp_inv {U : Type*} [DecidableEq U]
    (cov : ι → Finset U) {SStar : Finset ι} {k : ℕ} (hcard : SStar.card ≤ k) :
    (1 - Real.exp (-1)) * cardSetCoverFn cov SStar ≤
      cardSetCoverFn cov (greedyMaxSeq (cardSetCoverFn cov) k) :=
  greedyMaxSeq_approx_one_sub_exp_inv (isPolymatroidFn_cardSetCoverFn cov) hcard

end PolymatroidGreedy

/-! ### 2. Set Cover Greedy Stopping and `(1 + ln n)` Approximation (Theorem 3.4) -/

section SetCoverGreedy

variable {ι U : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq U]

/-- **Algorithm 1 (`alg:g-cover`) marginal gain identity**: the marginal return of `i` at `S`
for `cardSetCoverFn cov` equals the cardinality `|cov i ∩ (U₀ \ S.biUnion cov)|`, where
`U₀ := Finset.univ.biUnion cov`. -/
theorem marginalReturn_cardSetCoverFn_eq_inter_uncovered (cov : ι → Finset U) (i : ι)
    (S : Finset ι) :
    marginalReturn (cardSetCoverFn cov) i S =
      ((cov i ∩ (Finset.univ.biUnion cov \ S.biUnion cov)).card : ℝ) := by
  rw [marginalReturn_def, cardSetCoverFn_def, cardSetCoverFn_def, Finset.biUnion_insert]
  have hcov_sub : cov i ⊆ Finset.univ.biUnion cov :=
    Finset.subset_biUnion_of_mem cov (Finset.mem_univ i)
  have hinter : cov i ∩ (Finset.univ.biUnion cov \ S.biUnion cov) = cov i \ S.biUnion cov := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hcov_sub h1, h2⟩⟩
  rw [hinter]
  have hdisj : Disjoint (cov i \ S.biUnion cov) (S.biUnion cov) := Finset.sdiff_disjoint
  have hunion : (cov i \ S.biUnion cov) ∪ S.biUnion cov = cov i ∪ S.biUnion cov :=
    Finset.sdiff_union_self_eq_union
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_sub_cancel_right]

/-- The greedy sequence `greedyMaxSeq (cardSetCoverFn cov)` covers `Finset.univ.biUnion cov`
within `Fintype.card ι` steps. -/
theorem exists_greedyMaxSeq_covers (cov : ι → Finset U) :
    ∃ t : ℕ, Finset.univ.biUnion cov ⊆ (greedyMaxSeq (cardSetCoverFn cov) t).biUnion cov := by
  refine ⟨Fintype.card ι, ?_⟩
  rw [greedyMaxSeq_eq_univ_of_le (cardSetCoverFn cov) le_rfl]

/-- Minimal step index at which `greedyMaxSeq (cardSetCoverFn cov)` covers
`Finset.univ.biUnion cov`. -/
def greedySetCoverStopTime (cov : ι → Finset U) : ℕ :=
  Nat.find (exists_greedyMaxSeq_covers cov)

/-- Definitional formula for `greedySetCoverStopTime`. -/
theorem greedySetCoverStopTime_def (cov : ι → Finset U) :
    greedySetCoverStopTime cov = Nat.find (exists_greedyMaxSeq_covers cov) := by rfl

/-- The stopping time is at most `Fintype.card ι`. -/
theorem greedySetCoverStopTime_le_card (cov : ι → Finset U) :
    greedySetCoverStopTime cov ≤ Fintype.card ι := by
  rw [greedySetCoverStopTime_def]
  exact Nat.find_min' (exists_greedyMaxSeq_covers cov)
    (by rw [greedyMaxSeq_eq_univ_of_le (cardSetCoverFn cov) le_rfl])

/-- The representative set returned by unconstrained greedy set cover (Algorithm 1 with
unlimited budget, stopping as soon as `Finset.univ.biUnion cov` is covered). -/
def greedySetCoverStop (cov : ι → Finset U) : Finset ι :=
  greedyMaxSeq (cardSetCoverFn cov) (greedySetCoverStopTime cov)

/-- Definitional formula for `greedySetCoverStop`. -/
theorem greedySetCoverStop_def (cov : ι → Finset U) :
    greedySetCoverStop cov =
      greedyMaxSeq (cardSetCoverFn cov) (greedySetCoverStopTime cov) := by rfl

/-- The cardinality of `greedySetCoverStop cov` equals `greedySetCoverStopTime cov`. -/
theorem greedySetCoverStop_card_eq (cov : ι → Finset U) :
    (greedySetCoverStop cov).card = greedySetCoverStopTime cov := by
  rw [greedySetCoverStop_def, greedyMaxSeq_card,
    min_eq_left (greedySetCoverStopTime_le_card cov)]

/-- `greedySetCoverStop cov` covers the entire ground union `Finset.univ.biUnion cov`. -/
theorem greedySetCoverStop_covers (cov : ι → Finset U) :
    (greedySetCoverStop cov).biUnion cov = Finset.univ.biUnion cov := by
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset_biUnion_of_subset_left cov (Finset.subset_univ _)) ?_
  rw [greedySetCoverStop_def, greedySetCoverStopTime_def]
  exact Nat.find_spec (exists_greedyMaxSeq_covers cov)

private lemma sub_div_le_harmonic_sub {a b : ℕ} (hba : b ≤ a) :
    ((a : ℝ) - (b : ℝ)) / (a : ℝ) ≤ (harmonic a : ℝ) - (harmonic b : ℝ) := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := Nat.eq_zero_of_le_zero (ha0 ▸ hba)
    simp [ha0, hb0]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
  have hharm_sub : (harmonic a : ℝ) - (harmonic b : ℝ) =
      ∑ r ∈ Finset.Icc (b + 1) a, (r : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
    push_cast
    have hsplit : Finset.Icc 1 a = Finset.Icc 1 b ∪ Finset.Icc (b + 1) a := by
      ext r
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 b) (Finset.Icc (b + 1) a) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Icc] at hr1 hr2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hharm_sub, ← Nat.cast_sub hba, div_eq_mul_inv]
  have hcard : (Finset.Icc (b + 1) a).card = a - b := by
    rw [Nat.card_Icc]
    omega
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  simp only [Finset.mem_Icc] at hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_le : (r : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hr.2
  exact inv_anti₀ hr_pos hr_le

/-- **Theorem 3.4 (`thm:greedy`, harmonic set-cover bound)**: for every covering family
`SStar : Finset ι` (`Finset.univ.biUnion cov ⊆ SStar.biUnion cov`),
`(greedySetCoverStop cov).card ≤ H_{|U₀|} * SStar.card`. -/
theorem greedySetCoverStop_card_le_harmonic (cov : ι → Finset U) {SStar : Finset ι}
    (hcov : Finset.univ.biUnion cov ⊆ SStar.biUnion cov) :
    ((greedySetCoverStop cov).card : ℝ) ≤
      (harmonic (Finset.univ.biUnion cov).card : ℝ) * (SStar.card : ℝ) := by
  set U₀ := Finset.univ.biUnion cov
  set f := cardSetCoverFn cov
  set S := greedyMaxSeq f
  set t_stop := greedySetCoverStopTime cov
  let u : ℕ → ℕ := fun t ↦ (U₀ \ (S t).biUnion cov).card
  have hu_eq : ∀ t : ℕ, (u t : ℝ) = (U₀.card : ℝ) - f (S t) := fun t ↦ by
    have hsub : (S t).biUnion cov ⊆ U₀ :=
      Finset.biUnion_subset_biUnion_of_subset_left cov (Finset.subset_univ _)
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    change (U₀ \ (S t).biUnion cov).card + ((S t).biUnion cov).card = U₀.card at hcard
    have hcardR : ((U₀ \ (S t).biUnion cov).card : ℝ) + (((S t).biUnion cov).card : ℝ) =
        (U₀.card : ℝ) := by exact_mod_cast hcard
    have hfSt : f (S t) = (((S t).biUnion cov).card : ℝ) := cardSetCoverFn_def cov (S t)
    linarith
  have hu_anti : ∀ t : ℕ, u (t + 1) ≤ u t := fun t ↦ by
    refine Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl ?_)
    exact Finset.biUnion_subset_biUnion_of_subset_left cov (greedyMaxSeq_subset_succ f t)
  have hstep_ineq : ∀ t ∈ Finset.range t_stop,
      (1 : ℝ) ≤ (SStar.card : ℝ) * ((harmonic (u t) : ℝ) - (harmonic (u (t + 1)) : ℝ)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hnotcov : ¬ (U₀ ⊆ (S t).biUnion cov) :=
      Nat.find_min (exists_greedyMaxSeq_covers cov) ht
    have hu_ne : (U₀ \ (S t).biUnion cov).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt Finset.sdiff_eq_empty_iff_subset.mp hnotcov)
    have hu_pos : (0 : ℝ) < (u t : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hu_ne)
    have ht_lt_univ : t < Fintype.card ι := lt_of_lt_of_le ht (greedySetCoverStopTime_le_card cov)
    have hSt_card : (S t).card = t := by rw [greedyMaxSeq_card, min_eq_left ht_lt_univ.le]
    have hSt_lt : (S t).card < Fintype.card ι := by omega
    have huniv_ne : (Finset.univ \ S t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    let _ : Nonempty ι := ⟨huniv_ne.choose⟩
    have hsucc : S (t + 1) = insert (greedySelectMax f (S t)) (S t) :=
      greedyMaxSeq_succ_of_nonempty f huniv_ne
    have hdiff_eq : (u t : ℝ) - (u (t + 1) : ℝ) =
        marginalReturn f (greedySelectMax f (S t)) (S t) := by
      rw [hu_eq t, hu_eq (t + 1), hsucc, marginalReturn_def]
      ring
    have hu_cov_sub : U₀ \ (S t).biUnion cov ⊆
        SStar.biUnion (fun j ↦ cov j ∩ (U₀ \ (S t).biUnion cov)) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxn⟩
      rcases Finset.mem_biUnion.mp (hcov hxU) with ⟨j, hjS, hxj⟩
      exact Finset.mem_biUnion.mpr
        ⟨j, hjS, Finset.mem_inter.mpr ⟨hxj, Finset.mem_sdiff.mpr ⟨hxU, hxn⟩⟩⟩
    have hut_le_sum : (u t : ℝ) ≤
        ∑ j ∈ SStar, ((cov j ∩ (U₀ \ (S t).biUnion cov)).card : ℝ) := by
      have hcard_le : u t ≤ ∑ j ∈ SStar, (cov j ∩ (U₀ \ (S t).biUnion cov)).card :=
        (Finset.card_le_card hu_cov_sub).trans Finset.card_biUnion_le
      exact_mod_cast hcard_le
    have hsum_le_mul : ∑ j ∈ SStar, ((cov j ∩ (U₀ \ (S t).biUnion cov)).card : ℝ) ≤
        (SStar.card : ℝ) * ((u t : ℝ) - (u (t + 1) : ℝ)) := by
      rw [hdiff_eq, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← marginalReturn_cardSetCoverFn_eq_inter_uncovered cov j (S t)]
      by_cases hj : j ∈ S t
      · rw [marginalReturn_of_mem f hj]
        exact (isPolymatroidFn_cardSetCoverFn cov).marginalReturn_nonneg _ _
      · exact marginalReturn_le_greedySelectMax f hj
    have hdiv_ge : 1 ≤ (SStar.card : ℝ) * (((u t : ℝ) - (u (t + 1) : ℝ)) / (u t : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hu_pos, one_mul]
      exact hut_le_sum.trans hsum_le_mul
    have hharm_step := sub_div_le_harmonic_sub (hu_anti t)
    exact hdiv_ge.trans (mul_le_mul_of_nonneg_left hharm_step (Nat.cast_nonneg SStar.card))
  have hsum_ge : (t_stop : ℝ) ≤
      (SStar.card : ℝ) * ((harmonic (u 0) : ℝ) - (harmonic (u t_stop) : ℝ)) := by
    calc
      (t_stop : ℝ) = ∑ _t ∈ Finset.range t_stop, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range t_stop,
            (SStar.card : ℝ) * ((harmonic (u t) : ℝ) - (harmonic (u (t + 1)) : ℝ)) :=
          Finset.sum_le_sum hstep_ineq
      _ = (SStar.card : ℝ) *
            ∑ t ∈ Finset.range t_stop, ((harmonic (u t) : ℝ) - (harmonic (u (t + 1)) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (SStar.card : ℝ) * ((harmonic (u 0) : ℝ) - (harmonic (u t_stop) : ℝ)) := by
          rw [Finset.sum_range_sub' (fun t ↦ (harmonic (u t) : ℝ)) t_stop]
  have hu0 : u 0 = U₀.card := by
    simp [u, S, greedyMaxSeq_zero]
  have hut_stop : u t_stop = 0 := by
    change (U₀ \ (greedySetCoverStop cov).biUnion cov).card = 0
    rw [greedySetCoverStop_covers cov, Finset.sdiff_self, Finset.card_empty]
  rw [hu0, hut_stop, harmonic_zero, Rat.cast_zero, sub_zero, mul_comm] at hsum_ge
  rwa [greedySetCoverStop_card_eq cov]

/-- **Theorem 3.4 (`thm:greedy`, `(1 + ln n)` approximation)**: for every nonempty covered ground
set `Finset.univ.biUnion cov` (`1 ≤ (Finset.univ.biUnion cov).card`) and every covering family
`SStar : Finset ι` (`Finset.univ.biUnion cov ⊆ SStar.biUnion cov`),
`((greedySetCoverStop cov).card : ℝ) ≤
  (1 + Real.log (Finset.univ.biUnion cov).card) * SStar.card`. -/
theorem greedySetCoverStop_card_le_one_add_log (cov : ι → Finset U)
    (hne : (Finset.univ.biUnion cov).Nonempty) {SStar : Finset ι}
    (hcov : Finset.univ.biUnion cov ⊆ SStar.biUnion cov) :
    ((greedySetCoverStop cov).card : ℝ) ≤
      (1 + Real.log ((Finset.univ.biUnion cov).card : ℝ)) * (SStar.card : ℝ) := by
  have hge1 : (1 : ℝ) ≤ ((Finset.univ.biUnion cov).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hharm :
      (harmonic (Finset.univ.biUnion cov).card : ℝ) ≤
        1 + Real.log ((Finset.univ.biUnion cov).card : ℝ) := by
    have hfl := harmonic_floor_le_one_add_log ((Finset.univ.biUnion cov).card : ℝ) hge1
    rwa [Nat.floor_natCast] at hfl
  exact (greedySetCoverStop_card_le_harmonic cov hcov).trans
    (mul_le_mul_of_nonneg_right hharm (Nat.cast_nonneg SStar.card))

/-- When the ground union `Finset.univ.biUnion cov` is empty, `greedySetCoverStop cov` stops at
step `0` and equals `∅`. -/
theorem greedySetCoverStop_eq_empty_of_biUnion_eq_empty (cov : ι → Finset U)
    (h : Finset.univ.biUnion cov = ∅) :
    greedySetCoverStop cov = ∅ := by
  have ht0 : greedySetCoverStopTime cov = 0 := by
    rw [greedySetCoverStopTime_def]
    exact Nat.eq_zero_of_le_zero
      (Nat.find_min' (exists_greedyMaxSeq_covers cov) (by rw [h]; exact Finset.empty_subset _))
  rw [greedySetCoverStop_def, ht0, greedyMaxSeq_zero]

/-- When the ground union `Finset.univ.biUnion cov` is empty, `greedySetCoverStop cov` has
cardinality `0`. -/
theorem greedySetCoverStop_card_eq_zero_of_biUnion_eq_empty (cov : ι → Finset U)
    (h : Finset.univ.biUnion cov = ∅) :
    (greedySetCoverStop cov).card = 0 := by
  rw [greedySetCoverStop_eq_empty_of_biUnion_eq_empty cov h, Finset.card_empty]

end SetCoverGreedy

/-- Intended-domain non-vacuity witness for Theorem 3.4 (`thm:greedy`): an explicit family of
three nonempty subsets of `Fin 4` covering `Finset.univ`, realizing both the `(1 - 1/e)`
budgeted bound (`k = 2`) and the `(1 + ln |U₀|)` unconstrained bound (`1 ≤ |U₀|`). -/
theorem exists_nontrivial_greedySetCover_approx :
    let cov : Fin 3 → Finset (Fin 4) := fun i ↦
      match i.val with
      | 0 => {0, 1}
      | 1 => {2, 3}
      | _ => {0, 2}
    let SStar : Finset (Fin 3) := {0, 1}
    (∀ i, (cov i).Nonempty) ∧
      Finset.univ.biUnion cov = Finset.univ ∧
      (Finset.univ.biUnion cov).Nonempty ∧
      SStar.card ≤ 2 ∧
      Finset.univ.biUnion cov ⊆ SStar.biUnion cov ∧
      0 < cardSetCoverFn cov SStar ∧
      (1 - Real.exp (-1)) * cardSetCoverFn cov SStar ≤
        cardSetCoverFn cov (greedyMaxSeq (cardSetCoverFn cov) 2) ∧
      ((greedySetCoverStop cov).card : ℝ) ≤
        (1 + Real.log ((Finset.univ.biUnion cov).card : ℝ)) * (SStar.card : ℝ) := by
  intro cov SStar
  have hcov_ne : ∀ i : Fin 3, (cov i).Nonempty := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨v, hv⟩
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with rfl | rfl | rfl <;> simp [Fin.ext_iff]
    rcases hi with rfl | rfl | rfl
    · exact ⟨0, by simp [cov]⟩
    · exact ⟨2, by simp [cov]⟩
    · exact ⟨0, by simp [cov]⟩
  have hSStar_cov : Finset.univ ⊆ SStar.biUnion cov := by
    intro u _
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
      rcases u with ⟨v, hv⟩
      have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hv4 with rfl | rfl | rfl | rfl <;> simp [Fin.ext_iff]
    rcases hu with rfl | rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨0, by simp [SStar], by simp [cov]⟩
    · exact Finset.mem_biUnion.mpr ⟨0, by simp [SStar], by simp [cov]⟩
    · exact Finset.mem_biUnion.mpr ⟨1, by simp [SStar], by simp [cov]⟩
    · exact Finset.mem_biUnion.mpr ⟨1, by simp [SStar], by simp [cov]⟩
  have hSStar_sub_univ : SStar.biUnion cov ⊆ Finset.univ.biUnion cov :=
    Finset.biUnion_subset_biUnion_of_subset_left cov (Finset.subset_univ SStar)
  have huniv : Finset.univ.biUnion cov = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) (hSStar_cov.trans hSStar_sub_univ)
  have hne : (Finset.univ.biUnion cov).Nonempty := by
    rw [huniv]
    exact Finset.univ_nonempty
  have hcard : SStar.card ≤ 2 := by
    have h := Finset.card_insert_le (0 : Fin 3) {1}
    rw [Finset.card_singleton] at h
    exact h
  have hcov : Finset.univ.biUnion cov ⊆ SStar.biUnion cov := by
    rw [huniv]
    exact hSStar_cov
  have hpos : 0 < cardSetCoverFn cov SStar := by
    rw [cardSetCoverFn_def]
    exact_mod_cast Finset.card_pos.mpr (hne.mono hcov)
  exact ⟨hcov_ne, huniv, hne, hcard, hcov, hpos,
    cardSetCoverFn_greedyMaxSeq_approx_one_sub_exp_inv cov hcard,
    greedySetCoverStop_card_le_one_add_log cov hne hcov⟩

/-! ### 3. Static Greedy `1/k` Lower Bound and Tightness (Proposition 3.1) -/

section StaticTopK

/-- Predicate asserting that `S : Finset ι` is a static top-`k` selection for `cov`: it has
cardinality `min k (Fintype.card ι)` and every element of `S` covers at least as many items
individually as every element outside `S`. -/
def IsStaticTopK {ι U : Type*} [Fintype ι] (cov : ι → Finset U) (k : ℕ) (S : Finset ι) : Prop :=
  S.card = min k (Fintype.card ι) ∧ ∀ i ∈ S, ∀ j ∉ S, (cov j).card ≤ (cov i).card

/-- Definitional formula for `IsStaticTopK`. -/
theorem isStaticTopK_def {ι U : Type*} [Fintype ι] (cov : ι → Finset U) (k : ℕ) (S : Finset ι) :
    IsStaticTopK cov k S =
      (S.card = min k (Fintype.card ι) ∧ ∀ i ∈ S, ∀ j ∉ S, (cov j).card ≤ (cov i).card) := by rfl

/-- Equivalence characterizing `IsStaticTopK`. -/
@[grind =] theorem isStaticTopK_iff {ι U : Type*} [Fintype ι] (cov : ι → Finset U)
    (k : ℕ) (S : Finset ι) :
    IsStaticTopK cov k S ↔
      S.card = min k (Fintype.card ι) ∧ ∀ i ∈ S, ∀ j ∉ S, (cov j).card ≤ (cov i).card := by
  rfl

/-- Every finite set family `cov : ι → Finset U` admits a static top-`k` selection. -/
theorem exists_isStaticTopK {ι U : Type*} [Fintype ι] (cov : ι → Finset U) (k : ℕ) :
    ∃ S : Finset ι, IsStaticTopK cov k S := by
  classical
  let m := min k (Fintype.card ι)
  let 𝒜 := (Finset.univ : Finset ι).powersetCard m
  have h𝒜 : 𝒜.Nonempty := by
    obtain ⟨S, _, hSm⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (by simpa only [Finset.card_univ] using min_le_right k _)
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSm⟩⟩
  obtain ⟨S, hS𝒜, hSmax⟩ := Finset.exists_max_image 𝒜 (fun T ↦ ∑ x ∈ T, (cov x).card) h𝒜
  have hSm : S.card = m := (Finset.mem_powersetCard.mp hS𝒜).2
  refine ⟨S, hSm, fun i hi j hj ↦ ?_⟩
  let S' := insert j (S.erase i)
  have hj_erase : j ∉ S.erase i := fun hmem ↦ hj (Finset.mem_of_mem_erase hmem)
  have hS'm : S'.card = m := by
    rw [Finset.card_insert_of_notMem hj_erase, Finset.card_erase_of_mem hi]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hS'𝒜 : S' ∈ 𝒜 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S', hS'm⟩
  have hle := hSmax S' hS'𝒜
  have hsumS' : ∑ x ∈ S', (cov x).card = (cov j).card + ∑ x ∈ S.erase i, (cov x).card :=
    Finset.sum_insert hj_erase
  have hsumS : (cov i).card + ∑ x ∈ S.erase i, (cov x).card = ∑ x ∈ S, (cov x).card :=
    Finset.add_sum_erase S (fun x ↦ (cov x).card) hi
  omega

/-- **Proposition 3.1 (`prop:static`, `1/k` lower bound)**: for `0 < k`, any static top-`k`
selection `S` guarantees at least `1 / k` of the coverage of any `SStar` with `SStar.card ≤ k`. -/
theorem staticTopK_ge_div_card {ι U : Type*} [Fintype ι] [DecidableEq U] (cov : ι → Finset U)
    {k : ℕ} (hk : 0 < k) {S SStar : Finset ι} (hS : IsStaticTopK cov k S)
    (hcard : SStar.card ≤ k) :
    (1 / (k : ℝ)) * cardSetCoverFn cov SStar ≤ cardSetCoverFn cov S := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hSStar : SStar.Nonempty
  · have hι_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨hSStar.choose⟩
    have hS_pos : 0 < S.card := by
      rw [hS.1]
      exact lt_min hk hι_pos
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hS_pos
    have hle_single : ∀ j ∈ SStar, (cov j).card ≤ (S.biUnion cov).card := by
      intro j _
      by_cases hjS : j ∈ S
      · exact Finset.card_le_card (Finset.subset_biUnion_of_mem cov hjS)
      · exact (hS.2 i₀ hi₀ j hjS).trans
          (Finset.card_le_card (Finset.subset_biUnion_of_mem cov hi₀))
    have hnat : (SStar.biUnion cov).card ≤ k * (S.biUnion cov).card := by
      calc
        (SStar.biUnion cov).card ≤ ∑ j ∈ SStar, (cov j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ SStar, (S.biUnion cov).card := Finset.sum_le_sum hle_single
        _ = SStar.card * (S.biUnion cov).card := by simp
        _ ≤ k * (S.biUnion cov).card := Nat.mul_le_mul_right _ hcard
    have hreal : cardSetCoverFn cov SStar ≤ (k : ℝ) * cardSetCoverFn cov S := by
      rw [cardSetCoverFn_def, cardSetCoverFn_def]
      exact_mod_cast hnat
    rw [one_div, inv_mul_le_iff₀ hk_pos]
    exact hreal
  · have hSStar_empty : SStar = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSStar
    rw [hSStar_empty, cardSetCoverFn_empty, mul_zero, cardSetCoverFn_def]
    exact Nat.cast_nonneg _

/-- **Proposition 3.1 (`prop:static`, exact `1/k` worst-case equality with ties)**: for every
`k ≥ 1`, there exists a finite set family admitting a static top-`k` selection `S` and a `k`-set
`SStar` with `0 < cardSetCoverFn cov SStar` and
`cardSetCoverFn cov S = (1 / k) * cardSetCoverFn cov SStar`. -/
theorem exists_staticTopK_tight_ratio {k : ℕ} (hk : 1 ≤ k) :
    ∃ (ι U : Type) (_ : Fintype ι) (_ : DecidableEq U) (cov : ι → Finset U)
      (S SStar : Finset ι),
      IsStaticTopK cov k S ∧ SStar.card = k ∧ 0 < cardSetCoverFn cov SStar ∧
        cardSetCoverFn cov S = (1 / (k : ℝ)) * cardSetCoverFn cov SStar := by
  let ι := Fin k ⊕ Fin k
  let U := Fin k
  let z₀ : Fin k := ⟨0, hk⟩
  let cov : ι → Finset U := Sum.elim (fun _ ↦ {z₀}) (fun r ↦ {r})
  let S : Finset ι := Finset.univ.image Sum.inl
  let SStar : Finset ι := Finset.univ.image Sum.inr
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hSStar_card : SStar.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  have hcov_card : ∀ x : ι, (cov x).card = 1 := by
    rintro (a | r) <;> simp [cov]
  have hS_static : IsStaticTopK cov k S := by
    refine ⟨?_, fun i _ j _ ↦ ?_⟩
    · rw [hS_card, Fintype.card_sum, Fintype.card_fin]
      omega
    · rw [hcov_card j, hcov_card i]
  have hS_union : S.biUnion cov = {z₀} := by
    ext u
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, cov]
    constructor
    · rintro ⟨x, ⟨a, rfl⟩, hx⟩
      simpa using hx
    · intro hu
      exact ⟨Sum.inl z₀, ⟨z₀, rfl⟩, by simpa using hu⟩
  have hSStar_union : SStar.biUnion cov = Finset.univ := by
    ext u
    simp only [SStar, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      iff_true, cov]
    exact ⟨Sum.inr u, ⟨u, rfl⟩, by simp⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨ι, U, inferInstance, inferInstance, cov, S, SStar, hS_static, hSStar_card, ?_, ?_⟩
  · rw [cardSetCoverFn_def, hSStar_union, Finset.card_univ, Fintype.card_fin]
    exact hk_pos
  · rw [cardSetCoverFn_def, cardSetCoverFn_def, hS_union, hSStar_union, Finset.card_singleton,
      Finset.card_univ, Fintype.card_fin, Nat.cast_one]
    field_simp

/-- **Proposition 3.1 (`prop:static`, strict gap `< 1/k + ε` without ties)**: for every `k ≥ 1`
and `ε > 0`, there exists a finite set family and a `k`-set `SStar` with
`0 < cardSetCoverFn cov SStar` such that EVERY static top-`k` selection `S` satisfies
`cardSetCoverFn cov S < (1 / k + ε) * cardSetCoverFn cov SStar`. -/
theorem exists_staticTopK_strict_gap_lt {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι U : Type) (_ : Fintype ι) (_ : DecidableEq U) (cov : ι → Finset U)
      (SStar : Finset ι),
      SStar.card = k ∧ 0 < cardSetCoverFn cov SStar ∧
        ∀ S : Finset ι, IsStaticTopK cov k S →
          cardSetCoverFn cov S < (1 / (k : ℝ) + ε) * cardSetCoverFn cov SStar := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / (ε * (k : ℝ)))
  have hM_pos : 0 < M := by
    have hpos : (0 : ℝ) < 1 / (ε * (k : ℝ)) := by positivity
    exact Nat.cast_pos.mp (hpos.trans hM_gt)
  let ι := Fin k ⊕ Fin k
  let U := Fin (M + 1) ⊕ (Fin k × Fin M)
  let A : Finset U := Finset.univ.image Sum.inl
  let B : Fin k → Finset U := fun r ↦ Finset.univ.image (fun m : Fin M ↦ Sum.inr (r, m))
  let cov : ι → Finset U := Sum.elim (fun _ ↦ A) B
  let SStar : Finset ι := Finset.univ.image Sum.inr
  have hA_card : A.card = M + 1 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hB_card : ∀ r : Fin k, (B r).card = M := fun r ↦ by
    have hinj : Function.Injective (fun m : Fin M ↦ (Sum.inr (r, m) : U)) :=
      fun m₁ m₂ h ↦ by cases h; rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSStar_card : SStar.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hSStar_union : SStar.biUnion cov = Finset.univ.image Sum.inr := by
    ext u
    simp only [SStar, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, cov]
    constructor
    · rintro ⟨x, ⟨r, rfl⟩, hx⟩
      simp only [Sum.elim_inr, B, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨m, rfl⟩
      exact ⟨(r, m), rfl⟩
    · rintro ⟨⟨r, m⟩, rfl⟩
      exact ⟨Sum.inr r, ⟨r, rfl⟩,
        by simp [B]⟩
  have hSStar_val : cardSetCoverFn cov SStar = (k : ℝ) * (M : ℝ) := by
    rw [cardSetCoverFn_def, hSStar_union,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hSStar_pos : 0 < cardSetCoverFn cov SStar := by
    rw [hSStar_val]
    exact mul_pos hk_pos (Nat.cast_pos.mpr hM_pos)
  refine ⟨ι, U, inferInstance, inferInstance, cov, SStar, hSStar_card, hSStar_pos, fun S hS ↦ ?_⟩
  have hS_card : S.card = k := by
    rw [hS.1, Fintype.card_sum, Fintype.card_fin]
    omega
  have hno_inr : ∀ r : Fin k, Sum.inr r ∉ S := by
    intro r hrS
    have hnot_all_inl : ∃ a : Fin k, Sum.inl a ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ.image Sum.inl : Finset ι) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact hall a
      have hinl_card : (Finset.univ.image Sum.inl : Finset ι).card = k := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      have hnot_mem : Sum.inr r ∉ (Finset.univ.image Sum.inl : Finset ι) := by simp
      have hstrict : (Finset.univ.image Sum.inl : Finset ι) ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hnot_mem (heq ▸ hrS)⟩
      have hlt := Finset.card_lt_card hstrict
      omega
    rcases hnot_all_inl with ⟨a, ha⟩
    have hle := hS.2 (Sum.inr r) hrS (Sum.inl a) ha
    simp only [cov, Sum.elim_inl, Sum.elim_inr, hA_card, hB_card] at hle
    omega
  have hS_union_sub : S.biUnion cov ⊆ A := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨x, hxS, hxu⟩
    cases x with
    | inl a => simpa [cov] using hxu
    | inr r => exact False.elim (hno_inr r hxS)
  have hS_le : cardSetCoverFn cov S ≤ (M : ℝ) + 1 := by
    rw [cardSetCoverFn_def]
    have hnat : (S.biUnion cov).card ≤ M + 1 :=
      (Finset.card_le_card hS_union_sub).trans_eq hA_card
    exact_mod_cast hnat
  have hgap : (M : ℝ) + 1 < (1 / (k : ℝ) + ε) * ((k : ℝ) * (M : ℝ)) := by
    have hmul : 1 < ε * (k : ℝ) * (M : ℝ) := by
      have h1 : 1 < (ε * (k : ℝ)) * (M : ℝ) := (div_lt_iff₀' (mul_pos hε hk_pos)).mp hM_gt
      linarith
    have hid : (1 / (k : ℝ) + ε) * ((k : ℝ) * (M : ℝ)) =
        (M : ℝ) + ε * (k : ℝ) * (M : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp
    linarith
  exact hS_le.trans_lt (hSStar_val ▸ hgap)

end StaticTopK

end Papers.arxiv_2510_00079
