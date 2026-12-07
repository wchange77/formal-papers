module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05245.Defs
public import Mathlib.Data.Finset.Density

import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Peeling Error Bound and Kolmogorov Maximal Inequality

This module formalizes the deterministic error bound for peelable edges in conservative Count-Min
sketches (Lemma 5 of Fusy–Kucherov, CIAC 2023, cited in `main.tex`
lines 225–227), together with an elementary finite-space Kolmogorov maximal inequality for uniform
i.i.d. streams and the resulting fixed-hypergraph error tail bound.

## Main results

- `Papers.arxiv_2302_05245.conservativeEstimate_eq_count_of_incEdges_singleton`: edges incident
  to a degree-1 vertex incur zero estimation error on every input stream.
- `Papers.arxiv_2302_05245.conservativeCounters_sub_count_le`: one-step recursive overestimate
  bound along a conservative Count-Min execution.
- `Papers.arxiv_2302_05245.overestimate_le_of_notMem_peelIter`: deterministic overestimate bound
  in terms of peeling round `r` and maximal running-count deviation over `edgeBall H r e`.
- `Papers.arxiv_2302_05245.dens_exists_prefix_deviation_ge_le`: Kolmogorov maximal inequality for
  running key occurrences in a uniform i.i.d. stream.
- `Papers.arxiv_2302_05245.dens_badError_le_of_notMem_peelIter`: fixed-hypergraph tail bound on
  relative error for any edge peeled in `r` rounds.
-/

public section

namespace Papers.arxiv_2302_05245

open Finset
open scoped BigOperators

section DeterministicPeelingError

variable {V E : Type*}

/-- If `v ∈ H.inc e` has degree `1` (`H.incEdges v = {e}`), then the counter at `v` never exceeds
the true count of `e`, and conservative Count-Min estimates `e` with zero error. -/
theorem conservativeCounters_le_count_of_incEdges_singleton [DecidableEq E]
    {H : MultiHypergraph V E} {e : E} {v : V} (hv_uniq : H.incEdges v = {e}) (I : List E) :
    conservativeCounters H I v ≤ I.count e := by
  induction I using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [conservativeCounters_concat, List.count_append, List.count_singleton]
    by_cases hxe : x = e
    · subst hxe
      simp only [beq_self_eq_true, ↓reduceIte]
      exact (conservativeStep_le_add_one H (conservativeCounters H xs) x v).trans
        (Nat.add_le_add_right ih 1)
    · have hnot : v ∉ H.inc x := by
        intro hvx
        have hx_inc : x ∈ H.incEdges v :=
          MultiHypergraph.mem_incEdges_iff.mpr ⟨H.mem_edges_of_mem_inc hvx, hvx⟩
        rw [hv_uniq, Finset.mem_singleton] at hx_inc
        exact hxe hx_inc
      have hbeq : (x == e) = false := beq_false_of_ne hxe
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [conservativeStep_eq_of_notMem hnot]
      exact ih

theorem conservativeEstimate_eq_count_of_incEdges_singleton [DecidableEq E]
    {H : MultiHypergraph V E} {e : E} {v : V} (hv : v ∈ H.inc e)
    (hv_uniq : H.incEdges v = {e}) (I : List E) :
    conservativeEstimate H I e = I.count e := by
  apply le_antisymm
  · exact (conservativeEstimate_le_counter I hv).trans
      (conservativeCounters_le_count_of_incEdges_singleton hv_uniq I)
  · exact count_le_conservativeEstimate I ⟨v, hv⟩

/-- **One-step conservative Count-Min recurrence**: at any vertex `v ∈ H.inc e`, either the counter
at `v` is at most `I.count e`, or some other incident edge `e' ∈ H.incEdges v` incremented `v` at
some prefix time `t ≤ I.length`, bounding `A_I(v) - occ_I(e)` by
`(c_t(e') - occ_t(e')) + (occ_t(e') - occ_t(e))`. -/
theorem conservativeCounters_sub_count_le [DecidableEq E] {H : MultiHypergraph V E} (I : List E)
    {e : E} {v : V} (hv : v ∈ H.inc e) :
    conservativeCounters H I v ≤ I.count e ∨
      ∃ e' ∈ H.incEdges v, e' ≠ e ∧ ∃ t ≤ I.length,
        (conservativeCounters H I v : ℤ) - (I.count e : ℤ) ≤
          ((conservativeEstimate H (I.take t) e' : ℤ) - ((I.take t).count e' : ℤ)) +
            (((I.take t).count e' : ℤ) - ((I.take t).count e : ℤ)) := by
  induction I using List.reverseRecOn with
  | nil => exact Or.inl (by simp)
  | append_singleton xs x ih =>
    by_cases hxe : x = e
    · subst hxe
      have hstep : conservativeCounters H (xs ++ [x]) v ≤ conservativeCounters H xs v + 1 := by
        rw [conservativeCounters_concat]
        exact conservativeStep_le_add_one H (conservativeCounters H xs) x v
      have hcnt : (xs ++ [x]).count x = xs.count x + 1 := by
        simp [List.count_append]
      rcases ih with hle | ⟨e', he'_inc, hne, t, ht, hbound⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨e', he'_inc, hne, t, by simp; omega, ?_⟩
        rw [List.take_append_of_le_length ht]
        have hstepZ : (conservativeCounters H (xs ++ [x]) v : ℤ) - ((xs ++ [x]).count x : ℤ) ≤
            (conservativeCounters H xs v : ℤ) - (xs.count x : ℤ) := by omega
        exact hstepZ.trans hbound
    · have hcnt : (xs ++ [x]).count e = xs.count e := by
        simp [List.count_append, hxe]
      by_cases hinc :
          conservativeStep H (conservativeCounters H xs) x v = conservativeCounters H xs v + 1
      · have ⟨hvx, _⟩ := conservativeStep_eq_add_one_iff.mp hinc
        have hx_inc : x ∈ H.incEdges v :=
          MultiHypergraph.mem_incEdges_iff.mpr ⟨H.mem_edges_of_mem_inc hvx, hvx⟩
        have hest :
            conservativeEstimate H (xs ++ [x]) x = conservativeCounters H (xs ++ [x]) v :=
          conservativeEstimate_eq_of_step_eq_add_one xs hinc
        refine Or.inr ⟨x, hx_inc, hxe, (xs ++ [x]).length, le_rfl, ?_⟩
        rw [List.take_length, hest]
        linarith
      · have hsame :
            conservativeCounters H (xs ++ [x]) v = conservativeCounters H xs v := by
          rw [conservativeCounters_concat]
          have h1 := le_conservativeStep H (conservativeCounters H xs) x v
          have h2 := conservativeStep_le_add_one H (conservativeCounters H xs) x v
          omega
        rcases ih with hle | ⟨e', he'_inc, hne, t, ht, hbound⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨e', he'_inc, hne, t, by simp; omega, ?_⟩
          rw [List.take_append_of_le_length ht, hsame, hcnt]
          exact hbound

/-- **Deterministic peeling error bound** (Fusy–Kucherov, CIAC 2023, Lemma 5; `main.tex:225-227`):
if edge `e ∈ H.edges` is peeled within `r` parallel rounds, and every edge `f ∈ edgeBall H r e`
has running-count deviation `|occ_t(f) - t * μ| ≤ D` for all prefixes `t ≤ I.length`, then for
every prefix `t ≤ I.length`, `c_t(e) - occ_t(e) ≤ 2 * r * D`. -/
theorem overestimate_take_le_of_notMem_peelIter [DecidableEq E] {H : MultiHypergraph V E}
    {r : ℕ} {e : E} (he : e ∈ H.edges) (hpeel : e ∉ (peelIter H r).edges)
    (I : List E) (μ D : ℝ) (hD : 0 ≤ D)
    (hdev : ∀ f ∈ edgeBall H r e, ∀ t ≤ I.length,
      |(((I.take t).count f : ℝ) - (t : ℝ) * μ)| ≤ D) :
    ∀ t ≤ I.length,
      ((conservativeEstimate H (I.take t) e : ℝ) - ((I.take t).count e : ℝ)) ≤
        2 * (r : ℝ) * D := by
  induction r generalizing e with
  | zero =>
    exfalso
    exact hpeel (by simpa using he)
  | succ r ih =>
    by_cases hprev : e ∉ (peelIter H r).edges
    · intro t ht
      have hdev_r : ∀ f ∈ edgeBall H r e, ∀ s ≤ I.length,
          |(((I.take s).count f : ℝ) - (s : ℝ) * μ)| ≤ D :=
        fun f hf s hs => hdev f (edgeBall_subset_succ H r e hf) s hs
      have h1 := ih he hprev hdev_r t ht
      have h2 : 2 * (r : ℝ) * D ≤ 2 * ((r + 1 : ℕ) : ℝ) * D := by
        push_cast
        nlinarith
      exact h1.trans h2
    · push Not at hprev
      have hnot_all :
          ¬ ∀ v ∈ H.inc e, ∃ e' ∈ (peelIter H r).edges, e' ≠ e ∧ v ∈ H.inc e' := by
        intro hall
        exact hpeel (mem_peelIter_succ_edges_iff.mpr ⟨hprev, hall⟩)
      push Not at hnot_all
      rcases hnot_all with ⟨v, hv, hall_peeled⟩
      intro t ht
      rcases conservativeCounters_sub_count_le (H := H) (I.take t) hv with hle |
        ⟨e', he'_inc, hne, s, hs, hbound⟩
      · have h1 : conservativeEstimate H (I.take t) e ≤ (I.take t).count e :=
          (conservativeEstimate_le_counter (I.take t) hv).trans hle
        have h1R : (conservativeEstimate H (I.take t) e : ℝ) ≤ ((I.take t).count e : ℝ) := by
          exact_mod_cast h1
        have hnonneg : 0 ≤ 2 * ((r + 1 : ℕ) : ℝ) * D := by positivity
        linarith
      · have ⟨he'_edges, hve'⟩ := MultiHypergraph.mem_incEdges_iff.mp he'_inc
        have he'_peel : e' ∉ (peelIter H r).edges := fun hm => hall_peeled e' hm hne hve'
        have hball_sub : edgeBall H r e' ⊆ edgeBall H (r + 1) e :=
          edgeBall_subset_edgeBall_succ_of_inter he'_edges hv hve'
        have hdev_e' : ∀ f ∈ edgeBall H r e', ∀ u ≤ I.length,
            |(((I.take u).count f : ℝ) - (u : ℝ) * μ)| ≤ D :=
          fun f hf u hu => hdev f (hball_sub hf) u hu
        have hs_le_t : s ≤ t := by
          have hlen : (I.take t).length = t := List.length_take_of_le ht
          omega
        have hs_le_I : s ≤ I.length := hs_le_t.trans ht
        have htake_st : (I.take t).take s = I.take s := by
          rw [List.take_take, Nat.min_eq_left hs_le_t]
        rw [htake_st] at hbound
        have hboundR :
            (conservativeCounters H (I.take t) v : ℝ) - ((I.take t).count e : ℝ) ≤
              ((conservativeEstimate H (I.take s) e' : ℝ) - ((I.take s).count e' : ℝ)) +
                (((I.take s).count e' : ℝ) - ((I.take s).count e : ℝ)) := by
          exact_mod_cast hbound
        have hest_le :
            (conservativeEstimate H (I.take t) e : ℝ) ≤ (conservativeCounters H (I.take t) v : ℝ) :=
          by exact_mod_cast conservativeEstimate_le_counter (I.take t) hv
        have hih := ih he'_edges he'_peel hdev_e' s hs_le_I
        have hdev_e'_s : |(((I.take s).count e' : ℝ) - (s : ℝ) * μ)| ≤ D :=
          hdev e' (hball_sub (mem_edgeBall_self H r e')) s hs_le_I
        have hdev_e_s : |(((I.take s).count e : ℝ) - (s : ℝ) * μ)| ≤ D :=
          hdev e (mem_edgeBall_self H (r + 1) e) s hs_le_I
        have hdiff : ((I.take s).count e' : ℝ) - ((I.take s).count e : ℝ) ≤ 2 * D := by
          have h1 := (abs_le.mp hdev_e'_s).2
          have h2 := (abs_le.mp hdev_e_s).1
          linarith
        have hgoal :
            (conservativeEstimate H (I.take t) e : ℝ) - ((I.take t).count e : ℝ) ≤
              2 * (r : ℝ) * D + 2 * D := by linarith
        have hrw : 2 * (r : ℝ) * D + 2 * D = 2 * ((r + 1 : ℕ) : ℝ) * D := by
          push_cast; ring
        linarith

/-- Specialization of `overestimate_take_le_of_notMem_peelIter` to the full stream `I`. -/
theorem overestimate_le_of_notMem_peelIter [DecidableEq E] {H : MultiHypergraph V E}
    {r : ℕ} {e : E} (he : e ∈ H.edges) (hpeel : e ∉ (peelIter H r).edges)
    (I : List E) (μ D : ℝ) (hD : 0 ≤ D)
    (hdev : ∀ f ∈ edgeBall H r e, ∀ t ≤ I.length,
      |(((I.take t).count f : ℝ) - (t : ℝ) * μ)| ≤ D) :
    ((conservativeEstimate H I e : ℝ) - (I.count e : ℝ)) ≤ 2 * (r : ℝ) * D := by
  simpa using overestimate_take_le_of_notMem_peelIter he hpeel I μ D hD hdev I.length le_rfl

end DeterministicPeelingError

section KolmogorovMaximal

private lemma count_take_ofFn {E : Type*} [DecidableEq E] {N : ℕ} (I : Fin N → E) (f : E)
    {t : ℕ} (ht : t ≤ N) :
    ((List.ofFn I).take t).count f =
      #(Finset.univ.filter fun i : Fin N => i.val < t ∧ I i = f) := by
  have hmap : (List.ofFn I).take t = ((List.finRange N).take t).map I := by
    rw [List.ofFn_eq_map, List.map_take]
  rw [hmap]
  have htake :
      (List.finRange N).take t =
        (List.finRange N).filter (fun i : Fin N => decide (i.val < t)) := by
    have hpref : List.finRange N = (List.finRange N).take t ++ (List.finRange N).drop t :=
      (List.take_append_drop t _).symm
    conv_rhs => rw [hpref]
    rw [List.filter_append]
    have hf1 : ((List.finRange N).take t).filter (fun i : Fin N => decide (i.val < t)) =
        (List.finRange N).take t := by
      rw [List.filter_eq_self]
      intro x hx
      rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      rw [List.length_take, List.length_finRange, Nat.min_eq_left ht] at hj
      simp [List.getElem_take, hj]
    have hf2 : ((List.finRange N).drop t).filter (fun i : Fin N => decide (i.val < t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      simp [List.getElem_drop]
    rw [hf1, hf2, List.append_nil]
  rw [htake, List.count_eq_countP, List.countP_map, List.countP_filter]
  have hnodup : (List.finRange N).Nodup := List.nodup_finRange N
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext i
  simp [and_comm]

private lemma expect_le_expect_univ {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private lemma expect_eval {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (g : α → ℝ) :
    (𝔼 x : ι → α, g (x i)) = 𝔼 a : α, g a := by
  have h := Fintype.expect_expect_update (F := fun x : ι → α => g (x i)) i
  simpa [Function.update_self] using h.symm

/-- Centered occurrence indicator `1_{x = f} - 1 / |E|`. -/
private noncomputable def centeredInd {E : Type*} [Fintype E] [DecidableEq E] (f x : E) : ℝ :=
  (if x = f then (1 : ℝ) else 0) - 1 / (Fintype.card E : ℝ)

/-- Running centered partial sum `∑_{i < t} (1_{I i = f} - 1 / |E|)` on stream `I : Fin N → E`. -/
private noncomputable def centeredSum {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (I : Fin N → E) (f : E) (t : ℕ) : ℝ :=
  ∑ i : Fin N, if i.val < t then centeredInd f (I i) else 0

private lemma expect_boole_eq_inv_card {E : Type*} [Fintype E] [DecidableEq E] (f : E) :
    (𝔼 x : E, if x = f then (1 : ℝ) else 0) = 1 / (Fintype.card E : ℝ) := by
  rw [Fintype.expect_boole, Finset.nnratCast_dens]
  have hfilt : (Finset.univ.filter fun x : E => x = f) = {f} := by
    ext x
    simp
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

private lemma expect_centeredInd {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] (f : E) :
    (𝔼 x : E, centeredInd f x) = 0 := by
  unfold centeredInd
  rw [Finset.expect_sub_distrib, Fintype.expect_const, expect_boole_eq_inv_card, sub_self]

private lemma expect_centeredInd_sq_le {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (f : E) :
    (𝔼 x : E, (centeredInd f x) ^ 2) ≤ 1 / (Fintype.card E : ℝ) := by
  have hsq : ∀ x : E, (centeredInd f x) ^ 2 =
      (if x = f then (1 : ℝ) else 0) * (1 - 2 / (Fintype.card E : ℝ)) +
        (1 / (Fintype.card E : ℝ)) ^ 2 := by
    intro x
    unfold centeredInd
    split_ifs <;> ring
  simp_rw [hsq]
  rw [Finset.expect_add_distrib, ← Finset.expect_mul, expect_boole_eq_inv_card,
    Fintype.expect_const]
  have h1 : 1 / (Fintype.card E : ℝ) * (1 - 2 / (Fintype.card E : ℝ)) +
      (1 / (Fintype.card E : ℝ)) ^ 2 =
      1 / (Fintype.card E : ℝ) - (1 / (Fintype.card E : ℝ)) ^ 2 := by ring
  rw [h1]
  nlinarith [sq_nonneg (1 / (Fintype.card E : ℝ))]

private lemma centeredSum_eq_count_sub {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (I : Fin N → E) (f : E) {t : ℕ} (ht : t ≤ N) :
    centeredSum I f t =
      (((List.ofFn I).take t).count f : ℝ) - (t : ℝ) / (Fintype.card E : ℝ) := by
  unfold centeredSum centeredInd
  have hcard_t : #(Finset.univ.filter fun i : Fin N => i.val < t) = t := by
    have h : Finset.univ.filter (fun i : Fin N => i.val < t) =
        Finset.image (fun j : Fin t => ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [h, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, hcard_t, nsmul_eq_mul,
    mul_one_div, count_take_ofFn I f ht]
  congr 1
  rw [Finset.sum_boole, Finset.filter_filter]

private lemma expect_centeredSum_sq_le {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (N : ℕ) (f : E) :
    (𝔼 I : Fin N → E, (centeredSum I f N) ^ 2) ≤ (N : ℝ) / (Fintype.card E : ℝ) := by
  have hsum : ∀ I : Fin N → E, centeredSum I f N = ∑ i : Fin N, centeredInd f (I i) := by
    intro I
    unfold centeredSum
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  simp_rw [hsum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  calc ∑ i : Fin N, 𝔼 I : Fin N → E, ∑ j : Fin N, centeredInd f (I i) * centeredInd f (I j)
      = ∑ i : Fin N, ∑ j : Fin N, 𝔼 I : Fin N → E, centeredInd f (I i) * centeredInd f (I j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.expect_sum_comm _ _ _
    _ = ∑ i : Fin N, 𝔼 I : Fin N → E, (centeredInd f (I i)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji
          rw [Fintype.expect_apply_pair (fun a b => centeredInd f a * centeredInd f b) hji.symm]
          simp_rw [← Finset.mul_expect, expect_centeredInd, mul_zero, Fintype.expect_const]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = ∑ _i : Fin N, 𝔼 x : E, (centeredInd f x) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => expect_eval i (fun x => (centeredInd f x) ^ 2)
    _ ≤ ∑ _i : Fin N, 1 / (Fintype.card E : ℝ) :=
        Finset.sum_le_sum fun _ _ => expect_centeredInd_sq_le f
    _ = (N : ℝ) / (Fintype.card E : ℝ) := by
        simp [div_eq_mul_inv]

/-- First hitting predicate for `|centeredSum I f t| ≥ γ`. -/
private def isFirstHit {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (I : Fin N → E) (f : E) (γ : ℝ) (t : ℕ) : Prop :=
  γ ≤ |centeredSum I f t| ∧ ∀ s < t, |centeredSum I f s| < γ

private noncomputable def firstHitInd {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (I : Fin N → E) (f : E) (γ : ℝ) (t : ℕ) : ℝ := by
  classical
  exact if isFirstHit I f γ t then 1 else 0

private lemma centeredSum_depends_on_prefix {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (f : E) (t : ℕ) {I₁ I₂ : Fin N → E} (h : ∀ i : Fin N, i.val < t → I₁ i = I₂ i) :
    centeredSum I₁ f t = centeredSum I₂ f t := by
  unfold centeredSum
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [h i hi]
  · rfl

private lemma isFirstHit_depends_on_prefix {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (f : E) (γ : ℝ) (t : ℕ) {I₁ I₂ : Fin N → E} (h : ∀ i : Fin N, i.val < t → I₁ i = I₂ i) :
    isFirstHit I₁ f γ t ↔ isFirstHit I₂ f γ t := by
  unfold isFirstHit
  have ht := centeredSum_depends_on_prefix f t h
  have hs : ∀ s < t, centeredSum I₁ f s = centeredSum I₂ f s :=
    fun s hst => centeredSum_depends_on_prefix f s fun i hi => h i (lt_trans hi hst)
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨ht ▸ h1, fun s hst => hs s hst ▸ h2 s hst⟩
  · exact ⟨ht.symm ▸ h1, fun s hst => (hs s hst).symm ▸ h2 s hst⟩

private lemma expect_firstHit_cross_zero {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {N : ℕ} (f : E) (γ : ℝ) (t : ℕ) :
    (𝔼 I : Fin N → E,
      firstHitInd I f γ t * centeredSum I f t * (centeredSum I f N - centeredSum I f t)) = 0 := by
  classical
  let P : Fin N → Prop := fun i => i.val < t
  let eSplit : (Fin N → E) ≃ ({i // P i} → E) × ({i // ¬ P i} → E) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => E)
  let prefVal : ({i // P i} → E) → ℝ := fun a =>
    let I0 : Fin N → E := eSplit.symm (a, fun _ => Classical.arbitrary E)
    firstHitInd I0 f γ t * centeredSum I0 f t
  let suffVal : ({i // ¬ P i} → E) → ℝ := fun b =>
    ∑ i : {i : Fin N // ¬ P i}, centeredInd f (b i)
  have hfactor : ∀ I : Fin N → E,
      firstHitInd I f γ t * centeredSum I f t * (centeredSum I f N - centeredSum I f t) =
      prefVal (eSplit I).1 * suffVal (eSplit I).2 := by
    intro I
    have hpref_eq : ∀ i : Fin N, i.val < t →
        eSplit.symm ((eSplit I).1, fun _ => Classical.arbitrary E) i = I i := by
      intro i hi
      simp [eSplit, P, hi]
    have h1 : firstHitInd (eSplit.symm ((eSplit I).1, fun _ => Classical.arbitrary E)) f γ t =
        firstHitInd I f γ t := by
      unfold firstHitInd
      simp [isFirstHit_depends_on_prefix f γ t hpref_eq]
    have h2 : centeredSum (eSplit.symm ((eSplit I).1, fun _ => Classical.arbitrary E)) f t =
        centeredSum I f t := centeredSum_depends_on_prefix f t hpref_eq
    have hdiff : centeredSum I f N - centeredSum I f t = suffVal (eSplit I).2 := by
      unfold centeredSum suffVal
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin N,
          (if i.val < N then centeredInd f (I i) else 0) -
            (if i.val < t then centeredInd f (I i) else 0) =
          if ¬ P i then centeredInd f (I i) else 0 := by
        intro i
        simp only [i.isLt, ↓reduceIte, P]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun i : Fin N => ¬ P i)
        (fun i => by simp [Finset.mem_filter]) (fun i => centeredInd f (I i))
    dsimp only [prefVal]
    rw [h1, h2, hdiff]
  simp_rw [hfactor]
  rw [Fintype.expect_equiv eSplit _ (fun p => prefVal p.1 * suffVal p.2) (fun _ => rfl),
    Fintype.expect_prod_type]
  have hsuff_zero : (𝔼 b : {i // ¬ P i} → E, suffVal b) = 0 := by
    unfold suffVal
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [expect_eval i (centeredInd f), expect_centeredInd]
  simp_rw [← Finset.mul_expect, hsuff_zero, mul_zero, Fintype.expect_const]

/-- **Kolmogorov's maximal inequality** for running occurrence counts of a fixed key `f` in a
uniform i.i.d. stream `I : Fin N → E` of length `N`:
`P(∃ t ≤ N, |occ_t(f) - t / |E|| ≥ γ) ≤ N / (|E| * γ^2)`. -/
theorem dens_exists_prefix_deviation_ge_le {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (N : ℕ) (f : E) {γ : ℝ} (hγ : 0 < γ) :
    ((Finset.univ.filter fun I : Fin N → E =>
        ∃ t ≤ N, γ ≤ |(((List.ofFn I).take t).count f : ℝ) - (t : ℝ) / (Fintype.card E : ℝ)|).dens
        : ℝ) ≤
      (N : ℝ) / ((Fintype.card E : ℝ) * γ ^ 2) := by
  classical
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hmain : γ ^ 2 *
      ((Finset.univ.filter fun I : Fin N → E =>
        ∃ t ≤ N, γ ≤ |centeredSum I f t|).dens : ℝ) ≤
      (𝔼 I : Fin N → E, (centeredSum I f N) ^ 2) := by
    rw [← Fintype.expect_boole, Finset.mul_expect]
    have hpw : ∀ I : Fin N → E,
        γ ^ 2 * (if ∃ t ≤ N, γ ≤ |centeredSum I f t| then (1 : ℝ) else 0) ≤
          ∑ t ∈ Finset.range (N + 1), firstHitInd I f γ t * (centeredSum I f t) ^ 2 := by
      intro I
      by_cases hex : ∃ t ≤ N, γ ≤ |centeredSum I f t|
      · simp only [hex, ↓reduceIte, mul_one]
        let t0 := Nat.find hex
        have ht0_spec : t0 ≤ N ∧ γ ≤ |centeredSum I f t0| := Nat.find_spec hex
        have ht0_hit : isFirstHit I f γ t0 :=
          ⟨ht0_spec.2, fun s hs => by
            have hnot := Nat.find_min hex hs
            push Not at hnot
            exact hnot (le_of_lt (lt_of_lt_of_le hs ht0_spec.1))⟩
        have hmem : t0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht0_spec.1)
        have hnonneg : ∀ t ∈ Finset.range (N + 1),
            0 ≤ firstHitInd I f γ t * (centeredSum I f t) ^ 2 := fun t _ => by
          unfold firstHitInd
          split_ifs <;> positivity
        have hle_sum : firstHitInd I f γ t0 * (centeredSum I f t0) ^ 2 ≤
            ∑ t ∈ Finset.range (N + 1), firstHitInd I f γ t * (centeredSum I f t) ^ 2 :=
          Finset.single_le_sum hnonneg hmem
        have hsq : γ ^ 2 ≤ (centeredSum I f t0) ^ 2 := by
          rw [← sq_abs (centeredSum I f t0)]
          exact sq_le_sq' (by linarith [abs_nonneg (centeredSum I f t0)]) ht0_spec.2
        have hind : firstHitInd I f γ t0 = 1 := by simp [firstHitInd, ht0_hit]
        rw [hind, one_mul] at hle_sum
        exact hsq.trans hle_sum
      · simp only [hex, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun t _ => by
          unfold firstHitInd
          split_ifs <;> positivity
    have hstep1 : (𝔼 I : Fin N → E,
          γ ^ 2 * (if ∃ t ≤ N, γ ≤ |centeredSum I f t| then (1 : ℝ) else 0)) ≤
        ∑ t ∈ Finset.range (N + 1),
          𝔼 I : Fin N → E, firstHitInd I f γ t * (centeredSum I f t) ^ 2 := by
      rw [← Finset.expect_sum_comm]
      exact expect_le_expect_univ hpw
    have hstep2 : ∀ t ∈ Finset.range (N + 1),
        (𝔼 I : Fin N → E, firstHitInd I f γ t * (centeredSum I f t) ^ 2) ≤
        (𝔼 I : Fin N → E, firstHitInd I f γ t * (centeredSum I f N) ^ 2) := by
      intro t _
      have hexp : ∀ I : Fin N → E,
          firstHitInd I f γ t * (centeredSum I f t) ^ 2 +
            2 * (firstHitInd I f γ t *
              centeredSum I f t * (centeredSum I f N - centeredSum I f t)) ≤
          firstHitInd I f γ t * (centeredSum I f N) ^ 2 := by
        intro I
        unfold firstHitInd
        split_ifs
        · nlinarith [sq_nonneg (centeredSum I f N - centeredSum I f t)]
        · linarith
      have hle := expect_le_expect_univ hexp
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, expect_firstHit_cross_zero, mul_zero,
        add_zero] at hle
      exact hle
    have hstep3 : (∑ t ∈ Finset.range (N + 1),
          𝔼 I : Fin N → E, firstHitInd I f γ t * (centeredSum I f N) ^ 2) ≤
        (𝔼 I : Fin N → E, (centeredSum I f N) ^ 2) := by
      rw [← Finset.expect_sum_comm]
      refine expect_le_expect_univ fun I => ?_
      rw [← Finset.sum_mul]
      have hle1 : (∑ t ∈ Finset.range (N + 1), firstHitInd I f γ t) ≤ 1 := by
        by_cases hex : ∃ t ∈ Finset.range (N + 1), isFirstHit I f γ t
        · rcases hex with ⟨t0, ht0_mem, ht0_hit⟩
          rw [Finset.sum_eq_single t0]
          · simp [firstHitInd, ht0_hit]
          · intro t _ hne
            have hnot : ¬ isFirstHit I f γ t := by
              intro ht_hit
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · linarith [ht0_hit.2 t hlt, ht_hit.1]
              · linarith [ht_hit.2 t0 hgt, ht0_hit.1]
            simp [firstHitInd, hnot]
          · intro h; exact absurd ht0_mem h
        · push Not at hex
          have h0 : ∑ t ∈ Finset.range (N + 1), firstHitInd I f γ t = 0 :=
            Finset.sum_eq_zero fun t ht => by simp [firstHitInd, hex t ht]
          linarith
      nlinarith [sq_nonneg (centeredSum I f N)]
    exact hstep1.trans ((Finset.sum_le_sum hstep2).trans hstep3)
  have heq_filter :
      (Finset.univ.filter fun I : Fin N → E =>
        ∃ t ≤ N, γ ≤ |(((List.ofFn I).take t).count f : ℝ) - (t : ℝ) / (Fintype.card E : ℝ)|) =
      (Finset.univ.filter fun I : Fin N → E =>
        ∃ t ≤ N, γ ≤ |centeredSum I f t|) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨t, ht, h⟩
    · exact ⟨t, ht, by rwa [centeredSum_eq_count_sub I f ht]⟩
    · exact ⟨t, ht, by rwa [← centeredSum_eq_count_sub I f ht]⟩
  rw [heq_filter]
  have h1 := hmain.trans (expect_centeredSum_sq_le N f)
  have hm : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ (mul_pos hm hγ2)]
  have h2 := (le_div_iff₀ hm).mp h1
  linarith

end KolmogorovMaximal

section FixedHypergraphTail

/-- **Fixed-hypergraph error tail bound** (combining Lemma 5 of Fusy–Kucherov with Kolmogorov's
maximal inequality): for any fixed hash hypergraph `H` on `E` and any edge `e` peeled within `r`
rounds, the uniform-stream failure probability of `{occ(e) = 0 ∨ relErr(e) > ε}` is at most
`#(edgeBall H r e) * |E| / (η² * N)` where `η = min (1 / 2) (ε / (4 * r + 2))`. -/
theorem dens_badError_le_of_notMem_peelIter {V E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (H : MultiHypergraph V E) (hEdges : H.edges = Finset.univ)
    {r : ℕ} {e : E} (hpeel : e ∉ (peelIter H r).edges)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    let η : ℝ := min (1 / 2) (ε / (4 * (r : ℝ) + 2))
    ((Finset.univ.filter fun I : Fin N → E =>
        (List.ofFn I).count e = 0 ∨ ε < relativeError H (List.ofFn I) e).dens : ℝ) ≤
      (#(edgeBall H r e) : ℝ) * (Fintype.card E : ℝ) / (η ^ 2 * (N : ℝ)) := by
  classical
  intro η
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / (4 * (r : ℝ) + 2) := min_le_right _ _
  have hm_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let γ : ℝ := η * (N : ℝ) / (Fintype.card E : ℝ)
  have hγ_pos : 0 < γ := div_pos (mul_pos hη_pos hN_pos) hm_pos
  let badF : E → Finset (Fin N → E) := fun f =>
    Finset.univ.filter fun I : Fin N → E =>
      ∃ t ≤ N, γ ≤ |(((List.ofFn I).take t).count f : ℝ) - (t : ℝ) / (Fintype.card E : ℝ)|
  have hsub :
      (Finset.univ.filter fun I : Fin N → E =>
        (List.ofFn I).count e = 0 ∨ ε < relativeError H (List.ofFn I) e) ⊆
      (edgeBall H r e).biUnion badF := by
    intro I hI
    rw [Finset.mem_filter] at hI
    by_contra hnot
    rw [Finset.mem_biUnion] at hnot
    push Not at hnot
    have hdev : ∀ f ∈ edgeBall H r e, ∀ t ≤ (List.ofFn I).length,
        |(((List.ofFn I).take t).count f : ℝ) - (t : ℝ) * (1 / (Fintype.card E : ℝ))| ≤ γ := by
      intro f hf t ht
      rw [List.length_ofFn] at ht
      have hnf := hnot f hf
      simp only [badF, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
        not_le] at hnf
      rw [mul_one_div]
      exact (hnf t ht).le
    have hdev_e_strict :
        |(((List.ofFn I).count e : ℝ) - (N : ℝ) / (Fintype.card E : ℝ))| < γ := by
      have hne := hnot e (mem_edgeBall_self H r e)
      simp only [badF, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
        not_le] at hne
      have h := hne N le_rfl
      have htake : (List.ofFn I).take N = List.ofFn I := by
        rw [List.take_of_length_le (by simp)]
      rwa [htake] at h
    have hocc_lower :
        (1 - η) * ((N : ℝ) / (Fintype.card E : ℝ)) < ((List.ofFn I).count e : ℝ) := by
      have h1 := (abs_lt.mp hdev_e_strict).1
      dsimp only [γ] at h1
      have hrew : (N : ℝ) / (Fintype.card E : ℝ) - η * (N : ℝ) / (Fintype.card E : ℝ) =
          (1 - η) * ((N : ℝ) / (Fintype.card E : ℝ)) := by ring
      linarith
    have hocc_posR : (0 : ℝ) < ((List.ofFn I).count e : ℝ) :=
      lt_trans (mul_pos (by linarith) (div_pos hN_pos hm_pos)) hocc_lower
    have hocc_pos : 0 < (List.ofFn I).count e := Nat.cast_pos.mp hocc_posR
    have hover := overestimate_le_of_notMem_peelIter (H := H) (hEdges ▸ Finset.mem_univ e)
      hpeel (List.ofFn I) (1 / (Fintype.card E : ℝ)) γ hγ_pos.le hdev
    have hrel_le : relativeError H (List.ofFn I) e ≤ ε := by
      rw [relativeError_le_iff_of_pos hocc_pos]
      have h4r : 4 * (r : ℝ) * η ≤ ε := by
        have hden : 0 < 4 * (r : ℝ) + 2 := by positivity
        have hmul := (le_div_iff₀ hden).mp hη_eps
        nlinarith
      have hstep : 2 * (r : ℝ) * γ ≤ ε * ((1 - η) * ((N : ℝ) / (Fintype.card E : ℝ))) := by
        have h1 : 1 / 2 ≤ 1 - η := by linarith
        dsimp only [γ]
        have hfrac : 0 ≤ (N : ℝ) / (Fintype.card E : ℝ) := (div_pos hN_pos hm_pos).le
        have hrew : 2 * (r : ℝ) * (η * (N : ℝ) / (Fintype.card E : ℝ)) =
            (2 * (r : ℝ) * η) * ((N : ℝ) / (Fintype.card E : ℝ)) := by ring
        rw [hrew, ← mul_assoc]
        have hcoef : 2 * (r : ℝ) * η ≤ ε * (1 - η) := by nlinarith
        exact mul_le_mul_of_nonneg_right hcoef hfrac
      nlinarith
    rcases hI.2 with hzero | hgt
    · omega
    · linarith
  have hdens_biUnion :
      (((edgeBall H r e).biUnion badF).dens : ℝ) ≤ ∑ f ∈ edgeBall H r e, ((badF f).dens : ℝ) := by
    induction (edgeBall H r e) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ((badF a ∪ s.biUnion badF).dens : ℝ) ≤
          (badF a).dens + (s.biUnion badF).dens := by
        exact_mod_cast Finset.dens_union_le (badF a) (s.biUnion badF)
      linarith
  have hmono :
      ((Finset.univ.filter fun I : Fin N → E =>
        (List.ofFn I).count e = 0 ∨ ε < relativeError H (List.ofFn I) e).dens : ℝ) ≤
      (((edgeBall H r e).biUnion badF).dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub
  have hterm : ∀ f ∈ edgeBall H r e,
      ((badF f).dens : ℝ) ≤ (Fintype.card E : ℝ) / (η ^ 2 * (N : ℝ)) := by
    intro f _
    have hk := dens_exists_prefix_deviation_ge_le N f hγ_pos
    have hEq : (N : ℝ) / ((Fintype.card E : ℝ) * γ ^ 2) =
        (Fintype.card E : ℝ) / (η ^ 2 * (N : ℝ)) := by
      dsimp only [γ]
      have hηne : η ≠ 0 := ne_of_gt hη_pos
      have hmne : (Fintype.card E : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      field_simp [hηne, hmne, hNne]
    exact hk.trans hEq.le
  calc
    ((Finset.univ.filter fun I : Fin N → E =>
        (List.ofFn I).count e = 0 ∨ ε < relativeError H (List.ofFn I) e).dens : ℝ)
      ≤ ∑ f ∈ edgeBall H r e, ((badF f).dens : ℝ) := hmono.trans hdens_biUnion
    _ ≤ ∑ _f ∈ edgeBall H r e, (Fintype.card E : ℝ) / (η ^ 2 * (N : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (#(edgeBall H r e) : ℝ) * (Fintype.card E : ℝ) / (η ^ 2 * (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end FixedHypergraphTail

end Papers.arxiv_2302_05245
