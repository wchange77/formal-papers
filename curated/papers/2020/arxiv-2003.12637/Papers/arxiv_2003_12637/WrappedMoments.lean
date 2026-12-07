module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfaun Noorani, Yagiz Savas, Alec Koppel,
   John Baras, Ufuk Topcu, Brian M. Sadler, "Collaborative Beamforming Under Localization
   Errors: A Discrete Optimization Approach", arXiv:2003.12637 (v2),
   https://arxiv.org/abs/2003.12637. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12637.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Wrapped Normal Trigonometric Moments and Off-Diagonal Fourth-Power Identity

This module formalizes the combinatorial fourth-power expansion of off-diagonal pair sums
(Appendix Lemma 1), the wrapped normal density and trigonometric moments of centered wrapped
Gaussian phases, the circular wrapped normal law of the nominal total phase, and reusable
measurability, integrability, and independence lemmas for wrapped phase variables from
`arXiv:2003.12637v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_12637.sq_sum_erase_eq`, `Papers.arxiv_2003_12637.sq_sum_erase_fin_eq`:
  combinatorial fourth-power expansion of off-diagonal pair sums (Appendix Lemma 1) by induction
  on finite sets.
- `Papers.arxiv_2003_12637.wrappedNormalDensity`,
  `Papers.arxiv_2003_12637.wrappedNormalDensity_eq_wrappedPDF`,
  `Papers.arxiv_2003_12637.wrappedNormalDensity_eq_inv_two_pi_mul_wrappedNormalPDFReal`:
  wrapped normal probability density and comparison with `TauCeti.Probability.wrappedNormalPDFReal`.
- `Papers.arxiv_2003_12637.integral_cexp_int_mul_gaussianReal`,
  `Papers.arxiv_2003_12637.integral_cos_centeredWrap_eq`,
  `Papers.arxiv_2003_12637.integral_sin_centeredWrap_eq`,
  `Papers.arxiv_2003_12637.integral_cos_sq_centeredWrap_eq`,
  `Papers.arxiv_2003_12637.integral_sin_sq_centeredWrap_eq`,
  `Papers.arxiv_2003_12637.integral_sin_mul_cos_centeredWrap_eq`:
  characteristic-function trigonometric moments of centered wrapped Gaussian phases.
- `Papers.arxiv_2003_12637.hasLaw_nominalTotalPhase_addCircle`,
  `Papers.arxiv_2003_12637.map_wrapTwoPi_nominalTotalPhase_eq_withDensity`:
  mean-zero wrapped normal law on $\mathrm{AddCircle}(2\pi)$ and $[0, 2\pi)$ density pushforward
  for the nominal total phase.
- `Papers.arxiv_2003_12637.aemeasurable_centeredWrap`,
  `Papers.arxiv_2003_12637.aestronglyMeasurable_comp_centeredWrap`,
  `Papers.arxiv_2003_12637.memLp_two_of_aestronglyMeasurable_abs_le`,
  `Papers.arxiv_2003_12637.integrable_of_aestronglyMeasurable_abs_le`,
  `Papers.arxiv_2003_12637.abs_mul_le_one`,
  `Papers.arxiv_2003_12637.iIndepFun_centeredPhase`:
  measurability, boundedness-$L^2$/integrability, and mutual-independence lemmas for centered
  wrapped phases.

## Source correspondence

- `appendices.tex` (Appendix Lemma 1, Equation (16)): fourth-power off-diagonal sum identity and
  its proof by induction.
- `dist_of_phi_conf.tex` (Section IV) and `appendices.tex`: Gaussian characteristic-function
  trigonometric moments and circular total-phase law supporting Propositions 1–3.
-/

public section

namespace Papers.arxiv_2003_12637

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

local instance instFactTwoPiPosWrapped : Fact (0 < 2 * π) := ⟨mul_pos two_pos pi_pos⟩

/-! ### 1. Combinatorial Identity for Off-Diagonal Sums (Appendix Lemma 1) -/

section TechLemma

private lemma sum_erase_insert {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    {a : ι} {S : Finset ι} (ha : a ∉ S) (f : ι → ι → R) :
    ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i, f i j =
      (∑ j ∈ S, f a j) + (∑ i ∈ S, f i a) + ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
  rw [Finset.sum_insert ha, Finset.erase_insert ha]
  have hsplit :
      ∑ i ∈ S, ∑ j ∈ (insert a S).erase i, f i j =
        (∑ i ∈ S, f i a) + ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.sum_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
  rw [hsplit]
  abel

private lemma sum_erase_comm {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (S : Finset ι) (f : ι → ι → R) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = ∑ j ∈ S, ∑ i ∈ S.erase j, f i j := by
  have h1 :
      ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = ∑ i ∈ S, ∑ j ∈ S, if j ≠ i then f i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.filter_ne' S i, Finset.sum_filter]
  have h2 :
      ∑ j ∈ S, ∑ i ∈ S.erase j, f i j = ∑ j ∈ S, ∑ i ∈ S, if i ≠ j then f i j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.filter_ne' S j, Finset.sum_filter]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma sum_mul_sum_erase_eq {ι R : Type*} [DecidableEq ι] [CommRing R]
    (S : Finset ι) (x : ι → R) :
    (∑ k ∈ S, x k) * (∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j) =
      2 * (∑ i ∈ S, ∑ j ∈ S.erase i, x i ^ 2 * x j) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i * x j * x k := by
  have hsplit :
      (∑ k ∈ S, x k) * (∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, (x i ^ 2 * x j + x i * x j ^ 2 +
          ∑ k ∈ (S.erase i).erase j, x i * x j * x k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hS :
        ∑ k ∈ S, x k * (x i * x j) =
          x i * (x i * x j) + (x j * (x i * x j) +
            ∑ k ∈ (S.erase i).erase j, x k * (x i * x j)) := by
      rw [← Finset.add_sum_erase S (fun k ↦ x k * (x i * x j)) hi,
        ← Finset.add_sum_erase (S.erase i) (fun k ↦ x k * (x i * x j))
          (Finset.mem_erase.mpr ⟨hji, hjS⟩)]
    rw [Finset.sum_mul, hS]
    have hsumk :
        ∑ k ∈ (S.erase i).erase j, x k * (x i * x j) =
          ∑ k ∈ (S.erase i).erase j, x i * x j * x k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsumk]
    ring
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  have hswap :
      ∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S.erase i, x i ^ 2 * x j := by
    rw [sum_erase_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  ring

private lemma sq_sum_eq_sum_sq_add_sum_erase {ι R : Type*} [DecidableEq ι] [CommRing R]
    (S : Finset ι) (x : ι → R) :
    (∑ i ∈ S, x i) ^ 2 =
      (∑ i ∈ S, x i ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j := by
  rw [sq, Finset.sum_mul]
  have hrow :
      ∀ i ∈ S, x i * ∑ j ∈ S, x j = x i ^ 2 + ∑ j ∈ S.erase i, x i * x j := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun j ↦ x i * x j) hi, sq]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]

private lemma sum_three_erase_insert {ι R : Type*} [DecidableEq ι] [CommRing R]
    {a : ι} {S : Finset ι} (ha : a ∉ S) (x : ι → R) :
    ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i, ∑ k ∈ ((insert a S).erase i).erase j,
        x i ^ 2 * x j * x k =
      x a ^ 2 * (∑ j ∈ S, ∑ k ∈ S.erase j, x j * x k) +
        2 * x a * (∑ i ∈ S, ∑ j ∈ S.erase i, x i ^ 2 * x j) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i ^ 2 * x j * x k := by
  rw [Finset.sum_insert ha, Finset.erase_insert ha]
  have h1 :
      ∑ j ∈ S, ∑ k ∈ S.erase j, x a ^ 2 * x j * x k =
        x a ^ 2 * ∑ j ∈ S, ∑ k ∈ S.erase j, x j * x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      ∑ i ∈ S, ∑ j ∈ (insert a S).erase i, ∑ k ∈ ((insert a S).erase i).erase j,
          x i ^ 2 * x j * x k =
        (x a * ∑ i ∈ S, ∑ j ∈ S.erase i, x i ^ 2 * x j) +
          (x a * ∑ i ∈ S, ∑ j ∈ S.erase i, x i ^ 2 * x j) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i ^ 2 * x j * x k := by
    have hinner :
        ∀ i ∈ S,
          ∑ j ∈ (insert a S).erase i, ∑ k ∈ ((insert a S).erase i).erase j,
              x i ^ 2 * x j * x k =
            (x a * ∑ k ∈ S.erase i, x i ^ 2 * x k) +
              (x a * ∑ j ∈ S.erase i, x i ^ 2 * x j) +
              ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i ^ 2 * x j * x k := by
      intro i hi
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have ha_erase : a ∉ S.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne, Finset.sum_insert ha_erase, Finset.erase_insert ha_erase]
      have hsub1 :
          ∑ k ∈ S.erase i, x i ^ 2 * x a * x k = x a * ∑ k ∈ S.erase i, x i ^ 2 * x k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsub2 :
          ∑ j ∈ S.erase i, ∑ k ∈ (insert a (S.erase i)).erase j, x i ^ 2 * x j * x k =
            (x a * ∑ j ∈ S.erase i, x i ^ 2 * x j) +
              ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i ^ 2 * x j * x k := by
        have hstep :
            ∀ j ∈ S.erase i,
              ∑ k ∈ (insert a (S.erase i)).erase j, x i ^ 2 * x j * x k =
                x a * (x i ^ 2 * x j) + ∑ k ∈ (S.erase i).erase j, x i ^ 2 * x j * x k := by
          intro j hj
          have hnej : a ≠ j := fun h ↦ ha_erase (h ▸ hj)
          have ha_erase2 : a ∉ (S.erase i).erase j :=
            fun h ↦ ha_erase (Finset.mem_of_mem_erase h)
          rw [Finset.erase_insert_of_ne hnej, Finset.sum_insert ha_erase2]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsub1, hsub2]
      ring
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

private lemma sum_four_erase_insert {ι R : Type*} [DecidableEq ι] [CommRing R]
    {a : ι} {S : Finset ι} (ha : a ∉ S) (x : ι → R) :
    ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i, ∑ k ∈ ((insert a S).erase i).erase j,
        ∑ l ∈ (((insert a S).erase i).erase j).erase k, x i * x j * x k * x l =
      4 * x a * (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i * x j * x k) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
  let T3 : R := ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i * x j * x k
  rw [Finset.sum_insert ha, Finset.erase_insert ha]
  have h1 :
      ∑ j ∈ S, ∑ k ∈ S.erase j, ∑ l ∈ (S.erase j).erase k, x a * x j * x k * x l = x a * T3 := by
    dsimp [T3]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 :
      ∑ i ∈ S, ∑ j ∈ (insert a S).erase i, ∑ k ∈ ((insert a S).erase i).erase j,
          ∑ l ∈ (((insert a S).erase i).erase j).erase k, x i * x j * x k * x l =
        3 * x a * T3 +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
    have hinner :
        ∀ i ∈ S,
          ∑ j ∈ (insert a S).erase i, ∑ k ∈ ((insert a S).erase i).erase j,
              ∑ l ∈ (((insert a S).erase i).erase j).erase k, x i * x j * x k * x l =
            3 * x a * (∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i * x j * x k) +
              ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
                ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
      intro i hi
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have ha_erase : a ∉ S.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne, Finset.sum_insert ha_erase, Finset.erase_insert ha_erase]
      have hja :
          ∑ k ∈ S.erase i, ∑ l ∈ (S.erase i).erase k, x i * x a * x k * x l =
            x a * ∑ k ∈ S.erase i, ∑ l ∈ (S.erase i).erase k, x i * x k * x l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hjb :
          ∑ j ∈ S.erase i, ∑ k ∈ (insert a (S.erase i)).erase j,
              ∑ l ∈ ((insert a (S.erase i)).erase j).erase k, x i * x j * x k * x l =
            (2 * x a * ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i * x j * x k) +
              ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
                ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
        have hstep :
            ∀ j ∈ S.erase i,
              ∑ k ∈ (insert a (S.erase i)).erase j,
                  ∑ l ∈ ((insert a (S.erase i)).erase j).erase k, x i * x j * x k * x l =
                2 * x a * (∑ k ∈ (S.erase i).erase j, x i * x j * x k) +
                  ∑ k ∈ (S.erase i).erase j,
                    ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
          intro j hj
          have hnej : a ≠ j := fun h ↦ ha_erase (h ▸ hj)
          have ha_erase2 : a ∉ (S.erase i).erase j :=
            fun h ↦ ha_erase (Finset.mem_of_mem_erase h)
          rw [Finset.erase_insert_of_ne hnej, Finset.sum_insert ha_erase2,
            Finset.erase_insert ha_erase2]
          have hka :
              ∑ l ∈ (S.erase i).erase j, x i * x j * x a * x l =
                x a * ∑ l ∈ (S.erase i).erase j, x i * x j * x l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          have hkb :
              ∑ k ∈ (S.erase i).erase j,
                  ∑ l ∈ (insert a ((S.erase i).erase j)).erase k, x i * x j * x k * x l =
                (x a * ∑ k ∈ (S.erase i).erase j, x i * x j * x k) +
                  ∑ k ∈ (S.erase i).erase j,
                    ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
            have hkstep :
                ∀ k ∈ (S.erase i).erase j,
                  ∑ l ∈ (insert a ((S.erase i).erase j)).erase k, x i * x j * x k * x l =
                    x a * (x i * x j * x k) +
                      ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
              intro k hk
              have hnek : a ≠ k := fun h ↦ ha_erase2 (h ▸ hk)
              have ha_erase3 : a ∉ ((S.erase i).erase j).erase k :=
                fun h ↦ ha_erase2 (Finset.mem_of_mem_erase h)
              rw [Finset.erase_insert_of_ne hnek, Finset.sum_insert ha_erase3]
              ring
            rw [Finset.sum_congr rfl hkstep, Finset.sum_add_distrib, Finset.mul_sum]
          rw [hka, hkb]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hja, hjb]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-- Appendix Lemma 1 (`appendices.tex:6-11`): combinatorial expansion of the square of an
off-diagonal sum $\bigl(\sum_{i \in S} \sum_{j \in S \setminus \{i\}} x_i x_j\bigr)^2$ over any
finite set $S$, proved by induction on $S$. -/
theorem sq_sum_erase_eq {ι R : Type*} [DecidableEq ι] [CommRing R] (S : Finset ι) (x : ι → R) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j) ^ 2 =
      2 * ∑ i ∈ S, ∑ j ∈ S.erase i, x i ^ 2 * x j ^ 2 +
        4 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i ^ 2 * x j * x k +
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          ∑ l ∈ ((S.erase i).erase j).erase k, x i * x j * x k * x l := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hA1 :
        ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i, x i * x j =
          (∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j) + 2 * x a * ∑ i ∈ S, x i := by
      rw [sum_erase_insert ha]
      have h1 : ∑ j ∈ S, x a * x j = x a * ∑ j ∈ S, x j := (Finset.mul_sum S _ _).symm
      have h2 : ∑ i ∈ S, x i * x a = x a * ∑ i ∈ S, x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]
      ring
    have hA2 :
        ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i, x i ^ 2 * x j ^ 2 =
          (∑ i ∈ S, ∑ j ∈ S.erase i, x i ^ 2 * x j ^ 2) + 2 * x a ^ 2 * ∑ i ∈ S, x i ^ 2 := by
      rw [sum_erase_insert ha]
      have h1 : ∑ j ∈ S, x a ^ 2 * x j ^ 2 = x a ^ 2 * ∑ j ∈ S, x j ^ 2 :=
        (Finset.mul_sum S _ _).symm
      have h2 : ∑ i ∈ S, x i ^ 2 * x a ^ 2 = x a ^ 2 * ∑ i ∈ S, x i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]
      ring
    have hA3 := sum_three_erase_insert ha x
    have hA4 := sum_four_erase_insert ha x
    have hB1 := sq_sum_eq_sum_sq_add_sum_erase S x
    have hBA := sum_mul_sum_erase_eq S x
    rw [hA1]
    calc
      ((∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j) + 2 * x a * ∑ i ∈ S, x i) ^ 2
        = (∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j) ^ 2 +
            4 * x a ^ 2 * (∑ i ∈ S, x i) ^ 2 +
            4 * x a * ((∑ i ∈ S, x i) * (∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j)) := by ring
      _ = 2 * ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i, x i ^ 2 * x j ^ 2 +
            4 * ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i,
              ∑ k ∈ ((insert a S).erase i).erase j, x i ^ 2 * x j * x k +
            ∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i,
              ∑ k ∈ ((insert a S).erase i).erase j,
                ∑ l ∈ (((insert a S).erase i).erase j).erase k, x i * x j * x k * x l := by
        rw [ih, hB1, hBA, hA2, hA3, hA4]
        ring

/-- Specialization of Appendix Lemma 1 (Equation (16), `appendices.tex:6-11`) to
$S = \{0, \dots, N-1\} \subseteq \mathrm{Fin}\, N$ for every $N \in \mathbb{N}$ (including
$N = 0, 1$ and $N \ge 1$). -/
theorem sq_sum_erase_fin_eq (N : ℕ) (x : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).erase i, x i * x j) ^ 2 =
      2 * ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).erase i, x i ^ 2 * x j ^ 2 +
        4 * ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          ∑ k ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j, x i ^ 2 * x j * x k +
        ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          ∑ k ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j,
            ∑ l ∈ (((Finset.univ : Finset (Fin N)).erase i).erase j).erase k,
              x i * x j * x k * x l :=
  sq_sum_erase_eq Finset.univ x

end TechLemma

/-! ### 2. Wrapped Normal Density, Trigonometric Moments, and Measurability Helpers -/

section WrappedNormalMoments

/-- Wrapped normal probability density
$f_{\Phi}(y) = \frac{1}{\sqrt{2 \pi \gamma}} \sum_{m \in \mathbb{Z}}
\exp\!\bigl(-(y + 2 m \pi)^2 / (2 \gamma)\bigr)$ on $[0, 2\pi)$ (totalized to $0$ when
$\gamma \le 0$). -/
noncomputable def wrappedNormalDensity (γ y : ℝ) : ℝ :=
  (√(2 * π * γ))⁻¹ * ∑' m : ℤ, Real.exp (-(y + 2 * (m : ℝ) * π) ^ 2 / (2 * γ))

/-- Definitional expansion of `wrappedNormalDensity`. -/
theorem wrappedNormalDensity_def (γ y : ℝ) :
    wrappedNormalDensity γ y =
      (√(2 * π * γ))⁻¹ * ∑' m : ℤ, Real.exp (-(y + 2 * (m : ℝ) * π) ^ 2 / (2 * γ)) := by
  rfl

/-- Applied formula for `wrappedNormalDensity`. -/
@[simp]
theorem wrappedNormalDensity_apply (γ y : ℝ) :
    wrappedNormalDensity γ y =
      (√(2 * π * γ))⁻¹ * ∑' m : ℤ, Real.exp (-(y + 2 * (m : ℝ) * π) ^ 2 / (2 * γ)) := by
  rfl

/-- At nonpositive effective error $\gamma \le 0$, the totalized wrapped normal density vanishes. -/
theorem wrappedNormalDensity_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (y : ℝ) :
    wrappedNormalDensity γ y = 0 := by
  rw [wrappedNormalDensity_def]
  have hle : 2 * π * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos pi_pos).le hγ
  rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero, zero_mul]

/-- For $\gamma > 0$, `wrappedNormalDensity γ y` coincides with the wrapped centered Gaussian
density `wrappedPDF (gaussianPDFReal 0 γ.toNNReal) y`. -/
theorem wrappedNormalDensity_eq_wrappedPDF {γ : ℝ} (hγ : 0 < γ) (y : ℝ) :
    wrappedNormalDensity γ y = wrappedPDF (gaussianPDFReal 0 γ.toNNReal) y := by
  rw [wrappedNormalDensity_def, wrappedPDF_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [gaussianPDFReal_def, Real.coe_toNNReal γ hγ.le]
  simp only [sub_zero]

/-- For $\gamma > 0$, `wrappedNormalDensity γ y` equals $(2\pi)^{-1}$ times
`TauCeti.Probability.wrappedNormalPDFReal 0 γ.toNNReal y`. -/
theorem wrappedNormalDensity_eq_inv_two_pi_mul_wrappedNormalPDFReal {γ : ℝ} (hγ : 0 < γ)
    (y : ℝ) :
    wrappedNormalDensity γ y =
      (2 * π)⁻¹ * TauCeti.Probability.wrappedNormalPDFReal 0 γ.toNNReal y := by
  rw [wrappedNormalDensity_eq_wrappedPDF hγ, wrappedPDF_gaussianPDFReal, AddCircle.coe_zero]

/-- Integer-harmonic characteristic moment $\mathbb{E}[e^{i p X}] = e^{i p \mu - \gamma p^2 / 2}$
of a Gaussian random variable $X \sim \mathcal{N}(\mu, \gamma)$ with $\gamma \ge 0$. -/
theorem integral_cexp_int_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (p : ℤ) :
    ∫ ω, Complex.exp (Complex.I * ((p : ℂ) * (X ω : ℂ))) ∂P =
      Complex.exp (Complex.I * ((p : ℂ) * (μ : ℂ)) - ((γ : ℂ) * (p : ℂ) ^ 2 / 2)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * ((p : ℂ) * (x : ℂ)))) (P.map X) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hmap :
      ∫ ω, Complex.exp (Complex.I * ((p : ℂ) * (X ω : ℂ))) ∂P =
        ∫ x, Complex.exp (((p : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂(gaussianReal μ γ.toNNReal) := by
    rw [← hX.map_eq, ← integral_map hX.aemeasurable hmeas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact congrArg Complex.exp (by push_cast; ring)
  rw [hmap, ← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal γ hγ]
  simp only [Complex.ofReal_intCast]
  ring_nf

private lemma integral_cexp_int_mul_centeredWrap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P)
    (η : ℝ) (p : ℤ) :
    ∫ ω, Complex.exp
        (Complex.I * ((p : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ))) ∂P =
      (Real.exp (-γ * (p : ℝ) ^ 2 / 2) : ℂ) := by
  have hwrap :
      (fun ω ↦ Complex.exp
          (Complex.I * ((p : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)))) =
        fun ω ↦ Complex.exp (-Complex.I * ((p : ℂ) * (μ : ℂ))) *
          Complex.exp (Complex.I * ((p : ℂ) * (wrapTwoPi (X ω) : ℂ))) := by
    ext ω
    rw [← Complex.exp_add]
    exact congrArg Complex.exp (by push_cast; ring)
  rw [hwrap, integral_const_mul, ← integral_cexp_int_mul_wrapTwoPi P X p,
    integral_cexp_int_mul_gaussianReal hγ hX p, ← Complex.exp_add]
  have hexp :
      -Complex.I * ((p : ℂ) * (μ : ℂ)) +
          (Complex.I * ((p : ℂ) * (μ : ℂ)) - (γ : ℂ) * (p : ℂ) ^ 2 / 2) =
        ((-γ * (p : ℝ) ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.ofReal_exp]

private lemma integrable_cexp_int_mul_centeredWrap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (μ η : ℝ) (p : ℤ) :
    Integrable (fun ω ↦ Complex.exp
      (Complex.I * ((p : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)))) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ Complex.exp
      (Complex.I * ((p : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)))) P := by
    have harg : Measurable fun x : ℝ ↦
        Complex.exp (Complex.I * ((p : ℂ) * ((-(μ + η) + wrapTwoPi x + η : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.add measurable_wrapTwoPi).add measurable_const))))
    exact (harg.comp_aemeasurable hX).aestronglyMeasurable
  refine Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnorm :
      ‖Complex.exp (Complex.I * ((p : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)))‖ =
        1 := by
    have hre :
        Complex.I * ((p : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)) =
          (((p : ℝ) * (-(μ + η) + wrapTwoPi (X ω) + η) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  exact hnorm.le

/-- First cosine moment $\mathbb{E}[\cos \Phi] = \sqrt{e^{-\gamma}}$ of the centered wrapped
Gaussian phase $\Phi = -(\mu + \eta) + (X \bmod 2\pi) + \eta$. -/
theorem integral_cos_centeredWrap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (η : ℝ) :
    ∫ ω, Real.cos (-(μ + η) + wrapTwoPi (X ω) + η) ∂P = √(Real.exp (-γ)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hint := integrable_cexp_int_mul_centeredWrap hX.aemeasurable μ η 1
  have hre :
      ∫ ω, Real.cos (-(μ + η) + wrapTwoPi (X ω) + η) ∂P =
        RCLike.re (∫ ω, Complex.exp
          (Complex.I * (((1 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ))) ∂P) := by
    rw [← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmul :
        Complex.I * (((1 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)) =
          ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ) * Complex.I := by
      simp [mul_comm]
    change Real.cos _ = (Complex.exp _).re
    rw [hmul, Complex.exp_ofReal_mul_I_re]
  rw [hre, integral_cexp_int_mul_centeredWrap hγ hX η 1]
  change (Real.exp (-γ * ((1 : ℤ) : ℝ) ^ 2 / 2) : ℂ).re = √(Real.exp (-γ))
  rw [Complex.ofReal_re]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
  congr 1
  norm_num

/-- First sine moment $\mathbb{E}[\sin \Phi] = 0$ of the centered wrapped Gaussian phase. -/
theorem integral_sin_centeredWrap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (η : ℝ) :
    ∫ ω, Real.sin (-(μ + η) + wrapTwoPi (X ω) + η) ∂P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hint := integrable_cexp_int_mul_centeredWrap hX.aemeasurable μ η 1
  have him :
      ∫ ω, Real.sin (-(μ + η) + wrapTwoPi (X ω) + η) ∂P =
        RCLike.im (∫ ω, Complex.exp
          (Complex.I * (((1 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ))) ∂P) := by
    rw [← integral_im hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmul :
        Complex.I * (((1 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)) =
          ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ) * Complex.I := by
      simp [mul_comm]
    change Real.sin _ = (Complex.exp _).im
    rw [hmul, Complex.exp_ofReal_mul_I_im]
  rw [him, integral_cexp_int_mul_centeredWrap hγ hX η 1]
  change (Real.exp (-γ * ((1 : ℤ) : ℝ) ^ 2 / 2) : ℂ).im = 0
  exact Complex.ofReal_im _

/-- Second harmonic cosine moment $\mathbb{E}[\cos(2\Phi)] = e^{-2\gamma}$ of the centered
wrapped Gaussian phase. -/
theorem integral_cos_two_mul_centeredWrap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (η : ℝ) :
    ∫ ω, Real.cos (2 * (-(μ + η) + wrapTwoPi (X ω) + η)) ∂P = Real.exp (-2 * γ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hint := integrable_cexp_int_mul_centeredWrap hX.aemeasurable μ η 2
  have hre :
      ∫ ω, Real.cos (2 * (-(μ + η) + wrapTwoPi (X ω) + η)) ∂P =
        RCLike.re (∫ ω, Complex.exp
          (Complex.I * (((2 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ))) ∂P) := by
    rw [← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmul :
        Complex.I * (((2 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)) =
          ((2 * (-(μ + η) + wrapTwoPi (X ω) + η) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    change Real.cos _ = (Complex.exp _).re
    rw [hmul, Complex.exp_ofReal_mul_I_re]
  rw [hre, integral_cexp_int_mul_centeredWrap hγ hX η 2]
  change (Real.exp (-γ * ((2 : ℤ) : ℝ) ^ 2 / 2) : ℂ).re = Real.exp (-2 * γ)
  rw [Complex.ofReal_re]
  congr 1
  norm_num
  ring

/-- Second harmonic sine moment $\mathbb{E}[\sin(2\Phi)] = 0$ of the centered wrapped Gaussian
phase. -/
theorem integral_sin_two_mul_centeredWrap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (η : ℝ) :
    ∫ ω, Real.sin (2 * (-(μ + η) + wrapTwoPi (X ω) + η)) ∂P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hint := integrable_cexp_int_mul_centeredWrap hX.aemeasurable μ η 2
  have him :
      ∫ ω, Real.sin (2 * (-(μ + η) + wrapTwoPi (X ω) + η)) ∂P =
        RCLike.im (∫ ω, Complex.exp
          (Complex.I * (((2 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ))) ∂P) := by
    rw [← integral_im hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmul :
        Complex.I * (((2 : ℤ) : ℂ) * ((-(μ + η) + wrapTwoPi (X ω) + η : ℝ) : ℂ)) =
          ((2 * (-(μ + η) + wrapTwoPi (X ω) + η) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    change Real.sin _ = (Complex.exp _).im
    rw [hmul, Complex.exp_ofReal_mul_I_im]
  rw [him, integral_cexp_int_mul_centeredWrap hγ hX η 2]
  change (Real.exp (-γ * ((2 : ℤ) : ℝ) ^ 2 / 2) : ℂ).im = 0
  exact Complex.ofReal_im _

private lemma integrable_cos_two_mul_centeredWrap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (μ η : ℝ) :
    Integrable (fun ω ↦ Real.cos (2 * (-(μ + η) + wrapTwoPi (X ω) + η))) P := by
  have hm : AEStronglyMeasurable
      (fun ω ↦ Real.cos (2 * (-(μ + η) + wrapTwoPi (X ω) + η))) P :=
    ((Real.continuous_cos.measurable.comp (measurable_const.mul
      ((measurable_const.add measurable_wrapTwoPi).add measurable_const))).comp_aemeasurable
      hX).aestronglyMeasurable
  exact Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun ω ↦ Real.abs_cos_le_one _)

/-- Second moment $\mathbb{E}[\cos^2 \Phi] = (1 + e^{-2\gamma}) / 2$ of the centered wrapped
Gaussian phase. -/
theorem integral_cos_sq_centeredWrap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (η : ℝ) :
    ∫ ω, (Real.cos (-(μ + η) + wrapTwoPi (X ω) + η)) ^ 2 ∂P =
      (1 + Real.exp (-2 * γ)) / 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hcos :
      (fun ω ↦ (Real.cos (-(μ + η) + wrapTwoPi (X ω) + η)) ^ 2) =
        fun ω ↦ (1 + Real.cos (2 * (-(μ + η) + wrapTwoPi (X ω) + η))) / 2 := by
    ext ω
    rw [Real.cos_sq]
    ring
  rw [hcos, integral_div, integral_add (integrable_const _)
      (integrable_cos_two_mul_centeredWrap hX.aemeasurable μ η),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_cos_two_mul_centeredWrap_eq hγ hX η]

/-- Second moment $\mathbb{E}[\sin^2 \Phi] = (1 - e^{-2\gamma}) / 2$ of the centered wrapped
Gaussian phase. -/
theorem integral_sin_sq_centeredWrap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (η : ℝ) :
    ∫ ω, (Real.sin (-(μ + η) + wrapTwoPi (X ω) + η)) ^ 2 ∂P =
      (1 - Real.exp (-2 * γ)) / 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsin :
      (fun ω ↦ (Real.sin (-(μ + η) + wrapTwoPi (X ω) + η)) ^ 2) =
        fun ω ↦ (1 - Real.cos (2 * (-(μ + η) + wrapTwoPi (X ω) + η))) / 2 := by
    ext ω
    rw [Real.sin_sq_eq_half_sub]
    ring
  rw [hsin, integral_div, integral_sub (integrable_const _)
      (integrable_cos_two_mul_centeredWrap hX.aemeasurable μ η),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_cos_two_mul_centeredWrap_eq hγ hX η]

/-- Cross moment $\mathbb{E}[\sin \Phi \cos \Phi] = 0$ of the centered wrapped Gaussian phase. -/
theorem integral_sin_mul_cos_centeredWrap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) (hX : HasLaw X (gaussianReal μ γ.toNNReal) P) (η : ℝ) :
    ∫ ω, Real.sin (-(μ + η) + wrapTwoPi (X ω) + η) *
        Real.cos (-(μ + η) + wrapTwoPi (X ω) + η) ∂P = 0 := by
  have htrig :
      (fun ω ↦ Real.sin (-(μ + η) + wrapTwoPi (X ω) + η) *
          Real.cos (-(μ + η) + wrapTwoPi (X ω) + η)) =
        fun ω ↦ Real.sin (2 * (-(μ + η) + wrapTwoPi (X ω) + η)) / 2 := by
    ext ω
    rw [Real.sin_two_mul]
    ring
  rw [htrig, integral_div, integral_sin_two_mul_centeredWrap_eq hγ hX η, zero_div]

/-- Under $r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$ with positive-semidefinite $\Sigma_i$,
$r_c \ne 0$, and $\lambda_c \ne 0$, the nominal total phase $\Phi_i$ reduced modulo $2\pi$ has the
centered wrapped normal law `wrappedNormalMeasure 0 (effectiveError r_c lam_c (covMat i)).toNNReal`.
-/
theorem hasLaw_nominalTotalPhase_addCircle {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ι → Ω → EuclideanSpace ℝ (Fin 3)} {μ : ι → EuclideanSpace ℝ (Fin 3)}
    {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ} {r_c : EuclideanSpace ℝ (Fin 3)}
    {lam_c : ℝ} {η : ι → ℝ} (i : ι)
    (hr : HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hcov : (covMat i).PosSemidef) (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    HasLaw
      (fun ω ↦ ((totalPhase (nominalPhase (fun j ↦ unwrappedPhaseMean r_c lam_c (μ j)) η)
        (fun j ↦ phaseOffset r_c lam_c (r j ω)) η i : ℝ) : AddCircle (2 * π)))
      (TauCeti.Probability.wrappedNormalMeasure 0
        (effectiveError r_c lam_c (covMat i)).toNNReal) P := by
  have hX : HasLaw (fun ω ↦ unwrappedPhaseOffset r_c lam_c (r i ω))
      (gaussianReal (unwrappedPhaseMean r_c lam_c (μ i))
        (effectiveError r_c lam_c (covMat i)).toNNReal) P :=
    hasLaw_unwrappedPhaseOffset hr hcov hrc hlam
  have hadd := hX.coe_wrappedNormalMeasure.add_const_wrappedNormalMeasure
    ((-unwrappedPhaseMean r_c lam_c (μ i) : ℝ) : AddCircle (2 * π))
  have hm :
      ((unwrappedPhaseMean r_c lam_c (μ i) : ℝ) : AddCircle (2 * π)) +
          ((-unwrappedPhaseMean r_c lam_c (μ i) : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero]
  rw [hm] at hadd
  refine hadd.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [totalPhase_apply, nominalPhase_apply, phaseOffset_apply]
  have hsplit :
      -(unwrappedPhaseMean r_c lam_c (μ i) + η i) +
          wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r i ω)) + η i =
        wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r i ω)) +
          (-unwrappedPhaseMean r_c lam_c (μ i)) := by
    ring
  rw [hsplit, AddCircle.coe_add, coe_wrapTwoPi]

/-- Under $r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$ with positive-semidefinite $\Sigma_i$,
$r_c \ne 0$, $\lambda_c \ne 0$, and positive effective error $\gamma_i > 0$, pushing forward along
$\omega \mapsto (\Phi_i(\omega) \bmod 2\pi)$ yields the measure on $[0, 2\pi)$ with wrapped
normal density `wrappedNormalDensity γ_i`. -/
theorem map_wrapTwoPi_nominalTotalPhase_eq_withDensity {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} {η : ι → ℝ} (i : ι)
    (hr : HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hcov : (covMat i).PosSemidef) (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0)
    (hγ_pos : 0 < effectiveError r_c lam_c (covMat i)) :
    P.map (fun ω ↦ wrapTwoPi
        (totalPhase (nominalPhase (fun j ↦ unwrappedPhaseMean r_c lam_c (μ j)) η)
          (fun j ↦ phaseOffset r_c lam_c (r j ω)) η i)) =
      (volume.restrict (Set.Ico 0 (2 * π))).withDensity
        fun y ↦ ENNReal.ofReal (wrappedNormalDensity (effectiveError r_c lam_c (covMat i)) y) := by
  set ϱ : ℝ := unwrappedPhaseMean r_c lam_c (μ i)
  set γ : ℝ := effectiveError r_c lam_c (covMat i)
  set X : Ω → ℝ := fun ω ↦ unwrappedPhaseOffset r_c lam_c (r i ω)
  have hX : HasLaw X (gaussianReal ϱ γ.toNNReal) P :=
    hasLaw_unwrappedPhaseOffset hr hcov hrc hlam
  have hsub : HasLaw (fun ω ↦ X ω - ϱ) (gaussianReal 0 γ.toNNReal) P := by
    simpa [sub_self] using gaussianReal_sub_const hX ϱ
  have hfn :
      (fun ω ↦ wrapTwoPi
          (totalPhase (nominalPhase (fun j ↦ unwrappedPhaseMean r_c lam_c (μ j)) η)
            (fun j ↦ phaseOffset r_c lam_c (r j ω)) η i)) =
        wrapTwoPi ∘ fun ω ↦ X ω - ϱ := by
    ext ω
    simp only [Function.comp_apply, totalPhase_apply, nominalPhase_apply, phaseOffset_apply]
    have hcoe :
        ((-(unwrappedPhaseMean r_c lam_c (μ i) + η i) +
            wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r i ω)) + η i : ℝ) :
              AddCircle (2 * π)) =
          ((X ω - ϱ : ℝ) : AddCircle (2 * π)) := by
      rw [AddCircle.coe_add, AddCircle.coe_add, coe_wrapTwoPi, ← AddCircle.coe_add,
        ← AddCircle.coe_add]
      congr 1
      dsimp only [ϱ, X]
      ring
    calc
      wrapTwoPi (-(unwrappedPhaseMean r_c lam_c (μ i) + η i) +
          wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r i ω)) + η i)
        = (AddCircle.equivIco (2 * π) 0
            ((-(unwrappedPhaseMean r_c lam_c (μ i) + η i) +
              wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r i ω)) + η i : ℝ) :
                AddCircle (2 * π)) : ℝ) := wrapTwoPi_def _
      _ = (AddCircle.equivIco (2 * π) 0 ((X ω - ϱ : ℝ) : AddCircle (2 * π)) : ℝ) :=
            congrArg Subtype.val (congrArg (AddCircle.equivIco (2 * π) 0) hcoe)
      _ = wrapTwoPi (X ω - ϱ) := (wrapTwoPi_def _).symm
  have hv : γ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hγ_pos).ne'
  rw [hfn,
    ← AEMeasurable.map_map_of_aemeasurable measurable_wrapTwoPi.aemeasurable hsub.aemeasurable,
    hsub.map_eq, gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def,
    map_wrapTwoPi_withDensity (measurable_gaussianPDFReal 0 γ.toNNReal)
      (gaussianPDFReal_nonneg 0 γ.toNNReal) (integrable_gaussianPDFReal 0 γ.toNNReal)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← wrappedNormalDensity_eq_wrappedPDF hγ_pos]

/-- Almost-everywhere measurability of the centered wrapped phase
$-(\mu + \eta) + (X \bmod 2\pi) + \eta$. -/
theorem aemeasurable_centeredWrap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (μ η : ℝ) :
    AEMeasurable (fun ω ↦ -(μ + η) + wrapTwoPi (X ω) + η) P :=
  ((measurable_const.add measurable_wrapTwoPi).add measurable_const).comp_aemeasurable hX

/-- Almost-everywhere strong measurability of a measurable observable composed with the centered
wrapped phase. -/
theorem aestronglyMeasurable_comp_centeredWrap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (μ η : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun ω ↦ f (-(μ + η) + wrapTwoPi (X ω) + η)) P :=
  (hf.comp_aemeasurable (aemeasurable_centeredWrap hX μ η)).aestronglyMeasurable

/-- On a probability space, every uniformly bounded a.e. strongly measurable real function lies in
$L^2$. -/
theorem memLp_two_of_aestronglyMeasurable_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (C : ℝ) (hb : ∀ ω, |f ω| ≤ C) : MemLp f 2 P :=
  MemLp.of_bound hf C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hb ω)

/-- On a probability space, every uniformly bounded a.e. strongly measurable real function is
Bochner integrable. -/
theorem integrable_of_aestronglyMeasurable_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (C : ℝ) (hb : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hb ω)

/-- Product bound $|a b| \le 1$ when $|a| \le 1$ and $|b| \le 1$. -/
theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc
    |a| * |b| ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

/-- Centered wrapped phases $-(\varrho_i + \eta_i) + (X_i \bmod 2\pi) + \eta_i$ preserve mutual
independence of the underlying phase offsets $X_i$. -/
theorem iIndepFun_centeredPhase {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hind : iIndepFun X P) (ϱ η : ι → ℝ) :
    iIndepFun (fun i ω ↦ -(ϱ i + η i) + wrapTwoPi (X i ω) + η i) P :=
  hind.comp (fun i x ↦ -(ϱ i + η i) + wrapTwoPi x + η i) fun _ ↦
    (measurable_const.add measurable_wrapTwoPi).add measurable_const

end WrappedNormalMoments

end Papers.arxiv_2003_12637
