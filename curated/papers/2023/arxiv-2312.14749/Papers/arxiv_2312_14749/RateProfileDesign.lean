module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Zunker, Marvin Geiselhart, Lucas
   Johannsen, Claus Kestel, Stephan ten Brink, Timo Vogt, Norbert Wehn, "Row-Merged Polar Codes:
   Analysis, Design and Decoder Implementation", arXiv:2312.14749 (v1),
   https://arxiv.org/abs/2312.14749v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14749.CosetFramework
public import Papers.arxiv_2312_14749.RowMergeDesign
public import Papers.arxiv_2312_14749.RowMergeEval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Iterative Rate-Profile Design, Verified $(1024, 512)$ Row-Merges, and Result Corollaries

This module formalizes Section III-C.2 (Algorithm 2 `alg:rate_profile_design`, non-decreasing rate
profiles, and Example 3 `ex:P5121024` together with Table II row 3), Section VI-A (Reed–Muller
minimum-distance preservation under row-merging), and Section VI-C (ASIC throughput, area
efficiency, energy efficiency, and power density identities) of `arXiv:2312.14749v1`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14749.initialRankedProfile`,
  `Papers.arxiv_2312_14749.rateProfileDesignLoop`,
  `Papers.arxiv_2312_14749.rateProfileDesign`,
  `Papers.arxiv_2312_14749.rateProfileDesign_spec`,
  `Papers.arxiv_2312_14749.rateProfileDesign_eq_none_of_full_rate`,
  `Papers.arxiv_2312_14749.nonDecreasing_of_rateProfileDesign_gt_minRowWeight`:
  iterative non-decreasing rate-profile design (`alg:rate_profile_design`), invariant verification,
  failure boundary at full rate, and Theorem 1 non-decreasing necessity.
* `Papers.arxiv_2312_14749.rateProfileDesignList`,
  `Papers.arxiv_2312_14749.rateProfileDesign_eq_list`,
  `Papers.arxiv_2312_14749.alg2_witness_sixteen_six_six`:
  computable list evaluation mirror for Algorithm 2 and concrete $[16, 6, 6]_2$ row-merged design
  witness lifting a decreasing $[16, 6, 4]_2$ profile to $d_{\min} = 6$.
* `Papers.arxiv_2312_14749.rm_five_ten_params`,
  `Papers.arxiv_2312_14749.example3FrozenLast7`,
  `Papers.arxiv_2312_14749.example3Top12Weight16`,
  `Papers.arxiv_2312_14749.example3RowMerges`,
  `Papers.arxiv_2312_14749.example3RowMerges_valid_and_zero_xor`,
  `Papers.arxiv_2312_14749.example3_nonvacuity_witness`:
  Reed–Muller $\mathcal{RM}(5, 10)$ parameters, characterization of the last $12$ and last $7$
  weight-$16$ channels $< 1024$, verification of Table II row 3 (`example3RowMerges`), and a
  concrete $[1024, 512]_2$ non-vacuity witness.
* `Papers.arxiv_2312_14749.rowMergedPolarCode_polarReedMullerSet_minDist`,
  `Papers.arxiv_2312_14749.codedThroughput`,
  `Papers.arxiv_2312_14749.areaEfficiency`,
  `Papers.arxiv_2312_14749.energyEfficiency`,
  `Papers.arxiv_2312_14749.powerDensity_eq_energyEfficiency_mul_areaEfficiency`:
  minimum-distance invariance for row-merged Reed–Muller codes and ASIC metric identities.

## Source correspondence

* `sec_design.tex`: lines 166–208 (Alg. `alg:rate_profile_design`,
  Example `ex:P5121024`)
* `tables/row_merges.tex`: lines 15–17
* `sec_results.tex`: lines 62–66, 248–251

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14749

open Finset Matrix TauCeti InformationTheory
open scoped BigOperators

/-! ### Section III-C.2: Iterative Non-Decreasing Rate-Profile Design (Algorithm 2) -/

/-- Initial $K$-channel rate-profile $\mathcal{I}_0 = \{q_j \mid j \in \mathbb{Z}_K\}$ formed by
the $K$ most reliable channels under ranking `q`. -/
def initialRankedProfile (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n))) (K : ℕ) :
    Finset (Fin (2 ^ n)) :=
  (finInitialInterval n K).image q

theorem initialRankedProfile_def (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n))) (K : ℕ) :
    initialRankedProfile n q K = (finInitialInterval n K).image q := (rfl)

@[simp] theorem initialRankedProfile_zero (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n))) :
    initialRankedProfile n q 0 = ∅ := by simp [initialRankedProfile_def]

@[simp] theorem initialRankedProfile_two_pow (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n))) :
    initialRankedProfile n q (2 ^ n) = Finset.univ := by
  ext x; simp only [initialRankedProfile_def, finInitialInterval_two_pow, Finset.mem_image,
    Finset.mem_univ, true_and, iff_true]
  exact ⟨q.symm x, q.apply_symm_apply x⟩

theorem card_initialRankedProfile {n K : ℕ} (q : Equiv.Perm (Fin (2 ^ n))) (hK : K ≤ 2 ^ n) :
    (initialRankedProfile n q K).card = K := by
  rw [initialRankedProfile_def, Finset.card_image_of_injective _ q.injective]
  have hbij : finInitialInterval n K =
      (Finset.range K).attach.image fun j ↦
        (⟨j.1, (Finset.mem_range.mp j.2).trans_le hK⟩ : Fin (2 ^ n)) := by
    ext x
    simp only [mem_finInitialInterval, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨x.1, hx, Fin.ext rfl⟩, fun ⟨a, ha, hax⟩ ↦ hax ▸ ha⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private theorem q_next_notMem_initialRankedProfile {n m : ℕ} (q : Equiv.Perm (Fin (2 ^ n)))
    (hm : m < 2 ^ n) : q ⟨m, hm⟩ ∉ initialRankedProfile n q m := by
  simp only [initialRankedProfile_def, Finset.mem_image, mem_finInitialInterval]
  rintro ⟨j, hj, heq⟩
  have hj_eq : j = ⟨m, hm⟩ := q.injective heq
  rw [hj_eq] at hj
  exact lt_irrefl m hj

private theorem initialRankedProfile_subset_succ (n m : ℕ) (q : Equiv.Perm (Fin (2 ^ n))) :
    initialRankedProfile n q m ⊆ initialRankedProfile n q (m + 1) := by
  intro x hx
  simp only [initialRankedProfile_def, Finset.mem_image, mem_finInitialInterval] at hx ⊢
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

/-- Recursive state loop for Algorithm 2 (`alg:rate_profile_design`), swapping the largest
minimum-weight active channel $\max(\mathcal{I}_{w_{\min}})$ for the next best unused ranked
channel $q_{K + \kappa}$ and recomputing $\mathcal{R} = \mathrm{merge\_rows}(\mathcal{I})$ until
$d_{\min}^* \le d_{\min}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$ or $K + \kappa = 2^n$. -/
noncomputable def rateProfileDesignLoop (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n)))
    (K dMinStar κ : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    Option (Finset (Fin (2 ^ n)) × Finset (Fin (2 ^ n) × Fin (2 ^ n))) :=
  if rowMergedMinDist n I R < dMinStar then
    if hlt : K + κ < 2 ^ n then
      if hne : (minWeightIndices n I).Nonempty then
        let iMax := (minWeightIndices n I).max' hne
        let I' := insert (q ⟨K + κ, hlt⟩) (I.erase iMax)
        let R' := mergeRows n I'
        rateProfileDesignLoop n q K dMinStar (κ + 1) I' R'
      else
        none
    else
      none
  else
    some (I, R)
termination_by 2 ^ n - (K + κ)
decreasing_by omega

/-- Unfolding equation for `rateProfileDesignLoop`. -/
theorem rateProfileDesignLoop_eq (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n)))
    (K dMinStar κ : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    rateProfileDesignLoop n q K dMinStar κ I R =
      if rowMergedMinDist n I R < dMinStar then
        if hlt : K + κ < 2 ^ n then
          if hne : (minWeightIndices n I).Nonempty then
            let iMax := (minWeightIndices n I).max' hne
            let I' := insert (q ⟨K + κ, hlt⟩) (I.erase iMax)
            let R' := mergeRows n I'
            rateProfileDesignLoop n q K dMinStar (κ + 1) I' R'
          else
            none
        else
          none
      else
        some (I, R) := by
  conv_lhs => rw [rateProfileDesignLoop]

/-- Iterative non-decreasing row-merged polar code rate-profile design (Algorithm 2). -/
noncomputable def rateProfileDesign (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n)))
    (K dMinStar : ℕ) :
    Option (Finset (Fin (2 ^ n)) × Finset (Fin (2 ^ n) × Fin (2 ^ n))) :=
  rateProfileDesignLoop n q K dMinStar 0 (initialRankedProfile n q K) ∅

theorem rateProfileDesign_def (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n))) (K dMinStar : ℕ) :
    rateProfileDesign n q K dMinStar =
      rateProfileDesignLoop n q K dMinStar 0 (initialRankedProfile n q K) ∅ := (rfl)

private theorem rateProfileDesignLoop_spec_aux (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n)))
    (K dMinStar : ℕ) :
    ∀ (m κ : ℕ) (I : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
      (IOut : Finset (Fin (2 ^ n))) (ROut : Finset (Fin (2 ^ n) × Fin (2 ^ n))),
      2 ^ n - (K + κ) ≤ m →
      I.card = K →
      I ⊆ initialRankedProfile n q (K + κ) →
      ValidRowMerges I R →
      DisjointFrozenTargets R →
      (R = ∅ ∨ R = mergeRows n I) →
      rateProfileDesignLoop n q K dMinStar κ I R = some (IOut, ROut) →
      IOut.card = K ∧
        Module.finrank (ZMod 2) (rowMergedPolarCode n IOut ROut) = K ∧
        ValidRowMerges IOut ROut ∧
        DisjointFrozenTargets ROut ∧
        totalDynamicFrozenXorCount IOut (rowMergeMatrix IOut ROut) = 0 ∧
        dMinStar ≤ rowMergedMinDist n IOut ROut ∧
        minRowWeight n IOut ≤ rowMergedMinDist n IOut ROut ∧
        (ROut = ∅ ∨ ROut = mergeRows n IOut)
  | 0, κ, I, R, IOut, ROut, hm, hcard, _, hValid, hDisj, hR_form, hres => by
    rw [rateProfileDesignLoop_eq] at hres
    by_cases hlt : rowMergedMinDist n I R < dMinStar
    · simp only [hlt, ↓reduceIte] at hres
      split_ifs at hres with hbound hne
      · omega
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      exact ⟨hcard, hcard ▸ finrank_rowMergedPolarCode hValid, hValid, hDisj,
        totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero hDisj, not_lt.mp hlt,
        minRowWeight_le_rowMergedMinDist hValid, hR_form⟩
  | m + 1, κ, I, R, IOut, ROut, hm, hcard, hsub, hValid, hDisj, hR_form, hres => by
    rw [rateProfileDesignLoop_eq] at hres
    by_cases hlt : rowMergedMinDist n I R < dMinStar
    · simp only [hlt, ↓reduceIte] at hres
      split_ifs at hres with hbound hne
      · let iMax := (minWeightIndices n I).max' hne
        have hiMax_mem : iMax ∈ I := minWeightIndices_subset n I (Finset.max'_mem _ hne)
        have hq_not_prefix : q ⟨K + κ, hbound⟩ ∉ initialRankedProfile n q (K + κ) :=
          q_next_notMem_initialRankedProfile q hbound
        have hq_not_I : q ⟨K + κ, hbound⟩ ∉ I := fun hmem ↦ hq_not_prefix (hsub hmem)
        have hq_not_erase : q ⟨K + κ, hbound⟩ ∉ I.erase iMax :=
          fun hmem ↦ hq_not_I (Finset.mem_of_mem_erase hmem)
        let I' := insert (q ⟨K + κ, hbound⟩) (I.erase iMax)
        let R' := mergeRows n I'
        have hcard' : I'.card = K := by
          rw [Finset.card_insert_of_notMem hq_not_erase, Finset.card_erase_of_mem hiMax_mem, hcard]
          have hpos : 0 < K := by rw [← hcard]; exact Finset.card_pos.mpr ⟨iMax, hiMax_mem⟩
          omega
        have hsub' : I' ⊆ initialRankedProfile n q (K + (κ + 1)) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_erase
          · simp only [initialRankedProfile_def, Finset.mem_image, mem_finInitialInterval]
            exact ⟨⟨K + κ, hbound⟩, by dsimp only; omega, rfl⟩
          · exact initialRankedProfile_subset_succ n (K + κ) q
              (hsub (Finset.mem_of_mem_erase hx_erase))
        exact rateProfileDesignLoop_spec_aux n q K dMinStar m (κ + 1) I' R' IOut ROut
          (by omega) hcard' hsub' (validRowMerges_mergeRows n I')
          (disjointFrozenTargets_mergeRows n I') (Or.inr rfl) hres
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      exact ⟨hcard, hcard ▸ finrank_rowMergedPolarCode hValid, hValid, hDisj,
        totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero hDisj, not_lt.mp hlt,
        minRowWeight_le_rowMergedMinDist hValid, hR_form⟩

/-- Main soundness theorem for Algorithm 2 (`alg:rate_profile_design`): whenever
`rateProfileDesign n q K dMinStar = some (I, R)` for $K \le 2^n$, `I` has cardinality $K$,
`rowMergedPolarCode n I R` has dimension $K$, `R` is valid with disjoint frozen targets and zero
dynamic-frozen XOR overhead ($N_{\mathrm{XOR}} = 0$), and $d_{\min}^* \le
d_{\min}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$. -/
theorem rateProfileDesign_spec {n K dMinStar : ℕ} {q : Equiv.Perm (Fin (2 ^ n))}
    {I : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hK : K ≤ 2 ^ n) (hres : rateProfileDesign n q K dMinStar = some (I, R)) :
    I.card = K ∧
      Module.finrank (ZMod 2) (rowMergedPolarCode n I R) = K ∧
      ValidRowMerges I R ∧
      DisjointFrozenTargets R ∧
      totalDynamicFrozenXorCount I (rowMergeMatrix I R) = 0 ∧
      dMinStar ≤ rowMergedMinDist n I R ∧
      minRowWeight n I ≤ rowMergedMinDist n I R ∧
      (R = ∅ ∨ R = mergeRows n I) := by
  rw [rateProfileDesign_def] at hres
  exact rateProfileDesignLoop_spec_aux n q K dMinStar (2 ^ n - K) 0
    (initialRankedProfile n q K) ∅ I R (by omega) (card_initialRankedProfile q hK)
    (by simp) (validRowMerges_empty _) disjointFrozenTargets_empty (Or.inl rfl) hres

/-- At full code dimension $K = 2^n$, the initial rate-profile is $\mathbb{Z}_{2^n}$ with
$d_{\min} = 1$, so Algorithm 2 immediately returns `none` (design failure) for any target
$d_{\min}^* > 1$. -/
theorem rateProfileDesign_eq_none_of_full_rate {n dMinStar : ℕ}
    (q : Equiv.Perm (Fin (2 ^ n))) (hd : 1 < dMinStar) :
    rateProfileDesign n q (2 ^ n) dMinStar = none := by
  rw [rateProfileDesign_def, rateProfileDesignLoop_eq, initialRankedProfile_two_pow,
    rowMergedMinDist_empty_right]
  have h0 : (0 : Fin (2 ^ n)) ∈ (Finset.univ : Finset (Fin (2 ^ n))) := Finset.mem_univ _
  have hmin : minRowWeight n Finset.univ ≤ 1 := by
    simpa [hammingNorm_polarTransformRow] using minRowWeight_le_hammingNorm h0
  have hlt : minRowWeight n Finset.univ < dMinStar := hmin.trans_lt hd
  simp [hlt]

/-- Theorem 1 necessity for Algorithm 2 (`sec_design.tex:174`): whenever Algorithm 2 returns a code
whose row-merged minimum distance strictly exceeds $w_{\min}(\mathcal{I})$, its rate-profile
$\mathcal{I}$ cannot be decreasing. -/
theorem nonDecreasing_of_rateProfileDesign_gt_minRowWeight {n K dMinStar : ℕ}
    {q : Equiv.Perm (Fin (2 ^ n))} {I : Finset (Fin (2 ^ n))}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))} (hK : K ≤ 2 ^ n)
    (hres : rateProfileDesign n q K dMinStar = some (I, R))
    (hgt : minRowWeight n I < rowMergedMinDist n I R) :
    ¬ IsDecreasingPolarSet n I := by
  intro hdec
  have hValid := (rateProfileDesign_spec hK hres).2.2.1
  have heq := hammingMinDist_rowMergedPolarCode_eq_of_isDecreasingPolarSet hdec hValid
  rw [← rowMergedMinDist_def, ← minRowWeight_def] at heq
  omega

/-! ### Computable List Mirror for Algorithm 2 and Concrete $[16, 6, 6]_2$ Witness -/

/-- Fuel-bounded computable list loop for Algorithm 2 (`alg:rate_profile_design`). -/
@[expose] def rateProfileDesignListLoop (n : ℕ) (qL : List (Fin (2 ^ n))) (K dMinStar : ℕ) :
    ℕ → ℕ → List (Fin (2 ^ n)) → List (Fin (2 ^ n) × Fin (2 ^ n)) →
      Option (List (Fin (2 ^ n)) × List (Fin (2 ^ n) × Fin (2 ^ n)))
  | 0, _, _, _ => none
  | fuel + 1, κ, IL, RL =>
    if rowMergedMinDistList n IL RL < dMinStar then
      if K + κ < 2 ^ n then
        match (minWeightIndicesList n IL).getLast?, qL[K + κ]? with
        | some iMax, some qNew =>
          let IL' := (List.finRange (2 ^ n)).filter fun x ↦
            (IL.contains x && (x != iMax)) || (x == qNew)
          let RL' := mergeRowsWindowedList (2 ^ n) n IL'
          rateProfileDesignListLoop n qL K dMinStar fuel (κ + 1) IL' RL'
        | _, _ => none
      else
        none
    else
      some (IL, RL)

/-- Pure list-based evaluation mirror of `rateProfileDesign`. -/
@[expose] def rateProfileDesignList (n : ℕ) (qL : List (Fin (2 ^ n))) (K dMinStar : ℕ) :
    Option (List (Fin (2 ^ n)) × List (Fin (2 ^ n) × Fin (2 ^ n))) :=
  let initSet := qL.take K
  let IL₀ := (List.finRange (2 ^ n)).filter fun x ↦ initSet.contains x
  rateProfileDesignListLoop n qL K dMinStar (2 ^ n + 1) 0 IL₀ []

private theorem getLast?_eq_some_max'_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {L : List α} {S : Finset α}, L.Pairwise (· < ·) → L.toFinset = S →
      (hne : S.Nonempty) → L.getLast? = some (S.max' hne)
  | [], _, _, hS, hne => by
    simp only [List.toFinset_nil] at hS
    subst hS; exact (Finset.not_nonempty_empty hne).elim
  | [a], S, _, hS, hne => by
    have hSa : S = {a} := by rw [← hS]; ext x; simp
    subst hSa; simp
  | a :: b :: bs, S, hPair, hS, hne => by
    have hPair_tail : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hPair).2
    have hlt_all := (List.pairwise_cons.mp hPair).1
    let S' : Finset α := (b :: bs).toFinset
    have hne' : S'.Nonempty := ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩
    have ih := getLast?_eq_some_max'_of_pairwise_lt hPair_tail rfl hne'
    have ha_lt_max : a < S'.max' hne' :=
      hlt_all _ (List.mem_toFinset.mp (Finset.max'_mem S' hne'))
    have hS_ins : S = insert a S' := by rw [← hS]; ext x; simp [S']
    have hmax_eq : S.max' hne = S'.max' hne' := by
      apply le_antisymm
      · refine Finset.max'_le S hne _ fun x hx ↦ ?_
        rw [hS_ins, Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · exact ha_lt_max.le
        · exact Finset.le_max' S' x hx'
      · refine Finset.max'_le S' hne' _ fun x hx ↦ ?_
        exact Finset.le_max' S x (hS_ins ▸ Finset.mem_insert_of_mem hx)
    rw [List.getLast?_cons_cons, ih, hmax_eq]

private theorem pairwise_lt_finRange_filter {n : ℕ} (p : Fin (2 ^ n) → Bool) :
    ((List.finRange (2 ^ n)).filter p).Pairwise (· < ·) :=
  (List.pairwise_iff_getElem.mpr fun _ _ _ _ hab ↦ by simp [hab]).filter _

private theorem toFinset_rateProfileDesignListLoop (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n)))
    {qL : List (Fin (2 ^ n))} (hqL_get : ∀ j : Fin (2 ^ n), qL[j.1]? = some (q j))
    (K dMinStar : ℕ) :
    ∀ (fuel κ : ℕ) (IL : List (Fin (2 ^ n))) (RL : List (Fin (2 ^ n) × Fin (2 ^ n)))
      (I : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n))),
      2 ^ n - (K + κ) < fuel →
      IL.Pairwise (· < ·) → IL.toFinset = I → RL.toFinset = R → ValidRowMerges I R →
      (rateProfileDesignListLoop n qL K dMinStar fuel κ IL RL).map
        (fun p ↦ (p.1.toFinset, p.2.toFinset)) = rateProfileDesignLoop n q K dMinStar κ I R
  | 0, _, _, _, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | fuel + 1, κ, IL, RL, I, R, hlt, hPair, hIL, hRL, hValid => by
    rw [rateProfileDesignListLoop, rateProfileDesignLoop_eq]
    rw [← rowMergedMinDist_eq_rowMergedMinDistList hPair hIL hRL hValid]
    split_ifs with hdist hbound hne
    · have hget_q : qL[K + κ]? = some (q ⟨K + κ, hbound⟩) := hqL_get ⟨K + κ, hbound⟩
      have hlast : (minWeightIndicesList n IL).getLast? =
          some ((minWeightIndices n I).max' hne) :=
        getLast?_eq_some_max'_of_pairwise_lt (pairwise_lt_minWeightIndicesList n IL)
          (toFinset_minWeightIndicesList hIL) hne
      rw [hlast, hget_q]
      dsimp only
      let iMax := (minWeightIndices n I).max' hne
      let qNew := q ⟨K + κ, hbound⟩
      let IL' := (List.finRange (2 ^ n)).filter fun x ↦
        (IL.contains x && (x != iMax)) || (x == qNew)
      let RL' := mergeRowsWindowedList (2 ^ n) n IL'
      have hPair' : IL'.Pairwise (· < ·) := pairwise_lt_finRange_filter _
      have hIL' : IL'.toFinset = insert qNew (I.erase iMax) := by
        ext x
        simp only [IL', List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.or_eq_true, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq,
          bne_iff_ne, beq_iff_eq, Finset.mem_insert, Finset.mem_erase, ← hIL]
        tauto
      have hRL' : RL'.toFinset = mergeRows n (insert qNew (I.erase iMax)) := by
        rw [mergeRows_def]
        exact toFinset_mergeRowsWindowedList (2 ^ n) n hPair' hIL'
      exact toFinset_rateProfileDesignListLoop n q hqL_get K dMinStar fuel
        (κ + 1) IL' RL' (insert qNew (I.erase iMax)) (mergeRows n (insert qNew (I.erase iMax)))
        (by omega) hPair' hIL' hRL' (validRowMerges_mergeRows n _)
    · have hnil : minWeightIndicesList n IL = [] := by
        by_contra hne_list
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne_list
        exact hne ⟨x, (toFinset_minWeightIndicesList hIL) ▸ List.mem_toFinset.mpr hx⟩
      rw [hnil]
      rfl
    · rfl
    · simp only [Option.map_some, hIL, hRL]

/-- Equivalence between `rateProfileDesignList` and `rateProfileDesign`. -/
theorem rateProfileDesign_eq_list (n : ℕ) (q : Equiv.Perm (Fin (2 ^ n)))
    {qL : List (Fin (2 ^ n))} (hqL_len : qL.length = 2 ^ n)
    (hqL_get : ∀ j : Fin (2 ^ n), qL[j.1]? = some (q j)) (K dMinStar : ℕ) :
    (rateProfileDesignList n qL K dMinStar).map (fun p ↦ (p.1.toFinset, p.2.toFinset)) =
      rateProfileDesign n q K dMinStar := by
  rw [rateProfileDesignList, rateProfileDesign_def]
  let IL₀ := (List.finRange (2 ^ n)).filter fun x ↦ (qL.take K).contains x
  have hIL₀ : IL₀.toFinset = initialRankedProfile n q K := by
    ext x
    simp only [IL₀, initialRankedProfile_def, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and, List.elem_eq_mem, decide_eq_true_eq,
      Finset.mem_image, mem_finInitialInterval]
    rw [List.mem_iff_getElem?]
    constructor
    · rintro ⟨j, hj⟩
      have hjn : j < min K qL.length := by
        by_contra hge
        have hlen : (qL.take K).length = min K qL.length := List.length_take
        rw [List.getElem?_eq_none (by omega)] at hj
        cases hj
      have hj_2n : j < 2 ^ n := (lt_min_iff.mp hjn).2.trans_le hqL_len.le
      rw [List.getElem?_take_of_lt (lt_min_iff.mp hjn).1, hqL_get ⟨j, hj_2n⟩] at hj
      exact ⟨⟨j, hj_2n⟩, (lt_min_iff.mp hjn).1, Option.some.inj hj⟩
    · rintro ⟨j, hjK, rfl⟩
      refine ⟨j.1, ?_⟩
      rw [List.getElem?_take_of_lt hjK, hqL_get j]
  refine toFinset_rateProfileDesignListLoop n q hqL_get K dMinStar (2 ^ n + 1) 0 IL₀ []
    (initialRankedProfile n q K) ∅ (by omega) (pairwise_lt_finRange_filter _) hIL₀
    List.toFinset_nil (validRowMerges_empty _)

private def suffixWeightVal' (n a t : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦ decide (t ≤ k) && a.testBit k).length

private theorem polarSuffixWeight_eq_suffixWeightVal' {n : ℕ} (i : Fin (2 ^ n)) (t : ℕ) :
    polarSuffixWeight n i t = suffixWeightVal' n i.1 t := by
  rw [polarSuffixWeight_def, suffixWeightVal']
  let L := (List.range n).filter fun k ↦ decide (t ≤ k) && i.1.testBit k
  have hnodup : L.Nodup := List.Nodup.filter _ List.nodup_range
  have hfin : L.toFinset = (Finset.Ico t n).filter (fun k ↦ i.1.testBit k = true) := by
    ext k
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ico]
    tauto
  change _ = L.length
  rw [← List.toFinset_card_of_nodup hnodup, hfin]

private def channelLEBool' (n a b : ℕ) : Bool :=
  (List.range n).all fun t ↦ decide (suffixWeightVal' n a t ≤ suffixWeightVal' n b t)

private theorem polarChannelLE_iff_channelLEBool' {n : ℕ} {i j : Fin (2 ^ n)} :
    PolarChannelLE n i j ↔ channelLEBool' n i.1 j.1 = true := by
  rw [polarChannelLE_iff_polarSuffixWeight_le]
  simp only [channelLEBool', List.all_eq_true, List.mem_range, decide_eq_true_eq,
    polarSuffixWeight_eq_suffixWeightVal']

/-- Channel ranking list for the concrete $[16, 6, 6]_2$ Algorithm 2 witness. -/
@[expose] def witness16List : List (Fin (2 ^ 4)) :=
  [7, 11, 12, 13, 14, 15, 5, 0, 1, 2, 3, 4, 6, 8, 9, 10]

private def witness16InvList : List (Fin (2 ^ 4)) :=
  [7, 8, 9, 10, 11, 6, 12, 0, 13, 14, 15, 1, 2, 3, 4, 5]

/-- Channel ranking permutation for the concrete $[16, 6, 6]_2$ Algorithm 2 witness. -/
def witness16Perm : Equiv.Perm (Fin (2 ^ 4)) where
  toFun j := witness16List[j.1]'(by have := j.2; simp [witness16List])
  invFun x := witness16InvList[x.1]'(by have := x.2; simp [witness16InvList])
  left_inv j := by fin_cases j <;> decide
  right_inv x := by fin_cases x <;> decide

private theorem pairwise_witness16_merged :
    ([5, 7, 11, 13, 14, 15] : List (Fin (2 ^ 4))).Pairwise (· < ·) := by decide

private theorem toFinset_witness16_merged :
    ([5, 7, 11, 13, 14, 15] : List (Fin (2 ^ 4))).toFinset = {5, 7, 11, 13, 14, 15} := by
  ext x; fin_cases x <;> decide

/-- Concrete $[16, 6, 6]_2$ witness for Algorithm 2 (`alg:rate_profile_design`): starting from
the decreasing $[16, 6, 4]_2$ rate-profile $\mathcal{I}_0 = \{7, 11, 12, 13, 14, 15\}$ (which by
Theorem 1 cannot exceed $d_{\min} = 4$ under any pre-transform), one iteration of Algorithm 2
freezes $12 = \max(\mathcal{I}_{w_{\min}})$, unfreezes $5 = q_6$, produces the non-decreasing
profile $\mathcal{I}_1 = \{5, 7, 11, 13, 14, 15\}$, and row-merges $\{(5, 10)\}$ to raise the
minimum distance to $6$ with $A_6 = 16$, dimension $6$, and $N_{\mathrm{XOR}} = 0$. -/
theorem alg2_witness_sixteen_six_six :
    let I₀ : Finset (Fin (2 ^ 4)) := {7, 11, 12, 13, 14, 15}
    let I₁ : Finset (Fin (2 ^ 4)) := {5, 7, 11, 13, 14, 15}
    let R₁ : Finset (Fin (2 ^ 4) × Fin (2 ^ 4)) := {(5, 10)}
    initialRankedProfile 4 witness16Perm 6 = I₀ ∧
      IsDecreasingPolarSet 4 I₀ ∧
      minRowWeight 4 I₀ = 4 ∧
      rateProfileDesign 4 witness16Perm 6 6 = some (I₁, R₁) ∧
      ¬ IsDecreasingPolarSet 4 I₁ ∧
      Module.finrank (ZMod 2) (rowMergedPolarCode 4 I₁ R₁) = 6 ∧
      totalDynamicFrozenXorCount I₁ (rowMergeMatrix I₁ R₁) = 0 ∧
      rowMergedMinDist 4 I₁ R₁ = 6 ∧
      rowMergedMinWeightCount 4 I₁ R₁ = 16 := by
  have hinit : initialRankedProfile 4 witness16Perm 6 =
      ({7, 11, 12, 13, 14, 15} : Finset (Fin (2 ^ 4))) := by
    rw [initialRankedProfile_def]
    ext x
    simp only [Finset.mem_image, mem_finInitialInterval, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;>
      simp only [witness16Perm, Equiv.coe_fn_mk, witness16List] <;>
      exact by decide
  have hdec0 : IsDecreasingPolarSet 4 ({7, 11, 12, 13, 14, 15} : Finset (Fin (2 ^ 4))) := by
    have hcl : polarUpperClosure 4 ({7, 12} : Finset (Fin (2 ^ 4))) =
        {7, 11, 12, 13, 14, 15} := by
      ext x
      rw [mem_polarUpperClosure]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
        polarChannelLE_iff_channelLEBool']
      fin_cases x <;> decide
    rw [← hcl]
    exact isDecreasingPolarSet_polarUpperClosure 4 _
  have hw0 : minRowWeight 4 ({7, 11, 12, 13, 14, 15} : Finset (Fin (2 ^ 4))) = 4 := by
    rw [minRowWeight_eq_inf' (Finset.insert_nonempty _ _)]
    simp only [Nat.popcount_eq_length_bitIndices]; decide
  have hlen : witness16List.length = 2 ^ 4 := rfl
  have hget : ∀ j : Fin (2 ^ 4), witness16List[j.1]? = some (witness16Perm j) := fun j ↦ by
    have hlt : j.1 < witness16List.length := by rw [hlen]; exact j.2
    rw [List.getElem?_eq_getElem hlt]
    rfl
  have hlist : rateProfileDesignList 4 witness16List 6 6 =
      some ([5, 7, 11, 13, 14, 15], [(5, 10)]) := by decide +kernel
  have halg : rateProfileDesign 4 witness16Perm 6 6 =
      some (({5, 7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4))),
        ({(5, 10)} : Finset (Fin (2 ^ 4) × Fin (2 ^ 4)))) := by
    rw [← rateProfileDesign_eq_list 4 witness16Perm hlen hget 6 6, hlist]
    dsimp only [Option.map]
    congr 1
  have hspec := rateProfileDesign_spec (by decide : 6 ≤ 2 ^ 4) halg
  have hRL : ([(5, 10)] : List (Fin (2 ^ 4) × Fin (2 ^ 4))).toFinset = {(5, 10)} := by
    ext p; simp
  have hv1 : ValidRowMerges ({5, 7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4))) {(5, 10)} :=
    hspec.2.2.1
  have hd1 :
      rowMergedMinDist 4 ({5, 7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4))) {(5, 10)} = 6 := by
    rw [rowMergedMinDist_eq_rowMergedMinDistList pairwise_witness16_merged
      toFinset_witness16_merged hRL hv1]
    decide +kernel
  have ha1 : rowMergedMinWeightCount 4 ({5, 7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4)))
      {(5, 10)} = 16 := by
    rw [rowMergedMinWeightCount_eq_rowMergedMinWeightCountList pairwise_witness16_merged
      toFinset_witness16_merged hRL hv1]
    decide +kernel
  have hndec1 : ¬ IsDecreasingPolarSet 4 ({5, 7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4))) := by
    apply nonDecreasing_of_rateProfileDesign_gt_minRowWeight (by decide : 6 ≤ 2 ^ 4) halg
    have hw1 : minRowWeight 4 ({5, 7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4))) = 4 := by
      rw [minRowWeight_eq_inf' (Finset.insert_nonempty _ _)]
      simp only [Nat.popcount_eq_length_bitIndices]; decide
    omega
  exact ⟨hinit, hdec0, hw0, halg, hndec1, hspec.2.1, hspec.2.2.2.2.1, hd1, ha1⟩

/-! ### Section III-C.2 Example 3 and Table II Row 3 ($N = 1024, K = 512$) -/

/-- The Reed–Muller code $\mathcal{RM}(5, 10)$ of block length $1024$ has dimension $638$ and
minimum Hamming distance $32$. -/
theorem rm_five_ten_params :
    Module.finrank (ZMod 2) (polarCode 10 (polarReedMullerSet 5 10)) = 638 ∧
      Set.hammingMinDist
        (polarCode 10 (polarReedMullerSet 5 10) : Set (Fin (2 ^ 10) → ZMod 2)) = 32 := by
  rw [finrank_polarCode_polarReedMullerSet, hammingMinDist_polarCode_polarReedMullerSet]
  decide

/-- The $7$ largest weight-$16$ synthetic channel indices in $\mathrm{Fin}(2^{10})$. -/
def example3FrozenLast7 : Finset (Fin (2 ^ 10)) :=
  {897, 898, 900, 904, 912, 928, 960}

theorem example3FrozenLast7_def :
    example3FrozenLast7 = {897, 898, 900, 904, 912, 928, 960} := (rfl)

/-- The $12$ largest weight-$16$ synthetic channel indices in $\mathrm{Fin}(2^{10})$. -/
def example3Top12Weight16 : Finset (Fin (2 ^ 10)) :=
  {834, 836, 840, 848, 864, 897, 898, 900, 904, 912, 928, 960}

theorem example3Top12Weight16_def :
    example3Top12Weight16 =
      {834, 836, 840, 848, 864, 897, 898, 900, 904, 912, 928, 960} := (rfl)

private theorem popcount_mul_two_pow_add {k a b : ℕ} (hb : b < 2 ^ k) :
    (a * 2 ^ k + b).popcount = a.popcount + b.popcount := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hq : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
    rcases Nat.mod_two_eq_zero_or_one b with hpar | hpar
    · have hb_eq : b = 2 * (b / 2) := by omega
      have hsum : a * 2 ^ (k + 1) + b = 2 * (a * 2 ^ k + b / 2) := by rw [pow_succ]; ring_nf; omega
      rw [hsum, Nat.popcount_two_mul]
      conv_rhs => rhs; rw [hb_eq, Nat.popcount_two_mul]
      exact ih hq
    · have hb_eq : b = 2 * (b / 2) + 1 := by omega
      have hsum : a * 2 ^ (k + 1) + b = 2 * (a * 2 ^ k + b / 2) + 1 := by
        rw [pow_succ]; ring_nf; omega
      rw [hsum, Nat.popcount_two_mul_add_one]
      conv_rhs => rhs; rw [hb_eq, Nat.popcount_two_mul_add_one]
      rw [ih hq, add_assoc]

private theorem popcount_one_lt_128_iff (r : Fin 128) :
    popcountBounded 7 r.1 = 1 ↔ r.1 ∈ ([1, 2, 4, 8, 16, 32, 64] : List ℕ) := by
  have h : ((List.finRange 128).all fun x ↦
      decide (popcountBounded 7 x.1 = 1) ==
        ([1, 2, 4, 8, 16, 32, 64] : List ℕ).contains x.1) = true := by
    decide
  have hx := List.all_eq_true.mp h r (List.mem_finRange r)
  simp only [beq_iff_eq, List.elem_eq_mem, decide_eq_decide] at hx
  exact hx

private theorem popcount_one_lt_64_iff (r : Fin 64) :
    popcountBounded 6 r.1 = 1 ↔ r.1 ∈ ([1, 2, 4, 8, 16, 32] : List ℕ) := by
  have h : ((List.finRange 64).all fun x ↦
      decide (popcountBounded 6 x.1 = 1) ==
        ([1, 2, 4, 8, 16, 32] : List ℕ).contains x.1) = true := by
    decide
  have hx := List.all_eq_true.mp h r (List.mem_finRange r)
  simp only [beq_iff_eq, List.elem_eq_mem, decide_eq_decide] at hx
  exact hx

/-- `example3FrozenLast7` consists precisely of all $j \in \mathrm{Fin}(1024)$ with
$\mathrm{wt}(g_j) = 16$ and $j \ge 897$, and has cardinality $7$. -/
theorem example3FrozenLast7_eq_filter :
    example3FrozenLast7 =
        (Finset.univ.filter fun j : Fin (2 ^ 10) ↦ j.1.popcount = 4 ∧ 897 ≤ j.1) ∧
      example3FrozenLast7.card = 7 := by
  have hfilt : (Finset.univ.filter fun j : Fin (2 ^ 10) ↦ j.1.popcount = 4 ∧ 897 ≤ j.1) =
      example3FrozenLast7 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, example3FrozenLast7,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpop, hge⟩
      have hdecomp : j.1 = 7 * 2 ^ 7 + j.1 % 128 := by omega
      have hr : j.1 % 128 < 2 ^ 7 := Nat.mod_lt _ (by omega)
      have hp := popcount_mul_two_pow_add (a := 7) hr
      rw [← hdecomp] at hp
      have h7 : Nat.popcount 7 = 3 := by
        rw [Nat.popcount_eq_length_bitIndices]; decide
      rw [hpop, h7] at hp
      have hrem_pop : (j.1 % 128).popcount = 1 := by omega
      have hr1 : popcountBounded 7 (j.1 % 128) = 1 := by
        rw [← popcount_eq_popcountBounded (⟨j.1 % 128, hr⟩ : Fin (2 ^ 7))]
        exact hrem_pop
      have hmem := (popcount_one_lt_128_iff ⟨j.1 % 128, hr⟩).mp hr1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · exact Or.inl (Fin.ext (by change j.1 = 897; omega))
      · exact Or.inr (Or.inl (Fin.ext (by change j.1 = 898; omega)))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext (by change j.1 = 900; omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by change j.1 = 904; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by change j.1 = 912; omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Fin.ext (by change j.1 = 928; omega)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Fin.ext (by change j.1 = 960; omega)))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [Nat.popcount_eq_length_bitIndices] <;> decide
  refine ⟨hfilt.symm, ?_⟩
  rw [example3FrozenLast7_def]; decide

/-- `example3Top12Weight16` consists precisely of all $j \in \mathrm{Fin}(1024)$ with
$\mathrm{wt}(g_j) = 16$ and $j \ge 834$, and has cardinality $12$. -/
theorem example3Top12Weight16_eq_filter :
    example3Top12Weight16 =
        (Finset.univ.filter fun j : Fin (2 ^ 10) ↦ j.1.popcount = 4 ∧ 834 ≤ j.1) ∧
      example3Top12Weight16.card = 12 := by
  have hfilt : (Finset.univ.filter fun j : Fin (2 ^ 10) ↦ j.1.popcount = 4 ∧ 834 ≤ j.1) =
      example3Top12Weight16 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, example3Top12Weight16,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpop, hge⟩
      by_cases hj896 : 896 ≤ j.1
      · have hj897 : 897 ≤ j.1 := by
          by_contra hlt
          have heq : j.1 = 896 := by omega
          have hp896 : Nat.popcount 896 = 3 := by
            rw [Nat.popcount_eq_length_bitIndices]; decide
          rw [heq, hp896] at hpop; omega
        have hmem7 : j ∈ example3FrozenLast7 :=
          example3FrozenLast7_eq_filter.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop, hj897⟩
        simp only [example3FrozenLast7, Finset.mem_insert, Finset.mem_singleton] at hmem7
        tauto
      · have hdecomp : j.1 = 13 * 2 ^ 6 + j.1 % 64 := by omega
        have hr : j.1 % 64 < 2 ^ 6 := Nat.mod_lt _ (by omega)
        have hp := popcount_mul_two_pow_add (a := 13) hr
        rw [← hdecomp] at hp
        have h13 : Nat.popcount 13 = 3 := by
          rw [Nat.popcount_eq_length_bitIndices]; decide
        rw [hpop, h13] at hp
        have hrem_pop : (j.1 % 64).popcount = 1 := by omega
        have hr1 : popcountBounded 6 (j.1 % 64) = 1 := by
          rw [← popcount_eq_popcountBounded (⟨j.1 % 64, hr⟩ : Fin (2 ^ 6))]
          exact hrem_pop
        have hmem := (popcount_one_lt_64_iff ⟨j.1 % 64, hr⟩).mp hr1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h
        · omega
        · exact Or.inl (Fin.ext (by change j.1 = 834; omega))
        · exact Or.inr (Or.inl (Fin.ext (by change j.1 = 836; omega)))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by change j.1 = 840; omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by change j.1 = 848; omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by change j.1 = 864; omega))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [Nat.popcount_eq_length_bitIndices] <;> decide
  refine ⟨hfilt.symm, ?_⟩
  rw [example3Top12Weight16_def]; decide

/-- The $12$ row-merge pairs listed in Table II row 3 (`tables/row_merges.tex:15-17`) for
Example 3 ($N = 1024, K = 512$). -/
def example3RowMerges : Finset (Fin (2 ^ 10) × Fin (2 ^ 10)) :=
  {(720, 769), (720, 774), (736, 770), (736, 777), (808, 833), (808, 912),
   (816, 960), (834, 904), (836, 928), (840, 900), (848, 898), (864, 897)}

private def example3RowMergeList : List (Fin (2 ^ 10) × Fin (2 ^ 10)) :=
  [(720, 769), (720, 774), (736, 770), (736, 777), (808, 833), (808, 912),
   (816, 960), (834, 904), (836, 928), (840, 900), (848, 898), (864, 897)]

private theorem example3RowMerges_eq_toFinset :
    example3RowMerges = example3RowMergeList.toFinset := by
  ext p; simp [example3RowMerges, example3RowMergeList]

/-- `example3RowMerges` contains $12$ pairs. -/
theorem card_example3RowMerges : example3RowMerges.card = 12 := by
  rw [example3RowMerges_eq_toFinset, List.toFinset_card_of_nodup (by decide)]
  rfl

private theorem list_injOn_of_nodup_map' {α β : Type*} {f : α → β} :
    ∀ {L : List α}, (L.map f).Nodup → ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q
  | [], _, p, hp, _, _, _ => nomatch hp
  | a :: l, hnd, p, hp, q, hq, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hpl <;> rcases List.mem_cons.mp hq with rfl | hql
    · rfl
    · exact (hnd.1 (heq ▸ List.mem_map_of_mem hql)).elim
    · exact (hnd.1 (heq.symm ▸ List.mem_map_of_mem hpl)).elim
    · exact list_injOn_of_nodup_map' hnd.2 p hpl q hql heq

/-- All $12$ dynamic frozen target positions in `example3RowMerges` are pairwise distinct. -/
theorem disjointFrozenTargets_example3RowMerges : DisjointFrozenTargets example3RowMerges := by
  rw [disjointFrozenTargets_iff, example3RowMerges_eq_toFinset]
  intro p hp q hq heq
  rw [List.mem_toFinset] at hp hq
  exact congrArg Prod.fst
    (list_injOn_of_nodup_map' (by decide : (example3RowMergeList.map Prod.snd).Nodup) p hp q hq heq)

/-- Every pair $(i, d) \in \mathrm{example3RowMerges}$ satisfies $i < d$, $\mathrm{wt}(g_i) = 16$,
$\lvert \mathrm{supp}(d) \setminus \mathrm{supp}(i) \rvert \ge 2$, and
$\mathrm{wt}(g_i \oplus g_d) > \mathrm{wt}(g_i)$. -/
theorem example3RowMerges_pairs_spec :
    ∀ p ∈ example3RowMerges,
      p.1 < p.2 ∧ 2 ^ p.1.1.popcount = 16 ∧ 2 ≤ (Nat.ldiff p.2.1 p.1.1).popcount ∧
        hammingNorm (polarTransformRow 10 p.1) <
          hammingNorm (polarTransformRow 10 p.1 + polarTransformRow 10 p.2) := by
  have hbool :
      (example3RowMergeList.all fun p ↦
        decide (p.1 < p.2) && decide (2 ^ popcountBounded 10 p.1.1 = 16) &&
          decide (2 ≤ ldiffPopcountBounded 10 p.2.1 p.1.1)) = true := by
    decide
  intro p hp
  rw [example3RowMerges_eq_toFinset, List.mem_toFinset] at hp
  have h := List.all_eq_true.mp hbool p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← popcount_eq_popcountBounded,
    ← popcount_ldiff_eq_ldiffPopcountBounded] at h
  refine ⟨h.1.1, h.1.2, h.2, ?_⟩
  rw [lt_hammingNorm_polarTransformRow_add_iff]
  exact h.2

/-- Structural soundness and zero XOR overhead for any $N = 1024$ rate-profile $\mathcal{I}$
using `example3RowMerges` ($\mathcal{I}$ contains the $9$ source rows and avoids the $12$ frozen
targets, including the $7$ frozen rows `example3FrozenLast7`): `ValidRowMerges`,
$|\mathcal{D}| = 12$, $N_{\mathrm{XOR}} = 0$, dimension $|\mathcal{I}|$, and every one of the $5$
preceding weight-$16$ rows $\{834, 836, 840, 848, 864\}$ receives a weight-increasing frozen partner
in $\mathcal{F}_i^*$. -/
theorem example3RowMerges_valid_and_zero_xor {I : Finset (Fin (2 ^ 10))}
    (hsrc : example3RowMerges.image Prod.fst ⊆ I)
    (hdisjI : Disjoint I (example3RowMerges.image Prod.snd)) :
    ValidRowMerges I example3RowMerges ∧
      (dynamicFrozenSet I (rowMergeMatrix I example3RowMerges)).card = 12 ∧
      totalDynamicFrozenXorCount I (rowMergeMatrix I example3RowMerges) = 0 ∧
      Module.finrank (ZMod 2) (rowMergedPolarCode 10 I example3RowMerges) = I.card ∧
      minRowWeight 10 I ≤ rowMergedMinDist 10 I example3RowMerges ∧
      ∀ i ∈ ({834, 836, 840, 848, 864} : Finset (Fin (2 ^ 10))),
        (weightIncreasingFrozen 10 I i).Nonempty := by
  have hValid : ValidRowMerges I example3RowMerges := by
    rw [validRowMerges_iff]
    intro p hp
    have hlt := (example3RowMerges_pairs_spec p hp).1
    exact ⟨hsrc (Finset.mem_image_of_mem Prod.fst hp),
      Finset.disjoint_right.mp hdisjI (Finset.mem_image_of_mem Prod.snd hp), hlt⟩
  have hcardD : (dynamicFrozenSet I (rowMergeMatrix I example3RowMerges)).card = 12 := by
    rw [card_dynamicFrozenSet_rowMergeMatrix hValid disjointFrozenTargets_example3RowMerges,
      card_example3RowMerges]
  have hWif : ∀ {i d : Fin (2 ^ 10)}, (i, d) ∈ example3RowMerges →
      d ∈ weightIncreasingFrozen 10 I i := by
    intro i d hid
    rw [mem_weightIncreasingFrozen_iff_ldiff]
    have hspec := example3RowMerges_pairs_spec (i, d) hid
    exact ⟨Finset.disjoint_right.mp hdisjI (Finset.mem_image_of_mem Prod.snd hid),
      hspec.1, hspec.2.2.1⟩
  refine ⟨hValid, hcardD,
    totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero disjointFrozenTargets_example3RowMerges,
    finrank_rowMergedPolarCode hValid, minRowWeight_le_rowMergedMinDist hValid, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact ⟨904, hWif (by simp [example3RowMerges])⟩
  · exact ⟨928, hWif (by simp [example3RowMerges])⟩
  · exact ⟨900, hWif (by simp [example3RowMerges])⟩
  · exact ⟨898, hWif (by simp [example3RowMerges])⟩
  · exact ⟨897, hWif (by simp [example3RowMerges])⟩

private def example3Extra117List : List (Fin (2 ^ 10)) :=
  [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122,
   124, 143, 151, 155, 157, 158, 167, 171, 173, 174, 179, 181, 182, 185, 186, 188, 199, 203,
   205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248,
   271, 279, 283, 285, 286, 295, 299, 301, 302, 307, 309, 310, 313, 314, 316, 327, 331, 333,
   334, 339, 341, 342, 345, 346, 348, 355, 357, 358, 361, 362, 364, 369, 370, 372, 376, 391,
   395, 397, 398, 403, 405, 406, 409, 410, 412, 419, 421, 422, 425, 426, 428, 433, 434, 436,
   440, 451, 453, 454, 457, 458, 460]

/-- Concrete $[1024, 512]_2$ non-vacuity witness rate-profile for `example3RowMerges` combining
the $9$ merge source indices (weight $16$), the $386$-element $\mathcal{RM}(4, 10)$ set
(weight $\ge 64$), and $117$ weight-$32$ indices (`popcount = 5`). -/
def example3WitnessProfile : Finset (Fin (2 ^ 10)) :=
  example3RowMerges.image Prod.fst ∪ (polarReedMullerSet 4 10 ∪ example3Extra117List.toFinset)

/-- Non-vacuity witness on an actual $[1024, 512]_2$ profile satisfying all hypotheses of
`example3RowMerges_valid_and_zero_xor`, achieving dimension $512$, $|\mathcal{D}| = 12$,
$N_{\mathrm{XOR}} = 0$, $w_{\min} = 16$, and $\{834, 836, 840, 848, 864\} \subseteq
\mathcal{I}_{w_{\min}}^*$. -/
theorem example3_nonvacuity_witness :
    example3WitnessProfile.card = 512 ∧
      minRowWeight 10 example3WitnessProfile = 16 ∧
      ValidRowMerges example3WitnessProfile example3RowMerges ∧
      (dynamicFrozenSet example3WitnessProfile
        (rowMergeMatrix example3WitnessProfile example3RowMerges)).card = 12 ∧
      totalDynamicFrozenXorCount example3WitnessProfile
        (rowMergeMatrix example3WitnessProfile example3RowMerges) = 0 ∧
      Module.finrank (ZMod 2)
        (rowMergedPolarCode 10 example3WitnessProfile example3RowMerges) = 512 ∧
      ({834, 836, 840, 848, 864} : Finset (Fin (2 ^ 10))) ⊆
        preTransformableIndices 10 example3WitnessProfile := by
  have hrm_card : (polarReedMullerSet 4 10).card = 386 := by
    rw [← finrank_polarCode, finrank_polarCode_polarReedMullerSet]
    decide
  have hsrc_pop : ∀ j ∈ example3RowMerges.image Prod.fst, popcountBounded 10 j.1 = 4 := by
    have hall : (example3RowMergeList.all fun p ↦ decide (popcountBounded 10 p.1.1 = 4)) =
        true := by decide
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    rw [example3RowMerges_eq_toFinset, List.mem_toFinset] at hp
    simpa using List.all_eq_true.mp hall p hp
  have hext_pop : ∀ j ∈ example3Extra117List.toFinset, popcountBounded 10 j.1 = 5 := by
    have hall : (example3Extra117List.all fun j ↦ decide (popcountBounded 10 j.1 = 5)) =
        true := by decide
    intro j hj
    rw [List.mem_toFinset] at hj
    simpa using List.all_eq_true.mp hall j hj
  have hsrc_card : (example3RowMerges.image Prod.fst).card = 9 := by
    have heq : example3RowMerges.image Prod.fst =
        ({720, 736, 808, 816, 834, 836, 840, 848, 864} : Finset (Fin (2 ^ 10))) := by
      ext j; simp [example3RowMerges]
    rw [heq]; decide
  have hext_card : example3Extra117List.toFinset.card = 117 := by
    rw [List.toFinset_card_of_nodup (by decide)]; decide
  have hdisj_rm_ext : Disjoint (polarReedMullerSet 4 10) example3Extra117List.toFinset := by
    rw [Finset.disjoint_left]
    intro j hrm hext
    have h6 := mem_polarReedMullerSet.mp hrm
    have h5 := hext_pop j hext
    rw [← popcount_eq_popcountBounded] at h5
    omega
  have hdisj_src : Disjoint (example3RowMerges.image Prod.fst)
      (polarReedMullerSet 4 10 ∪ example3Extra117List.toFinset) := by
    rw [Finset.disjoint_left]
    intro j hsrc hj
    have h4 := hsrc_pop j hsrc
    rw [← popcount_eq_popcountBounded] at h4
    rcases Finset.mem_union.mp hj with hrm | hext
    · have h6 := mem_polarReedMullerSet.mp hrm; omega
    · have h5 := hext_pop j hext
      rw [← popcount_eq_popcountBounded] at h5; omega
  have hcard : example3WitnessProfile.card = 512 := by
    rw [example3WitnessProfile, Finset.card_union_of_disjoint hdisj_src,
      Finset.card_union_of_disjoint hdisj_rm_ext, hsrc_card, hrm_card, hext_card]
  have hsrc : example3RowMerges.image Prod.fst ⊆ example3WitnessProfile :=
    Finset.subset_union_left
  have hdisj_tgt : Disjoint example3WitnessProfile (example3RowMerges.image Prod.snd) := by
    have hdisj_src_tgt :
        Disjoint (example3RowMerges.image Prod.fst) (example3RowMerges.image Prod.snd) := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rcases Finset.mem_image.mp hj₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hj₂ with ⟨q, hq, heq⟩
      rw [example3RowMerges_eq_toFinset, List.mem_toFinset] at hp hq
      have hall : (example3RowMergeList.all fun a ↦
          example3RowMergeList.all fun b ↦ decide (a.1 ≠ b.2)) = true := by decide
      have hne := List.all_eq_true.mp (List.all_eq_true.mp hall p hp) q hq
      simp [heq] at hne
    have hdisj_tgt_pop : ∀ d ∈ example3RowMerges.image Prod.snd,
        popcountBounded 10 d.1 ≤ 4 := by
      have hall : (example3RowMergeList.all fun p ↦ decide (popcountBounded 10 p.2.1 ≤ 4)) =
          true := by decide
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      rw [example3RowMerges_eq_toFinset, List.mem_toFinset] at hp
      simpa using List.all_eq_true.mp hall p hp
    rw [example3WitnessProfile, Finset.disjoint_left]
    intro j hj hjt
    have hd_pop := hdisj_tgt_pop j hjt
    rw [← popcount_eq_popcountBounded] at hd_pop
    rcases Finset.mem_union.mp hj with h1 | h2
    · exact Finset.disjoint_left.mp hdisj_src_tgt h1 hjt
    · rcases Finset.mem_union.mp h2 with hrm | hext
      · have h6 := mem_polarReedMullerSet.mp hrm; omega
      · have h5 := hext_pop j hext
        rw [← popcount_eq_popcountBounded] at h5; omega
  have h834 : (834 : Fin (2 ^ 10)) ∈ example3WitnessProfile :=
    hsrc (Finset.mem_image.mpr ⟨(834, 904), by simp [example3RowMerges], rfl⟩)
  have hw16 : minRowWeight 10 example3WitnessProfile = 16 := by
    rw [minRowWeight_eq_inf' ⟨834, h834⟩]
    apply le_antisymm
    · refine (Finset.inf'_le _ h834).trans ?_
      have hp : popcountBounded 10 (834 : Fin (2 ^ 10)).1 = 4 := by decide
      rw [← popcount_eq_popcountBounded] at hp
      rw [hp]; norm_num
    · refine Finset.le_inf' _ _ fun j hj ↦ ?_
      have hj4 : 4 ≤ j.1.popcount := by
        rw [example3WitnessProfile] at hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · have h4 := hsrc_pop j h1
          rw [← popcount_eq_popcountBounded] at h4; omega
        · rcases Finset.mem_union.mp h2 with hrm | hext
          · have h6 := mem_polarReedMullerSet.mp hrm; omega
          · have h5 := hext_pop j hext
            rw [← popcount_eq_popcountBounded] at h5; omega
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ j.1.popcount := Nat.pow_le_pow_right (by omega) hj4
  have hmain := example3RowMerges_valid_and_zero_xor hsrc hdisj_tgt
  have h5pre : ({834, 836, 840, 848, 864} : Finset (Fin (2 ^ 10))) ⊆
      preTransformableIndices 10 example3WitnessProfile := by
    intro i hi
    rw [mem_preTransformableIndices, hw16]
    have hi_src : i ∈ example3RowMerges.image Prod.fst := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨(834, 904), by simp [example3RowMerges], rfl⟩
      · exact Finset.mem_image.mpr ⟨(836, 928), by simp [example3RowMerges], rfl⟩
      · exact Finset.mem_image.mpr ⟨(840, 900), by simp [example3RowMerges], rfl⟩
      · exact Finset.mem_image.mpr ⟨(848, 898), by simp [example3RowMerges], rfl⟩
      · exact Finset.mem_image.mpr ⟨(864, 897), by simp [example3RowMerges], rfl⟩
    have hi_pop := hsrc_pop i hi_src
    rw [← popcount_eq_popcountBounded] at hi_pop
    exact ⟨⟨hsrc hi_src, by rw [hi_pop]; norm_num⟩, hmain.2.2.2.2.2 i hi⟩
  exact ⟨hcard, hw16, hmain.1, hmain.2.1, hmain.2.2.1, hcard ▸ hmain.2.2.2.1, h5pre⟩

/-! ### Section VI-A & Section VI-C Corollaries -/

/-- Section VI-A (`sec_results.tex:65`): any valid row-merge pre-transformation applied to a
Reed–Muller rate-profile $\mathcal{RM}(r, n)$ preserves its exact minimum Hamming distance
$2^{n - r}$. -/
theorem rowMergedPolarCode_polarReedMullerSet_minDist (r n : ℕ)
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))} (hR : ValidRowMerges (polarReedMullerSet r n) R) :
    rowMergedMinDist n (polarReedMullerSet r n) R = 2 ^ (n - r) := by
  rw [rowMergedMinDist_def,
    hammingMinDist_rowMergedPolarCode_eq_of_isDecreasingPolarSet
      (isDecreasingPolarSet_polarReedMullerSet r n) hR,
    hammingMinDist_polarCode_polarReedMullerSet]

/-- Greedy row-merged Reed–Muller codes produced by `mergeRows` or `mergeRowsTwo` have exact
minimum distance $2^{n - r}$. -/
theorem rowMergedPolarCode_polarReedMullerSet_minDist_mergeRows (r n : ℕ) :
    rowMergedMinDist n (polarReedMullerSet r n) (mergeRows n (polarReedMullerSet r n)) =
        2 ^ (n - r) ∧
      rowMergedMinDist n (polarReedMullerSet r n) (mergeRowsTwo n (polarReedMullerSet r n)) =
        2 ^ (n - r) :=
  ⟨rowMergedPolarCode_polarReedMullerSet_minDist r n (validRowMerges_mergeRows n _),
    rowMergedPolarCode_polarReedMullerSet_minDist r n (validRowMerges_mergeRowsTwo n _)⟩

/-- Coded throughput $T_{\mathrm{c}} = f_{\mathrm{clk}} \cdot N$ (`sec_results.tex:248`). -/
def codedThroughput (fClk : ℝ) (N : ℕ) : ℝ := fClk * N

theorem codedThroughput_def (fClk : ℝ) (N : ℕ) : codedThroughput fClk N = fClk * N := (rfl)

/-- Area efficiency $\mu_{\mathrm{A}} = T_{\mathrm{c}} / A$ (`sec_results.tex:249`). -/
noncomputable def areaEfficiency (fClk : ℝ) (N : ℕ) (area : ℝ) : ℝ :=
  codedThroughput fClk N / area

theorem areaEfficiency_def (fClk : ℝ) (N : ℕ) (area : ℝ) :
    areaEfficiency fClk N area = codedThroughput fClk N / area := (rfl)

/-- Energy efficiency $\mu_{\mathrm{E}} = P / T_{\mathrm{c}}$ (`sec_results.tex:249`). -/
noncomputable def energyEfficiency (fClk : ℝ) (N : ℕ) (power : ℝ) : ℝ :=
  power / codedThroughput fClk N

theorem energyEfficiency_def (fClk : ℝ) (N : ℕ) (power : ℝ) :
    energyEfficiency fClk N power = power / codedThroughput fClk N := (rfl)

/-- Power density identity $P / A = \mu_{\mathrm{E}} \cdot \mu_{\mathrm{A}}$ (`sec_results.tex:251`)
for nonzero clock frequency $f_{\mathrm{clk}}$ and positive block length $N$. -/
theorem powerDensity_eq_energyEfficiency_mul_areaEfficiency {fClk area power : ℝ} {N : ℕ}
    (hf : fClk ≠ 0) (hN : N ≠ 0) :
    power / area = energyEfficiency fClk N power * areaEfficiency fClk N area := by
  have hT : codedThroughput fClk N ≠ 0 := mul_ne_zero hf (Nat.cast_ne_zero.mpr hN)
  rw [energyEfficiency_def, areaEfficiency_def, div_mul_div_cancel₀ hT]

end Papers.arxiv_2312_14749
