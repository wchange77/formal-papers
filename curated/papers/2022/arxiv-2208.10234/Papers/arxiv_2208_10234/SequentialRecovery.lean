module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.SingleFold
public import Papers.arxiv_2208_10234.SufficientConditions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Multi-Fold Sequential Greedy Recovery and Erratum 2 (`arXiv:2208.10234v1`)

This module formalizes the multi-fold greedy sequential clustering and fold-parameter recovery
theory for Modulo Event-Driven Sampling (MEDS), together with the Erratum 2 counterexample showing
why `(N + 1)`-interval separation (`S2PlusOneCond`, matching `fig:thresholding_illustration`) is
required in place of `N`-interval separation (`S2Cond`), from Dorian Florescu and Ayush Bhandari,
*Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation*
(`arXiv:2208.10234v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Arbitrary-`τ₀` difference equation and finite exceedance set**:
  `Papers.arxiv_2208_10234.nonuniformDiff_eq_of_fwdDiff_one_eq`,
  `Papers.arxiv_2208_10234.nonuniformDiff_asdmSampleX_moduloHysteresisOut_eq`,
  `Papers.arxiv_2208_10234.exceedanceSet_finite_of_abs_nonuniformDiff_primG_lt`,
  `Papers.arxiv_2208_10234.exceedanceFinset`,
  `Papers.arxiv_2208_10234.exceedanceFinset_def`,
  `Papers.arxiv_2208_10234.mem_exceedanceFinset_iff`.
- **Sequential greedy multi-fold clustering and recovery**:
  `Papers.arxiv_2208_10234.IsRecoveredFoldCluster`,
  `Papers.arxiv_2208_10234.isRecoveredFoldCluster_def`,
  `Papers.arxiv_2208_10234.isRecoveredFoldCluster_iff`,
  `Papers.arxiv_2208_10234.IsRecoveredFoldCluster.estFoldSign_eq`,
  `Papers.arxiv_2208_10234.IsRecoveredFoldCluster.estFoldTime_mem`,
  `Papers.arxiv_2208_10234.IsRecoveredFoldCluster.abs_sub_estFoldTime_le`,
  `Papers.arxiv_2208_10234.sequentialClusters_eq_of_separated_folds`,
  `Papers.arxiv_2208_10234.meds_sequential_fold_recovery`,
  `Papers.arxiv_2208_10234.meds_sequential_fold_recovery_of_item2`.
- **Erratum 2 counterexample**:
  `Papers.arxiv_2208_10234.S2Cond_sequentialClusters_counterexample`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section IV-C (`subsect:MultipleFolds`, `eq:supp_Eg_multi`, `eq:bound_separation`, `eq:k_m1_k_M1`,
  `eq:k_mr_k_Mr`, `lem:sufficient_conditions`, `fig:thresholding_illustration`): sequential greedy
  clustering and exact multi-fold sign/time recovery under `S₁` and `S₂⁺`.

## Formalization Notes

- In `subsect:MultipleFolds` (`eq:bound_separation`, `eq:k_m1_k_M1`, `eq:k_mr_k_Mr`), the
  `N`-interval separation condition `S₂` (`h^* / (Ω g_∞) ≥ N T_max`) guarantees disjointness of the
  individual stencils `𝕊_N^r` (`K_{r+1} - K_r ≥ N`) but permits `K_{r+1} - K_r = N`, in which case
  a cluster starting at `k_m^r = K_r - N + 2` has greedy search cutoff `k_m^r + N - 1 = K_r + 1 =
  K_{r+1} - N + 1` and merges the first exceedance index of fold `r + 1` into cluster `r`
  (`S2Cond_sequentialClusters_counterexample`). Requiring `(N + 1)`-interval separation
  (`S2PlusOneCond`, as in `fig:thresholding_illustration(b)`) yields `K_{r+1} - K_r ≥ N + 1` and
  guarantees exact greedy recovery (`meds_sequential_fold_recovery`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Arbitrary-`τ₀` Difference Equation and Finite Exceedance Sets -/

/-- If two integer-indexed sequences have identical first forward differences `fwdDiff 1`, then
their `N`-th nonuniform finite differences coincide for every `1 ≤ N` and every `k : ℤ`. -/
theorem nonuniformDiff_eq_of_fwdDiff_one_eq (t : ℤ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {f g : ℤ → ℝ} (hfg : ∀ j : ℤ, fwdDiff 1 f j = fwdDiff 1 g j) (k : ℤ) :
    nonuniformDiff t N f k = nonuniformDiff t N g k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m generalizing k with
  | zero =>
    change nonuniformDiff t 1 f k = nonuniformDiff t 1 g k
    rw [nonuniformDiff_one, nonuniformDiff_one, ← fwdDiff_one f k, ← fwdDiff_one g k, hfg k]
  | succ n ih =>
    rw [nonuniformDiff_succ t (n + 1) f k, nonuniformDiff_succ t (n + 1) g k, ih (k + 1), ih k]

/-- Arbitrary-`τ₀` `N`-th nonuniform difference equation for MEDS-ASDM (`1 ≤ N`, without requiring
`0 ≤ p.1` on folds):
`𝒟^N X(t_k) = 𝒟^N G(t_k) - 𝒟^N E_g(t_k)` for all `k : ℤ`. -/
theorem nonuniformDiff_asdmSampleX_moduloHysteresisOut_eq {Ω lam h δ b : ℝ} {g : ℝ → ℝ}
    {τ₀ : ℝ} {N : ℕ} (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 1 ≤ N) (hg_cont : Continuous g)
    (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam) (k : ℤ) :
    let folds := moduloFoldList lam h g τ₀
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    nonuniformDiff t N (asdmSampleX δ b t) k =
      nonuniformDiff t N (fun m ↦ primG g (t m)) k -
        nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k := by
  intro folds t
  have h1 : ∀ j : ℤ,
      fwdDiff 1 (asdmSampleX δ b t) j =
        fwdDiff 1 (fun m ↦ primG g (t m) - primFoldResidual lam h folds (t m)) j := by
    intro j
    rw [fwdDiff_sub, fwdDiff_one_asdmSampleX_moduloHysteresisOut_eq hΩ hlam hh hh_lt hδ hlamb
      hg_cont hg hτ₀ hpre j]
  rw [nonuniformDiff_eq_of_fwdDiff_one_eq t hN h1 k, nonuniformDiff_sub]

/-- Finite-set version of `exceedanceSet lam h t N X`, defined as `hfin.toFinset` when
`exceedanceSet` is finite (and `∅` otherwise). -/
def exceedanceFinset (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) : Finset ℤ := by
  classical
  exact if hfin : (exceedanceSet lam h t N X).Finite then hfin.toFinset else ∅

/-- Definitional unfolding of `exceedanceFinset`. -/
theorem exceedanceFinset_def (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) :
    exceedanceFinset lam h t N X =
      by
        classical
        exact if hfin : (exceedanceSet lam h t N X).Finite then hfin.toFinset else ∅ := by
  rfl

/-- Evaluation formula for `exceedanceFinset`. -/
@[grind =]
theorem exceedanceFinset_apply (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) :
    exceedanceFinset lam h t N X =
      by
        classical
        exact if hfin : (exceedanceSet lam h t N X).Finite then hfin.toFinset else ∅ := by
  rfl

/-- Whenever `exceedanceSet lam h t N X` is finite, membership in `exceedanceFinset lam h t N X`
coincides with membership in `exceedanceSet lam h t N X`. -/
theorem mem_exceedanceFinset_iff {lam h : ℝ} {t : ℤ → ℝ} {N : ℕ} {X : ℤ → ℝ}
    (hfin : (exceedanceSet lam h t N X).Finite) (k : ℤ) :
    k ∈ exceedanceFinset lam h t N X ↔ k ∈ exceedanceSet lam h t N X := by
  classical
  rw [exceedanceFinset_def, dite_eq_left_of_eq_true (eq_true hfin), Set.Finite.mem_toFinset]

private lemma nonempty_support_mem_of_fold_stencil {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ}
    (hN : 2 ≤ N) (lam h : ℝ) {folds : List (ℝ × ℝ)} {ks : List ℤ}
    (hlen : folds.length = ks.length)
    (hmem : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)))
    {k : ℤ}
    (hk : nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k ≠ 0) :
    ∃ (i : ℕ) (hi : i < folds.length),
      k ∈ Set.Icc (ks[i]'(hlen ▸ hi) - (N : ℤ) + 1) (ks[i]'(hlen ▸ hi)) :=
  supp_nonuniformDiff_primFoldResidual ht hN lam h hlen hmem (Function.mem_support.mpr hk)

/-- Whenever `|𝒟^N G(t_k)| < Ψ^N[k]` and `X` satisfies the `N`-fold measurement equation for
`folds` with bin indices `ks`, the exceedance set `exceedanceSet lam h t N X` is contained in the
finite union `⋃ i < folds.length, [ks[i] - N + 1, ks[i]]` and is therefore finite. -/
theorem exceedanceSet_finite_of_abs_nonuniformDiff_primG_lt {lam h : ℝ} {t : ℤ → ℝ}
    (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N) {folds : List (ℝ × ℝ)} {ks : List ℤ}
    (hlen : folds.length = ks.length)
    (hmem : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)))
    {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k : ℤ,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k) :
    (exceedanceSet lam h t N X).Finite ∧
      exceedanceSet lam h t N X ⊆
        ⋃ i : Fin folds.length,
          Set.Icc (ks[i.1]'(hlen ▸ i.2) - (N : ℤ) + 1) (ks[i.1]'(hlen ▸ i.2)) := by
  have hsub : exceedanceSet lam h t N X ⊆
      ⋃ i : Fin folds.length,
        Set.Icc (ks[i.1]'(hlen ▸ i.2) - (N : ℤ) + 1) (ks[i.1]'(hlen ▸ i.2)) := by
    intro k hk
    have hE_ne : nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k ≠ 0 := by
      intro hE0
      rw [mem_exceedanceSet_iff, hX k, hE0, sub_zero] at hk
      exact (not_le_of_gt (hG_bd k)) hk
    obtain ⟨i, hi, hk_Icc⟩ := nonempty_support_mem_of_fold_stencil ht hN lam h hlen hmem hE_ne
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hk_Icc⟩
  have hfin_uni : (⋃ i : Fin folds.length,
      Set.Icc (ks[i.1]'(hlen ▸ i.2) - (N : ℤ) + 1) (ks[i.1]'(hlen ▸ i.2))).Finite :=
    Set.finite_iUnion fun i ↦ Set.finite_Icc _ _
  exact ⟨hfin_uni.subset hsub, hsub⟩

/-! ### Section 2: Separated-Fold Sequential Greedy Clustering and Multi-Fold Recovery -/

private lemma nonuniformDiff_primFoldResidual_eq_singleton_on_window {t : ℤ → ℝ}
    (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N) (lam h : ℝ) {folds : List (ℝ × ℝ)} {ks : List ℤ}
    (hlen : folds.length = ks.length)
    (hmem : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)))
    (hsep : ∀ (i : ℕ) (hi : i + 1 < ks.length),
      ks[i] + ((N : ℤ) + 1) ≤ ks[i + 1])
    {r : ℕ} (hr : r < folds.length) {k : ℤ}
    (hk : k ∈ Set.Icc (ks[r]'(hlen ▸ hr) - (N : ℤ) + 1) (ks[r]'(hlen ▸ hr))) :
    nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k =
      nonuniformDiff t N (fun m ↦ primFoldResidual lam h [folds[r]] (t m)) k := by
  have hmono_sep : ∀ {a b : ℕ} (hab : a + 1 ≤ b) (hb : b < ks.length),
      ks[a]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (hab.trans hb.le)) + ((N : ℤ) + 1) ≤
        ks[b]'hb := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact hsep a hb
    | succ m hm ih =>
      have hm_lt : m < ks.length := Nat.lt_of_succ_lt hb
      have h1 := ih hm_lt
      have h2 := hsep m hb
      omega
  have hsingle_zero : ∀ (j : ℕ) (hj : j < folds.length), j ≠ r →
      nonuniformDiff t N (fun m ↦ primFoldResidual lam h [folds[j]] (t m)) k = 0 := by
    intro j hj hne
    refine nonuniformDiff_primFoldResidual_singleton_eq_zero_of_notMem ht (hmem j hj)
      (folds[j]).2 lam h hN ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := hmono_sep hlt (hlen ▸ hr)
      intro hkj
      have := hkj.2
      have := hk.1
      omega
    · have hgap := hmono_sep hgt (hlen ▸ hj)
      intro hkj
      have := hkj.1
      have := hk.2
      omega
  rw [nonuniformDiff_primFoldResidual_eq_sum]
  have hsum_range :
      (folds.map fun q ↦
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [q] (t m)) k).sum =
        ∑ j : Fin folds.length,
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [folds[j.1]] (t m)) k := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
  rw [hsum_range]
  let rFin : Fin folds.length := ⟨r, hr⟩
  rw [Finset.sum_eq_single rFin
    (fun j _ hne ↦ hsingle_zero j.1 j.2 fun hEq ↦ hne (Fin.ext hEq))
    (fun hnot ↦ absurd (Finset.mem_univ rFin) hnot)]

private lemma foldCluster_props {lam h : ℝ} (hlam : 0 < lambdaH lam h) {t : ℤ → ℝ}
    (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N) {folds : List (ℝ × ℝ)} {ks : List ℤ}
    (hlen : folds.length = ks.length)
    (hsigns : ∀ p ∈ folds, p.2 ∈ ({1, -1} : Set ℝ))
    (hmem : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)))
    (hsep : ∀ (i : ℕ) (hi : i + 1 < ks.length),
      ks[i] + ((N : ℤ) + 1) ≤ ks[i + 1])
    {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k : ℤ,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k)
    (hfin : (exceedanceSet lam h t N X).Finite) (K : ℤ) (r : ℕ) (hr : r < folds.length)
    (hK : ks[r]'(hlen ▸ hr) = K) :
    let S_all := exceedanceFinset lam h t N X
    let C := S_all.filter fun k ↦ k ∈ Set.Icc (K - (N : ℤ) + 1) K
    C.Nonempty ∧
      ∀ hC : C.Nonempty,
        C.min' hC ∈ ({K - (N : ℤ) + 1, K - (N : ℤ) + 2} : Set ℤ) ∧
          C.max' hC ∈ ({K - 1, K} : Set ℤ) ∧
          C.min' hC ≤ C.max' hC := by
  intro S_all C
  have hmem_r : (folds[r]).1 ∈ Set.Icc (t K) (t (K + 1)) := hK ▸ hmem r hr
  have hs_r : (folds[r]).2 ∈ ({1, -1} : Set ℝ) := hsigns _ (List.getElem_mem hr)
  have hX_loc : ∀ k ∈ Set.Icc (K - (N : ℤ) + 1) K,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(folds[r].1, folds[r].2)]
            (t m)) k := by
    intro k hk
    have hwin := nonuniformDiff_primFoldResidual_eq_singleton_on_window ht hN lam h hlen hmem
      hsep hr (hK ▸ hk)
    rw [hX k, hwin]
  have hC_sub : (C : Set ℤ) ⊆ Set.Icc (K - (N : ℤ) + 1) K := by
    intro k hk
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
  have hC_mem : ∀ k ∈ Set.Icc (K - (N : ℤ) + 1) K,
      k ∈ C ↔ k ∈ exceedanceSet lam h t N X := by
    intro k hk
    dsimp only [C]
    rw [Finset.mem_filter, mem_exceedanceFinset_iff hfin]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hk⟩⟩
  exact singleFold_cluster_endpoints hlam ht hN hmem_r hs_r (fun k _ ↦ hG_bd k) hX_loc
    hC_sub hC_mem

private lemma sequentialClusters_tail_induction {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N) {folds : List (ℝ × ℝ)} {ks : List ℤ}
    (hlen : folds.length = ks.length)
    (hsigns : ∀ p ∈ folds, p.2 ∈ ({1, -1} : Set ℝ))
    (hmem : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)))
    (hsep : ∀ (i : ℕ) (hi : i + 1 < ks.length),
      ks[i] + ((N : ℤ) + 1) ≤ ks[i + 1])
    {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k : ℤ,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k)
    (hfin : (exceedanceSet lam h t N X).Finite) :
    let S_all := exceedanceFinset lam h t N X
    let winCluster := fun K : ℤ ↦ S_all.filter fun k ↦ k ∈ Set.Icc (K - (N : ℤ) + 1) K
    let tailUnion : List ℤ → Finset ℤ := fun L ↦ (L.map winCluster).foldr (· ∪ ·) ∅
    ∀ (L : List ℤ),
      (∀ K ∈ L, ∃ (r : ℕ) (hr : r < folds.length), ks[r]'(hlen ▸ hr) = K) →
      (∀ (i : ℕ) (hi : i + 1 < L.length), L[i] + ((N : ℤ) + 1) ≤ L[i + 1]) →
      ∃ hlen_L : (sequentialClusters N (tailUnion L)).length = L.length,
        ∀ (j : ℕ) (hj : j < L.length),
          ∃ hC : (winCluster L[j]).Nonempty,
            (sequentialClusters N (tailUnion L))[j]'(hlen_L.symm ▸ hj) =
              ((winCluster L[j]).min' hC, (winCluster L[j]).max' hC) := by
  intro S_all winCluster tailUnion L hL_in hL_sep
  induction L with
  | nil =>
    refine ⟨by simp [tailUnion], fun j hj ↦ ?_⟩
    simp at hj
  | cons K L' ih =>
    obtain ⟨r, hr, hK⟩ := hL_in K List.mem_cons_self
    obtain ⟨hC_ne, hC_props⟩ :=
      foldCluster_props hlam ht hN hlen hsigns hmem hsep hG_bd hX hfin K r hr hK
    have hL'_in : ∀ K' ∈ L', ∃ (r' : ℕ) (hr' : r' < folds.length), ks[r']'(hlen ▸ hr') = K' :=
      fun K' hmem' ↦ hL_in K' (List.mem_cons_of_mem K hmem')
    have hL'_sep : ∀ (i : ℕ) (hi : i + 1 < L'.length), L'[i] + ((N : ℤ) + 1) ≤ L'[i + 1] :=
      fun i hi ↦ hL_sep (i + 1) (by simpa using Nat.succ_lt_succ hi)
    obtain ⟨ih_len, ih_get⟩ := ih hL'_in hL'_sep
    have hK_mono : ∀ K' ∈ L', K + ((N : ℤ) + 1) ≤ K' := by
      intro K' hmem'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem'
      have hL'_pos : 0 < L'.length := Nat.zero_lt_of_lt hj
      have h1_lt : 0 + 1 < (K :: L').length := Nat.succ_lt_succ hL'_pos
      have h0 : L'[0]'hL'_pos = (K :: L')[1]'h1_lt := rfl
      have hK0 : K + ((N : ℤ) + 1) ≤ L'[0]'hL'_pos := by
        rw [h0]
        exact hL_sep 0 h1_lt
      have h0j : ∀ (m : ℕ) (hm : m < L'.length), L'[0]'hL'_pos ≤ L'[m]'hm := fun m hm ↦ by
        induction m with
        | zero => exact le_rfl
        | succ n ihn =>
          have hn : n < L'.length := Nat.lt_of_succ_lt hm
          have hs := hL'_sep n hm
          have hstep : L'[n]'hn ≤ L'[n + 1]'hm := by omega
          exact (ihn hn).trans hstep
      exact hK0.trans (h0j j hj)
    set C := winCluster K
    have hmin_mem : C.min' hC_ne = K - (N : ℤ) + 1 ∨ C.min' hC_ne = K - (N : ℤ) + 2 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hC_props hC_ne).1
    have hC_ub : ∀ k ∈ C, k ≤ C.min' hC_ne + (N : ℤ) - 1 := by
      intro k hk
      have hmin_ge : K - (N : ℤ) + 1 ≤ C.min' hC_ne := by
        rcases hmin_mem with h1 | h2 <;> omega
      have hk_le : k ≤ K := (Finset.mem_filter.mp hk).2.2
      omega
    have htail_lb : ∀ k ∈ tailUnion L', C.min' hC_ne + (N : ℤ) - 1 < k := by
      intro k hk
      have hmem_fold : ∀ (M : List ℤ) {k : ℤ}, k ∈ (M.map winCluster).foldr (· ∪ ·) ∅ →
          ∃ K' ∈ M, k ∈ winCluster K' := by
        intro M
        induction M with
        | nil => intro _ hc; simp at hc
        | cons x xs ixs =>
          intro _ hc
          simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at hc
          rcases hc with hx | hxs
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨K', hK', hk'⟩ := ixs hxs
            exact ⟨K', List.mem_cons_of_mem x hK', hk'⟩
      obtain ⟨K', hK'_mem, hk'_win⟩ := hmem_fold L' hk
      have hK_le_K' := hK_mono K' hK'_mem
      have hk_ge : K' - (N : ℤ) + 1 ≤ k := (Finset.mem_filter.mp hk'_win).2.1
      have hmin_le : C.min' hC_ne ≤ K - (N : ℤ) + 2 := by
        rcases hmin_mem with h1 | h2 <;> omega
      omega
    have hcons :
        sequentialClusters N (tailUnion (K :: L')) =
          (C.min' hC_ne, C.max' hC_ne) :: sequentialClusters N (tailUnion L') := by
      have hunion : tailUnion (K :: L') = C ∪ tailUnion L' := by
        simp [tailUnion, C]
      rw [hunion]
      exact sequentialClusters_union_cons (by omega : 1 ≤ N) hC_ne hC_ub htail_lb
    have hlen_cons : (sequentialClusters N (tailUnion (K :: L'))).length = (K :: L').length := by
      rw [hcons, List.length_cons, List.length_cons, ih_len]
    refine ⟨hlen_cons, fun j hj ↦ ?_⟩
    rcases j with _ | j'
    · refine ⟨hC_ne, ?_⟩
      simp [hcons, C]
    · have hj' : j' < L'.length := by simpa using Nat.lt_of_succ_lt_succ hj
      obtain ⟨hCj, heq_j⟩ := ih_get j' hj'
      refine ⟨hCj, ?_⟩
      simp only [hcons, List.getElem_cons_succ]
      exact heq_j

/-- Exact cluster-isolation and fold-parameter recovery predicate for a cluster endpoint pair
`c = (km, kM)` matched to a fold `fold = (τ, s)` in sampling bin `[t K, t (K + 1))` with
maximum inter-spike step `Tmax`: `km ∈ {K - N + 1, K - N + 2}`, `kM ∈ {K - 1, K}`, `km ≤ kM`,
exact sign `estFoldSign t N X km = s`, bin containment
`estFoldTime t N km kM ∈ [t K, t (K + 1)]`, span `kM - km ∈ {N - 1, N - 2, N - 3}`, and sharp
casewise error bounds `|τ - estFoldTime t N km kM| ≤ Tmax / 2` (or `≤ Tmax` in Case 2). -/
def IsRecoveredFoldCluster (t : ℤ → ℝ) (Tmax : ℝ) (N : ℕ) (X : ℤ → ℝ) (K : ℤ)
    (fold : ℝ × ℝ) (c : ℤ × ℤ) : Prop :=
  c.1 ∈ ({K - (N : ℤ) + 1, K - (N : ℤ) + 2} : Set ℤ) ∧
    c.2 ∈ ({K - 1, K} : Set ℤ) ∧
    c.1 ≤ c.2 ∧
    estFoldSign t N X c.1 = fold.2 ∧
    estFoldTime t N c.1 c.2 ∈ Set.Icc (t K) (t (K + 1)) ∧
    c.2 - c.1 ∈ ({(N : ℤ) - 1, (N : ℤ) - 2, (N : ℤ) - 3} : Set ℤ) ∧
    (c.2 - c.1 = (N : ℤ) - 1 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax / 2) ∧
    (c.2 - c.1 = (N : ℤ) - 2 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax) ∧
    (c.2 - c.1 = (N : ℤ) - 3 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax / 2) ∧
    |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax

/-- Definitional unfolding of `IsRecoveredFoldCluster`. -/
theorem isRecoveredFoldCluster_def (t : ℤ → ℝ) (Tmax : ℝ) (N : ℕ) (X : ℤ → ℝ) (K : ℤ)
    (fold : ℝ × ℝ) (c : ℤ × ℤ) :
    IsRecoveredFoldCluster t Tmax N X K fold c =
      (c.1 ∈ ({K - (N : ℤ) + 1, K - (N : ℤ) + 2} : Set ℤ) ∧
        c.2 ∈ ({K - 1, K} : Set ℤ) ∧
        c.1 ≤ c.2 ∧
        estFoldSign t N X c.1 = fold.2 ∧
        estFoldTime t N c.1 c.2 ∈ Set.Icc (t K) (t (K + 1)) ∧
        c.2 - c.1 ∈ ({(N : ℤ) - 1, (N : ℤ) - 2, (N : ℤ) - 3} : Set ℤ) ∧
        (c.2 - c.1 = (N : ℤ) - 1 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax / 2) ∧
        (c.2 - c.1 = (N : ℤ) - 2 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax) ∧
        (c.2 - c.1 = (N : ℤ) - 3 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax / 2) ∧
        |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax) := by rfl

/-- Logical characterization of `IsRecoveredFoldCluster`. -/
@[simp, grind =]
theorem isRecoveredFoldCluster_iff {t : ℤ → ℝ} {Tmax : ℝ} {N : ℕ} {X : ℤ → ℝ} {K : ℤ}
    {fold : ℝ × ℝ} {c : ℤ × ℤ} :
    IsRecoveredFoldCluster t Tmax N X K fold c ↔
      c.1 ∈ ({K - (N : ℤ) + 1, K - (N : ℤ) + 2} : Set ℤ) ∧
        c.2 ∈ ({K - 1, K} : Set ℤ) ∧
        c.1 ≤ c.2 ∧
        estFoldSign t N X c.1 = fold.2 ∧
        estFoldTime t N c.1 c.2 ∈ Set.Icc (t K) (t (K + 1)) ∧
        c.2 - c.1 ∈ ({(N : ℤ) - 1, (N : ℤ) - 2, (N : ℤ) - 3} : Set ℤ) ∧
        (c.2 - c.1 = (N : ℤ) - 1 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax / 2) ∧
        (c.2 - c.1 = (N : ℤ) - 2 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax) ∧
        (c.2 - c.1 = (N : ℤ) - 3 → |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax / 2) ∧
        |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax := by rfl

/-- Fold-sign recovery projection from `IsRecoveredFoldCluster`. -/
theorem IsRecoveredFoldCluster.estFoldSign_eq {t : ℤ → ℝ} {Tmax : ℝ} {N : ℕ} {X : ℤ → ℝ} {K : ℤ}
    {fold : ℝ × ℝ} {c : ℤ × ℤ} (hc : IsRecoveredFoldCluster t Tmax N X K fold c) :
    estFoldSign t N X c.1 = fold.2 :=
  hc.2.2.2.1

/-- Fold-time bin containment projection from `IsRecoveredFoldCluster`. -/
theorem IsRecoveredFoldCluster.estFoldTime_mem {t : ℤ → ℝ} {Tmax : ℝ} {N : ℕ} {X : ℤ → ℝ} {K : ℤ}
    {fold : ℝ × ℝ} {c : ℤ × ℤ} (hc : IsRecoveredFoldCluster t Tmax N X K fold c) :
    estFoldTime t N c.1 c.2 ∈ Set.Icc (t K) (t (K + 1)) :=
  hc.2.2.2.2.1

/-- Fold-time error projection from `IsRecoveredFoldCluster`. -/
theorem IsRecoveredFoldCluster.abs_sub_estFoldTime_le {t : ℤ → ℝ} {Tmax : ℝ} {N : ℕ} {X : ℤ → ℝ}
    {K : ℤ} {fold : ℝ × ℝ} {c : ℤ × ℤ} (hc : IsRecoveredFoldCluster t Tmax N X K fold c) :
    |fold.1 - estFoldTime t N c.1 c.2| ≤ Tmax :=
  hc.2.2.2.2.2.2.2.2.2

/-- **Multi-fold sequential greedy clustering and parameter recovery (`subsect:MultipleFolds`,
`eq:k_m1_k_M1`, `eq:k_mr_k_Mr`)**: on any `(Tmin, Tmax)`-separated grid `t` with `2 ≤ N`, if a
list `folds` of sign-`{±1}` folds placed in grid bins `ks` satisfies the `(N + 1)`-bin separation
condition `ks[r] + (N + 1) ≤ ks[r + 1]`, `|𝒟^N G(t_k)| < Ψ^N[k]` for all `k : ℤ`, and the
`N`-difference measurement equation for `X`, then `sequentialClusters N (exceedanceFinset ...)`
returns `folds.length` clusters satisfying `IsRecoveredFoldCluster`. -/
theorem sequentialClusters_eq_of_separated_folds {lam h Tmin Tmax : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} (hN : 2 ≤ N)
    {folds : List (ℝ × ℝ)} {ks : List ℤ} (hlen : folds.length = ks.length)
    (hsigns : ∀ p ∈ folds, p.2 ∈ ({1, -1} : Set ℝ))
    (hmem : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)))
    (hsep : ∀ (i : ℕ) (hi : i + 1 < ks.length), ks[i] + ((N : ℤ) + 1) ≤ ks[i + 1])
    {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k : ℤ,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)) k) :
    let clusters := sequentialClusters N (exceedanceFinset lam h t N X)
    ∃ hlen_c : clusters.length = folds.length,
      ∀ (r : ℕ) (hr : r < folds.length),
        IsRecoveredFoldCluster t Tmax N X (ks[r]'(hlen ▸ hr)) folds[r]
          (clusters[r]'(hlen_c.symm ▸ hr)) := by
  obtain ⟨hfin, hsub⟩ :=
    exceedanceSet_finite_of_abs_nonuniformDiff_primG_lt ht.strictMono hN hlen hmem hG_bd hX
  let S_all := exceedanceFinset lam h t N X
  let winCluster := fun K : ℤ ↦ S_all.filter fun k ↦ k ∈ Set.Icc (K - (N : ℤ) + 1) K
  let tailUnion : List ℤ → Finset ℤ := fun L ↦ (L.map winCluster).foldr (· ∪ ·) ∅
  have hS_eq : S_all = tailUnion ks := by
    have hfoldr_mem : ∀ (L : List ℤ) (k : ℤ),
        k ∈ tailUnion L ↔ ∃ K ∈ L, k ∈ winCluster K := fun L k ↦ by
      induction L with
      | nil => simp [tailUnion]
      | cons x xs ih =>
        simp only [tailUnion, List.map_cons, List.foldr_cons, Finset.mem_union]
        constructor
        · rintro (hx | hxs)
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨K', hK', hk'⟩ := ih.mp hxs
            exact ⟨K', List.mem_cons_of_mem x hK', hk'⟩
        · rintro ⟨K', hK', hk'⟩
          rcases List.mem_cons.mp hK' with rfl | hxs
          · exact Or.inl hk'
          · exact Or.inr (ih.mpr ⟨K', hxs, hk'⟩)
    ext k
    rw [hfoldr_mem ks k]
    constructor
    · intro hk
      have hk_set : k ∈ exceedanceSet lam h t N X := (mem_exceedanceFinset_iff hfin k).mp hk
      obtain ⟨i, hk_Icc⟩ := Set.mem_iUnion.mp (hsub hk_set)
      exact ⟨ks[i.1], List.getElem_mem (hlen ▸ i.2), Finset.mem_filter.mpr ⟨hk, hk_Icc⟩⟩
    · rintro ⟨K, _, hk_win⟩
      exact (Finset.mem_filter.mp hk_win).1
  have hks_in : ∀ K ∈ ks, ∃ (r : ℕ) (hr : r < folds.length), ks[r]'(hlen ▸ hr) = K := by
    intro K hK
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hK
    exact ⟨r, hlen.symm ▸ hr, hget⟩
  obtain ⟨hlen_tail, hget_tail⟩ := sequentialClusters_tail_induction hlam ht.strictMono hN hlen
    hsigns hmem hsep hG_bd hX hfin ks hks_in hsep
  have hlen_c : (sequentialClusters N S_all).length = folds.length := by
    rw [hS_eq, hlen_tail, hlen]
  refine ⟨hlen_c, fun r hr ↦ ?_⟩
  have hr_ks : r < ks.length := hlen ▸ hr
  obtain ⟨hCr_ne, hCr_eq⟩ := hget_tail r hr_ks
  dsimp only [winCluster] at hCr_ne hCr_eq
  set K := ks[r]'hr_ks
  set C := S_all.filter fun k ↦ k ∈ Set.Icc (K - (N : ℤ) + 1) K
  have hC_props := (foldCluster_props hlam ht.strictMono hN hlen hsigns hmem hsep hG_bd hX hfin
    K r hr rfl).2 hCr_ne
  have hpair : (sequentialClusters N S_all)[r]'(hlen_c.symm ▸ hr) =
      (C.min' hCr_ne, C.max' hCr_ne) := by
    have hidx1 : (sequentialClusters N (tailUnion ks))[r]'(hlen_tail.symm ▸ hr_ks) =
        (sequentialClusters N S_all)[r]'(hlen_c.symm ▸ hr) := by
      simp only [hS_eq]
    rw [← hidx1]
    exact hCr_eq
  have hkm_eq : ((sequentialClusters N S_all)[r]'(hlen_c.symm ▸ hr)).1 = C.min' hCr_ne := by
    rw [hpair]
  have hkM_eq : ((sequentialClusters N S_all)[r]'(hlen_c.symm ▸ hr)).2 = C.max' hCr_ne := by
    rw [hpair]
  have hkm_exc : C.min' hCr_ne ∈ exceedanceSet lam h t N X :=
    (mem_exceedanceFinset_iff hfin _).mp (Finset.mem_filter.mp (C.min'_mem hCr_ne)).1
  have hkm_min : C.min' hCr_ne = K - (N : ℤ) + 2 →
      K - (N : ℤ) + 1 ∉ exceedanceSet lam h t N X := by
    intro heq hmem_left
    have hleft_C : K - (N : ℤ) + 1 ∈ C := by
      dsimp only [C]
      rw [Finset.mem_filter, mem_exceedanceFinset_iff hfin]
      exact ⟨hmem_left, le_rfl, by omega⟩
    have hle := C.min'_le _ hleft_C
    omega
  have hX_loc : ∀ k ∈ ({K - (N : ℤ) + 1, C.min' hCr_ne} : Set ℤ),
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(folds[r].1, folds[r].2)]
            (t m)) k := by
    intro k hk
    have hk_Icc : k ∈ Set.Icc (K - (N : ℤ) + 1) K := by
      rcases hk with rfl | rfl
      · exact ⟨le_rfl, by omega⟩
      · exact (Finset.mem_filter.mp (C.min'_mem hCr_ne)).2
    have hwin := nonuniformDiff_primFoldResidual_eq_singleton_on_window ht.strictMono hN lam h hlen
      hmem hsep hr hk_Icc
    rw [hX k, hwin]
  have hconv := th_convergence_tau_of_cluster hlam ht hN (hmem r hr)
    (hsigns _ (List.getElem_mem hr)) hC_props.1 hC_props.2.1 hC_props.2.2 hkm_exc hkm_min
    (hG_bd _) (hG_bd _) hX_loc
  rw [isRecoveredFoldCluster_iff]
  rw [hkm_eq, hkM_eq]
  exact ⟨hC_props.1, hC_props.2.1, hC_props.2.2, hconv⟩

/-- **Complete MEDS multi-fold recovery under `S₁` and `S₂⁺`**: given `g` real `Ω`-band-limited
and continuous with `|g τ₀| < lam` and `∀ u ≤ τ₀, |g u| ≤ lam`, `0 < h < lam < b`, `0 < δ`,
`2 ≤ N`, `S1Cond lam h δ b Ω N (supNorm g)`, and `S2PlusOneCond lam h δ b Ω N (supNorm g)`, greedy
sequential clustering of `exceedanceFinset lam h t N (asdmSampleX δ b t)` yields
`R = (moduloFoldList lam h g τ₀).length` clusters satisfying `IsRecoveredFoldCluster`, recovering
every fold sign `s_r` and every fold time `τ_r` within `[t K_r, t (K_r + 1)]` with error
`|τ_r - τ̃_r| ≤ Tmax = 2 * δ / (b - lam)` (`≤ Tmax / 2` when `kM_r - km_r ∈ {N - 1, N - 3}`). -/
theorem meds_sequential_fold_recovery {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hs1 : S1Cond lam h δ b Ω N (supNorm g))
    (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g)) :
    let folds := moduloFoldList lam h g τ₀
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    let X := asdmSampleX δ b t
    let clusters := sequentialClusters N (exceedanceFinset lam h t N X)
    ∃ hlen_c : clusters.length = folds.length,
      ∀ (r : ℕ) (hr : r < folds.length),
        IsRecoveredFoldCluster t (2 * δ / (b - lam)) N X (foldBin t (folds[r]).1) folds[r]
          (clusters[r]'(hlen_c.symm ▸ hr)) := by
  intro folds t X clusters
  have hmod_le := abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre
  have ht_asdm : IsASDMTriggerSeq δ b (moduloHysteresisOut lam h g τ₀) t :=
    isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
      (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀) hmod_le
  have ht_grid : IsSeparatedSamplingGrid (2 * δ / (b + lam)) (2 * δ / (b - lam)) t :=
    ht_asdm.isSeparatedSamplingGrid hδ hlamb hmod_le
  let ks : List ℤ := folds.map (fun p ↦ foldBin t p.1)
  have hlen : folds.length = ks.length := by simp [ks]
  have hsigns : ∀ p ∈ folds, p.2 ∈ ({1, -1} : Set ℝ) :=
    moduloFoldList_sign_mem hΩ hlam hh hh_lt hg_cont hg hτ₀
  have hmem_Ico : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Ico (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)) := by
    intro i hi
    have hki : ks[i]'(hlen ▸ hi) = foldBin t (folds[i]).1 := by simp [ks]
    rw [hki]
    exact foldBin_mem_Ico ht_grid (folds[i]).1
  have hmem_Icc : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)) :=
    fun i hi ↦ Set.Ico_subset_Icc_self (hmem_Ico i hi)
  have hsep_idx : ∀ (i : ℕ) (hi : i + 1 < ks.length), ks[i] + ((N : ℤ) + 1) ≤ ks[i + 1] := by
    intro i hi
    have hi1 : i + 1 < folds.length := hlen ▸ hi
    have hsep_real := S2PlusOneCond_implies_fold_separation hΩ hlam hh hh_lt hδ hlamb hN
      hg_cont hg hτ₀ hs2 hi1
    have hbin := foldBin_sub_ge_of_sub_ge ht_grid (hmem_Ico i (Nat.lt_of_succ_lt hi1))
      (hmem_Ico (i + 1) hi1) (M := N + 1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hsep_real)
    simpa only [Nat.cast_add, Nat.cast_one] using hbin
  have hG_bd := S1Cond_implies_abs_nonuniformDiff_primG_lt hΩ hlam hh hh_lt hδ hlamb hN
    hg_cont hg hτ₀ hpre hs1
  have hX := nonuniformDiff_asdmSampleX_moduloHysteresisOut_eq hΩ hlam hh hh_lt hδ hlamb
    (by omega : 1 ≤ N) hg_cont hg hτ₀ hpre
  obtain ⟨hlen_c, hrec⟩ := sequentialClusters_eq_of_separated_folds (lambdaH_pos hh.le hh_lt)
    ht_grid hN hlen hsigns hmem_Icc hsep_idx hG_bd hX
  refine ⟨hlen_c, fun r hr ↦ ?_⟩
  have hk_r : ks[r]'(hlen ▸ hr) = foldBin t (folds[r]).1 := by simp [ks]
  have hr_main := hrec r hr
  simpa only [hk_r] using hr_main

/-- **Item 2 corollary for multi-fold sequential recovery**: under the Item 2 parameter bound
`δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * (N + 1) * Ω * supNorm g)` (with
regularity guard `N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * N * supNorm g` and `0 < supNorm g`),
`meds_sequential_fold_recovery` yields exact sign recovery and `≤ Tmax` time error. -/
theorem meds_sequential_fold_recovery_of_item2 {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hsup_pos : 0 < supNorm g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hreg : N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * (N : ℝ) * supNorm g)
    (hδ_lt :
      δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * ((N : ℝ) + 1) * Ω * supNorm g)) :
    let folds := moduloFoldList lam h g τ₀
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    let X := asdmSampleX δ b t
    let clusters := sequentialClusters N (exceedanceFinset lam h t N X)
    ∃ hlen_c : clusters.length = folds.length,
      ∀ (r : ℕ) (hr : r < folds.length),
        IsRecoveredFoldCluster t (2 * δ / (b - lam)) N X (foldBin t (folds[r]).1) folds[r]
          (clusters[r]'(hlen_c.symm ▸ hr)) := by
  obtain ⟨hs1, hs2⟩ := sufficient_conditions_item2_plusOne hΩ hlam hh hh_lt hlamb hδ hN hsup_pos
    hreg hδ_lt
  exact meds_sequential_fold_recovery hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg hτ₀ hpre hs1 hs2

/-! ### Section 3: Erratum 2 Counterexample to `N`-Interval Separation (`S2Cond`) -/

private lemma hasDerivAt_bandlimitedSinc_ne_zero {Ω u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (bandlimitedSinc Ω)
      ((Ω * u * Real.cos (Ω * u) - Real.sin (Ω * u)) / (Real.pi * u ^ 2)) u := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden : Real.pi * u ≠ 0 := mul_ne_zero hpi hu
  have hnum : HasDerivAt (fun x : ℝ ↦ Real.sin (Ω * x)) (Ω * Real.cos (Ω * u)) u := by
    have hlin : HasDerivAt (fun x : ℝ ↦ Ω * x) Ω u := by
      simpa using (hasDerivAt_id u).const_mul Ω
    simpa [mul_comm] using hlin.sin
  have hden_d : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have hq := hnum.div hden_d hden
  have heq : (fun x : ℝ ↦ Real.sin (Ω * x) / (Real.pi * x)) =ᶠ[𝓝 u] bandlimitedSinc Ω := by
    filter_upwards [eventually_ne_nhds hu] with x hx
    exact (bandlimitedSinc_eq_sin_div hx).symm
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  field_simp [hpi, hu]

private lemma sub_sin_ge_cube_on_Icc {t : ℝ} (ht1 : -(1 / 10 : ℝ) ≤ t) (ht2 : t ≤ 0) :
    (-t) ^ 3 / 6 ≤ t * Real.cos t - Real.sin t := by
  let ψ : ℝ → ℝ := fun x ↦ x * Real.cos x - Real.sin x + x ^ 3 / 6
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (-x * Real.sin x + x ^ 2 / 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.cos y)
        (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.sin y) (Real.cos x) x := Real.hasDerivAt_sin x
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (3 * x ^ 2 / 6) x :=
      (hasDerivAt_pow 3 x).div_const 6
    convert (h1.sub h2).add h3 using 1
    ring
  have hnonpos : ∀ x ∈ Set.Icc (-(1 / 10 : ℝ)) 0, deriv ψ x ≤ 0 := fun x hx ↦ by
    rw [(hψ_deriv x).deriv]
    let s : ℝ := -x
    have hs0 : 0 ≤ s := neg_nonneg.mpr hx.2
    have hspi : s ≤ Real.pi / 2 := by
      have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      dsimp only [s]; linarith [hx.1]
    have hsin_lb : 2 / Real.pi * s ≤ Real.sin s := Real.mul_le_sin hs0 hspi
    have hhalf_lt : s / 2 ≤ 2 / Real.pi * s := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hfrac : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
        (le_div_iff₀ Real.pi_pos).mpr (by linarith)
      nlinarith [hs0]
    have hsin_half : s / 2 ≤ Real.sin s := hhalf_lt.trans hsin_lb
    have hsin_neg : -x * Real.sin x = -s * Real.sin s := by
      dsimp only [s]; rw [Real.sin_neg]; ring
    rw [hsin_neg, show x ^ 2 = s ^ 2 by dsimp only [s]; ring]
    nlinarith [hs0, hsin_half]
  have hanti : AntitoneOn ψ (Set.Icc (-(1 / 10 : ℝ)) 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hψ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ hnonpos x (interior_subset hx)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 10 : ℝ)) 0 := ⟨by norm_num, le_rfl⟩
  have ht_mem : t ∈ Set.Icc (-(1 / 10 : ℝ)) 0 := ⟨ht1, ht2⟩
  have hle := hanti ht_mem h0_mem ht2
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at hle
  dsimp only [ψ] at hle
  linarith [show (-t) ^ 3 = -(t ^ 3) by ring]

private lemma deriv_bandlimitedSinc_pos_of_mem_Icc {u : ℝ} (hu1 : -6 ≤ u) (hu2 : u ≤ -1) :
    1 / (6 * 1000000 * Real.pi) ≤ deriv (bandlimitedSinc (1 / 100)) u := by
  have hu0 : u ≠ 0 := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hderiv := (hasDerivAt_bandlimitedSinc_ne_zero (Ω := 1 / 100) hu0).deriv
  have hθ1 : -(1 / 10 : ℝ) ≤ (1 / 100 : ℝ) * u := by linarith
  have hθ2 : (1 / 100 : ℝ) * u ≤ 0 := by linarith
  have hnum_ge : (-(1 / 100 * u)) ^ 3 / 6 ≤
      (1 / 100) * u * Real.cos ((1 / 100) * u) - Real.sin ((1 / 100) * u) :=
    sub_sin_ge_cube_on_Icc hθ1 hθ2
  have hdiv_ge : (-(1 / 100 * u)) ^ 3 / 6 / (Real.pi * u ^ 2) ≤
      ((1 / 100) * u * Real.cos ((1 / 100) * u) - Real.sin ((1 / 100) * u)) / (Real.pi * u ^ 2) :=
    div_le_div_of_nonneg_right hnum_ge (by positivity)
  have hsimp : (-(1 / 100 * u)) ^ 3 / 6 / (Real.pi * u ^ 2) = (-u) / (6 * 1000000 * Real.pi) := by
    field_simp [hu0, hpi.ne']
    ring
  have h1 : 1 / (6 * 1000000 * Real.pi) ≤ (-u) / (6 * 1000000 * Real.pi) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hderiv]
  exact h1.trans (hsimp ▸ hdiv_ge)

private lemma psiThreshold_two_uniform (lam h : ℝ) (k : ℤ) :
    psiThreshold lam h (fun m : ℤ ↦ (m : ℝ)) 2 k = lambdaH lam h / 4 := by
  have hmu : ∀ l j : ℤ,
      muKernel (fun m : ℤ ↦ (m : ℝ)) l 2 j = if j = l - 1 then 1 / 2 else 0 := fun l j ↦ by
    rw [muKernel_two]
    split_ifs with hj
    · push_cast; ring_nf
    · rfl
  have hbeta : ∀ l j : ℤ,
      betaKernel (fun m : ℤ ↦ (m : ℝ)) l 2 j = if j = l then 1 / 2 else 0 := fun l j ↦ by
    rw [betaKernel_two]
    split_ifs with hj
    · push_cast; ring_nf
    · rfl
  have hphi1 : ∀ l : ℤ, phi1 (fun m : ℤ ↦ (m : ℝ)) 2 l = 1 / 4 := fun l ↦ by
    rw [phi1_def, hmu, hbeta, hbeta]
    have hne : l - 1 ≠ l := by omega
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
    norm_num
  have hphi0 : ∀ l : ℤ, phi0 (fun m : ℤ ↦ (m : ℝ)) 2 l = 1 / 4 := fun l ↦ by
    rw [phi0_eq_phi1_two, hphi1]
  rw [psiThreshold_def, hphi0, hphi0, hphi1, hphi1, min_self, min_self]
  ring

private lemma supNorm_unit_bandlimitedSinc_sub (Ω c : ℝ) (hΩ : 0 < Ω) :
    supNorm (fun x : ℝ ↦ bandlimitedSinc Ω (x - c)) = Ω / Real.pi := by
  let g : ℝ → ℝ := fun x ↦ bandlimitedSinc Ω (x - c)
  have hg_cont : Continuous g :=
    (continuous_bandlimitedSinc Ω).comp (continuous_id.sub continuous_const)
  have hg_bl : IsRealBandLimited Ω g := isRealBandLimited_bandlimitedSinc_sub hΩ.le c
  refine le_antisymm ?_ ?_
  · rw [supNorm_le_iff hg_cont hg_bl]
    intro x
    dsimp only [g]
    rw [bandlimitedSinc_apply, abs_mul, abs_of_pos (div_pos hΩ Real.pi_pos)]
    calc (Ω / Real.pi) * |Real.sinc (Ω * (x - c))|
        ≤ (Ω / Real.pi) * 1 := by gcongr; exact Real.abs_sinc_le_one _
      _ = Ω / Real.pi := mul_one _
  · have hc : |g c| = Ω / Real.pi := by
      dsimp only [g]
      rw [bandlimitedSinc_apply, sub_self, mul_zero, Real.sinc_zero, mul_one,
        abs_of_pos (div_pos hΩ Real.pi_pos)]
    exact hc ▸ abs_le_supNorm hg_cont hg_bl c

/-- **Erratum 2 counterexample (`subsect:MultipleFolds`, `eq:bound_separation`, `eq:k_m1_k_M1`,
`eq:k_mr_k_Mr`)**: under the section-local separated-grid and prescribed-fold hypotheses, exhibits
a uniform separated sampling grid `t k = k` (`Tmin = Tmax = 1`), `N = 2`, `lam = 1`, `h = 1/2`,
`δ = 1/2`, `b = 2`, `Ω = 1/100`, a continuous `Ω`-band-limited signal `g`, and two prescribed folds
`folds = [(3/4, 1), (11/4, -1)]` (`K₁ = 0`, `K₂ = 2`, `τ₂ - τ₁ = 2 = N * Tmax`) satisfying
`|𝒟² G(t_k)| < Ψ²[k]`, `hStar lam h / (Ω * supNorm g) ≥ N * Tmax`, `S1Cond`, and `S2Cond`
(rather than realizing `(folds, t)` from `(moduloFoldList, asdmTriggerSeq)`), yet
`exceedanceFinset lam h t 2 X = {0, 1, 2}` and `sequentialClusters 2 {0, 1, 2} = [(0, 1), (2, 2)]`,
so `estFoldTime t 2 0 1 = 3 / 2 ∉ [t 0, t 1]` and `|τ₁ - 3 / 2| = 3 / 4 > 1 / 2 = Tmax / 2`. -/
theorem S2Cond_sequentialClusters_counterexample :
    let lam : ℝ := 1
    let h : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let b : ℝ := 2
    let Ω : ℝ := 1 / 100
    let N : ℕ := 2
    let Tmin : ℝ := 1
    let Tmax : ℝ := 1
    let t : ℤ → ℝ := fun k ↦ (k : ℝ)
    let folds : List (ℝ × ℝ) := [(3 / 4, 1), (11 / 4, -1)]
    let g : ℝ → ℝ := fun x ↦ bandlimitedSinc Ω (x - 5)
    let X : ℤ → ℝ := fun k ↦ primG g (t k) - primFoldResidual lam h folds (t k)
    IsSeparatedSamplingGrid Tmin Tmax t ∧
      Continuous g ∧ IsRealBandLimited Ω g ∧
      (3 / 4 : ℝ) ∈ Set.Ico (t 0) (t 1) ∧
      (11 / 4 : ℝ) ∈ Set.Ico (t 2) (t 3) ∧
      (N : ℝ) * Tmax ≤ (11 / 4 : ℝ) - (3 / 4 : ℝ) ∧
      (N : ℝ) * Tmax ≤ hStar lam h / (Ω * supNorm g) ∧
      S1Cond lam h δ b Ω N (supNorm g) ∧
      S2Cond lam h δ b Ω N (supNorm g) ∧
      (∀ k : ℤ, |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k) ∧
      exceedanceFinset lam h t N X = ({0, 1, 2} : Finset ℤ) ∧
      sequentialClusters N (exceedanceFinset lam h t N X) = [(0, 1), (2, 2)] ∧
      estFoldTime t N 0 1 = 3 / 2 ∧
      estFoldTime t N 0 1 ∉ Set.Icc (t 0) (t 1) ∧
      Tmax / 2 < |(3 / 4 : ℝ) - estFoldTime t N 0 1| := by
  dsimp only
  let Ω : ℝ := 1 / 100
  let t : ℤ → ℝ := fun k ↦ (k : ℝ)
  let folds : List (ℝ × ℝ) := [(3 / 4, 1), (11 / 4, -1)]
  let g : ℝ → ℝ := fun x ↦ bandlimitedSinc Ω (x - 5)
  let X : ℤ → ℝ := fun k ↦ primG g (t k) - primFoldResidual 1 (1 / 2) folds (t k)
  have hΩ : 0 < Ω := by dsimp only [Ω]; norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_grid : IsSeparatedSamplingGrid 1 1 t := by
    rw [isSeparatedSamplingGrid_iff]
    exact ⟨zero_lt_one, le_rfl, fun k ↦ by dsimp only [t]; push_cast; constructor <;> linarith⟩
  have hg_cont : Continuous g :=
    (continuous_bandlimitedSinc Ω).comp (continuous_id.sub continuous_const)
  have hg_bl : IsRealBandLimited Ω g := isRealBandLimited_bandlimitedSinc_sub hΩ.le 5
  have hsup : supNorm g = Ω / Real.pi := supNorm_unit_bandlimitedSinc_sub Ω 5 hΩ
  have hsup_pos : 0 < supNorm g := by rw [hsup]; positivity
  have htau1 : (3 / 4 : ℝ) ∈ Set.Ico (t 0) (t 1) := by dsimp only [t]; norm_num
  have htau2 : (11 / 4 : ℝ) ∈ Set.Ico (t 2) (t 3) := by dsimp only [t]; norm_num
  have hsep_tau : ((2 : ℕ) : ℝ) * 1 ≤ (11 / 4 : ℝ) - (3 / 4 : ℝ) := by norm_num
  have hsep_cond : ((2 : ℕ) : ℝ) * 1 ≤ hStar 1 (1 / 2) / (Ω * supNorm g) := by
    rw [hStar_eq_left (by norm_num), hsup]
    have hden_pos : 0 < Ω * (Ω / Real.pi) := by positivity
    rw [le_div_iff₀ hden_pos]
    dsimp only [Ω]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have h1 : 1 / 100 / Real.pi < 1 / 300 := by
      rw [div_lt_div_iff₀ hpi (by norm_num)]; linarith
    norm_num
    linarith
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hs1 : S1Cond 1 (1 / 2) (1 / 2) 2 Ω 2 (supNorm g) := by
    rw [S1Cond_iff, asdmRatioC_def, lambdaH_def, hsup]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hnum : ((2 + 1) / (2 - 1)) ^ 2 / (2 - 1) * (2 * (1 / 2) * Ω * Real.exp 1) ^ 1 *
        (Ω / Real.pi) < 1 / 100 := by
      dsimp only [Ω]
      have h1 : 1 / 100 / Real.pi < 1 / 300 := by
        rw [div_lt_div_iff₀ hpi (by norm_num)]; linarith
      nlinarith [he_lt, he_pos]
    have hden : (1 : ℝ) / 100 <
        (1 - 1 / 2 / 2) / ((2 + 1) / (2 - 1) * ((2 : ℕ) : ℝ) * Real.exp 1) := by
      rw [lt_div_iff₀ (by positivity)]
      norm_num
      linarith
    simpa using hnum.trans hden
  have hs2 : S2Cond 1 (1 / 2) (1 / 2) 2 Ω 2 (supNorm g) := by
    rw [S2Cond_iff, hStar_eq_left (by norm_num), hsup]
    dsimp only [Ω]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have h1 : 1 / 100 / Real.pi < 1 / 300 := by
      rw [div_lt_div_iff₀ hpi (by norm_num)]; linarith
    norm_num
    linarith
  have hG_bd : ∀ k : ℤ,
      |nonuniformDiff t 2 (fun m ↦ primG g (t m)) k| < psiThreshold 1 (1 / 2) t 2 k := by
    intro k
    have hpsi : psiThreshold 1 (1 / 2) t 2 k = 3 / 16 := by
      rw [show t = fun m : ℤ ↦ (m : ℝ) from rfl, psiThreshold_two_uniform, lambdaH_def]
      norm_num
    have hbd := nonuniformDiff_primG_abs_le_sharp hΩ.le (by omega : 1 ≤ 2) ht_grid.strictMono
      hg_cont hg_bl k
    rw [hsup] at hbd
    have hlt : Ω ^ (2 - 1) * (Ω / Real.pi) / ((Nat.factorial 2 : ℕ) : ℝ) < 3 / 16 := by
      dsimp only [Ω]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have h1 : 1 / 100 / Real.pi < 1 / 300 := by
        rw [div_lt_div_iff₀ hpi (by norm_num)]; linarith
      norm_num
      linarith
    exact hbd.trans_lt (hlt.trans_eq hpsi.symm)
  have hX_eq : ∀ k : ℤ, nonuniformDiff t 2 X k =
      nonuniformDiff t 2 (fun m ↦ primG g (t m)) k -
        nonuniformDiff t 2 (fun m ↦ primFoldResidual 1 (1 / 2) folds (t m)) k :=
    fun k ↦ nonuniformDiff_sub t 2 _ _ k
  have hks : folds.length = ([0, 2] : List ℤ).length := rfl
  have hmem_bins : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (([0, 2] : List ℤ)[i]'(hks ▸ hi)))
        (t (([0, 2] : List ℤ)[i]'(hks ▸ hi) + 1)) := by
    intro i hi
    rcases i with _ | _ | i
    · exact Set.Ico_subset_Icc_self htau1
    · exact Set.Ico_subset_Icc_self htau2
    · exfalso; simp [folds] at hi
  obtain ⟨hfin, hsub_exc⟩ :=
    exceedanceSet_finite_of_abs_nonuniformDiff_primG_lt ht_grid.strictMono (by omega) hks
      hmem_bins hG_bd hX_eq
  have hE_eval : ∀ k : ℤ,
      nonuniformDiff t 2 (fun m ↦ primFoldResidual 1 (1 / 2) folds (t m)) k =
        if k = -1 then 3 / 16
        else if k = 0 then 9 / 16
        else if k = 1 then -(3 / 16)
        else if k = 2 then -(9 / 16)
        else 0 := by
    intro k
    have hsum : folds = [(3 / 4, 1)] ++ [(11 / 4, -1)] := rfl
    rw [nonuniformDiff_primFoldResidual_eq_sum]
    simp only [folds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [nonuniformDiff_primFoldResidual_singleton ht_grid.strictMono (Set.Ico_subset_Icc_self htau1)
        1 1 (1 / 2) le_rfl k,
      nonuniformDiff_primFoldResidual_singleton ht_grid.strictMono (Set.Ico_subset_Icc_self htau2)
        (-1) 1 (1 / 2) le_rfl k]
    simp only [muKernel_two, betaKernel_two]
    have hwp1 : (t (0 + 1) - 3 / 4) / (t (0 + 1) - t 0) = 1 / 4 := by
      dsimp only [t]; norm_num
    have hwp2 : (t (2 + 1) - 11 / 4) / (t (2 + 1) - t 2) = 1 / 4 := by
      dsimp only [t]; norm_num
    rw [hwp1, hwp2]
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨
        (k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2)) with
      rfl | rfl | rfl | rfl | ⟨hn1, hn0, hn1', hn2⟩
    · norm_num [t]
    · norm_num [t]
    · norm_num [t]
    · norm_num [t]
    · simp only [hn1, hn0, hn1', hn2, show k ≠ 0 - 1 by omega, show k ≠ 2 - 1 by omega,
        ↓reduceIte, zero_mul, add_zero, mul_zero]
  have hG_window : ∀ k ∈ ({-1, 0, 1, 2} : Set ℤ),
      0 < nonuniformDiff t 2 (fun m ↦ primG g (t m)) k ∧
        nonuniformDiff t 2 (fun m ↦ primG g (t m)) k < 3 / 16 := by
    intro k hk
    have hlt_316 : |nonuniformDiff t 2 (fun m ↦ primG g (t m)) k| < 3 / 16 := by
      have hpsi : psiThreshold 1 (1 / 2) t 2 k = 3 / 16 := by
        rw [show t = fun m : ℤ ↦ (m : ℝ) from rfl, psiThreshold_two_uniform, lambdaH_def]
        norm_num
      exact hpsi ▸ hG_bd k
    refine ⟨?_, (abs_lt.mp hlt_316).2⟩
    obtain ⟨ξ, hξ, hderiv_eq⟩ := exists_iteratedDeriv_nonuniformDiff_primG (by omega : 1 ≤ 2)
      ht_grid.strictMono hg_cont hg_bl k
    rw [hderiv_eq, show 2 - 1 = 1 by rfl, iteratedDeriv_one]
    have hd_g : deriv g ξ = deriv (bandlimitedSinc Ω) (ξ - 5) := by
      have hs : HasDerivAt (fun x : ℝ ↦ bandlimitedSinc Ω (x - 5))
          (deriv (bandlimitedSinc Ω) (ξ - 5) * 1) ξ := by
        have hbl0 := (isRealBandLimited_bandlimitedSinc hΩ.le).contDiff_of_continuous
          (continuous_bandlimitedSinc Ω) 1
        exact ((hbl0.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp ξ
          ((hasDerivAt_id ξ).sub_const 5)
      change deriv (fun x : ℝ ↦ bandlimitedSinc Ω (x - 5)) ξ = _
      rw [hs.deriv, mul_one]
    have hk_range : -1 ≤ k ∧ k ≤ 2 := by
      rcases hk with rfl | rfl | rfl | rfl <;> omega
    have hξ_lo : -1 ≤ ξ := by
      have h1 : t (-1) ≤ t k := ht_grid.strictMono.monotone hk_range.1
      have htm1 : t (-1) = -1 := by dsimp only [t]; norm_num
      linarith [hξ.1]
    have hξ_hi : ξ ≤ 4 := by
      have h1 : t (k + (2 : ℕ)) ≤ t 4 := ht_grid.strictMono.monotone (by omega)
      have ht4 : t 4 = 4 := by dsimp only [t]; norm_num
      linarith [hξ.2]
    have hd_pos : 0 < deriv g ξ := by
      rw [hd_g]
      dsimp only [Ω]
      have hlb := deriv_bandlimitedSinc_pos_of_mem_Icc (u := ξ - 5)
        (by linarith [hξ_lo]) (by linarith [hξ_hi])
      exact lt_of_lt_of_le (by positivity) hlb
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac]
    exact div_pos hd_pos two_pos
  have hpsi_val : ∀ k : ℤ, psiThreshold 1 (1 / 2) t 2 k = 3 / 16 := fun k ↦ by
    rw [show t = fun m : ℤ ↦ (m : ℝ) from rfl, psiThreshold_two_uniform, lambdaH_def]; norm_num
  have hexc_eq : exceedanceFinset 1 (1 / 2) t 2 X = ({0, 1, 2} : Finset ℤ) := by
    ext k
    rw [mem_exceedanceFinset_iff hfin, mem_exceedanceSet_iff, hpsi_val k, hX_eq k, hE_eval k]
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨
        (k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2)) with
      rfl | rfl | rfl | rfl | ⟨hn1, hn0, hn1', hn2⟩
    · obtain ⟨hGpos, hGlt⟩ := hG_window (-1) (Or.inl rfl)
      simp only [↓reduceIte]
      have hnot : ¬ (3 / 16 ≤ |nonuniformDiff t 2 (fun m ↦ primG g (t m)) (-1) - 3 / 16|) := by
        rw [not_le, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact ⟨fun h ↦ absurd h hnot, fun h ↦ by simp at h⟩
    · obtain ⟨hGpos, hGlt⟩ := hG_window 0 (Or.inr (Or.inl rfl))
      simp only [show (0 : ℤ) ≠ -1 by omega, ↓reduceIte]
      have hge : 3 / 16 ≤ |nonuniformDiff t 2 (fun m ↦ primG g (t m)) 0 - 9 / 16| :=
        le_trans (by linarith) (neg_le_abs _)
      exact ⟨fun _ ↦ by simp, fun _ ↦ hge⟩
    · obtain ⟨hGpos, hGlt⟩ := hG_window 1 (Or.inr (Or.inr (Or.inl rfl)))
      simp only [show (1 : ℤ) ≠ -1 by omega, show (1 : ℤ) ≠ 0 by omega, ↓reduceIte]
      have hge : 3 / 16 ≤ |nonuniformDiff t 2 (fun m ↦ primG g (t m)) 1 - -(3 / 16)| :=
        le_trans (by linarith) (le_abs_self _)
      exact ⟨fun _ ↦ by simp, fun _ ↦ hge⟩
    · obtain ⟨hGpos, hGlt⟩ := hG_window 2 (Or.inr (Or.inr (Or.inr rfl)))
      simp only [show (2 : ℤ) ≠ -1 by omega, show (2 : ℤ) ≠ 0 by omega,
        show (2 : ℤ) ≠ 1 by omega, ↓reduceIte]
      have hge : 3 / 16 ≤ |nonuniformDiff t 2 (fun m ↦ primG g (t m)) 2 - -(9 / 16)| :=
        le_trans (by linarith) (le_abs_self _)
      exact ⟨fun _ ↦ by simp, fun _ ↦ hge⟩
    · simp only [hn1, hn0, hn1', hn2, ↓reduceIte, sub_zero,
        Finset.mem_insert, Finset.mem_singleton]
      have hGlt := (hpsi_val k) ▸ hG_bd k
      exact ⟨fun h ↦ absurd h (not_le_of_gt hGlt), fun h ↦ by simp at h⟩
  have hclust : sequentialClusters 2 ({0, 1, 2} : Finset ℤ) = [(0, 1), (2, 2)] := by
    have hstep1 := sequentialClusters_union_cons (N := 2) (by omega : 1 ≤ 2)
      (S₁ := ({0, 1} : Finset ℤ)) (S₂ := ({2} : Finset ℤ)) ⟨0, by simp⟩
      (fun k hk ↦ by
        have hmin : ({0, 1} : Finset ℤ).min' ⟨0, by simp⟩ = 0 := by
          apply le_antisymm (Finset.min'_le _ 0 (by simp))
          refine Finset.le_min' _ _ _ fun x hx ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          omega
        rw [hmin]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        omega)
      (fun k hk ↦ by
        have hmin : ({0, 1} : Finset ℤ).min' ⟨0, by simp⟩ = 0 := by
          apply le_antisymm (Finset.min'_le _ 0 (by simp))
          refine Finset.le_min' _ _ _ fun x hx ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          omega
        rw [hmin]
        simp only [Finset.mem_singleton] at hk
        omega)
    have hmin01 : ({0, 1} : Finset ℤ).min' ⟨0, by simp⟩ = 0 := by
      apply le_antisymm (Finset.min'_le _ 0 (by simp))
      refine Finset.le_min' _ _ _ fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    have hmax01 : ({0, 1} : Finset ℤ).max' ⟨0, by simp⟩ = 1 := by
      apply le_antisymm _ (Finset.le_max' _ 1 (by simp))
      refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    have hstep2 := sequentialClusters_union_cons (N := 2) (by omega : 1 ≤ 2)
      (S₁ := ({2} : Finset ℤ)) (S₂ := (∅ : Finset ℤ)) ⟨2, by simp⟩
      (fun k hk ↦ by simp only [Finset.mem_singleton] at hk; simp [hk])
      (fun k hk ↦ by simp at hk)
    have hmin2 : ({2} : Finset ℤ).min' ⟨2, by simp⟩ = 2 := by simp
    have hmax2 : ({2} : Finset ℤ).max' ⟨2, by simp⟩ = 2 := by simp
    have hu1 : ({0, 1} : Finset ℤ) ∪ {2} = {0, 1, 2} := by ext x; simp
    have hu2 : ({2} : Finset ℤ) ∪ ∅ = {2} := Finset.union_empty _
    rw [hu1, hmin01, hmax01] at hstep1
    rw [hu2, hmin2, hmax2, sequentialClusters_empty] at hstep2
    rw [hstep1, hstep2]
  have hest : estFoldTime t 2 0 1 = 3 / 2 := by
    rw [estFoldTime_of_sub_eq_sub_one t 2 (by norm_num)]
    dsimp only [t]; norm_num
  have hnot_Icc : estFoldTime t 2 0 1 ∉ Set.Icc (t 0) (t 1) := by
    rw [hest, Set.mem_Icc]
    dsimp only [t]; norm_num
  have herr_gt : (1 : ℝ) / 2 < |(3 / 4 : ℝ) - estFoldTime t 2 0 1| := by
    rw [hest]; norm_num
  exact ⟨ht_grid, hg_cont, hg_bl, htau1, htau2, hsep_tau, hsep_cond, hs1, hs2, hG_bd,
    hexc_eq, hexc_eq ▸ hclust, hest, hnot_Icc, herr_gt⟩

end Papers.arxiv_2208_10234
