module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_14993.Kernels

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Set-Partition Faà di Bruno Formula, Global Smooth Inverses, and Periodic Standard Kernel

This module develops the combinatorial chain-rule primitives, global one-dimensional smooth
inverses, periodic bump kernels, and 1D-to-`EuclideanSpace ℝ (Fin 1)` smoothness bridges for
nonparametric estimation of ordinary differential equations (`arXiv:2407.14993v1`).

1. **Set partitions and Faà di Bruno's formula**: `finPartitions k` enumerates all partitions of
   `Fin k` into nonempty pairwise-disjoint blocks, and `iteratedDeriv_comp_eq_sum_finPartitions`
   establishes the set-partition iterated chain rule for `C^k` scalar functions `f, g : ℝ → ℝ`.
2. **Global smooth 1D inverse and periodic standard kernel**: `globalSmoothInv` constructs the
   global `C^∞` inverse of any `g : ℝ → ℝ` with uniformly positive derivative, and
   `periodicStdKernel` constructs the `1`-periodic `C^∞` nonnegative bump supported on `ℝ \ ℤ`
   with strictly positive derivative norm and `L^p([0, 1])` derivative integral.
3. **1D-to-Euclidean smoothness bridges**: scalar `iteratedDeriv` characterizations of
   `holderSeminormClass 1` and `holderClassScalar 1`.

## Main declarations

* `finPartitions`, `finPartitions_def`, `mem_finPartitions_iff`, `finPartitions_zero`,
  `iteratedDeriv_comp_eq_sum_finPartitions`: finite set partitions of `Fin k` and Faà di Bruno's
  iterated chain rule.
* `globalSmoothInv`, `globalSmoothInv_def`, `leftInverse_globalSmoothInv`,
  `rightInverse_globalSmoothInv`, `apply_globalSmoothInv`, `globalSmoothInv_apply`,
  `abs_globalSmoothInv_sub_le`, `lipschitz_globalSmoothInv`, `contDiff_globalSmoothInv`,
  `deriv_globalSmoothInv`: global `C^∞` inverse of strictly increasing smooth maps on `ℝ`.
* `periodicStdKernel`, `periodicStdKernel_def`, `periodicStdKernel_apply`,
  `periodic_periodicStdKernel`, `periodicStdKernel_add_intCast`, `periodicStdKernel_nonneg`,
  `periodicStdKernel_pos_iff`, `periodicStdKernel_intCast`, `contDiff_periodicStdKernel`,
  `exists_bound_iteratedDeriv_periodicStdKernel`, `deriv_periodicStdKernel_one_fourth_pos`,
  `iSup_abs_deriv_periodicStdKernel_pos`, `integral_rpow_abs_deriv_periodicStdKernel_pos`,
  `exists_periodicStdKernel_mem_holderSeminormClass`: `1`-periodic smooth nonnegative bump kernel.
* `mem_holderSeminormClass_oneDim_of_iteratedDeriv`,
  `abs_iteratedDeriv_sub_le_of_mem_holderSeminormClass_oneDim`,
  `mem_holderClassScalar_oneDim_of_iteratedDeriv`: one-dimensional Euclidean smoothness bridges.

## Source correspondence

* Periodic diffeomorphism construction (`sec_app_stubble.tex`, lines 29–42) — `globalSmoothInv`,
  `periodicStdKernel`, `periodic_periodicStdKernel`, `contDiff_periodicStdKernel`,
  `integral_rpow_abs_deriv_periodicStdKernel_pos`.
* `\label{lmm:faa:di:bruno}` (`sec_app_stubble.tex`, lines 170–186) — `finPartitions`,
  `iteratedDeriv_comp_eq_sum_finPartitions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open scoped ContDiff NNReal Topology

/-! ### Set partitions of `Fin k` and Faà di Bruno's formula -/

/-- The `Finset` of all set partitions `B` of `Fin k` into nonempty pairwise-disjoint blocks whose
union is `Finset.univ`. -/
def finPartitions (k : ℕ) : Finset (Finset (Finset (Fin k))) :=
  Finset.univ.filter fun B ↦
    (∀ b ∈ B, b.Nonempty) ∧
    (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧
    B.biUnion id = Finset.univ

lemma finPartitions_def (k : ℕ) :
    finPartitions k = Finset.univ.filter fun B ↦
      (∀ b ∈ B, b.Nonempty) ∧
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧
      B.biUnion id = Finset.univ := by rfl

@[simp, grind =] lemma mem_finPartitions_iff {k : ℕ} {B : Finset (Finset (Fin k))} :
    B ∈ finPartitions k ↔
      (∀ b ∈ B, b.Nonempty) ∧
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧
      B.biUnion id = Finset.univ := by
  simp [finPartitions_def]

@[simp] lemma finPartitions_zero :
    finPartitions 0 = ({∅} : Finset (Finset (Finset (Fin 0)))) := by
  ext B
  rw [mem_finPartitions_iff, Finset.mem_singleton]
  constructor
  · intro ⟨hne, _, _⟩
    by_contra hB
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hB
    obtain ⟨i, _⟩ := hne b hb
    exact Fin.elim0 i
  · rintro rfl
    refine ⟨by simp, by simp, ?_⟩
    ext i
    exact Fin.elim0 i

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f f' : ι → ℝ → ℝ}
    {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, f' i x * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a x) x := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod := hfa.mul (ih hfs)
    have hfun : (f a * fun y ↦ ∏ i ∈ s, f i y) = fun y ↦ ∏ i ∈ insert a s, f i y := by
      ext y; simp [Finset.prod_insert ha]
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private def liftBlock {k : ℕ} (b : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  b.map Fin.castSuccEmb

private lemma liftBlock_injective {k : ℕ} : Function.Injective (@liftBlock k) := by
  intro b₁ b₂ h
  ext i
  have hm := Finset.ext_iff.mp h (Fin.castSucc i)
  simpa [liftBlock] using hm

@[simp] private lemma card_liftBlock {k : ℕ} (b : Finset (Fin k)) :
    (liftBlock b).card = b.card := Finset.card_map _

@[simp] private lemma last_notMem_liftBlock {k : ℕ} (b : Finset (Fin k)) :
    Fin.last k ∉ liftBlock b := by
  simp only [liftBlock, Finset.mem_map, Fin.castSuccEmb_apply]
  rintro ⟨i, _, hi⟩
  exact (Fin.castSucc_lt_last i).ne hi

private def addSingletonPart {k : ℕ} (B : Finset (Finset (Fin k))) :
    Finset (Finset (Fin (k + 1))) :=
  insert {Fin.last k} (B.image liftBlock)

private def insertIntoBlock {k : ℕ} (B : Finset (Finset (Fin k))) (b : Finset (Fin k)) :
    Finset (Finset (Fin (k + 1))) :=
  insert (insert (Fin.last k) (liftBlock b)) ((B.erase b).image liftBlock)

private def restrictPart {k : ℕ} (C : Finset (Finset (Fin (k + 1)))) :
    Finset (Finset (Fin k)) :=
  (C.image fun c ↦ Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ c).filter Finset.Nonempty

private lemma restrictPart_mem_finPartitions {k : ℕ} {C : Finset (Finset (Fin (k + 1)))}
    (hC : C ∈ finPartitions (k + 1)) : restrictPart C ∈ finPartitions k := by
  rcases mem_finPartitions_iff.mp hC with ⟨_, hdisj, hcov⟩
  rw [mem_finPartitions_iff]
  refine ⟨fun b hb ↦ (Finset.mem_filter.mp hb).2, ?_, ?_⟩
  · intro b₁ hb₁ b₂ hb₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb₁).1 with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb₂).1 with ⟨c₂, hc₂, rfl⟩
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact Finset.disjoint_left.mp (hdisj c₁ hc₁ c₂ hc₂ hc_ne)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  · ext i
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    have hmem : Fin.castSucc i ∈ C.biUnion id := by rw [hcov]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hmem with ⟨c, hc, hic⟩
    let b : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ Fin.castSucc j ∈ c
    have hib : i ∈ b := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hic⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc, ⟨i, hib⟩⟩, hib⟩

private lemma addSingletonPart_mem_finPartitions {k : ℕ} {B : Finset (Finset (Fin k))}
    (hB : B ∈ finPartitions k) : addSingletonPart B ∈ finPartitions (k + 1) := by
  rcases mem_finPartitions_iff.mp hB with ⟨hne, hdisj, hcov⟩
  rw [mem_finPartitions_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Finset.singleton_nonempty _
    · rcases Finset.mem_image.mp hc' with ⟨b, hb, rfl⟩
      exact (hne b hb).map
  · intro c₁ hc₁ c₂ hc₂ hne_c
    rcases Finset.mem_insert.mp hc₁ with rfl | hc₁'
    · rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
      · exact (hne_c rfl).elim
      · rcases Finset.mem_image.mp hc₂' with ⟨b₂, _, rfl⟩
        exact Finset.disjoint_singleton_left.mpr (last_notMem_liftBlock b₂)
    · rcases Finset.mem_image.mp hc₁' with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
      · exact Finset.disjoint_singleton_right.mpr (last_notMem_liftBlock b₁)
      · rcases Finset.mem_image.mp hc₂' with ⟨b₂, hb₂, rfl⟩
        have hb_ne : b₁ ≠ b₂ := fun h ↦ hne_c (by rw [h])
        exact Finset.disjoint_map Fin.castSuccEmb |>.mpr (hdisj b₁ hb₁ b₂ hb₂ hb_ne)
  · ext x
    simp only [addSingletonPart, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · exact ⟨{Fin.last k}, Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩
    · have hi : i ∈ B.biUnion id := by rw [hcov]; exact Finset.mem_univ i
      rcases Finset.mem_biUnion.mp hi with ⟨b, hb, hib⟩
      refine ⟨liftBlock b, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb), ?_⟩
      exact Finset.mem_map.mpr ⟨i, hib, rfl⟩

private lemma insertIntoBlock_mem_finPartitions {k : ℕ} {B : Finset (Finset (Fin k))}
    (hB : B ∈ finPartitions k) {b : Finset (Fin k)} (hb : b ∈ B) :
    insertIntoBlock B b ∈ finPartitions (k + 1) := by
  rcases mem_finPartitions_iff.mp hB with ⟨hne, hdisj, hcov⟩
  rw [mem_finPartitions_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Finset.insert_nonempty _ _
    · rcases Finset.mem_image.mp hc' with ⟨b', hb', rfl⟩
      exact (hne b' (Finset.mem_of_mem_erase hb')).map
  · intro c₁ hc₁ c₂ hc₂ hne_c
    rcases Finset.mem_insert.mp hc₁ with rfl | hc₁'
    · rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
      · exact (hne_c rfl).elim
      · rcases Finset.mem_image.mp hc₂' with ⟨b₂, hb₂, rfl⟩
        rw [Finset.disjoint_insert_left]
        refine ⟨last_notMem_liftBlock b₂, ?_⟩
        exact Finset.disjoint_map Fin.castSuccEmb |>.mpr
          (hdisj b hb b₂ (Finset.mem_of_mem_erase hb₂) (Finset.ne_of_mem_erase hb₂).symm)
    · rcases Finset.mem_image.mp hc₁' with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
      · rw [Finset.disjoint_insert_right]
        refine ⟨last_notMem_liftBlock b₁, ?_⟩
        exact Finset.disjoint_map Fin.castSuccEmb |>.mpr
          (hdisj b₁ (Finset.mem_of_mem_erase hb₁) b hb (Finset.ne_of_mem_erase hb₁))
      · rcases Finset.mem_image.mp hc₂' with ⟨b₂, hb₂, rfl⟩
        have hb_ne : b₁ ≠ b₂ := fun h ↦ hne_c (by rw [h])
        exact Finset.disjoint_map Fin.castSuccEmb |>.mpr
          (hdisj b₁ (Finset.mem_of_mem_erase hb₁) b₂ (Finset.mem_of_mem_erase hb₂) hb_ne)
  · ext x
    simp only [insertIntoBlock, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · exact ⟨insert (Fin.last k) (liftBlock b), Finset.mem_insert_self _ _,
        Finset.mem_insert_self _ _⟩
    · have hi : i ∈ B.biUnion id := by rw [hcov]; exact Finset.mem_univ i
      rcases Finset.mem_biUnion.mp hi with ⟨b', hb', hib'⟩
      by_cases hbb' : b' = b
      · subst hbb'
        exact ⟨insert (Fin.last k) (liftBlock b'), Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hib', rfl⟩)⟩
      · exact ⟨liftBlock b',
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbb', hb'⟩)),
          Finset.mem_map.mpr ⟨i, hib', rfl⟩⟩

private lemma filter_castSucc_liftBlock {k : ℕ} (b : Finset (Fin k)) :
    (Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ liftBlock b) = b := by
  ext i
  simp [liftBlock]

private lemma filter_castSucc_insert_last_liftBlock {k : ℕ} (b : Finset (Fin k)) :
    (Finset.univ.filter fun i : Fin k ↦
      Fin.castSucc i ∈ insert (Fin.last k) (liftBlock b)) = b := by
  ext i
  simp [liftBlock]

private lemma restrictPart_addSingletonPart {k : ℕ} {B : Finset (Finset (Fin k))}
    (hB : B ∈ finPartitions k) : restrictPart (addSingletonPart B) = B := by
  rcases mem_finPartitions_iff.mp hB with ⟨hne, _, _⟩
  ext b
  simp only [restrictPart, addSingletonPart, Finset.mem_filter, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨⟨c, rfl | ⟨b', hb', rfl⟩, rfl⟩, hb_ne⟩
    · exfalso
      obtain ⟨i, hi⟩ := hb_ne
      simp at hi
    · rwa [filter_castSucc_liftBlock]
  · intro hb
    refine ⟨⟨liftBlock b, Or.inr ⟨b, hb, rfl⟩, filter_castSucc_liftBlock b⟩, hne b hb⟩

private lemma restrictPart_insertIntoBlock {k : ℕ} {B : Finset (Finset (Fin k))}
    (hB : B ∈ finPartitions k) {b : Finset (Fin k)} (hb : b ∈ B) :
    restrictPart (insertIntoBlock B b) = B := by
  rcases mem_finPartitions_iff.mp hB with ⟨hne, _, _⟩
  ext d
  simp only [restrictPart, insertIntoBlock, Finset.mem_filter, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨⟨c, rfl | ⟨b', hb', rfl⟩, rfl⟩, _⟩
    · rwa [filter_castSucc_insert_last_liftBlock]
    · rw [filter_castSucc_liftBlock]
      exact Finset.mem_of_mem_erase hb'
  · intro hd
    by_cases hdb : d = b
    · subst hdb
      exact ⟨⟨insert (Fin.last k) (liftBlock d), Or.inl rfl,
        filter_castSucc_insert_last_liftBlock d⟩, hne d hd⟩
    · exact ⟨⟨liftBlock d, Or.inr ⟨d, Finset.mem_erase.mpr ⟨hdb, hd⟩, rfl⟩,
        filter_castSucc_liftBlock d⟩, hne d hd⟩

private lemma filter_castSucc_nonempty_of_notMem_last {k : ℕ} {c : Finset (Fin (k + 1))}
    (hc : c.Nonempty) (hlast : Fin.last k ∉ c) :
    (Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ c).Nonempty := by
  obtain ⟨x, hx⟩ := hc
  refine Fin.lastCases (fun h ↦ (hlast h).elim) (fun i hi ↦ ?_) x hx
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma sum_finPartitions_succ {α : Type*} [AddCommMonoid α] (k : ℕ)
    (F : Finset (Finset (Fin (k + 1))) → α) :
    ∑ C ∈ finPartitions (k + 1), F C =
      (∑ B ∈ finPartitions k, F (addSingletonPart B)) +
      ∑ B ∈ finPartitions k, ∑ b ∈ B, F (insertIntoBlock B b) := by
  classical
  let S₁ := (finPartitions k).image addSingletonPart
  let S₂ := ((finPartitions k).sigma fun B ↦ B).image fun p ↦ insertIntoBlock p.1 p.2
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    rcases Finset.mem_image.mp hC₁ with ⟨B₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨⟨B₂, b₂⟩, hsig, hEq⟩
    have hb₂_mem : b₂ ∈ B₂ := (Finset.mem_sigma.mp hsig).2
    have hB₂_mem : B₂ ∈ finPartitions k := (Finset.mem_sigma.mp hsig).1
    have hb₂_ne : b₂.Nonempty := (mem_finPartitions_iff.mp hB₂_mem).1 b₂ hb₂_mem
    have hsing : {Fin.last k} ∈ insertIntoBlock B₂ b₂ := by
      rw [hEq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hsing with h_eq | h_im
    · obtain ⟨i, hi⟩ := hb₂_ne
      have hcast : Fin.castSucc i ∈ ({Fin.last k} : Finset (Fin (k + 1))) := by
        rw [h_eq]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      exact (Fin.castSucc_lt_last i).ne (Finset.mem_singleton.mp hcast)
    · rcases Finset.mem_image.mp h_im with ⟨b', _, hb'_eq⟩
      exact last_notMem_liftBlock b' (hb'_eq ▸ Finset.mem_singleton_self _)
  have hunion : finPartitions (k + 1) = S₁ ∪ S₂ := by
    ext C
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_sigma]
    constructor
    · intro hC
      rcases mem_finPartitions_iff.mp hC with ⟨hneC, hdisjC, hcovC⟩
      have hlast_mem : Fin.last k ∈ C.biUnion id := by rw [hcovC]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hlast_mem with ⟨c₀, hc₀, hlast_c₀⟩
      have hlast_c₀' : Fin.last k ∈ c₀ := hlast_c₀
      have hnot_last : ∀ c ∈ C, c ≠ c₀ → Fin.last k ∉ c := fun c hc hne hl ↦
        Finset.disjoint_left.mp (hdisjC c hc c₀ hc₀ hne) hl hlast_c₀'
      have hc_lift : ∀ c ∈ C, c ≠ c₀ →
          liftBlock (Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ c) = c := by
        intro c hc hne
        ext x
        refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · simp [last_notMem_liftBlock, hnot_last c hc hne]
        · simp [liftBlock]
      let B := restrictPart C
      have hB : B ∈ finPartitions k := restrictPart_mem_finPartitions hC
      let b₀ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ c₀
      have hc₀_eq : insert (Fin.last k) (liftBlock b₀) = c₀ := by
        ext x
        refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · simp [hlast_c₀']
        · simp [b₀, liftBlock]
      by_cases hb₀_emp : b₀ = ∅
      · left
        refine ⟨B, hB, ?_⟩
        have hc₀_sing : c₀ = {Fin.last k} := by
          rw [← hc₀_eq, hb₀_emp]; simp [liftBlock]
        ext c
        simp only [addSingletonPart, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨b, hbB, rfl⟩)
          · exact hc₀_sing ▸ hc₀
          · rcases Finset.mem_image.mp (Finset.mem_filter.mp hbB).1 with ⟨c', hc', rfl⟩
            have hc'_ne : c' ≠ c₀ := by
              intro h_eq
              subst h_eq
              exact (Finset.mem_filter.mp hbB).2.ne_empty hb₀_emp
            rwa [hc_lift c' hc' hc'_ne]
        · intro hc
          by_cases hcc₀ : c = c₀
          · exact Or.inl (hcc₀.trans hc₀_sing)
          · right
            let b' : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ c
            have hb'_ne : b'.Nonempty :=
              filter_castSucc_nonempty_of_notMem_last (hneC c hc) (hnot_last c hc hcc₀)
            exact ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc, hb'_ne⟩,
              hc_lift c hc hcc₀⟩
      · right
        have hb₀_ne : b₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hb₀_emp
        have hb₀B : b₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc₀, hb₀_ne⟩
        refine ⟨⟨B, b₀⟩, ⟨hB, hb₀B⟩, ?_⟩
        ext c
        simp only [insertIntoBlock, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨b, ⟨hbb₀, hbB⟩, rfl⟩)
          · rwa [hc₀_eq]
          · rcases Finset.mem_image.mp (Finset.mem_filter.mp hbB).1 with ⟨c', hc', rfl⟩
            have hc'_ne : c' ≠ c₀ := fun h_eq ↦ hbb₀ (by subst h_eq; rfl)
            rwa [hc_lift c' hc' hc'_ne]
        · intro hc
          by_cases hcc₀ : c = c₀
          · exact Or.inl (hcc₀.trans hc₀_eq.symm)
          · right
            let b' : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ c
            have hb'_ne : b'.Nonempty :=
              filter_castSucc_nonempty_of_notMem_last (hneC c hc) (hnot_last c hc hcc₀)
            have hb'B : b' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc, hb'_ne⟩
            have hb'_ne_b₀ : b' ≠ b₀ := by
              intro h_eq
              obtain ⟨i, hi⟩ := hb'_ne
              have hic : Fin.castSucc i ∈ c := (Finset.mem_filter.mp hi).2
              have hi₀ : i ∈ b₀ := h_eq ▸ hi
              have hic₀ : Fin.castSucc i ∈ c₀ := (Finset.mem_filter.mp hi₀).2
              exact Finset.disjoint_left.mp (hdisjC c hc c₀ hc₀ hcc₀) hic hic₀
            exact ⟨b', ⟨hb'_ne_b₀, hb'B⟩, hc_lift c hc hcc₀⟩
    · rintro (⟨B, hB, rfl⟩ | ⟨⟨B, b⟩, ⟨hB, hb⟩, rfl⟩)
      · exact addSingletonPart_mem_finPartitions hB
      · exact insertIntoBlock_mem_finPartitions hB hb
  have hinj₁ : Set.InjOn addSingletonPart (finPartitions k : Set (Finset (Finset (Fin k)))) :=
    fun B₁ hB₁ B₂ hB₂ hEq ↦ by
      have h := congrArg restrictPart hEq
      rwa [restrictPart_addSingletonPart (Finset.mem_coe.mp hB₁),
        restrictPart_addSingletonPart (Finset.mem_coe.mp hB₂)] at h
  have hinj₂ : Set.InjOn (fun p : Σ _ : Finset (Finset (Fin k)), Finset (Fin k) ↦
      insertIntoBlock p.1 p.2) (((finPartitions k).sigma fun B ↦ B : Finset _) : Set _) := by
    rintro ⟨B₁, b₁⟩ h₁ ⟨B₂, b₂⟩ h₂ hEq
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₁) with ⟨hB₁, hb₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₂) with ⟨hB₂, hb₂⟩
    have hB_eq : B₁ = B₂ := by
      have h := congrArg restrictPart hEq
      rwa [restrictPart_insertIntoBlock hB₁ hb₁, restrictPart_insertIntoBlock hB₂ hb₂] at h
    subst hB_eq
    have hEq' : insertIntoBlock B₁ b₁ = insertIntoBlock B₁ b₂ := hEq
    have hmem : insert (Fin.last k) (liftBlock b₁) ∈ insertIntoBlock B₁ b₂ := by
      rw [← hEq']; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h_ins | h_im
    · have hf := congrArg (fun c ↦ Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ c) h_ins
      rw [filter_castSucc_insert_last_liftBlock, filter_castSucc_insert_last_liftBlock] at hf
      exact Sigma.ext rfl (heq_of_eq hf)
    · rcases Finset.mem_image.mp h_im with ⟨b', _, hb'_eq⟩
      exact (last_notMem_liftBlock b' (hb'_eq ▸ Finset.mem_insert_self _ _)).elim
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj₁, Finset.sum_image hinj₂,
    Finset.sum_sigma]

private lemma card_addSingletonPart {k : ℕ} (B : Finset (Finset (Fin k))) :
    (addSingletonPart B).card = B.card + 1 := by
  have hnot : {Fin.last k} ∉ B.image liftBlock := by
    simp only [Finset.mem_image]
    rintro ⟨b, _, hb_eq⟩
    exact last_notMem_liftBlock b (hb_eq ▸ Finset.mem_singleton_self _)
  rw [addSingletonPart, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ liftBlock_injective]

private lemma card_insertIntoBlock {k : ℕ} {B : Finset (Finset (Fin k))} {b : Finset (Fin k)}
    (hb : b ∈ B) : (insertIntoBlock B b).card = B.card := by
  have hnot : insert (Fin.last k) (liftBlock b) ∉ (B.erase b).image liftBlock := by
    simp only [Finset.mem_image]
    rintro ⟨b', _, hb'_eq⟩
    exact last_notMem_liftBlock b' (hb'_eq ▸ Finset.mem_insert_self _ _)
  rw [insertIntoBlock, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ liftBlock_injective, Finset.card_erase_of_mem hb]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hb⟩)

private lemma prod_addSingletonPart {α : Type*} [CommMonoid α] {k : ℕ}
    (B : Finset (Finset (Fin k))) (h : ℕ → α) :
    (∏ c ∈ addSingletonPart B, h c.card) = h 1 * ∏ b ∈ B, h b.card := by
  have hnot : {Fin.last k} ∉ B.image liftBlock := by
    simp only [Finset.mem_image]
    rintro ⟨b, _, hb_eq⟩
    exact last_notMem_liftBlock b (hb_eq ▸ Finset.mem_singleton_self _)
  rw [addSingletonPart, Finset.prod_insert hnot, Finset.card_singleton,
    Finset.prod_image (fun _ _ _ _ heq ↦ liftBlock_injective heq)]
  simp [card_liftBlock]

private lemma prod_insertIntoBlock {α : Type*} [CommMonoid α] {k : ℕ}
    {B : Finset (Finset (Fin k))} {b : Finset (Fin k)} (h : ℕ → α) :
    (∏ c ∈ insertIntoBlock B b, h c.card) =
      h (b.card + 1) * ∏ b' ∈ B.erase b, h b'.card := by
  have hnot : insert (Fin.last k) (liftBlock b) ∉ (B.erase b).image liftBlock := by
    simp only [Finset.mem_image]
    rintro ⟨b', _, hb'_eq⟩
    exact last_notMem_liftBlock b' (hb'_eq ▸ Finset.mem_insert_self _ _)
  rw [insertIntoBlock, Finset.prod_insert hnot,
    Finset.card_insert_of_notMem (last_notMem_liftBlock b), card_liftBlock,
    Finset.prod_image (fun _ _ _ _ heq ↦ liftBlock_injective heq)]
  simp [card_liftBlock]

private lemma card_le_of_mem_finPartitions {k : ℕ} {B : Finset (Finset (Fin k))}
    (hB : B ∈ finPartitions k) : B.card ≤ k := by
  rcases mem_finPartitions_iff.mp hB with ⟨hne, hdisj, hcov⟩
  have hsum : ∑ b ∈ B, b.card = k := by
    have hc := congrArg Finset.card hcov
    have hdisj' : (B : Set (Finset (Fin k))).PairwiseDisjoint id :=
      fun b₁ hb₁ b₂ hb₂ hne_b ↦ hdisj b₁ hb₁ b₂ hb₂ hne_b
    rw [Finset.card_biUnion hdisj', Finset.card_univ, Fintype.card_fin] at hc
    simpa only [id_eq] using hc
  calc B.card = ∑ _b ∈ B, 1 := by simp
    _ ≤ ∑ b ∈ B, b.card := Finset.sum_le_sum fun b hb ↦ Finset.one_le_card.mpr (hne b hb)
    _ = k := hsum

private lemma block_card_le_of_mem_finPartitions {k : ℕ} {B : Finset (Finset (Fin k))}
    (_ : B ∈ finPartitions k) {b : Finset (Fin k)} (_ : b ∈ B) : b.card ≤ k := by
  simpa using Finset.card_le_univ b

/-- **Faà di Bruno's formula**: for `k`-times continuously
differentiable scalar functions `f, g : ℝ → ℝ` and every `x ∈ ℝ`, the `k`-th iterated derivative
of `f ∘ g` equals the sum over all set partitions `B ∈ finPartitions k` of
`iteratedDeriv B.card f (g x) * ∏ b ∈ B, iteratedDeriv b.card g x`. -/
theorem iteratedDeriv_comp_eq_sum_finPartitions {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (x : ℝ) :
    iteratedDeriv k (f ∘ g) x =
      ∑ B ∈ finPartitions k, iteratedDeriv B.card f (g x) * ∏ b ∈ B, iteratedDeriv b.card g x := by
  induction k generalizing x with
  | zero =>
    simp [finPartitions_zero]
  | succ k ih =>
    have hf_k : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hg_k : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hfun : iteratedDeriv k (f ∘ g) = fun y ↦
        ∑ B ∈ finPartitions k,
          iteratedDeriv B.card f (g y) * ∏ b ∈ B, iteratedDeriv b.card g y :=
      funext (ih hf_k hg_k)
    rw [iteratedDeriv_succ, hfun]
    have hg_diff : DifferentiableAt ℝ g x :=
      (hg.differentiable (by simp)).differentiableAt
    have hterm_deriv : ∀ B ∈ finPartitions k,
        HasDerivAt
          (fun y ↦ iteratedDeriv B.card f (g y) * ∏ b ∈ B, iteratedDeriv b.card g y)
          ((iteratedDeriv (B.card + 1) f (g x) * deriv g x) *
              (∏ b ∈ B, iteratedDeriv b.card g x) +
            iteratedDeriv B.card f (g x) *
              ∑ b ∈ B, iteratedDeriv (b.card + 1) g x *
                ∏ b' ∈ B.erase b, iteratedDeriv b'.card g x) x := by
      intro B hB
      have hB_le : B.card < k + 1 := Nat.lt_succ_of_le (card_le_of_mem_finPartitions hB)
      have hf_diff : DifferentiableAt ℝ (iteratedDeriv B.card f) (g x) :=
        (hf.differentiable_iteratedDeriv B.card (by exact_mod_cast hB_le)).differentiableAt
      have h1 : HasDerivAt (fun y ↦ iteratedDeriv B.card f (g y))
          (iteratedDeriv (B.card + 1) f (g x) * deriv g x) x := by
        have hd := hf_diff.hasDerivAt.comp x hg_diff.hasDerivAt
        rwa [← iteratedDeriv_succ] at hd
      have h2 : HasDerivAt (fun y ↦ ∏ b ∈ B, iteratedDeriv b.card g y)
          (∑ b ∈ B, iteratedDeriv (b.card + 1) g x *
            ∏ b' ∈ B.erase b, iteratedDeriv b'.card g x) x := by
        refine hasDerivAt_finset_prod B fun b hb ↦ ?_
        have hb_le : b.card < k + 1 := Nat.lt_succ_of_le (block_card_le_of_mem_finPartitions hB hb)
        have hgd : DifferentiableAt ℝ (iteratedDeriv b.card g) x :=
          (hg.differentiable_iteratedDeriv b.card (by exact_mod_cast hb_le)).differentiableAt
        have hd := hgd.hasDerivAt
        rwa [← iteratedDeriv_succ] at hd
      exact h1.mul h2
    have hsum_deriv : HasDerivAt
        (fun y ↦ ∑ B ∈ finPartitions k,
          iteratedDeriv B.card f (g y) * ∏ b ∈ B, iteratedDeriv b.card g y)
        (∑ B ∈ finPartitions k,
          ((iteratedDeriv (B.card + 1) f (g x) * deriv g x) *
              (∏ b ∈ B, iteratedDeriv b.card g x) +
            iteratedDeriv B.card f (g x) *
              ∑ b ∈ B, iteratedDeriv (b.card + 1) g x *
                ∏ b' ∈ B.erase b, iteratedDeriv b'.card g x)) x :=
      HasDerivAt.fun_sum hterm_deriv
    rw [hsum_deriv.deriv, Finset.sum_add_distrib, sum_finPartitions_succ]
    congr 1
    · refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [card_addSingletonPart, prod_addSingletonPart B (fun m ↦ iteratedDeriv m g x),
        iteratedDeriv_one]
      ring
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [card_insertIntoBlock hb, prod_insertIntoBlock (fun m ↦ iteratedDeriv m g x)]

/-! ### Global 1D smooth inverse and periodic standard kernel -/

/-- Global inverse on `ℝ` of a scalar map `g : ℝ → ℝ` when `g` is surjective (and `0` otherwise). -/
def globalSmoothInv (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  @dite ℝ (∃ x : ℝ, g x = y) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma globalSmoothInv_def (g : ℝ → ℝ) (y : ℝ) :
    globalSmoothInv g y =
      @dite ℝ (∃ x : ℝ, g x = y) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

private lemma monotone_sub_linear_of_deriv_ge {g : ℝ → ℝ} {c₁ : ℝ}
    (hg : Differentiable ℝ g) (hderiv : ∀ x, c₁ ≤ deriv g x) :
    Monotone fun t ↦ g t - c₁ * t := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun t ↦ deriv g t - c₁)
    (fun t ↦ (hg t).hasDerivAt.sub ((hasDerivAt_id t).const_mul c₁ |>.congr_deriv (mul_one c₁))) ?_
  intro t
  exact sub_nonneg.mpr (hderiv t)

private lemma strictMono_and_surjective_of_deriv_ge {g : ℝ → ℝ} {c₁ : ℝ}
    (hg : Differentiable ℝ g) (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) :
    StrictMono g ∧ Function.Surjective g := by
  have hmono : StrictMono g := strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le hc₁ (hderiv x)
  have hm := monotone_sub_linear_of_deriv_ge hg hderiv
  refine ⟨hmono, fun y ↦ ?_⟩
  let R : ℝ := max (|y - g 0| / c₁) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcR : |y - g 0| ≤ c₁ * R := by
    have h1 : |y - g 0| / c₁ ≤ R := le_max_left _ _
    rwa [div_le_iff₀ hc₁, mul_comm] at h1
  have ha : g (-R) ≤ y := by
    have hu := hm (by linarith : -R ≤ (0 : ℝ))
    have habs := neg_abs_le (y - g 0)
    linarith
  have hb : y ≤ g R := by
    have hl := hm hR_pos.le
    have habs := le_abs_self (y - g 0)
    linarith
  obtain ⟨x, _, hgx⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    hg.continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hgx⟩

/-- If `g : ℝ → ℝ` is differentiable with `0 < c₁ ≤ deriv g x` everywhere, then `globalSmoothInv g`
is a global right inverse of `g`. -/
theorem rightInverse_globalSmoothInv {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) :
    Function.RightInverse (globalSmoothInv g) g := by
  have hsurj := (strictMono_and_surjective_of_deriv_ge hg hc₁ hderiv).2
  intro y
  classical
  have hex : ∃ x : ℝ, g x = y := hsurj y
  have hd : globalSmoothInv g y = Classical.choose hex := by
    rw [globalSmoothInv_def]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hd]
  exact Classical.choose_spec hex

/-- If `g : ℝ → ℝ` is differentiable with `0 < c₁ ≤ deriv g x` everywhere, then `globalSmoothInv g`
is a global left inverse of `g`. -/
theorem leftInverse_globalSmoothInv {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) :
    Function.LeftInverse (globalSmoothInv g) g := by
  have hms := strictMono_and_surjective_of_deriv_ge hg hc₁ hderiv
  intro x
  exact hms.1.injective (rightInverse_globalSmoothInv hg hc₁ hderiv (g x))

lemma apply_globalSmoothInv {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) (y : ℝ) :
    g (globalSmoothInv g y) = y :=
  rightInverse_globalSmoothInv hg hc₁ hderiv y

lemma globalSmoothInv_apply {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) (x : ℝ) :
    globalSmoothInv g (g x) = x :=
  leftInverse_globalSmoothInv hg hc₁ hderiv x

/-- `globalSmoothInv g` is `(1 / c₁)`-Lipschitz whenever `0 < c₁ ≤ deriv g x` everywhere. -/
theorem abs_globalSmoothInv_sub_le {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) (y₁ y₂ : ℝ) :
    |globalSmoothInv g y₁ - globalSmoothInv g y₂| ≤ (1 / c₁) * |y₁ - y₂| := by
  let x₁ := globalSmoothInv g y₁
  let x₂ := globalSmoothInv g y₂
  have hy₁ : g x₁ = y₁ := rightInverse_globalSmoothInv hg hc₁ hderiv y₁
  have hy₂ : g x₂ = y₂ := rightInverse_globalSmoothInv hg hc₁ hderiv y₂
  have hm := monotone_sub_linear_of_deriv_ge hg hderiv
  have hstep : ∀ u v : ℝ, u ≤ v → c₁ * (v - u) ≤ g v - g u := fun u v huv ↦ by
    linarith [hm huv]
  have hmul : c₁ * |x₁ - x₂| ≤ |y₁ - y₂| := by
    rcases le_total x₁ x₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← hy₁, ← hy₂]
      exact (hstep x₁ x₂ hle).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), ← hy₁, ← hy₂]
      exact (hstep x₂ x₁ hle).trans (le_abs_self _)
  rw [one_div, ← le_div_iff₀' hc₁] at *
  rwa [div_eq_inv_mul] at hmul

/-- Bundled `LipschitzWith` version of `abs_globalSmoothInv_sub_le`. -/
theorem lipschitz_globalSmoothInv {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) :
    LipschitzWith ⟨1 / c₁, by positivity⟩ (globalSmoothInv g) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_globalSmoothInv_sub_le hg hc₁ hderiv y₁ y₂

/-- If `g : ℝ → ℝ` is `C^∞` with `0 < c₁ ≤ deriv g x` everywhere, then `globalSmoothInv g` is
`C^∞` on all of `ℝ`. -/
theorem contDiff_globalSmoothInv {g : ℝ → ℝ} {c₁ : ℝ} (hg : ContDiff ℝ ∞ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) :
    ContDiff ℝ ∞ (globalSmoothInv g) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := globalSmoothInv g y
  have hgx : g x = y := rightInverse_globalSmoothInv hg_diff hc₁ hderiv y
  have hpos : deriv g x ≠ 0 := (lt_of_lt_of_le hc₁ (hderiv x)).ne'
  have hfderiv : HasFDerivAt g
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv g x) hpos) : ℝ →L[ℝ] ℝ) x :=
    (hg_diff x).hasDerivAt.hasFDerivAt_equiv hpos
  have hloc := (hg.contDiffAt (x := x)).to_localInverse hfderiv (by simp)
  have hev_right : ∀ᶠ z in 𝓝 (g x),
      g ((hg.contDiffAt (x := x)).localInverse hfderiv (by simp) z) = z :=
    ((hg.contDiffAt (x := x)).hasStrictFDerivAt hfderiv (by simp)).eventually_right_inverse
  have hev_eq :
      (hg.contDiffAt (x := x)).localInverse hfderiv (by simp) =ᶠ[𝓝 y] globalSmoothInv g := by
    rw [← hgx]
    filter_upwards [hev_right] with z hz
    have h1 := leftInverse_globalSmoothInv hg_diff hc₁ hderiv
      ((hg.contDiffAt (x := x)).localInverse hfderiv (by simp) z)
    rw [hz] at h1
    exact h1.symm
  rw [hgx] at hloc
  exact hloc.congr_of_eventuallyEq hev_eq.symm

/-- Exact derivative formula `(g⁻¹)'(y) = (g'(g⁻¹(y)))⁻¹` for `globalSmoothInv g`. -/
theorem deriv_globalSmoothInv {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hc₁ : 0 < c₁) (hderiv : ∀ x, c₁ ≤ deriv g x) (y : ℝ) :
    deriv (globalSmoothInv g) y = (deriv g (globalSmoothInv g y))⁻¹ := by
  have hcont : ContinuousAt (globalSmoothInv g) y :=
    (lipschitz_globalSmoothInv hg hc₁ hderiv).continuous.continuousAt
  have hf : HasDerivAt g (deriv g (globalSmoothInv g y)) (globalSmoothInv g y) :=
    (hg (globalSmoothInv g y)).hasDerivAt
  have hne : deriv g (globalSmoothInv g y) ≠ 0 :=
    (lt_of_lt_of_le hc₁ (hderiv (globalSmoothInv g y))).ne'
  have hev : ∀ᶠ z in 𝓝 y, g (globalSmoothInv g z) = z :=
    Filter.Eventually.of_forall (rightInverse_globalSmoothInv hg hc₁ hderiv)
  exact (HasDerivAt.of_local_left_inverse hcont hf hne hev).deriv

/-- `1`-periodic smooth nonnegative bump kernel `K_per(x) = stdKernel(2 * Int.fract x - 1)` from
the periodic diffeomorphism construction (`sec_app_stubble.tex`, lines 29–30). -/
def periodicStdKernel (x : ℝ) : ℝ := stdKernel (2 * Int.fract x - 1)

lemma periodicStdKernel_def (x : ℝ) :
    periodicStdKernel x = stdKernel (2 * Int.fract x - 1) := by rfl

lemma periodicStdKernel_apply (x : ℝ) :
    periodicStdKernel x = stdKernel (2 * Int.fract x - 1) := by rfl

/-- `periodicStdKernel` is `1`-periodic on `ℝ`. -/
theorem periodic_periodicStdKernel : Function.Periodic periodicStdKernel 1 := fun x ↦ by
  simp [periodicStdKernel_def, Int.fract_add_one]

/-- Integer shifts leave `periodicStdKernel` invariant: `K_per(x + i) = K_per(x)` for `i : ℤ`. -/
@[simp] theorem periodicStdKernel_add_intCast (x : ℝ) (i : ℤ) :
    periodicStdKernel (x + (i : ℝ)) = periodicStdKernel x := by
  simp [periodicStdKernel_def]

/-- `periodicStdKernel` is nonnegative everywhere on `ℝ`. -/
theorem periodicStdKernel_nonneg (x : ℝ) : 0 ≤ periodicStdKernel x := by
  rw [periodicStdKernel_def, stdKernel_eq_ite]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- `periodicStdKernel x` is strictly positive if and only if `Int.fract x ≠ 0`. -/
@[simp, grind =] theorem periodicStdKernel_pos_iff {x : ℝ} :
    0 < periodicStdKernel x ↔ Int.fract x ≠ 0 := by
  have hnn : 0 ≤ periodicStdKernel x := periodicStdKernel_nonneg x
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, periodicStdKernel_def,
    ← Function.mem_support (f := stdKernel), support_stdKernel, Set.mem_Ioo]
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  constructor
  · intro ⟨h1, _⟩ hzero
    linarith
  · intro hne
    have hpos : 0 < Int.fract x := lt_of_le_of_ne hf0 hne.symm
    exact ⟨by linarith, by linarith⟩

@[simp] lemma periodicStdKernel_intCast (m : ℤ) : periodicStdKernel (m : ℝ) = 0 := by
  rw [periodicStdKernel_def, Int.fract_intCast, mul_zero, zero_sub, stdKernel_eq_ite]
  simp

private lemma stdKernel_eq_zero_of_notMem_Ioo {w : ℝ} (hw : w ∉ Set.Ioo (-1 : ℝ) 1) :
    stdKernel w = 0 := by
  rwa [← Function.notMem_support, support_stdKernel]

/-- `periodicStdKernel` is `C^∞` on all of `ℝ` (vanishing to infinite order at integers). -/
theorem contDiff_periodicStdKernel : ContDiff ℝ ∞ periodicStdKernel := by
  let K₀ : ℝ → ℝ := fun u ↦ stdKernel (2 * u - 1)
  have hK₀ : ContDiff ℝ ∞ K₀ :=
    contDiff_stdKernel.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hK₀_zero : ∀ {u : ℝ}, u ≤ 0 ∨ 1 ≤ u → K₀ u = 0 := fun {u} hu ↦ by
    apply stdKernel_eq_zero_of_notMem_Ioo
    rw [Set.mem_Ioo, not_and_or]
    rcases hu with hle | hge
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hfx : Int.fract x = 0
  · let m : ℤ := ⌊x⌋
    have hxm : x = (m : ℝ) := by
      have := Int.floor_add_fract x
      linarith
    have hev : periodicStdKernel =ᶠ[𝓝 x] fun y ↦ K₀ (y - (m : ℝ)) + K₀ (y - (m : ℝ) + 1) := by
      have hmem : x ∈ Set.Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by
        rw [hxm]; constructor <;> linarith
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
      rcases lt_or_ge y (m : ℝ) with hlt | hge
      · have hfl : ⌊y⌋ = m - 1 := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith [hy.1], by linarith⟩
        have hfr : Int.fract y = y - (m : ℝ) + 1 := by
          rw [Int.fract, hfl]; push_cast; ring
        have hz : K₀ (y - (m : ℝ)) = 0 := hK₀_zero (Or.inl (by linarith))
        change K₀ (Int.fract y) = K₀ (y - (m : ℝ)) + K₀ (y - (m : ℝ) + 1)
        rw [hfr, hz, zero_add]
      · have hfl : ⌊y⌋ = m := by
          rw [Int.floor_eq_iff]; exact ⟨hge, by linarith [hy.2]⟩
        have hfr : Int.fract y = y - (m : ℝ) := by rw [Int.fract, hfl]
        have hz : K₀ (y - (m : ℝ) + 1) = 0 := hK₀_zero (Or.inr (by linarith))
        change K₀ (Int.fract y) = K₀ (y - (m : ℝ)) + K₀ (y - (m : ℝ) + 1)
        rw [hfr, hz, add_zero]
    have hcd : ContDiff ℝ ∞ fun y ↦ K₀ (y - (m : ℝ)) + K₀ (y - (m : ℝ) + 1) :=
      (hK₀.comp (contDiff_id.sub contDiff_const)).add
        (hK₀.comp ((contDiff_id.sub contDiff_const).add contDiff_const))
    exact hcd.contDiffAt.congr_of_eventuallyEq hev
  · let m : ℤ := ⌊x⌋
    have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfx)
    have hlt1 : Int.fract x < 1 := Int.fract_lt_one x
    have hx_mem : x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) := by
      have hsum := Int.floor_add_fract x
      exact ⟨by linarith, by linarith⟩
    have hev : periodicStdKernel =ᶠ[𝓝 x] fun y ↦ K₀ (y - (m : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
      have hfl : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
      change K₀ (Int.fract y) = K₀ (y - (m : ℝ))
      rw [Int.fract, hfl]
    exact (hK₀.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev

/-- All iterated derivatives of `periodicStdKernel` are bounded across `ℝ`. -/
theorem exists_bound_iteratedDeriv_periodicStdKernel (m : ℕ) :
    ∃ C > 0, ∀ k ≤ m, ∀ x : ℝ, |iteratedDeriv k periodicStdKernel x| ≤ C := by
  have hper : ∀ k : ℕ, Function.Periodic (iteratedDeriv k periodicStdKernel) 1 := fun k ↦ by
    induction k with
    | zero => simpa using periodic_periodicStdKernel
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hshift : deriv (fun z ↦ iteratedDeriv k periodicStdKernel (z + 1)) x =
          deriv (iteratedDeriv k periodicStdKernel) (x + 1) :=
        deriv_comp_add_const (iteratedDeriv k periodicStdKernel) 1 x
      have hfun : (fun z ↦ iteratedDeriv k periodicStdKernel (z + 1)) =
          iteratedDeriv k periodicStdKernel := funext ih
      rw [hfun] at hshift
      exact hshift.symm
  have hbdd_k : ∀ k : ℕ, ∃ Ck : ℝ, ∀ x : ℝ, |iteratedDeriv k periodicStdKernel x| ≤ Ck := fun k ↦ by
    have hcont : Continuous fun x ↦ |iteratedDeriv k periodicStdKernel x| :=
      (contDiff_periodicStdKernel.continuous_iteratedDeriv k (by simp)).abs
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hcont.continuousOn
    refine ⟨|iteratedDeriv k periodicStdKernel x₀|, fun x ↦ ?_⟩
    have hfx : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have heq : iteratedDeriv k periodicStdKernel x =
        iteratedDeriv k periodicStdKernel (Int.fract x) := by
      conv_lhs => rw [← Int.floor_add_fract x, add_comm]
      simpa using (hper k).int_mul ⌊x⌋ (Int.fract x)
    rw [heq]
    exact hx₀ hfx
  choose Ck hCk using hbdd_k
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  let C : ℝ := ((Finset.range (m + 1)).sup' hne Ck) + 1
  have hC0 : 0 ≤ Ck 0 := (abs_nonneg _).trans (hCk 0 0)
  have hC_pos : 0 < C := by
    have hle : Ck 0 ≤ (Finset.range (m + 1)).sup' hne Ck :=
      Finset.le_sup' Ck (Finset.mem_range.mpr (Nat.succ_pos m))
    linarith
  refine ⟨C, hC_pos, fun k hk x ↦ (hCk k x).trans ?_⟩
  have hle : Ck k ≤ (Finset.range (m + 1)).sup' hne Ck :=
    Finset.le_sup' Ck (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  linarith

/-- `deriv periodicStdKernel (1 / 4)` is strictly positive. -/
theorem deriv_periodicStdKernel_one_fourth_pos :
    0 < deriv periodicStdKernel (1 / 4) := by
  have hev : periodicStdKernel =ᶠ[𝓝 (1 / 4 : ℝ)] fun y ↦ Real.exp (-(1 - (2 * y - 1) ^ 2)⁻¹) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)]
      with y hy
    have hfl : ⌊y⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hy.1.le, by simpa using hy.2⟩
    have hfr : Int.fract y = y := by simp [Int.fract, hfl]
    have hw : 2 * y - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [periodicStdKernel_def, hfr, stdKernel_eq_ite]
    simp [hw]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 (1 / 4) := by
    simpa using ((hasDerivAt_id (1 / 4 : ℝ)).const_mul 2).sub_const 1
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 - (2 * y - 1) ^ 2) 2 (1 / 4) := by
    convert (hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).sub (hlin.pow 2) using 1
    norm_num
  have hinv : HasDerivAt (fun y : ℝ ↦ -(1 - (2 * y - 1) ^ 2)⁻¹)
      (2 / (1 - (2 * (1 / 4 : ℝ) - 1) ^ 2) ^ 2) (1 / 4) := by
    convert (hpoly.inv (by norm_num)).neg using 1
    norm_num
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(1 - (2 * y - 1) ^ 2)⁻¹))
      (Real.exp (-(1 - (2 * (1 / 4 : ℝ) - 1) ^ 2)⁻¹) *
        (2 / (1 - (2 * (1 / 4 : ℝ) - 1) ^ 2) ^ 2)) (1 / 4) := hinv.exp
  rw [hev.deriv_eq, hexp.deriv]
  positivity

/-- The supremum `⨆ x, |deriv periodicStdKernel x|` is strictly positive
(with `BddAbove` established). -/
theorem iSup_abs_deriv_periodicStdKernel_pos :
    0 < ⨆ x : ℝ, |deriv periodicStdKernel x| := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_periodicStdKernel 1
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |deriv periodicStdKernel x|) :=
    ⟨C, Set.forall_mem_range.mpr fun x ↦ by simpa using hC 1 le_rfl x⟩
  exact lt_of_lt_of_le
    (abs_pos.mpr deriv_periodicStdKernel_one_fourth_pos.ne')
    (le_ciSup hbdd (1 / 4 : ℝ))

/-- For every `1 ≤ p`, the `L^p` integral `∫ x in 0..1, |deriv periodicStdKernel x| ^ p` is
strictly positive. -/
theorem integral_rpow_abs_deriv_periodicStdKernel_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < ∫ x in (0 : ℝ)..1, |deriv periodicStdKernel x| ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hderiv_cont : Continuous (deriv periodicStdKernel) := by
    rw [← iteratedDeriv_one]
    exact contDiff_periodicStdKernel.continuous_iteratedDeriv 1 (by simp)
  have hcont : Continuous fun x : ℝ ↦ |deriv periodicStdKernel x| ^ p :=
    hderiv_cont.abs.rpow_const fun _ ↦ Or.inr hp0.le
  refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ⟨1 / 4, by norm_num, ?_⟩
  exact Real.rpow_pos_of_pos (abs_pos.mpr deriv_periodicStdKernel_one_fourth_pos.ne') p

/-! ### 1D-to-`EuclideanSpace ℝ (Fin 1)` smoothness bridges -/

private def finOneLinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x.ofLp 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by
    ext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma isTimesDifferentiable_oneDim_of_contDiff {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) :
    IsTimesDifferentiable k (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x.ofLp 0)) := by
  have hcomp : ContDiff ℝ k (f ∘ finOneLinearIsometryEquiv) :=
    hf.comp finOneLinearIsometryEquiv.contDiff
  exact isTimesDifferentiable_of_contDiff hcomp

private lemma norm_iteratedFDeriv_oneDim_eq {k : ℕ} {f : ℝ → ℝ} (x : EuclideanSpace ℝ (Fin 1)) :
    ‖iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y.ofLp 0)) x‖ =
      |iteratedDeriv k f (x.ofLp 0)| := by
  change ‖iteratedFDeriv ℝ k (f ∘ finOneLinearIsometryEquiv) x‖ =
    |iteratedDeriv k f (finOneLinearIsometryEquiv x)|
  rw [finOneLinearIsometryEquiv.norm_iteratedFDeriv_comp_right f x k,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

private lemma norm_iteratedFDeriv_oneDim_sub_eq {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z.ofLp 0)) x -
        iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z.ofLp 0)) y‖ =
      |iteratedDeriv k f (x.ofLp 0) - iteratedDeriv k f (y.ofLp 0)| := by
  let e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (finOneLinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ)
  change ‖iteratedFDeriv ℝ k (f ∘ e) x - iteratedFDeriv ℝ k (f ∘ e) y‖ =
    |iteratedDeriv k f (e x) - iteratedDeriv k f (e y)|
  rw [e.iteratedFDeriv_comp_right hf x le_rfl, e.iteratedFDeriv_comp_right hf y le_rfl]
  have hsub :
      (iteratedFDeriv ℝ k f (e x)).compContinuousLinearMap (fun _ ↦ e) -
        (iteratedFDeriv ℝ k f (e y)).compContinuousLinearMap (fun _ ↦ e) =
      (iteratedFDeriv ℝ k f (e x) - iteratedFDeriv ℝ k f (e y)).compContinuousLinearMap
        (fun _ ↦ (finOneLinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
    ext v; rfl
  rw [hsub, ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv,
    iteratedFDeriv_eq_equiv_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

/-- **1D scalar Hölder-seminorm bridge**: if `f : ℝ → ℝ` is `C^ℓ` (`ℓ = strictFloorNat β`,
`0 < β`) and its `ℓ`-th iterated derivative is `(β - ℓ)`-Hölder with constant `L`, then
`x ↦ f (x.ofLp 0)` belongs to `holderSeminormClass 1 β L` (and conversely). -/
theorem mem_holderSeminormClass_oneDim_of_iteratedDeriv {β L : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (strictFloorNat β) f)
    (hsemi : ∀ u v : ℝ,
      |iteratedDeriv (strictFloorNat β) f u - iteratedDeriv (strictFloorNat β) f v| ≤
        L * |u - v| ^ (β - (strictFloorNat β : ℝ))) :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x.ofLp 0)) ∈ holderSeminormClass 1 β L := by
  have hnorm_sub : ∀ x y : EuclideanSpace ℝ (Fin 1), ‖x - y‖ = |x.ofLp 0 - y.ofLp 0| := fun x y ↦ by
    have hn := (finOneLinearIsometryEquiv.norm_map (x - y)).symm
    rw [Real.norm_eq_abs] at hn
    exact hn
  by_cases hβ1 : β ≤ 1
  · have hℓ : strictFloorNat β = 0 := strictFloorNat_eq_zero_of_le_one hβ1
    rw [mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩]
    intro x y
    have hxy := hsemi (x.ofLp 0) (y.ofLp 0)
    rw [hℓ, iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hxy
    rwa [hnorm_sub]
  · have hβgt : 1 < β := not_le.mp hβ1
    rw [mem_holderSeminormClass_of_one_lt hβgt]
    refine ⟨isTimesDifferentiable_oneDim_of_contDiff hf, fun x y ↦ ?_⟩
    rw [norm_iteratedFDeriv_oneDim_sub_eq hf x y, hnorm_sub]
    exact hsemi (x.ofLp 0) (y.ofLp 0)

/-- Inverse 1D scalar Hölder-seminorm bridge: membership of `x ↦ f (x.ofLp 0)` in
`holderSeminormClass 1 β L` (`0 < β`) for `C^ℓ` `f : ℝ → ℝ` yields the `(β - ℓ)`-Hölder bound on
`iteratedDeriv ℓ f`. -/
theorem abs_iteratedDeriv_sub_le_of_mem_holderSeminormClass_oneDim {β L : ℝ} (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (strictFloorNat β) f)
    (hmem : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x.ofLp 0)) ∈ holderSeminormClass 1 β L)
    (u v : ℝ) :
    |iteratedDeriv (strictFloorNat β) f u - iteratedDeriv (strictFloorNat β) f v| ≤
      L * |u - v| ^ (β - (strictFloorNat β : ℝ)) := by
  let x : EuclideanSpace ℝ (Fin 1) := finOneLinearIsometryEquiv.symm u
  let y : EuclideanSpace ℝ (Fin 1) := finOneLinearIsometryEquiv.symm v
  have hx : x.ofLp 0 = u := rfl
  have hy : y.ofLp 0 = v := rfl
  have hnorm : ‖x - y‖ = |u - v| := by
    change ‖finOneLinearIsometryEquiv.symm (u - v)‖ = |u - v|
    rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  by_cases hβ1 : β ≤ 1
  · have hℓ : strictFloorNat β = 0 := strictFloorNat_eq_zero_of_le_one hβ1
    have hxy := (mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩).mp hmem x y
    rw [hx, hy, hnorm] at hxy
    simpa [hℓ] using hxy
  · have hβgt : 1 < β := not_le.mp hβ1
    have hxy := ((mem_holderSeminormClass_of_one_lt hβgt).mp hmem).2 x y
    rwa [norm_iteratedFDeriv_oneDim_sub_eq hf x y, hx, hy, hnorm] at hxy

/-- **1D scalar Hölder-class bridge**: if `f : ℝ → ℝ` is `C^ℓ` (`ℓ = strictFloorNat β`,
`0 < β`) with `|iteratedDeriv k f u| ≤ L k` for all `k ≤ ℓ` and `(β - ℓ)`-Hölder `ℓ`-th derivative
with constant `Lβ`, then `x ↦ f (x.ofLp 0)` belongs to `holderClassScalar 1 β L Lβ`. -/
theorem mem_holderClassScalar_oneDim_of_iteratedDeriv {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (strictFloorNat β) f)
    (hderiv : ∀ k : Fin (strictFloorNat β + 1), ∀ u : ℝ, |iteratedDeriv k.1 f u| ≤ L k)
    (hsemi : ∀ u v : ℝ,
      |iteratedDeriv (strictFloorNat β) f u - iteratedDeriv (strictFloorNat β) f v| ≤
        Lβ * |u - v| ^ (β - (strictFloorNat β : ℝ))) :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x.ofLp 0)) ∈ holderClassScalar 1 β L Lβ := by
  rw [mem_holderClassScalar_iff]
  refine ⟨mem_holderSeminormClass_oneDim_of_iteratedDeriv hβ hf hsemi, fun k ↦ ?_⟩
  have hfk : ContDiff ℝ k.1 f := hf.of_le (by exact_mod_cast Fin.is_le k)
  refine mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le
    (isTimesDifferentiable_oneDim_of_contDiff hfk) fun x ↦ ?_
  rw [norm_iteratedFDeriv_oneDim_eq]
  exact hderiv k (x.ofLp 0)

/-- For every `1 ≤ β`, there exists `LK > 0` such that the `1`-dimensional Euclidean lift of
`periodicStdKernel` belongs to `holderSeminormClass 1 (β + 1) LK`. -/
theorem exists_periodicStdKernel_mem_holderSeminormClass {β : ℝ} (hβ : 1 ≤ β) :
    ∃ LK > 0, (fun x : EuclideanSpace ℝ (Fin 1) ↦ periodicStdKernel (x.ofLp 0)) ∈
      holderSeminormClass 1 (β + 1) LK := by
  let m := strictFloorNat (β + 1)
  have hβ1_pos : 0 < β + 1 := by linarith
  have hα_pos : 0 < β + 1 - (m : ℝ) := sub_strictFloorNat_pos hβ1_pos
  have hα_le : β + 1 - (m : ℝ) ≤ 1 := sub_strictFloorNat_le_one hβ1_pos
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_iteratedDeriv_periodicStdKernel (m + 1)
  refine ⟨2 * C, by positivity,
    mem_holderSeminormClass_oneDim_of_iteratedDeriv hβ1_pos
      (contDiff_periodicStdKernel.of_le (by simp)) fun u v ↦ ?_⟩
  by_cases huv : |u - v| ≤ 1
  · have hdiff : Differentiable ℝ (iteratedDeriv m periodicStdKernel) :=
      contDiff_periodicStdKernel.differentiable_iteratedDeriv m
        (by exact_mod_cast WithTop.coe_lt_top m)
    have hlip : |iteratedDeriv m periodicStdKernel u - iteratedDeriv m periodicStdKernel v| ≤
        C * |u - v| := by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdiff z)
        (fun z _ ↦ by
          rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_succ, Real.norm_eq_abs]
          exact hC (m + 1) le_rfl z)
        (Set.mem_univ v) (Set.mem_univ u)
      simpa [Real.norm_eq_abs] using hmvt
    have hpow : |u - v| ≤ |u - v| ^ (β + 1 - (m : ℝ)) := by
      rcases eq_or_lt_of_le (abs_nonneg (u - v)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα_pos.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos huv hα_le
    calc |iteratedDeriv m periodicStdKernel u - iteratedDeriv m periodicStdKernel v|
        ≤ C * |u - v| := hlip
      _ ≤ C * |u - v| ^ (β + 1 - (m : ℝ)) := by gcongr
      _ ≤ (2 * C) * |u - v| ^ (β + 1 - (m : ℝ)) := by
          nlinarith [Real.rpow_nonneg (abs_nonneg (u - v)) (β + 1 - (m : ℝ))]
  · have h1le : 1 ≤ |u - v| ^ (β + 1 - (m : ℝ)) :=
      Real.one_le_rpow (not_le.mp huv).le hα_pos.le
    calc |iteratedDeriv m periodicStdKernel u - iteratedDeriv m periodicStdKernel v|
        ≤ |iteratedDeriv m periodicStdKernel u| + |iteratedDeriv m periodicStdKernel v| :=
          abs_sub _ _
      _ ≤ C + C := add_le_add (hC m (Nat.le_succ m) u) (hC m (Nat.le_succ m) v)
      _ = 2 * C * 1 := by ring
      _ ≤ (2 * C) * |u - v| ^ (β + 1 - (m : ℝ)) := by gcongr


end

end Papers.arxiv_2407_14993

end
