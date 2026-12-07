module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Bariletto, Bernardo Flores, Stephen
   G. Walker, "Posterior Consistency in Parametric Models via a Tighter Notion of
   Identifiability", arXiv:2504.11360, https://arxiv.org/abs/2504.11360. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2504_11360.Defs

import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Density Oscillations and Weak-vs-Hellinger Divergence

This module formalizes minimal open-interval decompositions and oscillation counts of real
Lebesgue densities and proves that any sequence of Lebesgue densities converging weakly to a target
Lebesgue density while remaining separated from it in Hellinger distance must exhibit infinitely
many oscillations around the target density, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11360.IsOpenInterval`, `Papers.arxiv_2504_11360.oscillationCount`,
  `Papers.arxiv_2504_11360.exists_openInterval_decomp_iff`,
  `Papers.arxiv_2504_11360.sInf_openInterval_decomp_eq_oscillationCount`: open connected
  intervals in `ℝ`, oscillation counts in `ℕ∞`, and minimal pairwise-disjoint open-interval
  decompositions.
* `Papers.arxiv_2504_11360.tendsto_oscillationCount_atTop_of_isOpen`,
  `Papers.arxiv_2504_11360.tendsto_oscillationCount_atTop`,
  `Papers.arxiv_2504_11360.tendsto_toNat_oscillationCount_atTop`: divergence of oscillation
  counts to infinity under weak convergence and Hellinger separation.

## Source correspondence

* `arxiv.tex`:
  Section 4.1 (`\label{thm:oscillations}`, lines 495–523) and Supplementary Material
  (`Proof of Theorem~\ref{thm:oscillations}`, lines 811–862).

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_11360

/-! ### 1. Open intervals in `ℝ`, oscillation count, and minimal interval decompositions -/

/-- A subset `I ⊆ ℝ` is a nonempty open interval (bounded `(a, b)` or unbounded open ray
`(-∞, b)`, `(a, ∞)`, `(-∞, ∞)`) if it is open, nonempty, and order-connected. -/
def IsOpenInterval (I : Set ℝ) : Prop := IsOpen I ∧ I.Nonempty ∧ Set.OrdConnected I

/-- Unfolding characterization of `IsOpenInterval`. -/
@[simp, grind =]
theorem isOpenInterval_iff {I : Set ℝ} :
    IsOpenInterval I ↔ IsOpen I ∧ I.Nonempty ∧ Set.OrdConnected I := by rfl

/-- Every bounded open interval `Set.Ioo a b` with `a < b` satisfies `IsOpenInterval`. -/
theorem isOpenInterval_Ioo {a b : ℝ} (hab : a < b) : IsOpenInterval (Ioo a b) :=
  ⟨isOpen_Ioo, nonempty_Ioo.mpr hab, ordConnected_Ioo⟩

/-- Every open lower ray `Set.Iio b` satisfies `IsOpenInterval`. -/
theorem isOpenInterval_Iio (b : ℝ) : IsOpenInterval (Iio b) :=
  ⟨isOpen_Iio, ⟨b - 1, mem_Iio.mpr (by linarith)⟩, ordConnected_Iio⟩

/-- Every open upper ray `Set.Ioi a` satisfies `IsOpenInterval`. -/
theorem isOpenInterval_Ioi (a : ℝ) : IsOpenInterval (Ioi a) :=
  ⟨isOpen_Ioi, ⟨a + 1, mem_Ioi.mpr (by linarith)⟩, ordConnected_Ioi⟩

/-- The whole real line `Set.univ` satisfies `IsOpenInterval`. -/
theorem isOpenInterval_univ : IsOpenInterval (univ : Set ℝ) :=
  ⟨isOpen_univ, ⟨0, trivial⟩, ordConnected_univ⟩

/-- The extended-natural number of oscillations of `f` above `g`, defined as the cardinality in
`ℕ∞` of the connected components of `{x : ℝ | g x < f x}`. -/
noncomputable def oscillationCount (f g : ℝ → ℝ) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥{x : ℝ | g x < f x})

/-- Definitional formula for `oscillationCount`. -/
theorem oscillationCount_def (f g : ℝ → ℝ) :
    oscillationCount f g = ENat.card (ConnectedComponents ↥{x : ℝ | g x < f x}) := by rfl

/-- No density oscillates strictly above itself. -/
@[simp, grind =]
theorem oscillationCount_self (f : ℝ → ℝ) : oscillationCount f f = 0 := by
  rw [oscillationCount_def, ENat.card_eq_zero_iff_empty, ConnectedComponents.isEmpty_iff_isEmpty]
  exact ⟨fun ⟨_, hx⟩ ↦ lt_irrefl _ (mem_ofPred_eq.mp hx)⟩

/-- `oscillationCount f g = 0` if and only if `{x : ℝ | g x < f x}` is empty. -/
theorem oscillationCount_eq_zero_iff {f g : ℝ → ℝ} :
    oscillationCount f g = 0 ↔ {x : ℝ | g x < f x} = ∅ := by
  rw [oscillationCount_def, ENat.card_eq_zero_iff_empty, ConnectedComponents.isEmpty_iff_isEmpty,
    Set.isEmpty_coe_sort]

private lemma locallyConnectedSpace_real : LocallyConnectedSpace ℝ :=
  locallyConnectedSpace_iff_connected_subsets.mpr fun x U hxU ↦ by
    obtain ⟨r, _, hball⟩ := Metric.mem_nhds_iff.mp hxU
    refine ⟨Ioo (x - r) (x + r), Ioo_mem_nhds (by linarith) (by linarith),
      ordConnected_Ioo.isPreconnected, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma enatCard_connectedComponents_eq_of_openInterval_cover {A : Set ℝ} {k : ℕ}
    {I : Fin k → Set ℝ} (hdisj : Pairwise (Disjoint on I))
    (hI : ∀ i, IsOpenInterval (I i)) (hU : A = ⋃ i, I i) :
    ENat.card (ConnectedComponents ↥A) = (k : ℕ∞) := by
  let V : Fin k → Set ↥A := fun i ↦ ((↑) : ↥A → ℝ) ⁻¹' I i
  have hV_union : ⋃ i, V i = univ := by
    ext ⟨x, hx⟩; simp only [V, mem_iUnion, mem_preimage, mem_univ, iff_true]
    rwa [hU, mem_iUnion] at hx
  have hV_disj : Pairwise (Disjoint on V) := fun _ _ hij ↦ (hdisj hij).preimage _
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ (hI i).1.preimage continuous_subtype_val
  have hV_clopen : ∀ i, IsClopen (V i) := fun i ↦ ⟨isOpen_compl_iff.mp <| by
    have hcompl : (V i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set (Fin k)), V j := by
      ext z; simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff]
      refine ⟨fun hzi ↦ ?_, fun ⟨j, hji, hzj⟩ hzi ↦ Set.disjoint_left.mp (hV_disj hji) hzj hzi⟩
      obtain ⟨j, hzj⟩ := mem_iUnion.mp (hV_union ▸ mem_univ z)
      exact ⟨j, fun hjeq ↦ hzi (hjeq ▸ hzj), hzj⟩
    exact hcompl ▸ isOpen_biUnion fun j _ ↦ hV_open j, hV_open i⟩
  have hV_conn : ∀ i, IsConnected (V i) := fun i ↦ by
    have hsub : I i ⊆ A := hU ▸ subset_iUnion I i
    have himg : ((↑) : ↥A → ℝ) '' V i = I i := by
      ext y; simp only [V, mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨_, _, hyI, rfl⟩ ↦ hyI, fun hyI ↦ ⟨y, hsub hyI, hyI, rfl⟩⟩
    obtain ⟨y₀, hy₀⟩ := (hI i).2.1
    exact ⟨⟨⟨y₀, hsub hy₀⟩, hy₀⟩,
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ (hI i).2.2.isPreconnected)⟩
  simpa using ENat.card_congr
    (ConnectedComponents.equivOfIsClopenOfIsConnected hV_clopen hV_disj hV_union hV_conn)

private lemma exists_openInterval_cover_of_enatCard_eq {A : Set ℝ} (hA : IsOpen A) {k : ℕ}
    (hcard : ENat.card (ConnectedComponents ↥A) = (k : ℕ∞)) :
    ∃ I : Fin k → Set ℝ,
      Pairwise (Disjoint on I) ∧ (∀ i, IsOpenInterval (I i)) ∧ A = ⋃ i, I i := by
  classical
  have hfin : Finite (ConnectedComponents ↥A) :=
    ENat.card_lt_top.mp (hcard ▸ ENat.natCast_lt_top k)
  let _ : Fintype (ConnectedComponents ↥A) := Fintype.ofFinite (ConnectedComponents ↥A)
  have hfk : Fintype.card (ConnectedComponents ↥A) = k :=
    Nat.cast_inj.mp (ENat.card_eq_coe_fintype_card.symm.trans hcard)
  let e : Fin k ≃ ConnectedComponents ↥A := (Fintype.equivFinOfCardEq hfk).symm
  let I : Fin k → Set ℝ :=
    fun i ↦ Subtype.val '' (((↑) : ↥A → ConnectedComponents ↥A) ⁻¹' {e i})
  refine ⟨I, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · change Disjoint (I i) (I j); rw [Set.disjoint_left]
    rintro x ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, heq⟩
    rw [mem_preimage, mem_singleton_iff] at ha₁ ha₂
    exact hij (e.injective (ha₁.symm.trans ((Subtype.ext heq.symm) ▸ ha₂)))
  · obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (e i)
    have hIz : I i = connectedComponentIn A z.1 := by
      dsimp [I]
      rw [← hz, connectedComponents_preimage_singleton, ← connectedComponentIn_eq_image z.2]
    rw [hIz]; let _ : LocallyConnectedSpace ℝ := locallyConnectedSpace_real
    exact ⟨hA.connectedComponentIn, ⟨z.1, mem_connectedComponentIn z.2⟩,
      isPreconnected_connectedComponentIn.ordConnected⟩
  · ext x; simp only [I, mem_iUnion, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
    exact ⟨fun hx ↦ ⟨e.symm ↑(⟨x, hx⟩ : ↥A), x, hx, (e.apply_symm_apply _).symm, rfl⟩,
      fun ⟨_, _, hx, _, rfl⟩ ↦ hx⟩

/-- Minimal open-interval decomposition characterization: when `{x : ℝ | g x < f x}` is open, it
decomposes into `k` pairwise-disjoint nonempty open intervals in `ℝ` if and only if
`oscillationCount f g = k`. -/
theorem exists_openInterval_decomp_iff {f g : ℝ → ℝ} (hA : IsOpen {x : ℝ | g x < f x}) (k : ℕ) :
    (∃ I : Fin k → Set ℝ,
      Pairwise (Disjoint on I) ∧ (∀ i, IsOpenInterval (I i)) ∧ {x | g x < f x} = ⋃ i, I i) ↔
      oscillationCount f g = (k : ℕ∞) := by
  rw [oscillationCount_def]
  exact ⟨fun ⟨_, hdisj, hI, hU⟩ ↦ enatCard_connectedComponents_eq_of_openInterval_cover hdisj hI hU,
    exists_openInterval_cover_of_enatCard_eq hA⟩

/-- Covering `{x : ℝ | g x < f x}` by at most `k` order-connected sets bounds
`oscillationCount f g` above by `k`. -/
theorem oscillationCount_le_of_iUnion_ordConnected {f g : ℝ → ℝ} {k : ℕ} {I : Fin k → Set ℝ}
    (hI : ∀ i, Set.OrdConnected (I i)) (hU : {x : ℝ | g x < f x} = ⋃ i, I i) :
    oscillationCount f g ≤ (k : ℕ∞) := by
  classical
  set A := {x : ℝ | g x < f x}; let S := {i : Fin k // (I i).Nonempty}
  have hsub : ∀ i, I i ⊆ A := fun i ↦ hU ▸ subset_iUnion I i
  let φ : S → ConnectedComponents ↥A := fun s ↦ ↑(⟨s.2.some, hsub s.1 s.2.some_mem⟩ : ↥A)
  have hsurj : Surjective φ := fun c ↦ by
    obtain ⟨⟨y, hyA⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hyI⟩ := mem_iUnion.mp (hU ▸ hyA); let s : S := ⟨i, ⟨y, hyI⟩⟩
    refine ⟨s, Eq.symm ?_⟩; dsimp [φ]; rw [ConnectedComponents.coe_eq_coe']
    have hconn := (hI i).isPreconnected.subset_connectedComponentIn s.2.some_mem (hsub i) hyI
    rw [connectedComponentIn_eq_image (hsub i s.2.some_mem)] at hconn
    rcases hconn with ⟨⟨_, _⟩, hz_mem, rfl⟩; exact hz_mem
  exact (ENat.card_le_card_of_injective (Function.injective_surjInv hsurj)).trans
    ((ENat.card_le_card_of_injective Subtype.val_injective).trans_eq (by simp))

/-- Infimum characterization of `oscillationCount f g` as the minimum number (in `ℕ∞`) of
pairwise-disjoint nonempty open intervals whose union equals `{x : ℝ | g x < f x}`. -/
theorem sInf_openInterval_decomp_eq_oscillationCount {f g : ℝ → ℝ}
    (hA : IsOpen {x : ℝ | g x < f x}) :
    sInf {n : ℕ∞ | ∃ (m : ℕ) (I : Fin m → Set ℝ),
      (m : ℕ∞) = n ∧ Pairwise (Disjoint on I) ∧ (∀ i, IsOpenInterval (I i)) ∧
        {x | g x < f x} = ⋃ i, I i} = oscillationCount f g := by
  set S : Set ℕ∞ := {n : ℕ∞ | ∃ (m : ℕ) (I : Fin m → Set ℝ),
    (m : ℕ∞) = n ∧ Pairwise (Disjoint on I) ∧ (∀ i, IsOpenInterval (I i)) ∧
      {x | g x < f x} = ⋃ i, I i}
  cases hosc : oscillationCount f g with
  | top =>
    have hempty : S = ∅ := eq_empty_of_forall_notMem fun _ ⟨m, I, hm_eq, hdisj, hI, hU⟩ ↦ by
      subst hm_eq; exact ENat.natCast_ne_top m
        (((exists_openInterval_decomp_iff hA m).mp ⟨I, hdisj, hI, hU⟩).symm.trans hosc)
    rw [hempty, _root_.sInf_empty]
  | coe k =>
    have hsingleton : S = {(k : ℕ∞)} := by
      ext n; simp only [S, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨m, I, hm_eq, hdisj, hI, hU⟩ ↦ hm_eq.symm.trans
        (((exists_openInterval_decomp_iff hA m).mp ⟨I, hdisj, hI, hU⟩).symm.trans hosc), ?_⟩
      rintro rfl; obtain ⟨I, hdisj, hI, hU⟩ := (exists_openInterval_decomp_iff hA k).mpr hosc
      exact ⟨k, I, rfl, hdisj, hI, hU⟩
    rw [hsingleton, sInf_singleton]

/-! ### 2. Divergence of oscillation counts under weak convergence and Hellinger separation -/

private noncomputable def cdfModulus (g : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup (Set.range fun u : ℝ ↦ cdf (densityMeasure g) (u + δ) - cdf (densityMeasure g) u)

private lemma bddAbove_range_cdf_sub (g : ℝ → ℝ) (hg : IsLebesgueDensity g) (δ : ℝ) :
    BddAbove (Set.range fun u : ℝ ↦ cdf (densityMeasure g) (u + δ) - cdf (densityMeasure g) u) := by
  let _ := hg.isProbabilityMeasure_densityMeasure
  exact ⟨1, fun _ ⟨u, hu⟩ ↦
    hu ▸ by linarith [cdf_le_one (densityMeasure g) (u + δ), cdf_nonneg (densityMeasure g) u]⟩

private lemma cdfModulus_nonneg (g : ℝ → ℝ) (hg : IsLebesgueDensity g) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ cdfModulus g δ :=
  (sub_nonneg.mpr (monotone_cdf (densityMeasure g) (by linarith : (0 : ℝ) ≤ 0 + δ))).trans
    (le_csSup (bddAbove_range_cdf_sub g hg δ) ⟨0, rfl⟩)

private lemma measureReal_Ioc_le_cdfModulus {g : ℝ → ℝ} (hg : IsLebesgueDensity g) {δ : ℝ}
    (hδ : 0 ≤ δ) (u : ℝ) : (densityMeasure g).real (Ioc u (u + δ)) ≤ cdfModulus g δ := by
  let _ := hg.isProbabilityMeasure_densityMeasure
  rw [Measure.measureReal_Ioc_eq_cdf_sub (densityMeasure g) (by linarith)]
  exact le_csSup (bddAbove_range_cdf_sub g hg δ) ⟨u, rfl⟩

private lemma measureReal_Ico_le_cdfModulus {g : ℝ → ℝ} (hg : IsLebesgueDensity g) {δ : ℝ}
    (hδ : 0 ≤ δ) (u : ℝ) : (densityMeasure g).real (Ico u (u + δ)) ≤ cdfModulus g δ := by
  let _ := hg.isProbabilityMeasure_densityMeasure; let _ := hg.noAtoms_densityMeasure
  have hsub : Ico u (u + δ) ⊆ {u} ∪ Ioc u (u + δ) := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun h ↦ Or.inl h.symm) (fun hlt ↦ Or.inr ⟨hlt, hx.2.le⟩)
  have hsing : (densityMeasure g).real {u} = 0 := by simp [measureReal_def]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by rw [hsing, zero_add]; exact measureReal_Ioc_le_cdfModulus hg hδ u)

private lemma measureReal_thickening_sdiff_le_two_mul_cdfModulus {g : ℝ → ℝ}
    (hg : IsLebesgueDensity g) {I : Set ℝ} (hIne : I.Nonempty) (hIord : Set.OrdConnected I)
    {δ : ℝ} (hδ : 0 < δ) :
    (densityMeasure g).real (Metric.thickening δ I \ I) ≤ 2 * cdfModulus g δ := by
  classical
  let _ := hg.isProbabilityMeasure_densityMeasure
  let L : Set ℝ := if BddBelow I then Ioc (sInf I - δ) (sInf I) else ∅
  let R : Set ℝ := if BddAbove I then Ico (sSup I) (sSup I + δ) else ∅
  have hsub : Metric.thickening δ I \ I ⊆ L ∪ R := fun x ⟨hx_th, hx_not⟩ ↦ by
    obtain ⟨y, hyI, hdist⟩ := Metric.mem_thickening_iff.mp hx_th
    rw [Real.dist_eq, abs_lt] at hdist
    have hside : (∀ z ∈ I, x < z) ∨ (∀ z ∈ I, z < x) := by
      by_contra! hboth; obtain ⟨⟨z₁, hz₁, hzx₁⟩, ⟨z₂, hz₂, hxz₂⟩⟩ := hboth
      exact hx_not (hIord.out hz₁ hz₂ ⟨hzx₁, hxz₂⟩)
    rcases hside with hlt | hgt
    · have hbb : BddBelow I := ⟨x, fun z hz ↦ (hlt z hz).le⟩
      exact Or.inl (by dsimp [L]; rw [ite_eq_left hbb]; exact
        ⟨by linarith [csInf_le hbb hyI, hdist.1], le_csInf hIne fun z hz ↦ (hlt z hz).le⟩)
    · have hba : BddAbove I := ⟨x, fun z hz ↦ (hgt z hz).le⟩
      exact Or.inr (by dsimp [R]; rw [ite_eq_left hba]; exact
        ⟨csSup_le hIne fun z hz ↦ (hgt z hz).le, by linarith [le_csSup hba hyI, hdist.2]⟩)
  have hL_le : (densityMeasure g).real L ≤ cdfModulus g δ := by
    dsimp [L]; split_ifs; · simpa using measureReal_Ioc_le_cdfModulus hg hδ.le (sInf I - δ)
    · simp [cdfModulus_nonneg g hg hδ.le]
  have hR_le : (densityMeasure g).real R ≤ cdfModulus g δ := by
    dsimp [R]; split_ifs; · exact measureReal_Ico_le_cdfModulus hg hδ.le (sSup I)
    · simp [cdfModulus_nonneg g hg hδ.le]
  linarith [(measureReal_mono (μ := densityMeasure g) hsub).trans (measureReal_union_le L R)]

private lemma measureReal_thickening_compl_inter_le_two_mul_cdfModulus {g : ℝ → ℝ}
    (hg : IsLebesgueDensity g) {I : Set ℝ} (hIne : I.Nonempty) (hIord : Set.OrdConnected I)
    {δ : ℝ} (hδ : 0 < δ) :
    (densityMeasure g).real (Metric.thickening δ Iᶜ ∩ I) ≤ 2 * cdfModulus g δ := by
  classical
  let _ := hg.isProbabilityMeasure_densityMeasure
  let L : Set ℝ := if BddBelow I then Ico (sInf I) (sInf I + δ) else ∅
  let R : Set ℝ := if BddAbove I then Ioc (sSup I - δ) (sSup I) else ∅
  have hsub : Metric.thickening δ Iᶜ ∩ I ⊆ L ∪ R := fun x ⟨hx_th, hxI⟩ ↦ by
    obtain ⟨y, hy_not, hdist⟩ := Metric.mem_thickening_iff.mp hx_th
    rw [Real.dist_eq, abs_lt] at hdist
    rcases lt_or_gt_of_ne (fun hyx : y = x ↦ hy_not (hyx ▸ hxI)) with hyx | hxy
    · have hy_lt : ∀ z ∈ I, y < z := fun z hz ↦ lt_of_not_ge fun hzy ↦
        hy_not (hIord.out hz hxI ⟨hzy, hyx.le⟩)
      have hbb : BddBelow I := ⟨y, fun z hz ↦ (hy_lt z hz).le⟩
      exact Or.inl (by dsimp [L]; rw [ite_eq_left hbb]; exact
        ⟨csInf_le hbb hxI, by linarith [le_csInf hIne fun z hz ↦ (hy_lt z hz).le, hdist.2]⟩)
    · have hy_gt : ∀ z ∈ I, z < y := fun z hz ↦ lt_of_not_ge fun hyz ↦
        hy_not (hIord.out hxI hz ⟨hxy.le, hyz⟩)
      have hba : BddAbove I := ⟨y, fun z hz ↦ (hy_gt z hz).le⟩
      exact Or.inr (by dsimp [R]; rw [ite_eq_left hba]; exact
        ⟨by linarith [csSup_le hIne fun z hz ↦ (hy_gt z hz).le, hdist.1], le_csSup hba hxI⟩)
  have hL_le : (densityMeasure g).real L ≤ cdfModulus g δ := by
    dsimp [L]; split_ifs; · exact measureReal_Ico_le_cdfModulus hg hδ.le (sInf I)
    · simp [cdfModulus_nonneg g hg hδ.le]
  have hR_le : (densityMeasure g).real R ≤ cdfModulus g δ := by
    dsimp [R]; split_ifs; · simpa using measureReal_Ioc_le_cdfModulus hg hδ.le (sSup I - δ)
    · simp [cdfModulus_nonneg g hg hδ.le]
  linarith [(measureReal_mono (μ := densityMeasure g) hsub).trans (measureReal_union_le L R)]

private lemma tendsto_cdfModulus_zero {g : ℝ → ℝ} (hg : IsLebesgueDensity g) {δs : ℕ → ℝ}
    (hδ_pos : ∀ j, 0 < δs j) (hδ_lim : Tendsto δs atTop (𝓝 0)) :
    Tendsto (fun j ↦ cdfModulus g (δs j)) atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun η hη ↦ by
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.uniformContinuous_iff.mp hg.uniformContinuous_cdf_densityMeasure (η / 2) (half_pos hη)
    filter_upwards [(tendsto_order.mp hδ_lim).2 r hr_pos] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdfModulus_nonneg g hg (hδ_pos j).le)]
    have hle : cdfModulus g (δs j) ≤ η / 2 := csSup_le ⟨_, 0, rfl⟩ fun _ ⟨u, hu⟩ ↦ hu ▸ by
      have hcdf := hr (show dist (u + δs j) u < r by
        simpa [Real.dist_eq, abs_of_pos (hδ_pos j)] using hj)
      rw [Real.dist_eq] at hcdf; exact (le_abs_self _).trans hcdf.le
    linarith

private lemma measureReal_sub_le_thickening_sdiff {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) {A : Set ℝ} (hAm : MeasurableSet A)
    {δ : ℝ} (hδ_gt : weakDist (densityMeasure f) (densityMeasure g) < δ) :
    (densityMeasure f).real A - (densityMeasure g).real A ≤
      (densityMeasure g).real (Metric.thickening δ A \ A) + δ := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  let _ := hg.isProbabilityMeasure_densityMeasure
  have hδ_pos : 0 < δ := (weakDist_nonneg _ _).trans_lt hδ_gt
  rw [weakDist_eq_sInf_thickening] at hδ_gt
  set S : Set ℝ := {δ' : ℝ | 0 < δ' ∧ ∀ B : Set ℝ, MeasurableSet B →
    (densityMeasure f).real B ≤ (densityMeasure g).real (Metric.thickening δ' B) + δ' ∧
    (densityMeasure g).real B ≤ (densityMeasure f).real (Metric.thickening δ' B) + δ'}
  have hSne : S.Nonempty := ⟨1, zero_lt_one, fun B _ ↦
    ⟨by
      have h1 := (measureReal_mono (subset_univ B)).trans_eq (probReal_univ (μ := densityMeasure f))
      linarith [@measureReal_nonneg ℝ _ (densityMeasure g) (Metric.thickening 1 B)],
     by
      have h2 := (measureReal_mono (subset_univ B)).trans_eq (probReal_univ (μ := densityMeasure g))
      linarith [@measureReal_nonneg ℝ _ (densityMeasure f) (Metric.thickening 1 B)]⟩⟩
  obtain ⟨δ', ⟨_, hδ'_prop⟩, hδ'_lt⟩ := exists_lt_of_csInf_lt hSne hδ_gt
  linarith [(hδ'_prop A hAm).1, measureReal_mono (Metric.thickening_mono hδ'_lt.le A)
    (μ := densityMeasure g), measureReal_sdiff (μ := densityMeasure g)
      (Metric.self_subset_thickening hδ_pos A) hAm]

private lemma tendsto_enat_top_of_cdfModulus_bound {g : ℝ → ℝ} {fs : ℕ → ℝ → ℝ} {N : ℕ → ℕ∞}
    (hg : IsLebesgueDensity g)
    (hw : Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε)
    (hstep : ∀ j (k : ℕ) {δ : ℝ}, 0 < δ → weakDist (densityMeasure (fs j)) (densityMeasure g) < δ →
      N j = (k : ℕ∞) → ε ^ 2 / 2 ≤ 2 * (k : ℝ) * cdfModulus g δ + δ) :
    Tendsto N atTop (𝓝 ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]; intro K
  let δs : ℕ → ℝ := fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g) + 1 / ((j : ℝ) + 1)
  have hδ_gt : ∀ j, weakDist (densityMeasure (fs j)) (densityMeasure g) < δs j := fun j ↦
    lt_add_of_pos_right _ (by positivity)
  have hδ_pos : ∀ j, 0 < δs j := fun j ↦ (weakDist_nonneg _ _).trans_lt (hδ_gt j)
  have hδ_lim : Tendsto δs atTop (𝓝 0) := by
    simpa [δs, add_zero] using hw.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hmod_lim : Tendsto (fun j ↦ 2 * (K : ℝ) * cdfModulus g (δs j) + δs j) atTop (𝓝 0) := by
    simpa [mul_zero, add_zero, mul_assoc] using
      ((tendsto_cdfModulus_zero hg hδ_pos hδ_lim).const_mul (2 * (K : ℝ))).add hδ_lim
  filter_upwards [(tendsto_order.mp hmod_lim).2 (ε ^ 2 / 2) (by positivity)] with j hj_small
  by_contra hle; push Not at hle
  cases hosc : N j with
  | top => exact (ENat.natCast_lt_top K).not_ge (hosc ▸ hle)
  | coe k =>
    have hkK : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.cast_le.mp (hosc ▸ hle))
    nlinarith [hstep j k (hδ_pos j) (hδ_gt j) hosc, cdfModulus_nonneg g hg (hδ_pos j).le]

/-- Divergence of `oscillationCount (fs j) g` to `⊤` whenever `{x | g x < fs j x}` is open for each
`j`, `fs j` converges weakly to `g`, and `densityHellingerDist (fs j) g` stays bounded below by a
positive constant `ε`. -/
theorem tendsto_oscillationCount_atTop_of_isOpen {g : ℝ → ℝ} {fs : ℕ → ℝ → ℝ}
    (hg : IsLebesgueDensity g) (hfs : ∀ j, IsLebesgueDensity (fs j))
    (hA_open : ∀ j, IsOpen {x : ℝ | g x < fs j x})
    (hw : Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hh : ∀ j, ε ≤ densityHellingerDist (fs j) g) :
    Tendsto (fun j ↦ oscillationCount (fs j) g) atTop (𝓝 ⊤) :=
  tendsto_enat_top_of_cdfModulus_bound hg hw hε fun j k {δ} hδ_pos hδ_gt hosc ↦ by
    obtain ⟨I, _, hI, hU⟩ := (exists_openInterval_decomp_iff (hA_open j) k).mpr hosc
    set A := {x : ℝ | g x < fs j x}; let _ := hg.isProbabilityMeasure_densityMeasure
    have hlower : ε ^ 2 / 2 ≤ (densityMeasure (fs j)).real A - (densityMeasure g).real A := by
      linarith [pow_le_pow_left₀ hε.le (hh j) 2,
        sq_densityHellingerDist_le_two_mul_measureReal_sub (hfs j) hg]
    have hupper_lp := measureReal_sub_le_thickening_sdiff (hfs j) hg (hA_open j).measurableSet hδ_gt
    have hsub_th : Metric.thickening δ A \ A ⊆ ⋃ i : Fin k, (Metric.thickening δ (I i) \ I i) :=
      fun x ⟨hx_th, hx_not⟩ ↦ by
        obtain ⟨y, hyA, hdist⟩ := Metric.mem_thickening_iff.mp hx_th
        obtain ⟨i, hyI⟩ := mem_iUnion.mp (hU ▸ hyA)
        exact mem_iUnion.mpr ⟨i, Metric.mem_thickening_iff.mpr ⟨y, hyI, hdist⟩,
          fun hxI ↦ hx_not (hU ▸ mem_iUnion.mpr ⟨i, hxI⟩)⟩
    have hth_bound : (densityMeasure g).real (Metric.thickening δ A \ A) ≤
        2 * (k : ℝ) * cdfModulus g δ :=
      ((measureReal_mono hsub_th).trans (measureReal_iUnion_fintype_le _)).trans <|
        (Finset.sum_le_sum fun i _ ↦ measureReal_thickening_sdiff_le_two_mul_cdfModulus hg
          (hI i).2.1 (hI i).2.2 hδ_pos).trans_eq <| by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith

/-- Symmetric role of oscillations: if `g` and `fs j` are Lebesgue densities such that both strict
comparison sets `{x | g x < fs j x}` and `{x | fs j x < g x}` are open, `fs j` converges weakly to
`g`, and `ε ≤ densityHellingerDist (fs j) g` for all `j`, then both `oscillationCount (fs j) g`
and `oscillationCount g (fs j)` tend to `⊤`. -/
theorem tendsto_oscillationCount_atTop {g : ℝ → ℝ} {fs : ℕ → ℝ → ℝ}
    (hg : IsLebesgueDensity g) (hfs : ∀ j, IsLebesgueDensity (fs j))
    (hA_open : ∀ j, IsOpen {x : ℝ | g x < fs j x})
    (hB_open : ∀ j, IsOpen {x : ℝ | fs j x < g x})
    (hw : Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hh : ∀ j, ε ≤ densityHellingerDist (fs j) g) :
    Tendsto (fun j ↦ oscillationCount (fs j) g) atTop (𝓝 ⊤) ∧
      Tendsto (fun j ↦ oscillationCount g (fs j)) atTop (𝓝 ⊤) :=
  ⟨tendsto_oscillationCount_atTop_of_isOpen hg hfs hA_open hw hε hh,
   tendsto_enat_top_of_cdfModulus_bound hg hw hε fun j k {δ} hδ_pos hδ_gt hosc ↦ by
    obtain ⟨I, _, hI, hU⟩ := (exists_openInterval_decomp_iff (hB_open j) k).mpr hosc
    set B := {x : ℝ | fs j x < g x}
    let _ := hg.isProbabilityMeasure_densityMeasure
    let _ := (hfs j).isProbabilityMeasure_densityMeasure
    have hlower : ε ^ 2 / 2 ≤ (densityMeasure g).real B - (densityMeasure (fs j)).real B := by
      have hsq : ε ^ 2 ≤ densityHellingerDist g (fs j) ^ 2 :=
        densityHellingerDist_comm (fs j) g ▸ pow_le_pow_left₀ hε.le (hh j) 2
      linarith [sq_densityHellingerDist_le_two_mul_measureReal_sub hg (hfs j)]
    have hcompl_diff : (densityMeasure g).real B - (densityMeasure (fs j)).real B =
        (densityMeasure (fs j)).real Bᶜ - (densityMeasure g).real Bᶜ := by
      rw [probReal_compl_eq_one_sub (hB_open j).measurableSet,
        probReal_compl_eq_one_sub (hB_open j).measurableSet]; ring
    have hupper_lp := measureReal_sub_le_thickening_sdiff (hfs j) hg
      (hB_open j).measurableSet.compl hδ_gt
    have hsub_th : Metric.thickening δ Bᶜ \ Bᶜ ⊆ ⋃ i : Fin k, (Metric.thickening δ (I i)ᶜ ∩ I i) :=
      fun x ⟨hx_th, hx_not_c⟩ ↦ by
        obtain ⟨i, hxI⟩ := mem_iUnion.mp (hU ▸ not_not.mp hx_not_c)
        exact mem_iUnion.mpr ⟨i, Metric.thickening_subset_of_subset δ
          (compl_subset_compl.mpr (hU ▸ subset_iUnion I i)) hx_th, hxI⟩
    have hth_bound : (densityMeasure g).real (Metric.thickening δ Bᶜ \ Bᶜ) ≤
        2 * (k : ℝ) * cdfModulus g δ :=
      ((measureReal_mono hsub_th).trans (measureReal_iUnion_fintype_le _)).trans <|
        (Finset.sum_le_sum fun i _ ↦ measureReal_thickening_compl_inter_le_two_mul_cdfModulus hg
          (hI i).2.1 (hI i).2.2 hδ_pos).trans_eq <| by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith⟩

/-- Natural-number corollary of `tendsto_oscillationCount_atTop`: when each `fs j` has finitely
many oscillations above `g`, `(oscillationCount (fs j) g).toNat` tends to infinity in `ℕ`. -/
theorem tendsto_toNat_oscillationCount_atTop {g : ℝ → ℝ} {fs : ℕ → ℝ → ℝ}
    (hg : IsLebesgueDensity g) (hfs : ∀ j, IsLebesgueDensity (fs j))
    (hA_open : ∀ j, IsOpen {x : ℝ | g x < fs j x})
    (hfin : ∀ j, oscillationCount (fs j) g ≠ ⊤)
    (hw : Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hh : ∀ j, ε ≤ densityHellingerDist (fs j) g) :
    Tendsto (fun j ↦ (oscillationCount (fs j) g).toNat) atTop atTop := by
  rw [tendsto_atTop]; intro m
  filter_upwards [(ENat.tendsto_nhds_top_iff_natCast_lt.mp
    (tendsto_oscillationCount_atTop_of_isOpen hg hfs hA_open hw hε hh)) m] with j hj
  rw [← ENat.natCast_toNat (hfin j), Nat.cast_lt] at hj; exact hj.le

end Papers.arxiv_2504_11360
