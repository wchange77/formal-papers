module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v1),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21691.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Orbit-Decomposition Constructors and Measurability

This module establishes concrete constructors for `Papers.«arxiv-2510.21691».IsOrbitDecomposition`
on canonical group-action spaces—covering countable groups with `MeasureTheory.IsFundamentalDomain`,
finite groups with nontrivial stabilizers, and continuous measurable product/quotient actions—along
with transversal measurability of `orbitMeasure`, `orbitDensity`, `orbitMean`, and `orbitVariance`
for Section 3.1 and Appendix A of `arXiv:2510.21691v1`.

## Main declarations

* `Papers.«arxiv-2510.21691».isOrbitDecomposition_of_isFundamentalDomain`: constructor from
  `MeasureTheory.IsFundamentalDomain` for countable measure-preserving group actions.
* `Papers.«arxiv-2510.21691».stabilizerInvWeight`,
  `Papers.«arxiv-2510.21691».orbitMeasure_stabilizerInvWeight_eq`,
  `Papers.«arxiv-2510.21691».isOrbitDecomposition_fintype_stabilizer`: constructor for general
  finite group actions with arbitrary stabilizers (covering unequal orbit sizes).
* `Papers.«arxiv-2510.21691».isOrbitDecomposition_of_prod_measurableEquiv`: constructor for
  continuous group actions measurably equivalent to `G × Z`.
* `Papers.«arxiv-2510.21691».IsOrbitDecomposition.measurable_orbitMeasure`,
  `Papers.«arxiv-2510.21691».IsOrbitDecomposition.measurable_orbitDensity`,
  `Papers.«arxiv-2510.21691».IsOrbitDecomposition.measurable_orbitMean`,
  `Papers.«arxiv-2510.21691».IsOrbitDecomposition.measurable_orbitVariance`: measurability of orbit
  kernels and orbit moments under `[SFinite μG]`.

## Source correspondence

* Section 3.1 (`main.tex:236-240`), Assumption 2 (`assumption:assume`, `main.tex:398-400`), and
  Appendix A (`sec:iterated_integral`, `main.tex:1129-1140`):
  `isOrbitDecomposition_of_isFundamentalDomain`, `isOrbitDecomposition_fintype_stabilizer`,
  `isOrbitDecomposition_of_prod_measurableEquiv`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Concrete constructors for `IsOrbitDecomposition` -/

section OrbitConstructors

/-- Any countable discrete group `G` acting measurably and measure-preservingly on `(X, μX)` with
a fundamental domain `IsFundamentalDomain G F μX` induces a canonical `IsOrbitDecomposition` with
counting measure on `G` and unit Jacobian `α = 1`. -/
theorem isOrbitDecomposition_of_isFundamentalDomain
    {G X : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace X] [MulAction G X] {μX : Measure X} [SMulInvariantMeasure G X μX]
    {F : Set X} (hsmul : Measurable fun p : G × X ↦ p.1 • p.2)
    (hF : IsFundamentalDomain G F μX) :
    IsOrbitDecomposition G F μX (μX.restrict F) Measure.count (fun _ _ ↦ 1) where
  measurable_smul := hsmul
  measurable_weight := measurable_const
  weight_nonneg _ _ := zero_le_one
  weight_smul _ _ _ := rfl
  isMulRightInvariant := ⟨fun g ↦ by
    ext s hs
    have hmul : Measurable (· * g : G → G) := Measurable.of_discrete
    rw [Measure.map_apply hmul hs,
      ← lintegral_indicator_one (hmul hs), lintegral_count,
      ← lintegral_indicator_one hs, lintegral_count]
    exact Equiv.tsum_eq (Equiv.mulRight g) (s.indicator (1 : G → ℝ≥0∞))⟩
  null_compl := by
    rw [Measure.restrict_apply₀' hF.nullMeasurableSet]
    simp
  bind_eq := by
    ext B hB
    have hsmul_l : ∀ x : X, Measurable (· • x : G → X) :=
      fun x ↦ hsmul.comp (measurable_id.prodMk measurable_const)
    have horb_eq : ∀ x : X, orbitMeasure Measure.count (fun (_ : X) (_ : G) ↦ (1 : ℝ)) x =
        Measure.count.map (· • x) := fun x ↦ by
      rw [orbitMeasure_def]
      simp only [ENNReal.ofReal_one]
      rw [show (fun _ : G ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    have hmeas_orb : Measurable (orbitMeasure Measure.count (fun (_ : X) (_ : G) ↦ (1 : ℝ))) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have : (fun x : X ↦ orbitMeasure Measure.count (fun (_ : X) (_ : G) ↦ (1 : ℝ)) x A) =
          fun x : X ↦ ∫⁻ g : G, A.indicator (1 : X → ℝ≥0∞) (g • x) ∂Measure.count := by
        ext x
        rw [horb_eq x, Measure.map_apply (hsmul_l x) hA,
          ← lintegral_indicator_one ((hsmul_l x) hA)]
        refine lintegral_congr fun g ↦ ?_
        by_cases hg : g • x ∈ A <;> simp [hg]
      rw [this]
      exact Measurable.lintegral_prod_left' ((measurable_const.indicator hA).comp hsmul)
    rw [Measure.bind_apply hB hmeas_orb.aemeasurable]
    have hinner : (fun x : X ↦ orbitMeasure Measure.count (fun (_ : X) (_ : G) ↦ (1 : ℝ)) x B) =
        fun x : X ↦ ∑' g : G, B.indicator (1 : X → ℝ≥0∞) (g • x) := by
      ext x
      rw [horb_eq x, Measure.map_apply (hsmul_l x) hB,
        ← lintegral_indicator_one ((hsmul_l x) hB), lintegral_count]
      refine tsum_congr fun g ↦ ?_
      by_cases hg : g • x ∈ B <;> simp [hg]
    have : MeasurableConstSMul G X :=
      ⟨fun g ↦ hsmul.comp (measurable_const.prodMk measurable_id)⟩
    have htsum := lintegral_tsum (μ := μX.restrict F)
      (f := fun (g : G) (x : X) ↦ B.indicator (1 : X → ℝ≥0∞) (g • x)) fun g ↦
        ((measurable_const.indicator hB).comp
          (hsmul.comp (measurable_const.prodMk measurable_id))).aemeasurable
    rw [hinner, htsum, ← hF.lintegral_eq_tsum'' (B.indicator (1 : X → ℝ≥0∞)),
      lintegral_indicator_one hB]

/-- Stabilizer-normalized Jacobian weight `α(x, g) = |G_x|⁻¹` for a group `G` acting on a space
`X` (covering orbits of varying sizes as in Example 7). -/
noncomputable def stabilizerInvWeight (G : Type*) {X : Type*} [Group G]
    [MulAction G X] (x : X) (_ : G) : ℝ :=
  (Nat.card (MulAction.stabilizer G x) : ℝ)⁻¹

/-- `stabilizerInvWeight` is constant along each `G`-orbit because stabilizers of points in the
same orbit are conjugate subgroups of equal cardinality. -/
theorem stabilizerInvWeight_smul {G X : Type*} [Group G] [MulAction G X]
    (h g : G) (x : X) :
    stabilizerInvWeight G (h • x) g = stabilizerInvWeight G x (g * h) := by
  simp only [stabilizerInvWeight]
  congr 2
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective _ _ (MulAut.conj h).injective).symm.toEquiv

/-- On a finite discrete `G`-space `X`, `orbitMeasure Measure.count (stabilizerInvWeight G) x`
coincides with `Measure.count.restrict (MulAction.orbit G x)`. -/
theorem orbitMeasure_stabilizerInvWeight_eq {G X : Type*} [Group G] [Finite G] [Finite X]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MulAction G X] (x : X) :
    orbitMeasure Measure.count (stabilizerInvWeight G) x =
      Measure.count.restrict (MulAction.orbit G x) := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype X
  ext B _
  have hsmul : Measurable (· • x : G → X) := Measurable.of_discrete
  rw [orbitMeasure_def, Measure.map_apply hsmul MeasurableSet.of_discrete,
    withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count,
    tsum_fintype, Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.count_apply_finite _ (Set.toFinite _)]
  have hcard_pos : 0 < Nat.card (MulAction.stabilizer G x) := Nat.card_pos
  have hsum_orbit : ∀ z ∈ B ∩ MulAction.orbit G x,
      (∑ g ∈ Finset.univ.filter (fun g : G ↦ g • x = z),
        ENNReal.ofReal (stabilizerInvWeight G x g)) = 1 := by
    rintro z ⟨_, g₀, rfl⟩
    have hbij : Finset.card (Finset.univ.filter fun g : G ↦ g • x = g₀ • x) =
        Nat.card (MulAction.stabilizer G x) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := MulAction.stabilizer G x)]
      symm
      refine Finset.card_bij (fun (k : MulAction.stabilizer G x) _ ↦ g₀ * k.1)
        (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ Subtype.ext (mul_left_cancel heq))
        (fun g hg ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_smul]
        rw [k.2]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨⟨g₀⁻¹ * g, ?_⟩, Finset.mem_univ _, by group⟩
        rw [MulAction.mem_stabilizer_iff, mul_smul, hg, inv_smul_smul]
    simp only [stabilizerInvWeight]
    rw [Finset.sum_const, hbij, nsmul_eq_mul,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hcard_pos),
      ENNReal.ofReal_natCast, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hcard_pos.ne')
        (ENNReal.natCast_ne_top _)]
  have hpart : (∑ g : G, ((· • x) ⁻¹' B).indicator
      (fun g' ↦ ENNReal.ofReal (stabilizerInvWeight G x g')) g) =
      ∑ z ∈ (B ∩ MulAction.orbit G x).toFinset,
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ g • x = z),
          ENNReal.ofReal (stabilizerInvWeight G x g) := by
    rw [← Finset.sum_biUnion]
    · symm
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun g hg ↦ ?_
        simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_inter_iff, Finset.mem_filter,
          Finset.mem_univ, true_and] at hg
        obtain ⟨z, ⟨hzB, _⟩, rfl⟩ := hg
        simp [Set.mem_preimage, hzB]
      · intro g _ hnot
        simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_inter_iff, Finset.mem_filter,
          Finset.mem_univ, true_and, not_exists, not_and] at hnot
        have hgB : g • x ∉ B := fun hmem ↦ hnot (g • x) ⟨hmem, ⟨g, rfl⟩⟩ rfl
        simp [Set.mem_preimage, hgB]
    · intro z₁ _ z₂ _ hne
      refine Finset.disjoint_left.2 fun g hg₁ hg₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      exact hne (hg₁.symm.trans hg₂)
  rw [hpart, Finset.sum_congr rfl fun z hz ↦ hsum_orbit z (Set.mem_toFinset.1 hz),
    Finset.sum_const, nsmul_one]
  congr 2
  ext z
  simp

/-- Any finite group `G` acting on a finite discrete space `X` with an orbit-representative set
`F` (`∀ x, ∃! y, y ∈ F ∧ y ∈ orbit G x`) induces `IsOrbitDecomposition` for counting measure. -/
theorem isOrbitDecomposition_fintype_stabilizer
    {G X : Type*} [Group G] [Finite G] [Finite X]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]
    {F : Set X} (hF : ∀ x : X, ∃! y : X, y ∈ F ∧ y ∈ MulAction.orbit G x) :
    IsOrbitDecomposition G F Measure.count (Measure.count.restrict F) Measure.count
      (stabilizerInvWeight G) where
  measurable_smul := Measurable.of_discrete
  measurable_weight := Measurable.of_discrete
  weight_nonneg _ _ := inv_nonneg.2 (Nat.cast_nonneg _)
  weight_smul := stabilizerInvWeight_smul
  isMulRightInvariant := ⟨fun g ↦ by
    ext s _
    have hmul : Measurable (· * g : G → G) := Measurable.of_discrete
    rw [Measure.map_apply hmul MeasurableSet.of_discrete,
      ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_count,
      ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_count]
    exact Equiv.tsum_eq (Equiv.mulRight g) (s.indicator (1 : G → ℝ≥0∞))⟩
  null_compl := by
    rw [Measure.restrict_apply MeasurableSet.of_discrete]
    simp
  bind_eq := by
    classical
    cases nonempty_fintype G
    cases nonempty_fintype X
    ext B _
    have hm_orb : Measurable
        (orbitMeasure Measure.count (stabilizerInvWeight G) : X → Measure X) :=
      Measurable.of_discrete
    rw [Measure.bind_apply MeasurableSet.of_discrete hm_orb.aemeasurable]
    simp_rw [orbitMeasure_stabilizerInvWeight_eq]
    rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype,
      Measure.count_apply_finite _ (Set.toFinite _)]
    have hsum :
        (∑ y : X, F.indicator (fun x ↦ (Measure.count.restrict (MulAction.orbit G x)) B) y) =
          ∑ _z ∈ B.toFinset, (1 : ℝ≥0∞) := by
      trans ∑ y ∈ F.toFinset, ∑ _z ∈ (B ∩ MulAction.orbit G y).toFinset, (1 : ℝ≥0∞)
      · rw [← Finset.sum_subset (Finset.subset_univ F.toFinset)]
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hyF : y ∈ F := Set.mem_toFinset.1 hy
          rw [Set.indicator_of_mem hyF, Measure.restrict_apply MeasurableSet.of_discrete,
            Measure.count_apply_finite _ (Set.toFinite _), Finset.sum_const, nsmul_one]
          congr 2
          ext z
          simp
        · intro y _ hyF
          have hyF' : y ∉ F := fun h ↦ hyF (Set.mem_toFinset.2 h)
          simp [hyF']
      · rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext z
          simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_inter_iff]
          constructor
          · rintro ⟨_, _, hzB, _⟩
            exact hzB
          · intro hzB
            obtain ⟨y, ⟨hyF, hyorb⟩, _⟩ := hF z
            exact ⟨y, hyF, hzB, MulAction.mem_orbit_symm.1 hyorb⟩
        · intro y₁ hy₁ y₂ hy₂ hne
          refine Finset.disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
          have hy₁F : y₁ ∈ F := Set.mem_toFinset.1 hy₁
          have hy₂F : y₂ ∈ F := Set.mem_toFinset.1 hy₂
          simp only [Set.mem_toFinset, Set.mem_inter_iff] at hz₁ hz₂
          have h1 : y₁ ∈ F ∧ y₁ ∈ MulAction.orbit G z :=
            ⟨hy₁F, MulAction.mem_orbit_symm.1 hz₁.2⟩
          have h2 : y₂ ∈ F ∧ y₂ ∈ MulAction.orbit G z :=
            ⟨hy₂F, MulAction.mem_orbit_symm.1 hz₂.2⟩
          exact hne ((hF z).unique h1 h2)
    rw [hsum, Finset.sum_const, nsmul_one]
    congr 2
    ext z
    simp

/-- Any measurable equivalence `e : G × Z ≃ᵐ X` intertwining left multiplication on the first
factor with the `G`-action on `X` (`e (g * k, z) = g • e (k, z)`) induces `IsOrbitDecomposition`
for the pushforward product measure `(μG.prod μZ).map e` over transversal `e '' ({1} ×ˢ univ)`. -/
theorem isOrbitDecomposition_of_prod_measurableEquiv
    {G Z X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSpace Z] [MeasurableSpace X] [MulAction G X]
    {μG : Measure G} [SFinite μG] [μG.IsMulRightInvariant]
    (μZ : Measure Z) [SFinite μZ]
    (e : G × Z ≃ᵐ X) (he : ∀ (g k : G) (z : Z), e (g * k, z) = g • e (k, z))
    (h1 : MeasurableSet ({(1 : G)} : Set G)) :
    IsOrbitDecomposition G (e '' ({(1 : G)} ×ˢ (univ : Set Z)))
      ((μG.prod μZ).map e) (((Measure.dirac (1 : G)).prod μZ).map e) μG (fun _ _ ↦ 1) where
  measurable_smul := by
    have hfun : (fun p : G × X ↦ p.1 • p.2) =
        fun p : G × X ↦ e (p.1 * (e.symm p.2).1, (e.symm p.2).2) := by
      ext ⟨g, x⟩
      simpa using (he g (e.symm x).1 (e.symm x).2).symm
    rw [hfun]
    exact e.measurable.comp
      ((measurable_fst.mul (measurable_fst.comp (e.symm.measurable.comp measurable_snd))).prodMk
        (measurable_snd.comp (e.symm.measurable.comp measurable_snd)))
  measurable_weight := measurable_const
  weight_nonneg _ _ := zero_le_one
  weight_smul _ _ _ := rfl
  isMulRightInvariant := inferInstance
  null_compl := by
    have hmeas_im : MeasurableSet (e '' ({(1 : G)} ×ˢ (univ : Set Z))) :=
      e.measurableSet_image.2 (h1.prod MeasurableSet.univ)
    rw [Measure.map_apply e.measurable hmeas_im.compl]
    have hpre : e ⁻¹' (e '' ({(1 : G)} ×ˢ (univ : Set Z)))ᶜ = ({(1 : G)} ×ˢ (univ : Set Z))ᶜ := by
      rw [preimage_compl, Set.preimage_image_eq _ e.injective]
    rw [hpre]
    have hsub : ({(1 : G)} ×ˢ (univ : Set Z))ᶜ = ({(1 : G)}ᶜ : Set G) ×ˢ (univ : Set Z) := by
      ext ⟨g, z⟩; simp
    rw [hsub, Measure.prod_prod]
    simp [Measure.dirac_apply' (1 : G) h1.compl]
  bind_eq := by
    have hsmul_meas : Measurable fun p : G × X ↦ p.1 • p.2 := by
      have hfun : (fun p : G × X ↦ p.1 • p.2) =
          fun p : G × X ↦ e (p.1 * (e.symm p.2).1, (e.symm p.2).2) := by
        ext ⟨g, x⟩
        simpa using (he g (e.symm x).1 (e.symm x).2).symm
      rw [hfun]
      exact e.measurable.comp
        ((measurable_fst.mul (measurable_fst.comp (e.symm.measurable.comp measurable_snd))).prodMk
          (measurable_snd.comp (e.symm.measurable.comp measurable_snd)))
    have horb_meas : Measurable (orbitMeasure μG (fun (_ : X) (_ : G) ↦ (1 : ℝ))) := by
      refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
      have heq : (fun x : X ↦ orbitMeasure μG (fun (_ : X) (_ : G) ↦ (1 : ℝ)) x B) =
          fun x : X ↦ ∫⁻ g : G, B.indicator (1 : X → ℝ≥0∞) (g • x) ∂μG := by
        ext x
        have hx : Measurable (· • x : G → X) :=
          hsmul_meas.comp (measurable_id.prodMk measurable_const)
        simp only [orbitMeasure_def, ENNReal.ofReal_one]
        rw [show (fun _ : G ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
          Measure.map_apply hx hB, ← lintegral_indicator_one (hx hB)]
        refine lintegral_congr fun g ↦ ?_
        by_cases hg : g • x ∈ B <;> simp [hg]
      rw [heq]
      exact Measurable.lintegral_prod_left'
        ((measurable_const.indicator hB).comp hsmul_meas)
    ext B hB
    have horb_app : Measurable fun x : X ↦
        orbitMeasure μG (fun (_ : X) (_ : G) ↦ (1 : ℝ)) x B :=
      (Measure.measurable_coe hB).comp horb_meas
    have hf1 : Measurable fun x : G ↦
        ∫⁻ y : Z, orbitMeasure μG (fun (_ : X) (_ : G) ↦ (1 : ℝ)) (e (x, y)) B ∂μZ :=
      (horb_app.comp e.measurable).lintegral_prod_right'
    rw [Measure.bind_apply hB horb_meas.aemeasurable,
      lintegral_map horb_app e.measurable,
      lintegral_prod (fun a : G × Z ↦ orbitMeasure μG (fun (_ : X) (_ : G) ↦ (1 : ℝ)) (e a) B)
        (horb_app.comp e.measurable).aemeasurable,
      lintegral_dirac' (1 : G) hf1,
      Measure.map_apply e.measurable hB, ← lintegral_indicator_one (e.measurable hB)]
    have he_ind : ((e ⁻¹' B).indicator (1 : G × Z → ℝ≥0∞)) =
        fun a : G × Z ↦ B.indicator (1 : X → ℝ≥0∞) (e a) := rfl
    rw [he_ind, lintegral_prod_symm (fun a : G × Z ↦ B.indicator (1 : X → ℝ≥0∞) (e a))
      ((measurable_const.indicator hB).comp e.measurable).aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    have hz : Measurable (· • e (1, z) : G → X) :=
      hsmul_meas.comp (measurable_id.prodMk measurable_const)
    simp only [orbitMeasure_def, ENNReal.ofReal_one]
    rw [show (fun _ : G ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
      Measure.map_apply hz hB, ← lintegral_indicator_one (hz hB)]
    refine lintegral_congr fun g ↦ ?_
    have hgz : g • e (1, z) = e (g, z) := by simpa using (he g 1 z).symm
    by_cases hgB : e (g, z) ∈ B <;> simp [Set.mem_preimage, hgz, hgB]

end OrbitConstructors

/-! ### Transversal measurability of orbit measures and orbit moments -/

section OrbitMeasurability

/-- Automatic measurability of `x ↦ orbitMeasure μG α x` for any `[SFinite μG]` under
`IsOrbitDecomposition`. -/
theorem IsOrbitDecomposition.measurable_orbitMeasure
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α) :
    Measurable (orbitMeasure μG α) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have heq : (fun x : X ↦ orbitMeasure μG α x B) =
      fun x : X ↦ ∫⁻ g : G, B.indicator 1 (g • x) * ENNReal.ofReal (α x g) ∂μG := by
    ext x
    have hx : Measurable (· • x : G → X) := hdec.measurable_smul_left x
    rw [orbitMeasure_def, Measure.map_apply hx hB, withDensity_apply _ (hx hB),
      ← lintegral_indicator (hx hB)]
    refine lintegral_congr fun g ↦ ?_
    by_cases hg : g • x ∈ B <;> simp [Set.mem_preimage, hg]
  rw [heq]
  have hprod : Measurable fun p : G × X ↦
      B.indicator 1 (p.1 • p.2) * ENNReal.ofReal (α p.2 p.1) :=
    ((measurable_const.indicator hB).comp hdec.measurable_smul).mul
      (hdec.measurable_weight.comp measurable_swap).ennreal_ofReal
  exact hprod.lintegral_prod_left'

/-- Measurability of `orbitDensity (orbitMeasure μG α) q` for any `[SFinite μG]` under
`IsOrbitDecomposition`. -/
theorem IsOrbitDecomposition.measurable_orbitDensity
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α) {q : X → ℝ} (hq_meas : Measurable q) :
    Measurable (orbitDensity (orbitMeasure μG α) q) := by
  have hrew : orbitDensity (orbitMeasure μG α) q =
      fun x ↦ ∫ g : G, q (g • x) * α x g ∂μG := by
    ext x
    rw [orbitDensity_def]
    exact integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hq_meas.aestronglyMeasurable
  rw [hrew]
  have hprod : Measurable fun p : G × X ↦ q (p.1 • p.2) * α p.2 p.1 :=
    (hq_meas.comp hdec.measurable_smul).mul (hdec.measurable_weight.comp measurable_swap)
  exact hprod.stronglyMeasurable.integral_prod_left'.measurable

/-- Measurability of `orbitMean (orbitMeasure μG α) q f` for any `[SFinite μG]` under
`IsOrbitDecomposition`. -/
theorem IsOrbitDecomposition.measurable_orbitMean
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α) {q : X → ℝ} (hq_meas : Measurable q)
    {f : X → E} (hf_meas : Measurable f) :
    Measurable (orbitMean (orbitMeasure μG α) q f) := by
  have hdens : Measurable (orbitDensity (orbitMeasure μG α) q) :=
    hdec.measurable_orbitDensity hq_meas
  have hnum : (fun x ↦ ∫ z, q z • f z ∂orbitMeasure μG α x) =
      fun x ↦ ∫ g : G, α x g • (q (g • x) • f (g • x)) ∂μG := by
    ext x
    have hqf : Measurable fun z ↦ q z • f z := hq_meas.smul hf_meas
    exact integral_orbitMeasure (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hqf.aestronglyMeasurable
  have hnum_meas : Measurable fun x ↦ ∫ z, q z • f z ∂orbitMeasure μG α x := by
    rw [hnum]
    have hprod : Measurable fun p : G × X ↦ α p.2 p.1 • (q (p.1 • p.2) • f (p.1 • p.2)) :=
      (hdec.measurable_weight.comp measurable_swap).smul
        ((hq_meas.smul hf_meas).comp hdec.measurable_smul)
    exact hprod.stronglyMeasurable.integral_prod_left'.measurable
  have hdef : orbitMean (orbitMeasure μG α) q f =
      fun x ↦ (orbitDensity (orbitMeasure μG α) q x)⁻¹ •
        ∫ z, q z • f z ∂orbitMeasure μG α x := by
    ext x; exact orbitMean_def _ _ _ _
  rw [hdef]
  exact hdens.inv.smul hnum_meas

/-- Measurability of `orbitVariance (orbitMeasure μG α) q f` for any `[SFinite μG]` under
`IsOrbitDecomposition`. -/
theorem IsOrbitDecomposition.measurable_orbitVariance
    {G X E : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α) {q : X → ℝ} (hq_meas : Measurable q)
    {f : X → E} (hf_meas : Measurable f) :
    Measurable (orbitVariance (orbitMeasure μG α) q f) := by
  have hdens : Measurable (orbitDensity (orbitMeasure μG α) q) :=
    hdec.measurable_orbitDensity hq_meas
  have hmean : Measurable (orbitMean (orbitMeasure μG α) q f) :=
    hdec.measurable_orbitMean hq_meas hf_meas
  have hint_eq : (fun x ↦
      ∫ z, q z * ‖orbitMean (orbitMeasure μG α) q f x - f z‖ ^ 2 ∂orbitMeasure μG α x) =
      fun x ↦ ∫ g : G,
        q (g • x) * ‖orbitMean (orbitMeasure μG α) q f x - f (g • x)‖ ^ 2 * α x g ∂μG := by
    ext x
    have hm_x : Measurable fun z ↦
        q z * ‖orbitMean (orbitMeasure μG α) q f x - f z‖ ^ 2 :=
      hq_meas.mul ((measurable_const.sub hf_meas).norm.pow_const 2)
    exact integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
      (hdec.weight_nonneg x) hm_x.aestronglyMeasurable
  have hint_meas : Measurable fun x ↦
      ∫ z, q z * ‖orbitMean (orbitMeasure μG α) q f x - f z‖ ^ 2 ∂orbitMeasure μG α x := by
    rw [hint_eq]
    have hprod : Measurable fun p : G × X ↦
        q (p.1 • p.2) * ‖orbitMean (orbitMeasure μG α) q f p.2 - f (p.1 • p.2)‖ ^ 2 *
          α p.2 p.1 :=
      (((hq_meas.comp hdec.measurable_smul).mul
        (((hmean.comp measurable_snd).sub
          (hf_meas.comp hdec.measurable_smul)).norm.pow_const 2)).mul
        (hdec.measurable_weight.comp measurable_swap))
    exact hprod.stronglyMeasurable.integral_prod_left'.measurable
  have hdef : orbitVariance (orbitMeasure μG α) q f =
      fun x ↦ (orbitDensity (orbitMeasure μG α) q x)⁻¹ *
        ∫ z, q z * ‖orbitMean (orbitMeasure μG α) q f x - f z‖ ^ 2 ∂orbitMeasure μG α x := by
    ext x; exact orbitVariance_def _ _ _ _
  rw [hdef]
  exact hdens.inv.mul hint_meas

end OrbitMeasurability

end Papers.arxiv_2510_21691
