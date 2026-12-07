module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13825.Approximation
public import Papers.arxiv_2608_13825.ReferenceControl
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reference Histogram Approximation and Illustrative Evaluations

This module formalizes the finite-dimensional histogram projection scheme and concrete
initial-state evaluations for the illustrative saturated controlled reference model on
$\mathcal{X} = [0, 1]$ and $\mathcal{U} = \{-1, 0, 1\}$ from Section 8.6–8.7 of
`arXiv:2608.13825v1` under standard Lean axioms:

- Threshold-splitting uniform histogram partitions on $(0, \underline{x}]$ and $(\underline{x}, 1)$
  preserving the boundary atoms $\{0\}$ and $\{1\}$ exactly (`refHistPartition`, `refHistScheme`,
  `refHistScheme_proj_obs0`, `refHistScheme_proj_obs3`, `refHistCell_diam_le`), together with the
  approximate dynamic-programming model `refApproxDP`.
- Initial smooth belief $\pi_0 = \mathrm{Unif}[0.45, 0.75] \subset O_3$ (`refInitBelief`,
  `refInitInfoState`), exact initial filtered costs ($g(I_0, 0) = 3/400$, $g(I_0, \pm 1) =
  23/400$), exact initial boundary masses and $u = 1$ transition probabilities ($\vartheta_1 =
  \vartheta_4 = 0$, $\vartheta_2(I_0, 1) = 0$, $\vartheta_3(I_0, 1) = 1$), strict interior branch
  positivity for $u \in \{-1, 0\}$, and full trajectory-space instantiation of
  `BasicModelAssumptions` (`refModelAssumptions`, `refConstZeroAssumptions`).

## Main declarations

* `Papers.arxiv_2608_13825.refGridSize`, `Papers.arxiv_2608_13825.refHistCellCount`,
  `Papers.arxiv_2608_13825.refHistCell`, `Papers.arxiv_2608_13825.refDomMeasureOfObs`,
  `Papers.arxiv_2608_13825.iUnion_refHistCell_eq_obsClass`,
  `Papers.arxiv_2608_13825.refHistPartition`, `Papers.arxiv_2608_13825.refHistScheme`,
  `Papers.arxiv_2608_13825.refApproxDP`.
* `Papers.arxiv_2608_13825.refInitBelief`, `Papers.arxiv_2608_13825.refInitInfoState`,
  `Papers.arxiv_2608_13825.integral_refInitBelief_sq_sub_target`,
  `Papers.arxiv_2608_13825.filteredCost_refInitInfoState_zero`,
  `Papers.arxiv_2608_13825.refObsProb_refInitBelief_posOne_two`,
  `Papers.arxiv_2608_13825.refObsProb_refInitBelief_interior_pos`,
  `Papers.arxiv_2608_13825.refModelAssumptions`,
  `Papers.arxiv_2608_13825.refConstZeroAssumptions`,
  `Papers.arxiv_2608_13825.refNullFrontierSet`,
  `Papers.arxiv_2608_13825.refPrimitiveContinuityConditionsOn`,
  `Papers.arxiv_2608_13825.hasUniformBranchLowerBound_refInit`.

## Source correspondence

* Section 8.6 (,
  , ,
  , `arXiv:2608.13825v1`).
* Section 8.7 (,
  , , Table 2,
  `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma refThreshold_eq : refThreshold = 35 / 100 := rfl
private lemma refA_eq : refA = 85 / 100 := rfl
private lemma refB_eq : refB = 12 / 100 := rfl
private lemma refBeta0_eq (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refBeta0 μ u = ∫ x, refLowerAtom x u ∂(μ : Measure RefState) := rfl
private lemma refBeta1_eq (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refBeta1 μ u = ∫ x, refUpperAtom x u ∂(μ : Measure RefState) := rfl
private lemma refLowerAtom_eq (x : RefState) (u : RefAction) :
    refLowerAtom x u = refNoiseCDF (-refMean x u) := rfl
private lemma refUpperAtom_eq (x : RefState) (u : RefAction) :
    refUpperAtom x u = 1 - refNoiseCDF (1 - refMean x u) := rfl
private lemma refInteriorDensity_eq (y x : RefState) (u : RefAction) :
    refInteriorDensity y x u = refNoiseDensity ((y : ℝ) - refMean x u) := rfl

/-! ### Splitting histogram approximation preserving boundary atoms -/

/-- Effective grid resolution $\max\{1, N\}$ so that `N ∈ {10, 20, 40, 80}` matches verbatim. -/
def refGridSize (N : ℕ) : ℕ := if N = 0 then 1 else N

theorem refGridSize_pos (N : ℕ) : 0 < refGridSize N := by
  dsimp [refGridSize]; split_ifs with h <;> omega

/-- Number of histogram cells per nonempty observable class $O_1, O_2, O_3, O_4$ at grid
resolution `N`. -/
noncomputable def refHistCellCount (N : ℕ) (j : NonemptyObsClass refPartition) : ℕ :=
  match j.1 with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Nat.ceil (refThreshold * (refGridSize N : ℝ))
  | ⟨2, _⟩ => refGridSize N - Nat.floor (refThreshold * (refGridSize N : ℝ))
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1

theorem refHistCellCount_pos (N : ℕ) (j : NonemptyObsClass refPartition) :
    0 < refHistCellCount N j := by
  have hM : (0 : ℝ) < refGridSize N := Nat.cast_pos.mpr (refGridSize_pos N)
  have hth0 : 0 < refThreshold := by rw [refThreshold_eq]; norm_num
  have hth1 : refThreshold < 1 := by rw [refThreshold_eq]; norm_num
  rcases refObs_cases j with rfl | rfl | rfl | rfl
  · exact Nat.one_pos
  · exact Nat.ceil_pos.mpr (mul_pos hth0 hM)
  · dsimp [refHistCellCount, val_refObs2]
    have hfl : (Nat.floor (refThreshold * (refGridSize N : ℝ)) : ℝ) < refGridSize N :=
      (Nat.floor_le (mul_pos hth0 hM).le).trans_lt (by nlinarith)
    have hfl_nat : Nat.floor (refThreshold * (refGridSize N : ℝ)) < refGridSize N := by
      exact_mod_cast hfl
    omega
  · exact Nat.one_pos

/-- Classwise histogram cells splitting at $\underline{x} = 0.35$ and preserving $\{0\}, \{1\}$
exactly. -/
noncomputable def refHistCell (N : ℕ) (j : NonemptyObsClass refPartition)
    (ℓ : Fin (refHistCellCount N j)) : Set RefState :=
  let M : ℝ := (refGridSize N : ℝ)
  if j = refObs0 then {refZero}
  else if j = refObs1 then
    {y : RefState | (ℓ.1 : ℝ) / M < y.1 ∧ y.1 ≤ min (((ℓ.1 + 1 : ℕ) : ℝ) / M) refThreshold}
  else if j = refObs2 then
    let k₀ := Nat.floor (refThreshold * M)
    {y : RefState | max (((k₀ + ℓ.1 : ℕ) : ℝ) / M) refThreshold < y.1 ∧
      y.1 ≤ ((k₀ + ℓ.1 + 1 : ℕ) : ℝ) / M ∧ y.1 < 1}
  else {refOne}

/-- Classwise dominating measure indexed by `NonemptyObsClass refPartition`. -/
noncomputable def refDomMeasureOfObs (j : NonemptyObsClass refPartition) : Measure RefState :=
  match j.1 with
  | ⟨0, _⟩ => refDomMeasure 0
  | ⟨1, _⟩ => refDomMeasure 1
  | ⟨2, _⟩ => refDomMeasure 2
  | ⟨3, _⟩ => refDomMeasure 3
  | ⟨4, _⟩ => refDomMeasure 0

private lemma exists_nat_lt_and_le_ref {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ k : Fin M, (k.1 : ℝ) / M < u ∧ u ≤ ((k.1 + 1 : ℕ) : ℝ) / M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let m : ℕ := ⌈u * M⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈u * M⌉₊ := Nat.ceil_pos.mpr (mul_pos hu0 hM_pos)
  have hceil_le : ⌈u * M⌉₊ ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hm_succ : m + 1 = ⌈u * M⌉₊ := by omega
  refine ⟨⟨m, by omega⟩, (div_lt_iff₀ hM_pos).mpr ?_,
    (le_div_iff₀ hM_pos).mpr (hm_succ ▸ Nat.le_ceil _)⟩
  have hcast : (m : ℝ) = (⌈u * M⌉₊ : ℝ) - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) hm_succ; push_cast at this; linarith
  linarith [Nat.ceil_lt_add_one (mul_pos hu0 hM_pos).le]

private lemma refLeb_Ioc_eq_ref {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    refLeb {x : RefState | a < x.1 ∧ x.1 ≤ b} = ENNReal.ofReal (b - a) := by
  rw [refLeb_apply, show Subtype.val '' {x : RefState | a < x.1 ∧ x.1 ≤ b} = Set.Ioc a b by
    ext z; exact ⟨fun ⟨_, hy, hz⟩ ↦ hz ▸ hy,
      fun hz ↦ ⟨⟨z, ha.trans hz.1.le, hz.2.trans hb⟩, hz, rfl⟩⟩, Real.volume_Ioc]

private lemma refLeb_Ioo_eq_ref {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    refLeb {x : RefState | a < x.1 ∧ x.1 < b} = ENNReal.ofReal (b - a) := by
  rw [refLeb_apply, show Subtype.val '' {x : RefState | a < x.1 ∧ x.1 < b} = Set.Ioo a b by
    ext z; exact ⟨fun ⟨_, hy, hz⟩ ↦ hz ▸ hy,
      fun hz ↦ ⟨⟨z, ha.trans hz.1.le, hz.2.le.trans hb⟩, hz, rfl⟩⟩, Real.volume_Ioo]

private lemma refObs1_ne_0 : refObs1 ≠ refObs0 := fun h ↦ by cases congrArg (fun k ↦ k.1.1) h
private lemma refObs2_ne_0 : refObs2 ≠ refObs0 := fun h ↦ by cases congrArg (fun k ↦ k.1.1) h
private lemma refObs2_ne_1 : refObs2 ≠ refObs1 := fun h ↦ by cases congrArg (fun k ↦ k.1.1) h
private lemma refObs3_ne_0 : refObs3 ≠ refObs0 := fun h ↦ by cases congrArg (fun k ↦ k.1.1) h
private lemma refObs3_ne_1 : refObs3 ≠ refObs1 := fun h ↦ by cases congrArg (fun k ↦ k.1.1) h
private lemma refObs3_ne_2 : refObs3 ≠ refObs2 := fun h ↦ by cases congrArg (fun k ↦ k.1.1) h

/-- Exact union cover $\bigcup_\ell C_{N,j,\ell} = O_j$ for `refHistCell`. -/
theorem iUnion_refHistCell_eq_obsClass (N : ℕ) (j : NonemptyObsClass refPartition) :
    (⋃ ℓ : Fin (refHistCellCount N j), refHistCell N j ℓ) = refPartition.obsClass j.1 := by
  have hM_nat : 0 < refGridSize N := refGridSize_pos N
  have hM : (0 : ℝ) < refGridSize N := Nat.cast_pos.mpr hM_nat
  rcases refObs_cases j with rfl | rfl | rfl | rfl
  · have : Nonempty (Fin (refHistCellCount N refObs0)) := ⟨⟨0, refHistCellCount_pos N refObs0⟩⟩
    rw [val_refObs0, refPartition_obsClass_zero]; ext y; simp [refHistCell]
  · ext y
    have hcell : ∀ ℓ, refHistCell N refObs1 ℓ =
        {x : RefState | (ℓ.1 : ℝ) / refGridSize N < x.1 ∧
          x.1 ≤ min (((ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N) refThreshold} := fun ℓ ↦ by
      simp only [refHistCell, refObs1_ne_0, ↓reduceIte]
    simp_rw [hcell, Set.mem_iUnion, val_refObs1, refPartition_obsClass_one]
    refine ⟨fun ⟨ℓ, h1, h2⟩ ↦ ⟨lt_of_le_of_lt (by positivity) h1, h2.trans (min_le_right _ _)⟩,
      fun ⟨hy0, hyth⟩ ↦ ?_⟩
    obtain ⟨k, hk1, hk2⟩ := exists_nat_lt_and_le_ref hM_nat hy0 (y.2.2)
    have hkl : (k.1 : ℝ) < refThreshold * refGridSize N :=
      (div_lt_iff₀ hM).mp (hk1.trans_le hyth)
    have hk_lt : k.1 < Nat.ceil (refThreshold * refGridSize N) := Nat.lt_ceil.mpr hkl
    exact ⟨⟨k.1, hk_lt⟩, hk1, le_min hk2 hyth⟩
  · ext y
    let k₀ := Nat.floor (refThreshold * refGridSize N)
    have hcell : ∀ ℓ, refHistCell N refObs2 ℓ =
        {x : RefState | max (((k₀ + ℓ.1 : ℕ) : ℝ) / refGridSize N) refThreshold < x.1 ∧
          x.1 ≤ ((k₀ + ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N ∧ x.1 < 1} := fun ℓ ↦ by
      simp only [refHistCell, refObs2_ne_0, refObs2_ne_1, ↓reduceIte]; rfl
    simp_rw [hcell, Set.mem_iUnion, val_refObs2, refPartition_obsClass_two]
    refine ⟨fun ⟨ℓ, h1, _, h3⟩ ↦ ⟨(le_max_right _ _).trans_lt h1, h3⟩, fun ⟨hyth, hy1⟩ ↦ ?_⟩
    obtain ⟨k, hk1, hk2⟩ := exists_nat_lt_and_le_ref hM_nat
      (lt_trans (by rw [refThreshold_eq]; norm_num) hyth) hy1.le
    have hlt_fl : refThreshold * refGridSize N < ((k.1 + 1 : ℕ) : ℝ) :=
      (lt_div_iff₀ hM).mp (hyth.trans_le hk2)
    have hk_ge : k₀ ≤ k.1 := by
      by_contra hlt; push Not at hlt
      have : ((k.1 + 1 : ℕ) : ℝ) ≤ refThreshold * refGridSize N :=
        (by exact_mod_cast hlt : ((k.1 + 1 : ℕ) : ℝ) ≤ k₀).trans
          (Nat.floor_le (by rw [refThreshold_eq]; positivity))
      linarith
    have hbound : k.1 - k₀ < refHistCellCount N refObs2 := by
      change k.1 - k₀ < refGridSize N - k₀; omega
    refine ⟨⟨k.1 - k₀, hbound⟩, max_lt ?_ hyth, ?_, hy1⟩
    · have : k₀ + (k.1 - k₀) = k.1 := by omega
      simpa [this] using hk1
    · have : k₀ + (k.1 - k₀) + 1 = k.1 + 1 := by omega
      simpa [this] using hk2
  · have : Nonempty (Fin (refHistCellCount N refObs3)) := ⟨⟨0, refHistCellCount_pos N refObs3⟩⟩
    have hcell : ∀ ℓ, refHistCell N refObs3 ℓ = {refOne} := fun ℓ ↦ by
      simp only [refHistCell, refObs3_ne_0, refObs3_ne_1, refObs3_ne_2, ↓reduceIte]
    rw [val_refObs3, refPartition_obsClass_three]; ext y; simp [hcell]

/-- Concrete `ClassHistogramPartition` for the reference model at resolution `N`. -/
noncomputable def refHistPartition (N : ℕ) (j : NonemptyObsClass refPartition) :
    ClassHistogramPartition refPartition j (refDomMeasureOfObs j) (refHistCellCount N j) where
  cell := refHistCell N j
  measurableSet_cell ℓ := by
    dsimp [refHistCell]; split_ifs
    · exact measurableSet_singleton refZero
    · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)
    · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
        ((measurableSet_le measurable_subtype_coe measurable_const).inter
          (measurableSet_lt measurable_subtype_coe measurable_const))
    · exact measurableSet_singleton refOne
  cell_subset_obsClass ℓ _ hx := iUnion_refHistCell_eq_obsClass N j ▸ Set.mem_iUnion.mpr ⟨ℓ, hx⟩
  pairwiseDisjoint_cell ℓ₁ ℓ₂ hne := by
    have hM : (0 : ℝ) < refGridSize N := Nat.cast_pos.mpr (refGridSize_pos N)
    wlog hlt : ℓ₁.1 < ℓ₂.1 generalizing ℓ₁ ℓ₂
    · exact (this ℓ₂ ℓ₁ hne.symm
        (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm))).symm
    rcases refObs_cases j with rfl | rfl | rfl | rfl
    · exact absurd hlt (by have := ℓ₁.2; have := ℓ₂.2; change _ < 1 at this; omega)
    · refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      simp only [refHistCell, refObs1_ne_0, ↓reduceIte] at hy1 hy2
      have hdiv : ((ℓ₁.1 + 1 : ℕ) : ℝ) / refGridSize N ≤ (ℓ₂.1 : ℝ) / refGridSize N :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hM.le
      linarith [hy1.2, min_le_left (((ℓ₁.1 + 1 : ℕ) : ℝ) / refGridSize N) refThreshold, hy2.1]
    · refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      simp only [refHistCell, refObs2_ne_0, refObs2_ne_1, ↓reduceIte] at hy1 hy2
      let k₀ := Nat.floor (refThreshold * refGridSize N)
      have hdiv : ((k₀ + ℓ₁.1 + 1 : ℕ) : ℝ) / refGridSize N ≤
          ((k₀ + ℓ₂.1 : ℕ) : ℝ) / refGridSize N :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k₀ + ℓ₁.1 + 1 ≤ k₀ + ℓ₂.1)) hM.le
      have hle_max := le_max_left (((k₀ + ℓ₂.1 : ℕ) : ℝ) / refGridSize N) refThreshold
      linarith [hy1.2.1, hy2.1]
    · exact absurd hlt (by have := ℓ₁.2; have := ℓ₂.2; change _ < 1 at this; omega)
  measure_cell_pos ℓ := by
    have hM_nat : 0 < refGridSize N := refGridSize_pos N
    have hM : (0 : ℝ) < refGridSize N := Nat.cast_pos.mpr hM_nat
    rcases refObs_cases j with rfl | rfl | rfl | rfl
    · simp [refDomMeasureOfObs, refHistCell]
    · have hcell : refHistCell N refObs1 ℓ =
          {y : RefState | (ℓ.1 : ℝ) / refGridSize N < y.1 ∧
            y.1 ≤ min (((ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N) refThreshold} := by
        simp only [refHistCell, refObs1_ne_0, ↓reduceIte]
      have hsub : refHistCell N refObs1 ℓ ⊆ refPartition.obsClass 1 := by
        intro y hy; rw [hcell] at hy
        rw [refPartition_obsClass_one]
        exact ⟨lt_of_le_of_lt (by positivity) hy.1, hy.2.trans (min_le_right _ _)⟩
      have ha_lt : (ℓ.1 : ℝ) / refGridSize N <
          min (((ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N) refThreshold := by
        refine lt_min (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ.1) hM) ?_
        have hlt_ceil : ℓ.1 < Nat.ceil (refThreshold * refGridSize N) := ℓ.2
        exact (div_lt_iff₀ hM).mpr (Nat.lt_ceil.mp hlt_ceil)
      have hb_le : min (((ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N) refThreshold ≤ 1 :=
        (min_le_right _ _).trans (by rw [refThreshold_eq]; norm_num)
      rw [show refDomMeasureOfObs refObs1 = refLeb.restrict (refPartition.obsClass 1) from rfl,
        Measure.restrict_apply (by rw [hcell]; exact (measurableSet_lt measurable_const
          measurable_subtype_coe).inter (measurableSet_le measurable_subtype_coe measurable_const)),
        Set.inter_eq_self_of_subset_left hsub, hcell, refLeb_Ioc_eq_ref (by positivity) hb_le]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)
    · have hcell : refHistCell N refObs2 ℓ =
          {y : RefState | max (((Nat.floor (refThreshold * refGridSize N) + ℓ.1 : ℕ) : ℝ) /
              refGridSize N) refThreshold < y.1 ∧
            y.1 ≤ ((Nat.floor (refThreshold * refGridSize N) + ℓ.1 + 1 : ℕ) : ℝ) /
              refGridSize N ∧ y.1 < 1} := by
        simp only [refHistCell, refObs2_ne_0, refObs2_ne_1, ↓reduceIte]
      let k₀ := Nat.floor (refThreshold * refGridSize N)
      let a : ℝ := max (((k₀ + ℓ.1 : ℕ) : ℝ) / refGridSize N) refThreshold
      let b : ℝ := ((k₀ + ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N
      have hℓ_lt : ℓ.1 < refGridSize N - k₀ := ℓ.2
      have hk_le : k₀ + ℓ.1 + 1 ≤ refGridSize N := by omega
      have hb_le : b ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast hk_le)
      have ha_lt_b : a < b := by
        refine max_lt (div_lt_div_of_pos_right
          (by exact_mod_cast (by omega : k₀ + ℓ.1 < k₀ + ℓ.1 + 1)) hM) ?_
        rw [lt_div_iff₀ hM]
        exact (Nat.lt_floor_add_one (refThreshold * refGridSize N)).trans_le
          (by exact_mod_cast (by omega : k₀ + 1 ≤ k₀ + ℓ.1 + 1))
      have ha0 : 0 ≤ a := le_trans (by rw [refThreshold_eq]; norm_num) (le_max_right _ _)
      have hsub : refHistCell N refObs2 ℓ ⊆ refPartition.obsClass 2 := by
        intro y hy; rw [hcell] at hy
        rw [refPartition_obsClass_two]
        exact ⟨(le_max_right _ _).trans_lt hy.1, hy.2.2⟩
      have hIoo_sub : {y : RefState | a < y.1 ∧ y.1 < b} ⊆ refHistCell N refObs2 ℓ := by
        intro y hy; rw [hcell]; exact ⟨hy.1, hy.2.le, hy.2.trans_le hb_le⟩
      have hm_meas : MeasurableSet (refHistCell N refObs2 ℓ) := by
        rw [hcell]
        exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
          ((measurableSet_le measurable_subtype_coe measurable_const).inter
            (measurableSet_lt measurable_subtype_coe measurable_const))
      rw [show refDomMeasureOfObs refObs2 = refLeb.restrict (refPartition.obsClass 2) from rfl,
        Measure.restrict_apply hm_meas, Set.inter_eq_self_of_subset_left hsub]
      refine lt_of_lt_of_le ?_ (measure_mono hIoo_sub)
      rw [refLeb_Ioo_eq_ref ha0 hb_le]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt_b)
    · simp [refDomMeasureOfObs, refHistCell, refObs3_ne_0, refObs3_ne_1, refObs3_ne_2]
  measure_cell_lt_top ℓ := by
    rcases refObs_cases j with rfl | rfl | rfl | rfl
    · change (refDomMeasure 0) _ < ⊤; rw [refDomMeasure_zero]; exact measure_lt_top _ _
    · change (refDomMeasure 1) _ < ⊤; rw [refDomMeasure_one]; exact measure_lt_top _ _
    · change (refDomMeasure 2) _ < ⊤; rw [refDomMeasure_two]; exact measure_lt_top _ _
    · change (refDomMeasure 3) _ < ⊤; rw [refDomMeasure_three]; exact measure_lt_top _ _
  ae_cover_obsClass := by rw [iUnion_refHistCell_eq_obsClass, Set.sdiff_self, measure_empty]

/-- Bundled histogram `ClassProjectionScheme` for the reference model. -/
noncomputable def refHistScheme : ClassProjectionScheme refPartition :=
  histClassProjectionScheme refDomMeasureOfObs refHistPartition refHistCellCount_pos

/-- Boundary atom preservation on $O_1 = \{0\}$: $\Pi_{N,1}\mu = \delta_0$. -/
theorem refHistScheme_proj_obs0 (N : ℕ) (μ : ProbabilityMeasure RefState) :
    (refHistScheme.proj N refObs0 μ : Measure RefState) = Measure.dirac refZero := by
  have hm_dirac :
      (normHistCellMeasure (refHistPartition N refObs0) ⟨0, refHistCellCount_pos N refObs0⟩ :
        Measure RefState) = Measure.dirac refZero := by
    ext S hS
    rw [normHistCellMeasure_toMeasure_apply _ _ hS]
    change (refDomMeasure 0) (S ∩ {refZero}) / (refDomMeasure 0) {refZero} = _
    rw [refDomMeasure_zero, Measure.dirac_apply_of_mem (mem_singleton refZero), div_one]
    by_cases h0 : refZero ∈ S <;> simp [h0, Measure.dirac_apply' _ hS]
  have hmem := histProjection_mem_histogramFamily (refHistPartition N refObs0)
    (refHistCellCount_pos N refObs0) μ
  change histProjection (refHistPartition N refObs0) (refHistCellCount_pos N refObs0) μ ∈ _ at hmem
  rcases hmem with ⟨w, _, hw_sum, hν⟩
  let ℓ₀ : Fin (refHistCellCount N refObs0) := ⟨0, refHistCellCount_pos N refObs0⟩
  have huniq : ∀ ℓ : Fin (refHistCellCount N refObs0), ℓ = ℓ₀ := fun ℓ ↦
    Fin.ext (Nat.lt_one_iff.mp (ℓ.2 : ℓ.1 < 1))
  have hw0 : w ℓ₀ = 1 := by
    simpa [Finset.sum_eq_single_of_mem ℓ₀ (Finset.mem_univ ℓ₀) fun b _ hb ↦ absurd (huniq b) hb]
      using hw_sum
  change (histProjection (refHistPartition N refObs0)
    (refHistCellCount_pos N refObs0) μ : Measure RefState) = _
  rw [hν, Finset.sum_eq_single_of_mem ℓ₀ (Finset.mem_univ ℓ₀) fun b _ hb ↦ absurd (huniq b) hb,
    hw0, ENNReal.ofReal_one, one_smul, hm_dirac]

/-- Boundary atom preservation on $O_4 = \{1\}$: $\Pi_{N,4}\mu = \delta_1$. -/
theorem refHistScheme_proj_obs3 (N : ℕ) (μ : ProbabilityMeasure RefState) :
    (refHistScheme.proj N refObs3 μ : Measure RefState) = Measure.dirac refOne := by
  have hm_dirac :
      (normHistCellMeasure (refHistPartition N refObs3) ⟨0, refHistCellCount_pos N refObs3⟩ :
        Measure RefState) = Measure.dirac refOne := by
    ext S hS
    rw [normHistCellMeasure_toMeasure_apply _ _ hS]
    change (refDomMeasure 3) (S ∩ {refOne}) / (refDomMeasure 3) {refOne} = _
    rw [refDomMeasure_three, Measure.dirac_apply_of_mem (mem_singleton refOne), div_one]
    by_cases h1 : refOne ∈ S <;> simp [h1, Measure.dirac_apply' _ hS]
  have hmem := histProjection_mem_histogramFamily (refHistPartition N refObs3)
    (refHistCellCount_pos N refObs3) μ
  change histProjection (refHistPartition N refObs3) (refHistCellCount_pos N refObs3) μ ∈ _ at hmem
  rcases hmem with ⟨w, _, hw_sum, hν⟩
  let ℓ₀ : Fin (refHistCellCount N refObs3) := ⟨0, refHistCellCount_pos N refObs3⟩
  have huniq : ∀ ℓ : Fin (refHistCellCount N refObs3), ℓ = ℓ₀ := fun ℓ ↦
    Fin.ext (Nat.lt_one_iff.mp (ℓ.2 : ℓ.1 < 1))
  have hw0 : w ℓ₀ = 1 := by
    simpa [Finset.sum_eq_single_of_mem ℓ₀ (Finset.mem_univ ℓ₀) fun b _ hb ↦ absurd (huniq b) hb]
      using hw_sum
  change (histProjection (refHistPartition N refObs3)
    (refHistCellCount_pos N refObs3) μ : Measure RefState) = _
  rw [hν, Finset.sum_eq_single_of_mem ℓ₀ (Finset.mem_univ ℓ₀) fun b _ hb ↦ absurd (huniq b) hb,
    hw0, ENNReal.ofReal_one, one_smul, hm_dirac]

/-- Every interior cell $C_{N,j,\ell}$ in $O_2$ or $O_3$ has diameter at most
$\Delta_N = 1 / \mathrm{refGridSize}\; N$. -/
theorem refHistCell_diam_le (N : ℕ) (j : NonemptyObsClass refPartition)
    (ℓ : Fin (refHistCellCount N j)) {x y : RefState} (hx : x ∈ refHistCell N j ℓ)
    (hy : y ∈ refHistCell N j ℓ) : |(x : ℝ) - (y : ℝ)| ≤ 1 / (refGridSize N : ℝ) := by
  have hM : (0 : ℝ) < refGridSize N := Nat.cast_pos.mpr (refGridSize_pos N)
  rcases refObs_cases j with rfl | rfl | rfl | rfl
  · simp only [refHistCell, ↓reduceIte, mem_singleton_iff] at hx hy
    rw [hx, hy, sub_self, abs_zero]; positivity
  · simp only [refHistCell, refObs1_ne_0, ↓reduceIte] at hx hy
    have hx2 := hx.2.trans (min_le_left _ _)
    have hy2 := hy.2.trans (min_le_left _ _)
    have hstep : (((ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N) - (ℓ.1 : ℝ) / refGridSize N =
        1 / (refGridSize N : ℝ) := by push_cast; ring
    rw [abs_le]; constructor <;> linarith [hx.1, hy.1]
  · simp only [refHistCell, refObs2_ne_0, refObs2_ne_1, ↓reduceIte] at hx hy
    let k₀ := Nat.floor (refThreshold * refGridSize N)
    have hx1 : ((k₀ + ℓ.1 : ℕ) : ℝ) / refGridSize N < x.1 := (le_max_left _ _).trans_lt hx.1
    have hy1 : ((k₀ + ℓ.1 : ℕ) : ℝ) / refGridSize N < y.1 := (le_max_left _ _).trans_lt hy.1
    have hstep : (((k₀ + ℓ.1 + 1 : ℕ) : ℝ) / refGridSize N) -
        ((k₀ + ℓ.1 : ℕ) : ℝ) / refGridSize N = 1 / (refGridSize N : ℝ) := by push_cast; ring
    rw [abs_le]; constructor <;> linarith [hx.2.1, hy.2.1]
  · simp only [refHistCell, refObs3_ne_0, refObs3_ne_1, refObs3_ne_2, ↓reduceIte,
      mem_singleton_iff] at hx hy
    rw [hx, hy, sub_self, abs_zero]; positivity

/-- Approximate measurable dynamic-programming model at histogram resolution `N`. -/
noncomputable def refApproxDP (N : ℕ) :
    MeasurableDPModel refPartition (projectedStageCost refStageCost refHistScheme N)
      (approxInfoKernel refPartition refStateKernel refZeroMassRef refHistScheme N) refAlpha :=
  approxMeasurableDPModel_of_countable_action refPartition refStateKernel refZeroMassRef
    refHistScheme N refBoundedStageCost refAlpha

/-! ### Initial smooth belief `Unif[0.45, 0.75]`, exact initial evaluations, and joint model -/

/-- Affine map $e \mapsto 0.45 + 0.30\,e$ sending $[0, 1]$ onto $[0.45, 0.75] \subset O_3$. -/
noncomputable def refInitAffine (e : RefState) : RefState :=
  ⟨45 / 100 + (3 / 10) * e.1, ⟨by nlinarith [e.2.1], by nlinarith [e.2.2]⟩⟩

@[simp] theorem coe_refInitAffine (e : RefState) :
    (refInitAffine e : ℝ) = 45 / 100 + (3 / 10) * e.1 := rfl

theorem measurable_refInitAffine : Measurable refInitAffine :=
  (measurable_const.add (measurable_const.mul measurable_subtype_coe)).subtype_mk

theorem continuous_refInitAffine : Continuous refInitAffine :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

theorem refInitAffine_mem_obsClass_two (e : RefState) :
    refInitAffine e ∈ refPartition.obsClass 2 := by
  rw [refPartition_obsClass_two]
  have he0 : 0 ≤ (e : ℝ) := e.2.1
  have he1 : (e : ℝ) ≤ 1 := e.2.2
  change refThreshold < (refInitAffine e : ℝ) ∧ (refInitAffine e : ℝ) < 1
  rw [coe_refInitAffine, refThreshold_eq]
  exact ⟨by linarith, by linarith⟩

/-- Initial conditional belief $\pi_0 = \mathrm{Unif}[0.45, 0.75] \subset O_3$. -/
noncomputable def refInitBelief : ProbabilityMeasure RefState :=
  ⟨refLeb.map refInitAffine,
    (Measure.isProbabilityMeasure_map_iff measurable_refInitAffine.aemeasurable).mpr inferInstance⟩

theorem refInitBelief_obsClass_two :
    (refInitBelief : Measure RefState) (refPartition.obsClass 2) = 1 := by
  change refLeb.map refInitAffine (refPartition.obsClass 2) = 1
  rw [Measure.map_apply measurable_refInitAffine (refPartition.measurableSet_obsClass 2)]
  have hpre : refInitAffine ⁻¹' refPartition.obsClass 2 = Set.univ :=
    Set.eq_univ_iff_forall.mpr refInitAffine_mem_obsClass_two
  rw [hpre, measure_univ]

/-- Initial reference information state $I_0 = (3, \pi_0) \in \mathcal{I}$. -/
noncomputable def refInitInfoState : InfoSpace refPartition :=
  InfoSpace.mk' refObs2 refInitBelief refInitBelief_obsClass_two

private lemma integral_refLeb_comp_coe {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ e : RefState, f (e : ℝ) ∂refLeb = ∫ z in (0 : ℝ)..1, f z := by
  rw [← integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable, map_val_refLeb,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le zero_le_one]

/-- Exact expected squared tracking deviation under $\pi_0 = \mathrm{Unif}[0.45, 0.75]$:
$\int_{[0, 1]} (x - 0.6)^2 \, \pi_0(dx) = 3 / 400 = 0.0075$. -/
theorem integral_refInitBelief_sq_sub_target :
    ∫ x, ((x : ℝ) - refTarget) ^ 2 ∂(refInitBelief : Measure RefState) = 3 / 400 := by
  have hm : Measurable fun x : RefState ↦ ((x : ℝ) - refTarget) ^ 2 :=
    (measurable_subtype_coe.sub measurable_const).pow_const 2
  change ∫ x, ((x : ℝ) - refTarget) ^ 2 ∂(refLeb.map refInitAffine) = 3 / 400
  rw [integral_map measurable_refInitAffine.aemeasurable hm.aestronglyMeasurable]
  have hrew : (fun e : RefState ↦ ((refInitAffine e : ℝ) - refTarget) ^ 2) =
      fun e : RefState ↦ (9 / 100 : ℝ) * ((e : ℝ) - 1 / 2) ^ 2 := by
    ext e; rw [coe_refInitAffine, refTarget_eq]; ring
  rw [hrew, integral_const_mul,
    integral_refLeb_comp_coe (f := fun z : ℝ ↦ (z - 1 / 2) ^ 2)
      ((continuous_id.sub continuous_const).pow 2)]
  have hint : ∫ z in (0 : ℝ)..1, (z - 1 / 2) ^ 2 = 1 / 12 := by
    rw [intervalIntegral.integral_comp_sub_right (fun y ↦ y ^ 2) (1 / 2), zero_sub, sub_half,
      integral_pow]
    norm_num
  rw [hint]; norm_num

private lemma filteredCost_refInitInfoState_eq (u : RefAction) :
    filteredCost refStageCost refInitInfoState u = 3 / 400 + (1 / 20) * (u : ℝ) ^ 2 := by
  have h0 : refInitInfoState.obsLabel ≠ refObs0 := fun h ↦ by
    cases congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) h
  have h3 : refInitInfoState.obsLabel ≠ refObs3 := fun h ↦ by
    cases congrArg (fun k : NonemptyObsClass refPartition ↦ k.1.1) h
  rw [filteredCost_refStageCost_eq, belief_real_refZero_eq_ite refInitInfoState,
    belief_real_refOne_eq_ite refInitInfoState,
    show refInitInfoState.belief = refInitBelief from rfl, integral_refInitBelief_sq_sub_target,
    refCostQ_eq, refCostR_eq, refPenalty0_eq, refPenalty1_eq]
  simp only [h0, h3, ↓reduceIte]
  ring

/-- Exact immediate filtered cost $g(I_0, 0) = 3 / 400 = 0.0075$. -/
theorem filteredCost_refInitInfoState_zero :
    filteredCost refStageCost refInitInfoState refActZero = 3 / 400 := by
  rw [filteredCost_refInitInfoState_eq, coe_refActZero]; norm_num

/-- Exact immediate filtered cost $g(I_0, -1) = 23 / 400 = 0.0575$. -/
theorem filteredCost_refInitInfoState_negOne :
    filteredCost refStageCost refInitInfoState refActNegOne = 23 / 400 := by
  rw [filteredCost_refInitInfoState_eq, coe_refActNegOne]; norm_num

/-- Exact immediate filtered cost $g(I_0, 1) = 23 / 400 = 0.0575$. -/
theorem filteredCost_refInitInfoState_posOne :
    filteredCost refStageCost refInitInfoState refActPosOne = 23 / 400 := by
  rw [filteredCost_refInitInfoState_eq, coe_refActPosOne]; norm_num

private lemma refAction_eq_cases (u : RefAction) :
    (u : ℝ) = -1 ∨ (u : ℝ) = 0 ∨ (u : ℝ) = 1 := by
  have hmem : (u : ℝ) ∈ (({-1, 0, 1} : Finset ℝ) : Set ℝ) := u.2
  simpa only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using hmem

/-- Neutral action $u = 0$ uniquely minimizes the immediate filtered cost $g(I_0, u)$. -/
theorem filteredCost_refInitInfoState_zero_le (u : RefAction) :
    filteredCost refStageCost refInitInfoState refActZero ≤
      filteredCost refStageCost refInitInfoState u := by
  rcases refAction_eq_cases u with h | h | h
  · rw [show u = refActNegOne from Subtype.ext h, filteredCost_refInitInfoState_zero,
      filteredCost_refInitInfoState_negOne]; norm_num
  · rw [show u = refActZero from Subtype.ext h]
  · rw [show u = refActPosOne from Subtype.ext h, filteredCost_refInitInfoState_zero,
      filteredCost_refInitInfoState_posOne]; norm_num

private lemma refNoiseCDF_eq_zero_of_lt {z : ℝ} (hz : z < -6 / 100) : refNoiseCDF z = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
  have hwneg : w < -6 / 100 := lt_of_le_of_lt hw hz
  exact refNoiseDensity_eq_zero_of_gt (by rw [abs_of_neg (by linarith)]; linarith)

private lemma refNoiseCDF_eq_one_of_gt {z : ℝ} (hz : 6 / 100 < z) : refNoiseCDF z = 1 := by
  have h0 : 1 - refNoiseCDF z = 0 := by
    rw [one_sub_refNoiseCDF_eq_setIntegral_Ici]
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    have hwpos : 6 / 100 < w := lt_of_lt_of_le hz hw
    exact refNoiseDensity_eq_zero_of_gt (by rw [abs_of_pos (by linarith)]; linarith)
  linarith

private lemma refAction_mem_range (u : RefAction) : -1 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 := by
  rcases refAction_eq_cases u with h | h | h <;> rw [h] <;> norm_num

/-- Exact vanishing of the lower atomic boundary mass from $I_0$: $\vartheta_1(I_0, u) = 0$ for all
$u \in \{-1, 0, 1\}$. -/
theorem refObsProb_refInitBelief_zero (u : RefAction) : refObsProb refInitBelief u 0 = 0 := by
  rw [refObsProb_zero, refBeta0_eq]
  have hf : Continuous fun x : RefState ↦ refLowerAtom x u :=
    continuous_refLowerAtom.comp (continuous_id.prodMk continuous_const)
  change ∫ x, refLowerAtom x u ∂(refLeb.map refInitAffine) = 0
  rw [integral_map measurable_refInitAffine.aemeasurable hf.aestronglyMeasurable]
  refine integral_eq_zero_of_ae (ae_of_all _ fun e ↦ ?_)
  change refLowerAtom (refInitAffine e) u = 0
  rw [refLowerAtom_eq, refNoiseCDF_eq_zero_of_lt]
  have h0 := e.2.1; have hu := (refAction_mem_range u).1
  rw [refMean_apply, coe_refInitAffine, refA_eq, refB_eq]; nlinarith

/-- Exact vanishing of the upper atomic boundary mass from $I_0$: $\vartheta_4(I_0, u) = 0$ for all
$u \in \{-1, 0, 1\}$. -/
theorem refObsProb_refInitBelief_three (u : RefAction) : refObsProb refInitBelief u 3 = 0 := by
  rw [refObsProb_three, refBeta1_eq]
  have hf : Continuous fun x : RefState ↦ refUpperAtom x u :=
    continuous_refUpperAtom.comp (continuous_id.prodMk continuous_const)
  change ∫ x, refUpperAtom x u ∂(refLeb.map refInitAffine) = 0
  rw [integral_map measurable_refInitAffine.aemeasurable hf.aestronglyMeasurable]
  refine integral_eq_zero_of_ae (ae_of_all _ fun e ↦ ?_)
  change refUpperAtom (refInitAffine e) u = 0
  rw [refUpperAtom_eq, refNoiseCDF_eq_one_of_gt, sub_self]
  have h1 := e.2.2; have hu := (refAction_mem_range u).2
  rw [refMean_apply, coe_refInitAffine, refA_eq, refB_eq]; nlinarith

/-- Exact initial observation probability $\vartheta_2(I_0, 1) = 0$ under $u = 1$. -/
theorem refObsProb_refInitBelief_posOne_one :
    refObsProb refInitBelief refActPosOne 1 = 0 := by
  rw [refObsProb_one, intervalIntegral.integral_of_le (by rw [refThreshold_eq]; norm_num)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hf : Continuous fun x : RefState ↦ refInteriorDensity (refSat y) x refActPosOne :=
    continuous_refInteriorDensity.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  change ∫ x, refInteriorDensity (refSat y) x refActPosOne ∂(refLeb.map refInitAffine) = 0
  rw [integral_map measurable_refInitAffine.aemeasurable hf.aestronglyMeasurable]
  refine integral_eq_zero_of_ae (ae_of_all _ fun e ↦ ?_)
  change refInteriorDensity (refSat y) (refInitAffine e) refActPosOne = 0
  rw [refInteriorDensity_eq, coe_refSat_of_mem_Icc
    ⟨hy.1.le, hy.2.trans (by rw [refThreshold_eq]; norm_num)⟩, refNoiseDensity_eq_zero_of_gt]
  have he0 := e.2.1; have hy2 := hy.2
  rw [refMean_apply, coe_refInitAffine, refA_eq, refB_eq, coe_refActPosOne, refThreshold_eq] at *
  rw [abs_of_neg (by linarith)]; linarith

/-- Exact initial observation probability $\vartheta_3(I_0, 1) = 1$ under $u = 1$. -/
theorem refObsProb_refInitBelief_posOne_two :
    refObsProb refInitBelief refActPosOne 2 = 1 := by
  have hsum := sum_refObsProb_eq_one refInitBelief refActPosOne
  rw [Fin.sum_univ_four, refObsProb_refInitBelief_zero, refObsProb_refInitBelief_posOne_one,
    refObsProb_refInitBelief_three] at hsum
  linarith

private lemma refPredInteriorDensity_pos_at {u : RefAction} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {e₀ : RefState} (hw : |y - refMean (refInitAffine e₀) u| < 6 / 100) :
    0 < refPredInteriorDensity refInitBelief u (refSat y) := by
  have hc_x : Continuous fun x : RefState ↦ refInteriorDensity (refSat y) x u :=
    continuous_refInteriorDensity.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  change 0 < ∫ x, refInteriorDensity (refSat y) x u ∂(refLeb.map refInitAffine)
  rw [integral_map measurable_refInitAffine.aemeasurable hc_x.aestronglyMeasurable]
  let g : ℝ → ℝ := fun z ↦ refInteriorDensity (refSat y) (refInitAffine (refSat z)) u
  have hg_cont : Continuous g := hc_x.comp ((continuous_refInitAffine).comp continuous_refSat)
  have hge_eq : ∫ e, refInteriorDensity (refSat y) (refInitAffine e) u ∂refLeb =
      ∫ z in (0 : ℝ)..1, g z := by
    have heq : (fun e : RefState ↦ refInteriorDensity (refSat y) (refInitAffine e) u) =
        fun e : RefState ↦ g (e : ℝ) := funext fun e ↦ by dsimp [g]; rw [refSat_coe]
    rw [heq]; exact integral_refLeb_comp_coe hg_cont
  rw [hge_eq]
  have hg_pos : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ g z := fun z _ ↦
    refInteriorDensity_nonneg _ _ _
  have h_diff_cont : Continuous fun z : ℝ ↦ |y - refMean (refInitAffine (refSat z)) u| :=
    (continuous_const.sub (continuous_refMean.comp
      ((continuous_refInitAffine.comp continuous_refSat).prodMk continuous_const))).abs
  have hopen : IsOpen {z : ℝ | |y - refMean (refInitAffine (refSat z)) u| < 6 / 100} :=
    isOpen_lt h_diff_cont continuous_const
  have hz₀ : (e₀ : ℝ) ∈ {z : ℝ | |y - refMean (refInitAffine (refSat z)) u| < 6 / 100} := by
    change |y - refMean (refInitAffine (refSat (e₀ : ℝ))) u| < 6 / 100
    rw [refSat_coe]; exact hw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (e₀ : ℝ) hz₀
  have hinter_nonempty : ((Metric.ball (e₀ : ℝ) δ) ∩ Set.Ioo (0 : ℝ) 1).Nonempty := by
    let t := min (δ / 2) (1 / 4)
    have ht0 : 0 < t := lt_min (half_pos hδ) (by norm_num)
    by_cases h1 : (e₀ : ℝ) ≤ 1 / 2
    · refine ⟨(e₀ : ℝ) + t, Metric.mem_ball.mpr ?_,
        lt_add_of_le_of_pos e₀.2.1 ht0, by linarith [min_le_right (δ / 2) (1 / 4)]⟩
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · push Not at h1
      refine ⟨(e₀ : ℝ) - t, Metric.mem_ball.mpr ?_,
        by linarith [min_le_right (δ / 2) (1 / 4)], by linarith [e₀.2.2]⟩
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hinter_open : IsOpen (Metric.ball (e₀ : ℝ) δ ∩ Set.Ioo (0 : ℝ) 1) :=
    Metric.isOpen_ball.inter isOpen_Ioo
  have hpos_meas : 0 < volume (Function.support g ∩ Set.Ioc (0 : ℝ) 1) := by
    refine lt_of_lt_of_le (hinter_open.measure_pos volume hinter_nonempty) (measure_mono ?_)
    rintro z ⟨hz_ball, hz_Ioo⟩
    refine ⟨?_, hz_Ioo.1, hz_Ioo.2.le⟩
    have hwz := hball hz_ball
    change g z ≠ 0
    dsimp [g]
    rw [refInteriorDensity_eq, coe_refSat_of_mem_Icc ⟨hy0, hy1⟩, refNoiseDensity_eq_piecewise]
    split_ifs with h1 h2
    · exact absurd h1 (not_lt.mpr hwz.le)
    · have : 0 < 6 / 100 - |y - refMean (refInitAffine (refSat z)) u| := sub_pos.mpr hwz
      positivity
    · norm_num
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun z ↦ refInteriorDensity_nonneg _ _ _)
    (hg_cont.intervalIntegrable 0 1)).mpr ⟨zero_lt_one, hpos_meas⟩

private lemma refObsProb_pos_of_point {u : RefAction} {a b : ℝ} (hab : a < b) (ha0 : 0 ≤ a)
    (hb1 : b ≤ 1) (heq : refObsProb refInitBelief u = fun k ↦
      if k = 1 then ∫ y in (0 : ℝ)..refThreshold, refPredInteriorDensity refInitBelief u (refSat y)
      else if k = 2 then
        ∫ y in refThreshold..(1 : ℝ), refPredInteriorDensity refInitBelief u (refSat y)
      else 0) {k : Fin 4} (hk : (k = 1 ∧ a = 0 ∧ b = refThreshold) ∨
      (k = 2 ∧ a = refThreshold ∧ b = 1)) {y₀ : ℝ} (hy0_mem : y₀ ∈ Set.Ioo a b)
    (hpos_pt : 0 < refPredInteriorDensity refInitBelief u (refSat y₀)) :
    0 < refObsProb refInitBelief u k := by
  have hcont : Continuous fun y : ℝ ↦ refPredInteriorDensity refInitBelief u (refSat y) :=
    (continuous_refPredInteriorDensity refInitBelief u).comp continuous_refSat
  have hopen : IsOpen {y : ℝ | 0 < refPredInteriorDensity refInitBelief u (refSat y)} :=
    isOpen_lt continuous_const hcont
  have hinter_open : IsOpen
      ({y : ℝ | 0 < refPredInteriorDensity refInitBelief u (refSat y)} ∩ Set.Ioo a b) :=
    hopen.inter isOpen_Ioo
  have hmeas_pos : 0 < volume (Function.support
      (fun y ↦ refPredInteriorDensity refInitBelief u (refSat y)) ∩ Set.Ioc a b) := by
    refine lt_of_lt_of_le (hinter_open.measure_pos volume ⟨y₀, hpos_pt, hy0_mem⟩) (measure_mono ?_)
    rintro y ⟨hy_pos, hy_Ioo⟩
    exact ⟨ne_of_gt hy_pos, hy_Ioo.1, hy_Ioo.2.le⟩
  have hint_pos : 0 < ∫ y in a..b, refPredInteriorDensity refInitBelief u (refSat y) :=
    (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y ↦ refPredInteriorDensity_nonneg refInitBelief u (refSat y))
      (hcont.intervalIntegrable a b)).mpr ⟨hab, hmeas_pos⟩
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [heq] using hint_pos
  · simpa [heq] using hint_pos

/-- Strict positivity of interior initial transitions for $u = -1$ and $u = 0$ matching Table 2.
-/
theorem refObsProb_refInitBelief_interior_pos :
    0 < refObsProb refInitBelief refActNegOne 1 ∧
      0 < refObsProb refInitBelief refActNegOne 2 ∧
      0 < refObsProb refInitBelief refActZero 1 ∧
      0 < refObsProb refInitBelief refActZero 2 := by
  have hth0 : (0 : ℝ) < refThreshold := by rw [refThreshold_eq]; norm_num
  have hth1 : refThreshold < 1 := by rw [refThreshold_eq]; norm_num
  have heq : ∀ u, refObsProb refInitBelief u = fun k ↦
      if k = 1 then ∫ y in (0 : ℝ)..refThreshold, refPredInteriorDensity refInitBelief u (refSat y)
      else if k = 2 then
        ∫ y in refThreshold..(1 : ℝ), refPredInteriorDensity refInitBelief u (refSat y)
      else 0 := fun u ↦ funext fun k ↦ by
    fin_cases k
    · exact refObsProb_refInitBelief_zero u
    · exact refObsProb_one refInitBelief u
    · exact refObsProb_two refInitBelief u
    · exact refObsProb_refInitBelief_three u
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine refObsProb_pos_of_point hth0 le_rfl hth1.le (heq refActNegOne) (Or.inl ⟨rfl, rfl, rfl⟩)
      (y₀ := 26 / 100) ⟨by norm_num, by rw [refThreshold_eq]; norm_num⟩ ?_
    exact refPredInteriorDensity_pos_at (by norm_num) (by norm_num) (e₀ := refZero) (by
      rw [refMean_apply, coe_refInitAffine, refA_eq, refB_eq, coe_refZero, coe_refActNegOne]
      norm_num)
  · refine refObsProb_pos_of_point hth1 hth0.le le_rfl (heq refActNegOne) (Or.inr ⟨rfl, rfl, rfl⟩)
      (y₀ := 52 / 100) ⟨by rw [refThreshold_eq]; norm_num, by norm_num⟩ ?_
    exact refPredInteriorDensity_pos_at (by norm_num) (by norm_num) (e₀ := refOne) (by
      rw [refMean_apply, coe_refInitAffine, refA_eq, refB_eq, coe_refOne, coe_refActNegOne]
      norm_num)
  · refine refObsProb_pos_of_point hth0 le_rfl hth1.le (heq refActZero) (Or.inl ⟨rfl, rfl, rfl⟩)
      (y₀ := 34 / 100) ⟨by norm_num, by rw [refThreshold_eq]; norm_num⟩ ?_
    exact refPredInteriorDensity_pos_at (by norm_num) (by norm_num) (e₀ := refZero) (by
      rw [refMean_apply, coe_refInitAffine, refA_eq, refB_eq, coe_refZero, coe_refActZero]
      norm_num)
  · refine refObsProb_pos_of_point hth1 hth0.le le_rfl (heq refActZero) (Or.inr ⟨rfl, rfl, rfl⟩)
      (y₀ := 64 / 100) ⟨by rw [refThreshold_eq]; norm_num, by norm_num⟩ ?_
    exact refPredInteriorDensity_pos_at (by norm_num) (by norm_num) (e₀ := refOne) (by
      rw [refMean_apply, coe_refInitAffine, refA_eq, refB_eq, coe_refOne, coe_refActZero]
      norm_num)

/-- Full trajectory-space instantiation of `BasicModelAssumptions` on the genuine saturated
$[0, 1]$ reference POMDP for any Borel observation-history feedback policy. -/
noncomputable def refModelAssumptions
    (f_o : ∀ t : ℕ, ObsHistorySpace refPartition RefAction t → RefAction)
    (hf_o : ∀ t, Measurable (f_o t)) :
    BasicModelAssumptions (PomdpSampleSpace RefState RefAction ℝ ℝ)
      RefState RefAction ℝ ℝ 4 4 :=
  pomdpBasicModelAssumptions refPartition refG measurable_refG refNoiseEta refNoiseEps
    refZeroMassRef refInitBelief (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty)
    MeasurableSet.univ f_o hf_o (fun _ _ ↦ mem_infoAdmissibleActions_iff.mpr (by simp))

/-- Witness of joint consistency and non-vacuity of `BasicModelAssumptions` on the reference
POMDP using the constant neutral policy $U_t \equiv 0$. -/
noncomputable def refConstZeroAssumptions :
    BasicModelAssumptions (PomdpSampleSpace RefState RefAction ℝ ℝ)
      RefState RefAction ℝ ℝ 4 4 :=
  refModelAssumptions (fun _ _ ↦ refActZero) (fun _ ↦ measurable_const)

/-- Non-saturating region of $\mathcal{I} \times \mathcal{U}$ on the reference model where both
predictive boundary masses vanish ($\beta_0(\mu, u) = \beta_1(\mu, u) = 0$). -/
def refNullFrontierSet : Set (InfoSpace refPartition × RefAction) :=
  {p | refBeta0 p.1.belief p.2 = 0 ∧ refBeta1 p.1.belief p.2 = 0}

@[simp] theorem mem_refNullFrontierSet_iff (p : InfoSpace refPartition × RefAction) :
    p ∈ refNullFrontierSet ↔ refBeta0 p.1.belief p.2 = 0 ∧ refBeta1 p.1.belief p.2 = 0 :=
  Iff.rfl

/-- Every information state whose belief is supported on $[0.25, 0.95]$ belongs to
`refNullFrontierSet` under any control $u \in \{-1, 0, 1\}$. -/
theorem mem_refNullFrontierSet_of_support (I : InfoSpace refPartition) (u : RefAction)
    (hsupp : (I.belief : Measure RefState)
      {x : RefState | (25 / 100 : ℝ) ≤ x.1 ∧ x.1 ≤ 95 / 100} = 1) :
    (I, u) ∈ refNullFrontierSet := by
  let S₀ : Set RefState := {x : RefState | (25 / 100 : ℝ) ≤ x.1 ∧ x.1 ≤ 95 / 100}
  have hS₀ : MeasurableSet S₀ :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  have hcompl : (I.belief : Measure RefState) S₀ᶜ = 0 := by
    rw [prob_compl_eq_one_sub hS₀, hsupp, tsub_self]
  have hae : ∀ᵐ x ∂(I.belief : Measure RefState), x ∈ S₀ := ae_iff.mpr hcompl
  refine ⟨?_, ?_⟩
  · rw [refBeta0_eq]
    refine integral_eq_zero_of_ae (hae.mono fun x hx ↦ ?_)
    change refLowerAtom x u = 0
    rw [refLowerAtom_eq, refNoiseCDF_eq_zero_of_lt]
    have hu := (refAction_mem_range u).1
    rw [refMean_apply, refA_eq, refB_eq]; nlinarith [hx.1]
  · rw [refBeta1_eq]
    refine integral_eq_zero_of_ae (hae.mono fun x hx ↦ ?_)
    change refUpperAtom x u = 0
    rw [refUpperAtom_eq, refNoiseCDF_eq_one_of_gt, sub_self]
    have hu := (refAction_mem_range u).2
    rw [refMean_apply, refA_eq, refB_eq]; nlinarith [hx.2]

theorem refInitInfoState_mem_refNullFrontierSet (u : RefAction) :
    (refInitInfoState, u) ∈ refNullFrontierSet := by
  change refBeta0 refInitBelief u = 0 ∧ refBeta1 refInitBelief u = 0
  exact ⟨(refObsProb_zero refInitBelief u).symm.trans (refObsProb_refInitBelief_zero u),
    (refObsProb_three refInitBelief u).symm.trans (refObsProb_refInitBelief_three u)⟩

/-- Instantiation of `PrimitiveContinuityConditionsOn` (`(C1)` and `(C2)`) on the non-saturating
subset `refNullFrontierSet` of the $[0, 1]$ reference model. -/
theorem refPrimitiveContinuityConditionsOn :
    PrimitiveContinuityConditionsOn refPartition refStateKernel refNullFrontierSet where
  weaklyContinuous_Q := continuous_refStateKernel
  null_frontier p hp k := by
    obtain ⟨hb0, hb1⟩ := (mem_refNullFrontierSet_iff p).mp hp
    have hpred : (predictiveOp refStateKernel p.2 p.1.belief : Measure RefState) =
        (refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}).withDensity
          (fun y ↦ ENNReal.ofReal (refPredInteriorDensity p.1.belief p.2 y)) := by
      rw [predictiveOp_refStateKernel_eq, coe_refPredictiveMeasure, refPredictiveMeasure_eq,
        hb0, hb1, ENNReal.ofReal_zero, zero_smul, zero_smul, zero_add, add_zero]
    rw [hpred]
    rcases refObs_cases k with rfl | rfl | rfl | rfl
    · exact refPredictiveMeasure_interior_frontier_eq_zero p.1.belief p.2 0
    · exact refPredictiveMeasure_interior_frontier_eq_zero p.1.belief p.2 1
    · exact refPredictiveMeasure_interior_frontier_eq_zero p.1.belief p.2 2
    · exact refPredictiveMeasure_interior_frontier_eq_zero p.1.belief p.2 3

/-- Weak continuity of `refInfoKernel` on `refNullFrontierSet` via Appendix C primitive continuity.
-/
theorem isWeaklyContinuousInfoKernelOn_refNullFrontierSet :
    IsWeaklyContinuousInfoKernelOn refInfoKernel refNullFrontierSet :=
  isWeaklyContinuousInfoKernelOn_of_primitiveContinuity refZeroMassRef
    refPrimitiveContinuityConditionsOn

/-- Appendix C `(C3)` uniform positive branch lower bound on $\{(I_0, -1), (I_0, 0)\}$ for
interior branches $k \in \{O_2, O_3\}$. -/
theorem hasUniformBranchLowerBound_refInit (k : NonemptyObsClass refPartition)
    (hk : k = refObs1 ∨ k = refObs2) :
    HasUniformBranchLowerBound refPartition refStateKernel k
      {(refInitInfoState, refActNegOne), (refInitInfoState, refActZero)} := by
  have hsub : ({(refInitInfoState, refActNegOne), (refInitInfoState, refActZero)} :
      Set (InfoSpace refPartition × RefAction)) ⊆ refNullFrontierSet := by
    rintro p (rfl | rfl) <;> exact refInitInfoState_mem_refNullFrontierSet _
  have hcomp : IsCompact
      ({(refInitInfoState, refActNegOne), (refInitInfoState, refActZero)} :
        Set (InfoSpace refPartition × RefAction)) :=
    (Set.Finite.insert _ (Set.finite_singleton _)).isCompact
  refine hasUniformBranchLowerBound_of_isCompact refPrimitiveContinuityConditionsOn hsub hcomp k ?_
  rintro p (rfl | rfl) <;> rcases hk with rfl | rfl
  · exact (classProb_refStateKernel_eq refInitBelief refActNegOne 1).symm ▸
      refObsProb_refInitBelief_interior_pos.1
  · exact (classProb_refStateKernel_eq refInitBelief refActNegOne 2).symm ▸
      refObsProb_refInitBelief_interior_pos.2.1
  · exact (classProb_refStateKernel_eq refInitBelief refActZero 1).symm ▸
      refObsProb_refInitBelief_interior_pos.2.2.1
  · exact (classProb_refStateKernel_eq refInitBelief refActZero 2).symm ▸
      refObsProb_refInitBelief_interior_pos.2.2.2

end Papers.arxiv_2608_13825
