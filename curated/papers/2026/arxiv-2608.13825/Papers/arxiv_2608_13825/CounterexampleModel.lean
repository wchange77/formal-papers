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
public import Papers.arxiv_2608_13825.InformationEquivalence
public import Papers.arxiv_2608_13825.ReferenceDynamics

/-!
# Concrete `[0, 1]` Counterexample Model and Closed-Form Optimal Value

This module defines the underlying partially observable controlled Markov model on $\mathcal{X} =
[0, 1]$ used by `Papers/arxiv_2608_13825/ApproximationCounterexample.lean` to separate literal
Section 7.6 statements from their forward-invariant repairs under standard Lean axioms:

- Two-class observable partition $O_1 = [0, 1/2]$, $O_2 = (1/2, 1]$ (`cexPartition`), single-action
  space $\mathcal{U} = \mathrm{Unit}$, piecewise uniform dynamics `cexG`, and transition kernel
  `cexKernel`.
- Bounded Borel cost $c(x, u) = \mathbf{1}_{(5/12, 1]}(x)$ (`cexStageCost`, `cexBoundedStageCost`)
  whose filtered cost `filteredCost cexStageCost` is globally classwise $1$-Lipschitz in total
  variation.
- Smooth initial belief $\mu_0 = \mathrm{Unif}[0, 1/4]$ (`cexInitBelief`), canonical trajectory
  space instantiation of `BasicModelAssumptions` (`cexModelAssumptions`), and exact reachable
  belief family `cexReachable` with $\mathcal{R} = \{I_0\}$.
- Exact closed-form identification of the Bellman fixed point
  $V^*(j, \mu) = \mu((5/12, 1]) / (1 - \alpha)$ (`cexExactValueFn_eq_bellmanFixedPoint`) and proof
  that $V^*$ is globally classwise $(1 / (1 - \alpha))$-Lipschitz in total variation.

## Main declarations

* `Papers.arxiv_2608_13825.cexPartition`, `Papers.arxiv_2608_13825.cexObs0`,
  `Papers.arxiv_2608_13825.cexObs1`, `Papers.arxiv_2608_13825.cexG`,
  `Papers.arxiv_2608_13825.cexKernel`.
* `Papers.arxiv_2608_13825.cexStageCost`, `Papers.arxiv_2608_13825.cexBoundedStageCost`,
  `Papers.arxiv_2608_13825.isClasswiseTVLipschitz_cexFilteredCost`,
  `Papers.arxiv_2608_13825.cexInitBelief`, `Papers.arxiv_2608_13825.cexInitInfoState`,
  `Papers.arxiv_2608_13825.cexModelAssumptions`.
* `Papers.arxiv_2608_13825.cexReachable`,
  `Papers.arxiv_2608_13825.isForwardClosedBeliefFamily_cexReachable`,
  `Papers.arxiv_2608_13825.cexExactDP`,
  `Papers.arxiv_2608_13825.cexExactValueFn_eq_bellmanFixedPoint`,
  `Papers.arxiv_2608_13825.isClasswiseTVLipschitz_cexExactValueFn`.

## Source correspondence

* Section 7.6 (, ,
  `arXiv:2608.13825v1`); model component for
  `Papers/arxiv_2608_13825/ApproximationCounterexample.lean`.

## Formalization Notes

Documents the concrete $[0, 1]$ POMDP model underlying the counterexamples recorded in
`README.md#formalization-notes` for Section 7.6 of `arXiv:2608.13825v1`.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Concrete `[0, 1]` POMDP and standing model assumptions -/

/-- Two-cell measurable partition of $[0, 1]$ into $O_1 = [0, 1/2]$ and $O_2 = (1/2, 1]$. -/
def cexCell : Fin 2 → Set RefState
  | 0 => {x : RefState | x.1 ≤ 1 / 2}
  | 1 => {x : RefState | (1 : ℝ) / 2 < x.1}

theorem measurableSet_cexCell (i : Fin 2) : MeasurableSet (cexCell i) := by
  fin_cases i
  · exact measurableSet_le measurable_subtype_coe measurable_const
  · exact measurableSet_lt measurable_const measurable_subtype_coe

theorem pairwiseDisjoint_cexCell :
    Pairwise fun i j : Fin 2 ↦ Disjoint (cexCell i) (cexCell j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact Set.disjoint_left.mpr fun x (hx₁ : x.1 ≤ 1 / 2) (hx₂ : (1 : ℝ) / 2 < x.1) ↦ by linarith
  · exact Set.disjoint_left.mpr fun x (hx₁ : (1 : ℝ) / 2 < x.1) (hx₂ : x.1 ≤ 1 / 2) ↦ by linarith

theorem iUnion_cexCell_eq_univ : (⋃ i : Fin 2, cexCell i) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact (le_or_gt x.1 (1 / 2)).elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)

/-- Two-class observable partition $O_1 = [0, 1/2]$, $O_2 = (1/2, 1]$ of $[0, 1]$. -/
def cexPartition : ObservablePartition RefState 2 2 where
  cell := cexCell
  measurableSet_cell := measurableSet_cexCell
  pairwiseDisjoint := pairwiseDisjoint_cexCell
  iUnion_eq_univ := iUnion_cexCell_eq_univ
  classIndices j := {j}
  classIndices_nonempty j := Finset.singleton_nonempty j
  pairwiseDisjoint_classIndices _ _ hij := Finset.disjoint_singleton.mpr hij

theorem cexPartition_obsClass_castSucc (j : Fin 2) :
    cexPartition.obsClass j.castSucc = cexCell j := by simp [cexPartition]

@[simp] theorem cexPartition_obsClass_zero :
    cexPartition.obsClass 0 = {x : RefState | x.1 ≤ 1 / 2} := cexPartition_obsClass_castSucc 0
@[simp] theorem cexPartition_obsClass_one :
    cexPartition.obsClass 1 = {x : RefState | (1 : ℝ) / 2 < x.1} :=
  cexPartition_obsClass_castSucc 1
@[simp] theorem cexPartition_obsClass_two : cexPartition.obsClass 2 = ∅ := by
  change cexPartition.obsClass (Fin.last 2) = ∅
  rw [cexPartition.residualClass_eq_empty_iff]
  simp_rw [cexPartition_obsClass_castSucc]; exact iUnion_cexCell_eq_univ

/-- First nonempty observable class label $O_1 = [0, 1/2]$. -/
def cexObs0 : NonemptyObsClass cexPartition :=
  ⟨0, ⟨refZero, cexPartition_obsClass_zero.symm ▸ (show (refZero : ℝ) ≤ 1 / 2 by norm_num)⟩⟩
/-- Second nonempty observable class label $O_2 = (1/2, 1]$. -/
def cexObs1 : NonemptyObsClass cexPartition :=
  ⟨1, ⟨refOne, cexPartition_obsClass_one.symm ▸ (show (1 : ℝ) / 2 < (refOne : ℝ) by norm_num)⟩⟩

@[simp] theorem val_cexObs0 : cexObs0.1 = 0 := rfl
@[simp] theorem val_cexObs1 : cexObs1.1 = 1 := rfl

theorem cexObs_cases (k : NonemptyObsClass cexPartition) : k = cexObs0 ∨ k = cexObs1 := by
  rcases k with ⟨j, hj⟩; fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [cexPartition_obsClass_two] at hj

/-- Zero-mass branch reference measures $\rho_1 = \delta_0$ and $\rho_2 = \delta_1$. -/
noncomputable def cexZeroMassRef : ZeroMassBranchReference cexPartition where
  ref j _ := if j = 0 then diracProba refZero else diracProba refOne
  ref_obsClass_eq_one j hj := by
    fin_cases j
    · exact diracProba_toMeasure_apply_of_mem
        (cexPartition_obsClass_zero.symm ▸ (show (refZero : ℝ) ≤ 1 / 2 by norm_num))
    · exact diracProba_toMeasure_apply_of_mem
        (cexPartition_obsClass_one.symm ▸ (show (1 : ℝ) / 2 < (refOne : ℝ) by norm_num))
    · simp [cexPartition_obsClass_two] at hj

/-- Affine rescaling map $e \mapsto a + (b - a) e$ from $[0, 1]$ to $[a, b] \subseteq [0, 1]$. -/
noncomputable def cexAffine (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (e : RefState) : RefState :=
  ⟨a + (b - a) * e.1, ⟨by nlinarith [e.2.1], by nlinarith [e.2.2]⟩⟩

@[simp] theorem coe_cexAffine (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (e : RefState) :
    (cexAffine a b ha hab hb e : ℝ) = a + (b - a) * e.1 := rfl

theorem measurable_cexAffine (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Measurable (cexAffine a b ha hab hb) :=
  (measurable_const.add (measurable_const.mul measurable_subtype_coe)).subtype_mk

/-- Pushforward of `refLeb` under `cexAffine a b` equals normalized Lebesgue measure on
$(a, b]$ whenever $0 \le a < b \le 1$. -/
theorem map_cexAffine_refLeb {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    refLeb.map (cexAffine a b ha hab.le hb) =
      (ENNReal.ofReal (b - a))⁻¹ • refLeb.restrict {x : RefState | a < x.1 ∧ x.1 ≤ b} := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  ext S hS
  rw [Measure.map_apply (measurable_cexAffine a b ha hab.le hb) hS, smul_apply,
    Measure.restrict_apply hS, smul_eq_mul, refLeb_apply, refLeb_apply]
  let T : Set ℝ := Subtype.val '' S
  have hT : MeasurableSet T := measurableEmbedding_refState_val.measurableSet_image.mpr hS
  have himg1 : Subtype.val '' (cexAffine a b ha hab.le hb ⁻¹' S) =
      ((b - a) * ·) ⁻¹' ((a + ·) ⁻¹' (T ∩ Set.Icc a b)) := by
    ext u; refine ⟨fun ⟨e, heS, hu⟩ ↦ hu ▸ ⟨⟨_, heS, rfl⟩,
      le_add_of_nonneg_right (mul_nonneg hlen.le e.2.1), by nlinarith [e.2.2]⟩,
      fun ⟨⟨y, hyS, hy_eq⟩, hal, hbl⟩ ↦ ⟨⟨u, by nlinarith, by nlinarith⟩, ?_, rfl⟩⟩
    rwa [Set.mem_preimage, show cexAffine a b ha hab.le hb ⟨u, by nlinarith, by nlinarith⟩ = y
      from Subtype.ext hy_eq.symm]
  have himg2 : Subtype.val '' (S ∩ {x : RefState | a < x.1 ∧ x.1 ≤ b}) = T ∩ Set.Ioc a b := by
    ext z; exact ⟨fun ⟨y, ⟨hyS, hyI⟩, hz⟩ ↦ ⟨⟨y, hyS, hz⟩, hz ▸ hyI⟩,
      fun ⟨⟨y, hyS, hz⟩, hy1, hy2⟩ ↦ ⟨y, ⟨hyS, hz ▸ hy1, hz ▸ hy2⟩, hz⟩⟩
  rw [himg1, himg2, Real.volume_preimage_mul_left hlen.ne',
    show volume ((a + ·) ⁻¹' (T ∩ Set.Icc a b)) = volume (T ∩ Set.Icc a b) by
      rw [← Measure.map_apply (measurable_const_add a) (hT.inter measurableSet_Icc),
        map_add_left_eq_self],
    show volume (T ∩ Set.Icc a b) = volume (T ∩ Set.Ioc a b) by
      rw [← Measure.restrict_apply hT, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        Measure.restrict_apply hT],
    abs_of_pos (inv_pos.mpr hlen), ENNReal.ofReal_inv_of_pos hlen]

/-- Controlled state transition map $G : [0, 1] \times \mathrm{Unit} \times [0, 1] \times [0, 1]
\to [0, 1]$ sending $[0, 1/4] \to \mathrm{Unif}[0, 1/4]$,
$(1/4, 5/12] \to \mathrm{Unif}(3/8, 5/12]$, and $(5/12, 1] \to \mathrm{Unif}(5/12, 1/2]$. -/
noncomputable def cexG (p : RefState × Unit × RefState × RefState) : RefState :=
  if p.1.1 ≤ 1 / 4 then cexAffine 0 (1 / 4) le_rfl (by norm_num) (by norm_num) p.2.2.1
  else if p.1.1 ≤ 5 / 12 then
    cexAffine (3 / 8) (5 / 12) (by norm_num) (by norm_num) (by norm_num) p.2.2.1
  else cexAffine (5 / 12) (1 / 2) (by norm_num) (by norm_num) (by norm_num) p.2.2.1

theorem measurable_cexG : Measurable cexG := by
  have hmA : ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1),
      Measurable fun p : RefState × Unit × RefState × RefState ↦
        cexAffine a b ha hab hb p.2.2.1 := fun a b ha hab hb ↦
    (measurable_cexAffine a b ha hab hb).comp
      ((measurable_fst (α := RefState) (β := RefState)).comp
        ((measurable_snd (α := Unit) (β := RefState × RefState)).comp
          (measurable_snd (α := RefState) (β := Unit × RefState × RefState))))
  have hm : ∀ c : ℝ, MeasurableSet {p : RefState × Unit × RefState × RefState | p.1.1 ≤ c} :=
    fun c ↦ measurableSet_le
      (measurable_subtype_coe.comp
        (measurable_fst (α := RefState) (β := Unit × RefState × RefState)))
      measurable_const
  exact Measurable.ite (hm _) (hmA _ _ _ _ _)
    (Measurable.ite (hm _) (hmA _ _ _ _ _) (hmA _ _ _ _ _))

/-- Controlled Markov state-transition kernel $Q$ induced by `cexG` and i.i.d. uniform noises on
$[0, 1]$. -/
noncomputable abbrev cexKernel : Kernel (RefState × Unit) RefState :=
  stateKernel cexG measurable_cexG refLeb refLeb

theorem cexKernel_eq_map (x : RefState) (u : Unit) :
    cexKernel (x, u) = refLeb.map (fun e ↦ cexG (x, u, e, refZero)) := by
  have h1 : (fun ev : RefState × RefState ↦ cexG (x, u, ev.1, ev.2)) =
      (fun e : RefState ↦ cexG (x, u, e, refZero)) ∘ Prod.fst := by
    ext ev; simp [cexG]
  have hm1 : Measurable fun e : RefState ↦ cexG (x, u, e, refZero) :=
    measurable_cexG.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  rw [stateKernel_apply_eq_map, h1, ← Measure.map_map hm1 measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- Measurability of half-open intervals $(a, b]$ inside `RefState`. -/
theorem measurableSet_Ioc_ref (a b : ℝ) :
    MeasurableSet {x : RefState | a < x.1 ∧ x.1 ≤ b} :=
  (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)

/-- Disjointness helper showing $A \cap B = \varnothing$ when pointwise membership is contradictory.
-/
theorem cexInter_eq_empty_of_disj {A B : Set RefState} (h : ∀ x, x ∈ A → x ∈ B → False) :
    A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxB⟩ ↦ h x hxA hxB

/-- Exact `refLeb` measure of the half-open subinterval $(a, b] \subseteq [0, 1]$. -/
theorem refLeb_Ioc_eq {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    refLeb {x : RefState | a < x.1 ∧ x.1 ≤ b} = ENNReal.ofReal (b - a) := by
  rw [refLeb_apply, show Subtype.val '' {x : RefState | a < x.1 ∧ x.1 ≤ b} = Set.Ioc a b by
    ext z; exact ⟨fun ⟨_, hy, hz⟩ ↦ hz ▸ hy,
      fun hz ↦ ⟨⟨z, ha.trans hz.1.le, hz.2.trans hb⟩, hz, rfl⟩⟩, Real.volume_Ioc]

/-- Exact `refLeb` measure of the subinterval $[0, b] \subseteq [0, 1]$. -/
theorem refLeb_Iic_eq {b : ℝ} (hb1 : b ≤ 1) :
    refLeb {x : RefState | x.1 ≤ b} = ENNReal.ofReal b := by
  rw [refLeb_apply, show Subtype.val '' {x : RefState | x.1 ≤ b} = Set.Icc 0 b by
    ext z; exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨hz ▸ y.2.1, hz ▸ hy⟩,
      fun hz ↦ ⟨⟨z, hz.1, hz.2.trans hb1⟩, hz.2, rfl⟩⟩, Real.volume_Icc, sub_zero]

/-- Normalized uniform measure on $(a, b] \subseteq S$ evaluates to $1$ on $S$. -/
theorem smul_refLeb_Ioc_apply_eq_one {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : b - a = c) {S : Set RefState} (hS : MeasurableSet S)
    (hsub : {y : RefState | a < y.1 ∧ y.1 ≤ b} ⊆ S) :
    ((ENNReal.ofReal c)⁻¹ • refLeb.restrict {y : RefState | a < y.1 ∧ y.1 ≤ b}) S = 1 := by
  rw [smul_apply, Measure.restrict_apply hS, Set.inter_eq_self_of_subset_right hsub,
    refLeb_Ioc_eq ha hb, hc, smul_eq_mul, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (hc ▸ sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top]

theorem cexKernel_of_le_quarter {x : RefState} (hx : x.1 ≤ 1 / 4) (u : Unit) :
    cexKernel (x, u) = (ENNReal.ofReal (1 / 4))⁻¹ •
      refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 ≤ 1 / 4} := by
  rw [cexKernel_eq_map, show (fun e : RefState ↦ cexG (x, u, e, refZero)) =
      cexAffine 0 (1 / 4) le_rfl (by norm_num) (by norm_num) by
    ext e; rw [cexG, ite_eq_left_iff.mpr fun h ↦ (h hx).elim],
    map_cexAffine_refLeb (a := 0) (b := 1 / 4) le_rfl (by norm_num) (by norm_num)]; norm_num

theorem cexKernel_of_mem_mid {x : RefState} (hx1 : 1 / 4 < x.1) (hx2 : x.1 ≤ 5 / 12) (u : Unit) :
    cexKernel (x, u) = (ENNReal.ofReal (1 / 24))⁻¹ •
      refLeb.restrict {y : RefState | (3 : ℝ) / 8 < y.1 ∧ y.1 ≤ 5 / 12} := by
  rw [cexKernel_eq_map, show (fun e : RefState ↦ cexG (x, u, e, refZero)) =
      cexAffine (3 / 8) (5 / 12) (by norm_num) (by norm_num) (by norm_num) by
    ext e; rw [cexG, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx1 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hx2).elim],
    map_cexAffine_refLeb (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem cexKernel_of_gt_fiveTwelfths {x : RefState} (hx : 5 / 12 < x.1) (u : Unit) :
    cexKernel (x, u) = (ENNReal.ofReal (1 / 12))⁻¹ •
      refLeb.restrict {y : RefState | (5 : ℝ) / 12 < y.1 ∧ y.1 ≤ 1 / 2} := by
  rw [cexKernel_eq_map, show (fun e : RefState ↦ cexG (x, u, e, refZero)) =
      cexAffine (5 / 12) (1 / 2) (by norm_num) (by norm_num) (by norm_num) by
    ext e; rw [cexG, ite_eq_right_iff.mpr fun h ↦ (by linarith),
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim],
    map_cexAffine_refLeb (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Target cost region $A_{\mathrm{cost}} = (5/12, 1] \subseteq [0, 1]$. -/
def cexCostSet : Set RefState := {x : RefState | (5 : ℝ) / 12 < x.1}
theorem measurableSet_cexCostSet : MeasurableSet cexCostSet :=
  measurableSet_lt measurable_const measurable_subtype_coe

/-- Bounded Borel stage cost $c(x, u) = \mathbf{1}_{(5/12, 1]}(x)$ on $[0, 1] \times
\mathrm{Unit}$. -/
noncomputable def cexStageCost (p : RefState × Unit) : ℝ :=
  cexCostSet.indicator (fun _ ↦ (1 : ℝ)) p.1
theorem cexStageCost_nonneg (p : RefState × Unit) : 0 ≤ cexStageCost p :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.1
theorem cexStageCost_le_one (p : RefState × Unit) : cexStageCost p ≤ 1 :=
  Set.indicator_le_self' (fun _ _ ↦ zero_le_one) p.1

/-- `BoundedStageCost` bundle for `cexStageCost` with bound $C_c = 1$. -/
noncomputable def cexBoundedStageCost : BoundedStageCost cexStageCost where
  measurable_c := (measurable_const.indicator measurableSet_cexCostSet).comp measurable_fst
  bound := 1; bound_nonneg := zero_le_one
  abs_le x u := (abs_of_nonneg (cexStageCost_nonneg (x, u))).trans_le (cexStageCost_le_one (x, u))

/-- Integral evaluation $\int c(x, u) \, d\mu = \mu((5/12, 1])$. -/
theorem integral_cexStageCost (μ : ProbabilityMeasure RefState) (u : Unit) :
    ∫ x, cexStageCost (x, u) ∂(μ : Measure RefState) =
      (μ : Measure RefState).real cexCostSet := by
  change ∫ x, cexCostSet.indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure RefState) = _
  rw [integral_indicator measurableSet_cexCostSet, setIntegral_const, smul_eq_mul, mul_one]

theorem filteredCost_cexStageCost_eq (I : InfoSpace cexPartition) (u : Unit) :
    filteredCost cexStageCost I u = (I.belief : Measure RefState).real cexCostSet :=
  (filteredCost_apply _ _ _).trans (integral_cexStageCost I.belief u)

/-- `filteredCost cexStageCost` is globally classwise $1$-Lipschitz in total variation on all of
$\mathcal{I}$. -/
theorem isClasswiseTVLipschitz_cexFilteredCost (u : Unit) :
    IsClasswiseTVLipschitz 1
      (fun I : InfoSpace cexPartition ↦ filteredCost cexStageCost I u) := by
  refine ⟨zero_le_one, fun I₁ I₂ _ ↦ ?_⟩; simp only [filteredCost_cexStageCost_eq, one_mul]
  exact abs_measureReal_sub_le_tvProbDist I₁.belief I₂.belief measurableSet_cexCostSet

/-- Initial smooth belief $\mu_0 = \mathrm{Unif}[0, 1/4]$ on $\mathcal{X} = [0, 1]$. -/
noncomputable def cexInitBelief : ProbabilityMeasure RefState :=
  ⟨refLeb.map (cexAffine 0 (1 / 4) le_rfl (by norm_num) (by norm_num)),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_cexAffine 0 (1 / 4) le_rfl (by norm_num) (by norm_num)).aemeasurable).mpr
      inferInstance⟩

theorem coe_cexInitBelief : (cexInitBelief : Measure RefState) = (ENNReal.ofReal (1 / 4))⁻¹ •
    refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 ≤ 1 / 4} := by
  simpa [cexInitBelief, sub_zero] using
    map_cexAffine_refLeb (a := 0) (b := 1 / 4) le_rfl (by norm_num) (by norm_num)

/-- Explicit formula for `cexInitBelief` evaluated on a measurable set $S \subseteq [0, 1]$. -/
theorem cexInitBelief_apply {S : Set RefState} (hS : MeasurableSet S) :
    (cexInitBelief : Measure RefState) S =
      (ENNReal.ofReal (1 / 4))⁻¹ * refLeb (S ∩ {y : RefState | (0 : ℝ) < y.1 ∧ y.1 ≤ 1 / 4}) := by
  rw [coe_cexInitBelief, smul_apply, Measure.restrict_apply hS, smul_eq_mul]

theorem cexInitBelief_obsClass_zero :
    (cexInitBelief : Measure RefState) (cexPartition.obsClass 0) = 1 := by
  rw [coe_cexInitBelief]
  exact smul_refLeb_Ioc_apply_eq_one le_rfl (by norm_num) (by norm_num) (by norm_num)
    (cexPartition.measurableSet_obsClass 0)
    fun y hy ↦ cexPartition_obsClass_zero.symm ▸ (by linarith [hy.2] : y.1 ≤ 1 / 2)

theorem cexInitBelief_obsClass_one :
    (cexInitBelief : Measure RefState) (cexPartition.obsClass 1) = 0 := by
  refine measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
    (cexPartition.pairwiseDisjoint_obsClass (by decide : (1 : Fin 3) ≠ 0))) ?_
  rw [prob_compl_eq_one_sub (cexPartition.measurableSet_obsClass 0),
    cexInitBelief_obsClass_zero, tsub_self]

/-- Initial information state $I_0 = (O_1, \mu_0) \in \mathcal{I}$. -/
noncomputable def cexInitInfoState : InfoSpace cexPartition :=
  InfoSpace.mk' cexObs0 cexInitBelief cexInitBelief_obsClass_zero

/-! ### Canonical sample space and `BasicModelAssumptions` -/

/-- Concrete instantiation of `BasicModelAssumptions` on the canonical trajectory space
`PomdpSampleSpace RefState Unit RefState RefState` for the `[0, 1]` counterexample POMDP. -/
noncomputable def cexModelAssumptions :
    BasicModelAssumptions (PomdpSampleSpace RefState Unit RefState RefState)
      RefState Unit RefState RefState 2 2 :=
  let _ : Nonempty RefState := ⟨refZero⟩
  pomdpBasicModelAssumptions cexPartition cexG measurable_cexG refLeb refLeb cexZeroMassRef
    cexInitBelief (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty) MeasurableSet.univ
    (fun _ _ ↦ ()) (fun _ ↦ measurable_const)
    (fun _ _ ↦ mem_infoAdmissibleActions_iff.mpr (by simp))

/-! ### Exact reachable beliefs and closed-form optimal value $V^*$ -/

theorem cexKernel_obsClass_zero (x : RefState) (u : Unit) :
    cexKernel (x, u) (cexPartition.obsClass 0) = 1 := by
  by_cases hx1 : x.1 ≤ 1 / 4
  · simpa only [coe_cexInitBelief, ← cexKernel_of_le_quarter hx1 u] using
      cexInitBelief_obsClass_zero
  · push Not at hx1; by_cases hx2 : x.1 ≤ 5 / 12
    · rw [cexKernel_of_mem_mid hx1 hx2 u]
      exact smul_refLeb_Ioc_apply_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (cexPartition.measurableSet_obsClass 0)
        fun y hy ↦ cexPartition_obsClass_zero.symm ▸ (by linarith [hy.2] : y.1 ≤ 1 / 2)
    · push Not at hx2; rw [cexKernel_of_gt_fiveTwelfths hx2 u]
      exact smul_refLeb_Ioc_apply_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (cexPartition.measurableSet_obsClass 0)
        fun y hy ↦ cexPartition_obsClass_zero.symm ▸ (by linarith [hy.2] : y.1 ≤ 1 / 2)

theorem predictiveOp_cexKernel_obsClass_zero (μ : ProbabilityMeasure RefState) (u : Unit) :
    (predictiveOp cexKernel u μ : Measure RefState) (cexPartition.obsClass 0) = 1 := by
  rw [predictiveOp_toMeasure_apply _ u μ (cexPartition.measurableSet_obsClass 0)]
  simp_rw [cexKernel_obsClass_zero]; rw [lintegral_const, one_mul, measure_univ]

theorem classProb_cexKernel_zero (μ : ProbabilityMeasure RefState) (u : Unit) :
    classProb cexPartition cexKernel μ u 0 = 1 := by
  rw [← isProbabilityMeasure_unnormClassOp_iff]
  exact ⟨by rw [unnormClassOp_apply, Set.univ_inter, predictiveOp_cexKernel_obsClass_zero]⟩

theorem classProb_cexKernel_one (μ : ProbabilityMeasure RefState) (u : Unit) :
    classProb cexPartition cexKernel μ u 1 = 0 := by
  have hsum := sum_classProb_castSucc_eq_one_of_residual_empty cexPartition cexKernel μ u
    cexPartition_obsClass_two
  rw [Fin.sum_univ_two] at hsum
  change classProb cexPartition cexKernel μ u 0 +
    classProb cexPartition cexKernel μ u 1 = 1 at hsum
  linarith [classProb_cexKernel_zero μ u]

theorem predictiveOp_cexKernel_initBelief (u : Unit) :
    predictiveOp cexKernel u cexInitBelief = cexInitBelief := by
  have hsupp : (cexInitBelief : Measure RefState) {x : RefState | (1 : ℝ) / 4 < x.1} = 0 := by
    rw [cexInitBelief_apply (measurableSet_lt measurable_const measurable_subtype_coe),
      cexInter_eq_empty_of_disj fun x (hx1 : (1 : ℝ) / 4 < x.1)
        (hx2 : (0 : ℝ) < x.1 ∧ x.1 ≤ 1 / 4) ↦ not_lt_of_ge hx2.2 hx1,
      measure_empty, mul_zero]
  have hae : ∀ᵐ x ∂(cexInitBelief : Measure RefState),
      cexKernel (x, u) = (cexInitBelief : Measure RefState) :=
    ae_iff.mpr (measure_mono_null (fun x hx ↦ by
      by_cases hle : x.1 ≤ 1 / 4
      · exact (hx ((cexKernel_of_le_quarter hle u).trans coe_cexInitBelief.symm)).elim
      · exact lt_of_not_ge hle) hsupp)
  ext S hS; rw [predictiveOp_toMeasure_apply _ u _ hS,
    lintegral_congr_ae (hae.mono fun x hx ↦ by rw [hx]), lintegral_const, measure_univ, mul_one]

/-- Restriction invariance $\mu(S \cap O_1) = \mu(S)$ for beliefs supported on $O_1$. -/
theorem cexMeasure_inter_obsClass_zero_eq {μ : ProbabilityMeasure RefState}
    (hμ : (μ : Measure RefState) (cexPartition.obsClass 0) = 1) {S : Set RefState}
    (hS : MeasurableSet S) :
    (μ : Measure RefState) (S ∩ cexPartition.obsClass 0) = (μ : Measure RefState) S := by
  have hcompl : (μ : Measure RefState) (S \ cexPartition.obsClass 0) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl S (cexPartition.obsClass 0))
      (by rw [prob_compl_eq_one_sub (cexPartition.measurableSet_obsClass 0), hμ, tsub_self])
  have hadd := measure_union (μ := (μ : Measure RefState))
    (s₁ := S ∩ cexPartition.obsClass 0) (s₂ := S \ cexPartition.obsClass 0)
    (Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨_, hnx⟩ ↦ hnx hx)
    (hS.diff (cexPartition.measurableSet_obsClass 0))
  rwa [Set.inter_union_sdiff S (cexPartition.obsClass 0), hcompl, add_zero, eq_comm] at hadd

theorem filterUpdate_cexInitBelief_zero (u : Unit) :
    filterUpdate cexPartition cexKernel cexZeroMassRef 0 cexObs0.2 cexInitBelief u =
      cexInitBelief := by
  rw [filterUpdate_of_pos _ _ _ 0 cexObs0.2 (by rw [classProb_cexKernel_zero]; exact zero_lt_one)]
  ext S hS; rw [condProbMeasure_toMeasure_apply _ _ _ hS, predictiveOp_cexKernel_initBelief u,
    cexInitBelief_obsClass_zero, div_one,
    cexMeasure_inter_obsClass_zero_eq cexInitBelief_obsClass_zero hS]

/-- Exact reachable belief family $\mathcal{R}$ generated from `initialClassBeliefs cexPartition
cexInitBelief`. -/
noncomputable def cexReachable :
    NonemptyObsClass cexPartition → Set (ProbabilityMeasure RefState) :=
  ExactReachableBeliefs cexPartition cexKernel cexZeroMassRef
    (initialClassBeliefs cexPartition cexInitBelief)

theorem isForwardClosedBeliefFamily_cexReachable :
    IsForwardClosedBeliefFamily cexPartition cexKernel cexZeroMassRef cexReachable :=
  isForwardClosedBeliefFamily_exactReachableBeliefs cexPartition cexKernel cexZeroMassRef
    (initialClassBeliefs_subset_classSupportedProb cexPartition cexInitBelief)

theorem cexInitBelief_mem_initialClassBeliefs :
    cexInitBelief ∈ initialClassBeliefs cexPartition cexInitBelief cexObs0 := by
  refine ⟨by rw [val_cexObs0, cexInitBelief_obsClass_zero]; exact one_ne_zero, ?_⟩
  ext S hS; rw [condProbMeasure_toMeasure_apply _ _ _ hS, val_cexObs0,
    cexInitBelief_obsClass_zero, div_one,
    cexMeasure_inter_obsClass_zero_eq cexInitBelief_obsClass_zero hS]

theorem cexObs1_ne_cexObs0 : cexObs1 ≠ cexObs0 :=
  fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (congrArg Subtype.val h)

theorem cexReachable_eq : ∀ k : NonemptyObsClass cexPartition,
    cexReachable k = if k = cexObs0 then {cexInitBelief} else ∅ := by
  have hsub : ∀ k μ, μ ∈ cexReachable k →
      μ ∈ (if k = cexObs0 then ({cexInitBelief} : Set (ProbabilityMeasure RefState)) else ∅) := by
    intro k μ hμ; induction hμ with
    | @base j ν hν =>
      rcases cexObs_cases j with rfl | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Set.mem_singleton_iff]
        rcases hν with ⟨_, rfl⟩; exact cexInitBelief_mem_initialClassBeliefs.choose_spec.symm
      · exact (hν.choose cexInitBelief_obsClass_one).elim
    | @step j k' ν u _ hpos ih =>
      rcases cexObs_cases j with rfl | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Set.mem_singleton_iff] at ih; subst ih
        rcases cexObs_cases k' with rfl | rfl
        · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Set.mem_singleton_iff]
          exact filterUpdate_cexInitBelief_zero u
        · change 0 < classProb cexPartition cexKernel cexInitBelief u 1 at hpos
          rw [classProb_cexKernel_one] at hpos; exact (lt_irrefl (0 : ℝ) hpos).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (cexObs1_ne_cexObs0 h).elim] at ih; exact ih.elim
  intro k; refine Set.Subset.antisymm (hsub k) ?_
  rcases cexObs_cases k with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Set.singleton_subset_iff]
    exact subset_exactReachableBeliefs _ _ _ _ _ cexInitBelief_mem_initialClassBeliefs
  · rw [ite_eq_right_iff.mpr fun h ↦ (cexObs1_ne_cexObs0 h).elim]; exact Set.empty_subset _

theorem reachableInfoSet_cexReachable_eq :
    ReachableInfoSet cexPartition cexReachable = {cexInitInfoState} := by
  ext I; rw [mem_reachableInfoSet_iff, cexReachable_eq I.obsLabel, Set.mem_singleton_iff]
  rcases cexObs_cases I.obsLabel with h0 | h1
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h0).elim, Set.mem_singleton_iff]
    exact ⟨fun hb ↦ InfoSpace.ext h0 hb, fun hI ↦ by rw [hI]; rfl⟩
  · rw [ite_eq_right_iff.mpr fun h0 ↦ (cexObs1_ne_cexObs0 (h1 ▸ h0)).elim]
    exact ⟨False.elim, fun hI ↦
      cexObs1_ne_cexObs0 (h1 ▸ (show I.obsLabel = cexObs0 by rw [hI]; rfl))⟩

/-- Exact measurable dynamic-programming model on `InfoSpace cexPartition`. -/
noncomputable def cexExactDP (α : ℝ) : MeasurableDPModel cexPartition (filteredCost cexStageCost)
    (infoKernel cexPartition cexKernel cexZeroMassRef) α :=
  exactMeasurableDPModel_of_countable_action cexPartition cexKernel cexZeroMassRef
    cexBoundedStageCost α

/-- Closed-form candidate $V^*(j, \mu) = \mu((5/12, 1]) / (1 - \alpha)$ in $B_b(\mathcal{I})$. -/
noncomputable def cexExactValueFn (α : ℝ) : BoundedInfoFn cexPartition :=
  BoundedBorelMap.ofFunction
    (fun I : InfoSpace cexPartition ↦ (I.belief : Measure RefState).real cexCostSet / (1 - α))
    (((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id
        cexCostSet measurableSet_cexCostSet).ennreal_toReal.comp
        InfoSpace.measurable_belief).div_const (1 - α))
    ⟨1 / |1 - α|, div_nonneg zero_le_one (abs_nonneg _), fun I ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg measureReal_nonneg]
      exact div_le_div_of_nonneg_right
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) (abs_nonneg _)⟩

@[simp] theorem cexExactValueFn_apply (α : ℝ) (I : InfoSpace cexPartition) :
    cexExactValueFn α I = (I.belief : Measure RefState).real cexCostSet / (1 - α) :=
  BoundedBorelMap.ofFunction_apply _ _ _ I

theorem cexKernel_cexCostSet (x : RefState) (u : Unit) :
    (cexKernel (x, u)).real cexCostSet = cexCostSet.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : 5 / 12 < x.1
  · rw [Set.indicator_of_mem (hx : x ∈ cexCostSet), Measure.real,
      cexKernel_of_gt_fiveTwelfths hx u, smul_refLeb_Ioc_apply_eq_one (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) measurableSet_cexCostSet fun _ hy ↦ hy.1, ENNReal.toReal_one]
  · rw [Set.indicator_of_notMem (hx : x ∉ cexCostSet), Measure.real]; push Not at hx
    by_cases hx1 : x.1 ≤ 1 / 4
    · rw [cexKernel_of_le_quarter hx1 u, smul_apply,
        Measure.restrict_apply measurableSet_cexCostSet,
        cexInter_eq_empty_of_disj fun y (hy1 : (5 : ℝ) / 12 < y.1) hy2 ↦ by linarith [hy2.2],
        measure_empty, smul_zero, ENNReal.toReal_zero]
    · push Not at hx1; rw [cexKernel_of_mem_mid hx1 hx u, smul_apply,
        Measure.restrict_apply measurableSet_cexCostSet,
        cexInter_eq_empty_of_disj fun y (hy1 : (5 : ℝ) / 12 < y.1) hy2 ↦ by linarith [hy2.2],
        measure_empty, smul_zero, ENNReal.toReal_zero]

theorem predictiveOp_cexKernel_cexCostSet (μ : ProbabilityMeasure RefState) (u : Unit) :
    (predictiveOp cexKernel u μ : Measure RefState).real cexCostSet =
      (μ : Measure RefState).real cexCostSet := by
  rw [predictiveOp_real_apply _ u μ measurableSet_cexCostSet]; simp_rw [cexKernel_cexCostSet]
  rw [integral_indicator measurableSet_cexCostSet, setIntegral_const, smul_eq_mul, mul_one]

private theorem integral_infoKernel_cex_eq_obs0 (I : InfoSpace cexPartition) (u : Unit)
    (v : InfoSpace cexPartition → ℝ) :
    ∫ I', v I' ∂infoKernel cexPartition cexKernel cexZeroMassRef (I, u) =
      v (infoUpdate cexPartition cexKernel cexZeroMassRef I u cexObs0) := by
  rw [integral_infoKernel, Finset.sum_eq_single cexObs0]
  · rw [show infoObsProb cexPartition cexKernel I u cexObs0 = 1 from
      classProb_cexKernel_zero I.belief u, one_mul]
  · intro k _ hk; rcases cexObs_cases k with rfl | rfl
    · exact (hk rfl).elim
    · rw [show infoObsProb cexPartition cexKernel I u cexObs1 = 0 from
        classProb_cexKernel_one I.belief u, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem integral_infoKernel_cexExactValueFn (α : ℝ) (I : InfoSpace cexPartition) (u : Unit) :
    ∫ I', cexExactValueFn α I' ∂infoKernel cexPartition cexKernel cexZeroMassRef (I, u) =
      (I.belief : Measure RefState).real cexCostSet / (1 - α) := by
  have hpos : 0 < classProb cexPartition cexKernel I.belief u cexObs0.1 := by
    rw [val_cexObs0, classProb_cexKernel_zero]; exact zero_lt_one
  rw [integral_infoKernel_cex_eq_obs0, cexExactValueFn_apply, infoUpdate_belief,
    filterUpdate_of_pos cexPartition cexKernel cexZeroMassRef cexObs0.1 cexObs0.2 hpos,
    condProbMeasure_real_apply _ _ _ measurableSet_cexCostSet]
  simp only [Measure.real, val_cexObs0,
    cexMeasure_inter_obsClass_zero_eq (predictiveOp_cexKernel_obsClass_zero I.belief u)
      measurableSet_cexCostSet, predictiveOp_cexKernel_obsClass_zero, ENNReal.toReal_one, div_one]
  exact congrArg (· / (1 - α)) (predictiveOp_cexKernel_cexCostSet I.belief u)

/-- Exact closed-form identification of the Bellman fixed point:
$V^*(j, \mu) = \mu((5/12, 1]) / (1 - \alpha)$ for all $(j, \mu) \in \mathcal{I}$. -/
theorem cexExactValueFn_eq_bellmanFixedPoint {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    cexExactValueFn α = bellmanFixedPoint (cexExactDP α) hα₀ hα₁ := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  refine eq_bellmanFixedPoint_of_fixedPoint (cexExactDP α) hα₀ hα₁ ?_
  ext I; rw [bellmanOp_apply, rawBellmanOp_infoKernel_eq, ciInf_unique, PUnit.default_eq_unit,
    filteredCost_cexStageCost_eq, show ∑ k : NonemptyObsClass cexPartition,
        infoObsProb cexPartition cexKernel I () k *
          cexExactValueFn α (infoUpdate cexPartition cexKernel cexZeroMassRef I () k) =
        ∫ I', cexExactValueFn α I' ∂infoKernel cexPartition cexKernel cexZeroMassRef (I, ()) from
      (integral_infoKernel _ _ _ I () _).symm,
    integral_infoKernel_cexExactValueFn, cexExactValueFn_apply]
  field_simp [h1α]; ring

/-- Exact optimal value $V^*$ is globally classwise $(1 / (1 - \alpha))$-Lipschitz in total
variation on all of $\mathcal{I}$. -/
theorem isClasswiseTVLipschitz_cexExactValueFn {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    IsClasswiseTVLipschitz (1 / (1 - α)) (bellmanFixedPoint (cexExactDP α) hα₀ hα₁) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  rw [← cexExactValueFn_eq_bellmanFixedPoint hα₀ hα₁]
  refine ⟨div_nonneg zero_le_one h1α.le, fun I₁ I₂ _ ↦ ?_⟩
  change |cexExactValueFn α I₁ - cexExactValueFn α I₂| ≤ _
  rw [cexExactValueFn_apply, cexExactValueFn_apply, ← sub_div, abs_div, abs_of_pos h1α,
    div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left
    (abs_measureReal_sub_le_tvProbDist I₁.belief I₂.belief measurableSet_cexCostSet)
    (inv_nonneg.mpr h1α.le)

end Papers.arxiv_2608_13825
