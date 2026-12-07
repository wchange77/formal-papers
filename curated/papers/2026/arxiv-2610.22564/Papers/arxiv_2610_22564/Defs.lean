module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Jakob Gawlikowski,
   Michele Caprio, "Deterministic Bounds on Accuracy and Stability of Metric-Space Regression
   and Classification", arXiv:2610.22564 (v1), https://arxiv.org/abs/2610.22564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Semicontinuity.Defs
import PaperLib.Geometry.MetricMagnitude.HeineBorel

/-!
# Deterministic Framework, Feasible Sets, and Average Kernel Size

Formalizes the deterministic problem formulation, set-valued predictors, empirical regression loss,
upper and lower hemicontinuity bridges, local and global Lipschitz stability constants,
threshold-based feasible-set approximation, and the average kernel size under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.feasibleSet`: feasible target multiset `F_x` relative to an admissible
  input-target multiset.
- `Papers.arxiv_2610_22564.IsAdmissibleEnlargement`,
  `Papers.arxiv_2610_22564.ExistsAdmissibleEnlargement`: admissible dataset enlargement with
  genuine target ambiguity.
- `Papers.arxiv_2610_22564.heineBorel_iff`: characterization of `ProperSpace` via compactness of
  closed bounded subsets.
- `Papers.arxiv_2610_22564.empiricalError`, `Papers.arxiv_2610_22564.empiricalEError`:
  empirical root-`p` Hausdorff regression error on finite datasets.
- `Papers.arxiv_2610_22564.upperInverse`, `Papers.arxiv_2610_22564.lowerInverse`,
  `Papers.arxiv_2610_22564.upperHemicontinuousAt_iff_upperInverse`,
  `Papers.arxiv_2610_22564.lowerHemicontinuousAt_iff_lowerInverse`: upper/lower inverse bridges
  to `UpperHemicontinuousAt` and `LowerHemicontinuousAt`.
- `Papers.arxiv_2610_22564.localLipConst`, `Papers.arxiv_2610_22564.globalLipConst`,
  `Papers.arxiv_2610_22564.IsSetLipschitz`: local and global Hausdorff Lipschitz constants.
- `Papers.arxiv_2610_22564.IsThresholdCompatible`,
  `Papers.arxiv_2610_22564.ConstructedDataset`,
  `Papers.arxiv_2610_22564.approxFeasibleSets`,
  `Papers.arxiv_2610_22564.averageKernelSize`: threshold admissibility compatibility,
  feasible-set approximation algorithm, and average kernel size.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Definition `\label{def:feassetd}`: `feasibleSet`
  - Assumption `\label{as:feassetd}`: `IsAdmissibleEnlargement`, `ExistsAdmissibleEnlargement`
  - Equation `(1.3)`: `empiricalError`, `empiricalEError`
  - Assumption `\label{as:heineBy}`: `heineBorel_iff`
  - Remark `\label{rem:setvaluedloss}`: `empiricalError_mono_set`
  - Local/global Lipschitz constants and Definition `\label{def:hemicont}`: `localLipConst`,
    `globalLipConst`, `upperInverse`, `lowerInverse`, `upperHemicontinuousAt_iff_upperInverse`,
    `lowerHemicontinuousAt_iff_lowerInverse`
  - Assumption `\label{as:levelstauxy}`: `IsThresholdCompatible`
  - Algorithm `\label{alg:feasset}`: `ConstructedDataset`, `approxFeasibleSets`
  - Definition of average kernel size: `averageKernelSize`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open scoped ENNReal NNReal Topology
open Metric Filter Set

/-! ### Feasible multisets and admissible dataset enlargements -/

section FeasibleSets

variable {X Y : Type*} {M₁ : Set Y} {M₂ : Set X}

/-- Convert an indexed finite dataset `d : Fin M → α` into its underlying multiset of `M` tuples. -/
def datasetOfFn {α : Type*} {M : ℕ} (d : Fin M → α) : Multiset α :=
  Finset.univ.val.map d

theorem datasetOfFn_def {α : Type*} {M : ℕ} (d : Fin M → α) :
    datasetOfFn d = Finset.univ.val.map d := by
  rfl

@[simp]
theorem card_datasetOfFn {α : Type*} {M : ℕ} (d : Fin M → α) :
    (datasetOfFn d).card = M := by
  simp [datasetOfFn]

@[simp]
theorem mem_datasetOfFn_iff {α : Type*} {M : ℕ} {d : Fin M → α} {a : α} :
    a ∈ datasetOfFn d ↔ ∃ m : Fin M, d m = a := by
  simp [datasetOfFn]

@[simp]
theorem sum_map_datasetOfFn {α β : Type*} [AddCommMonoid β] {M : ℕ}
    (d : Fin M → α) (f : α → β) :
    ((datasetOfFn d).map f).sum = ∑ m : Fin M, f (d m) := by
  simp [datasetOfFn, Finset.sum, Function.comp_def]

/-- For an admissible input-target multiset `R` on `M₁ × M₂` and an input `x : M₂`, the feasible
multiset `F_x` collects all targets `y : M₁` paired with `x` in `R`, preserving multiplicities. -/
noncomputable def feasibleSet (R : Multiset (M₁ × M₂)) (x : M₂) : Multiset M₁ :=
  (@Multiset.filter _ (fun p : M₁ × M₂ ↦ p.2 = x) (Classical.decPred _) R).map Prod.fst

@[simp]
theorem mem_feasibleSet_iff {R : Multiset (M₁ × M₂)} {x : M₂} {y : M₁} :
    y ∈ feasibleSet R x ↔ (y, x) ∈ R := by
  classical
  simp only [feasibleSet, Multiset.mem_map, Multiset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨y, x, ⟨hmem, rfl⟩, rfl⟩

theorem count_feasibleSet {R : Multiset (M₁ × M₂)} {x : M₂} [DecidableEq M₁] [DecidableEq M₂]
    (y : M₁) :
    (feasibleSet R x).count y = R.count (y, x) := by
  induction R using Multiset.induction_on with
  | empty => simp [feasibleSet]
  | cons a s ih =>
    rcases a with ⟨y', x'⟩
    by_cases hx : x' = x
    · subst hx
      by_cases hy : y' = y
      · subst hy
        simp only [feasibleSet, Multiset.filter_cons_of_pos, Multiset.map_cons,
          Multiset.count_cons_self, Multiset.count_cons_self]
        exact congrArg (· + 1) ih
      · have hy' : y ≠ y' := Ne.symm hy
        have hne : (y, x') ≠ (y', x') := fun h ↦ hy' (Prod.ext_iff.mp h).1
        simp only [feasibleSet, Multiset.filter_cons_of_pos, Multiset.map_cons,
          Multiset.count_cons_of_ne hy', Multiset.count_cons_of_ne hne]
        exact ih
    · have hne' : (y, x) ≠ (y', x') := fun h ↦ hx (Prod.ext_iff.mp h).2.symm
      have hfilt : @Multiset.filter _ (fun p : M₁ × M₂ ↦ p.2 = x) (Classical.decPred _)
          ((y', x') ::ₘ s) =
          @Multiset.filter _ (fun p : M₁ × M₂ ↦ p.2 = x) (Classical.decPred _) s :=
        @Multiset.filter_cons_of_neg _ (fun p : M₁ × M₂ ↦ p.2 = x) (Classical.decPred _)
          (y', x') s hx
      rw [feasibleSet, hfilt, ← feasibleSet, Multiset.count_cons_of_ne hne', ih]

/-- An enlargement `D_M'` of an observed dataset `D_M` inside an admissible input-target multiset
`R`, where at least one input `x : M₂` admits two distinct feasible targets `y ≠ y'`. -/
def IsAdmissibleEnlargement (D_M D_M' R : Multiset (M₁ × M₂)) : Prop :=
  D_M ≤ D_M' ∧ D_M ⊆ R ∧ D_M' ⊆ R ∧
    ∃ (x : M₂) (y y' : M₁), y ≠ y' ∧ y ∈ feasibleSet D_M' x ∧ y' ∈ feasibleSet D_M' x

@[simp]
theorem isAdmissibleEnlargement_iff {D_M D_M' R : Multiset (M₁ × M₂)} :
    IsAdmissibleEnlargement D_M D_M' R ↔
      D_M ≤ D_M' ∧ D_M ⊆ R ∧ D_M' ⊆ R ∧
        ∃ (x : M₂) (y y' : M₁), y ≠ y' ∧ y ∈ feasibleSet D_M' x ∧ y' ∈ feasibleSet D_M' x := by
  rfl

/-- Existence of an admissible multiset `R` and an ambiguous enlargement `D_M'` of `D_M`. -/
def ExistsAdmissibleEnlargement (D_M : Multiset (M₁ × M₂)) : Prop :=
  ∃ R D_M' : Multiset (M₁ × M₂), IsAdmissibleEnlargement D_M D_M' R

@[simp]
theorem existsAdmissibleEnlargement_iff {D_M : Multiset (M₁ × M₂)} :
    ExistsAdmissibleEnlargement D_M ↔
      ∃ R D_M' : Multiset (M₁ × M₂), IsAdmissibleEnlargement D_M D_M' R := by
  rfl

end FeasibleSets

/-! ### Heine-Borel characterization and Hausdorff singleton distance -/

/-- A metric space satisfies `ProperSpace` if and only if every closed and bounded subset is
compact (the Heine-Borel property). -/
theorem heineBorel_iff (Y : Type*) [MetricSpace Y] :
    ProperSpace Y ↔ ∀ s : Set Y, IsClosed s → Bornology.IsBounded s → IsCompact s :=
  Metric.properSpace_iff_isCompact_of_isClosed_isBounded

/-- Set-valued image `\phi(S) = \bigcup_{x \in S} \phi(x)` of a subset of inputs. -/
def predImage {M₂ Y : Type*} (φ : M₂ → Set Y) (S : Set M₂) : Set Y :=
  ⋃ x ∈ S, φ x

@[simp]
theorem mem_predImage_iff {M₂ Y : Type*} {φ : M₂ → Set Y} {S : Set M₂} {y : Y} :
    y ∈ predImage φ S ↔ ∃ x ∈ S, y ∈ φ x := by
  simp [predImage]

/-- Singleton-valued lift `x ↦ {φ x}` of a single-valued predictor `φ : M₂ → Y`. -/
def singletonPred {M₂ Y : Type*} (φ : M₂ → Y) : M₂ → Set Y :=
  fun x ↦ {φ x}

@[simp]
theorem singletonPred_apply {M₂ Y : Type*} (φ : M₂ → Y) (x : M₂) :
    singletonPred φ x = {φ x} := by
  rfl

section HausdorffSingleton

variable {Y : Type*} [MetricSpace Y]

/-- Every point of a nonempty bounded set `s` lies within `Metric.hausdorffDist {y} s` of `y`. -/
theorem dist_le_hausdorffDist_singleton_left {y z : Y} {s : Set Y}
    (hz : z ∈ s) (hbs : Bornology.IsBounded s) :
    dist y z ≤ Metric.hausdorffDist {y} s := by
  have hfin : Metric.hausdorffEDist s {y} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨z, hz⟩ (Set.singleton_nonempty y)
      hbs Bornology.isBounded_singleton
  calc
    dist y z = dist z y := dist_comm y z
    _ = Metric.infDist z {y} := (Metric.infDist_singleton).symm
    _ ≤ Metric.hausdorffDist s {y} := Metric.infDist_le_hausdorffDist_of_mem hz hfin
    _ = Metric.hausdorffDist {y} s := Metric.hausdorffDist_comm

theorem dist_le_hausdorffDist_singleton_right {y z : Y} {s : Set Y}
    (hz : z ∈ s) (hbs : Bornology.IsBounded s) :
    dist z y ≤ Metric.hausdorffDist s {y} := by
  rw [dist_comm, Metric.hausdorffDist_comm]
  exact dist_le_hausdorffDist_singleton_left hz hbs

/-- For a nonempty bounded prediction set `s`, the Hausdorff distance `d_Y^H({y}, s)` coincides
with the pointwise worst-case distance `\sup_{z \in s} d_Y(y, z)`. -/
theorem hausdorffDist_singleton_left_eq_ciSup {y : Y} {s : Set Y}
    (hs : s.Nonempty) (hbs : Bornology.IsBounded s) :
    Metric.hausdorffDist {y} s = ⨆ z : s, dist y z.1 := by
  have _ : Nonempty s := hs.to_subtype
  have hbdd : BddAbove (Set.range fun z : s ↦ dist y z.1) := by
    rcases hbs.subset_closedBall y with ⟨r, hr⟩
    refine ⟨max r 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz : dist z.1 y ≤ r := Metric.mem_closedBall.mp (hr z.2)
    exact (dist_comm y z.1 ▸ hz).trans (le_max_left r 0)
  apply le_antisymm
  · have hnn : 0 ≤ ⨆ z : s, dist y z.1 := by
      rcases hs with ⟨z₀, hz₀⟩
      exact dist_nonneg.trans (le_ciSup hbdd ⟨z₀, hz₀⟩)
    refine Metric.hausdorffDist_le_of_mem_dist hnn ?_ ?_
    · intro w hw
      rcases Set.mem_singleton_iff.mp hw with rfl
      rcases hs with ⟨z₀, hz₀⟩
      exact ⟨z₀, hz₀, le_ciSup hbdd ⟨z₀, hz₀⟩⟩
    · intro z hz
      exact ⟨y, Set.mem_singleton y, by simpa [dist_comm] using le_ciSup hbdd ⟨z, hz⟩⟩
  · exact ciSup_le fun z ↦ dist_le_hausdorffDist_singleton_left z.2 hbs

/-- Enlarging a nonempty bounded prediction set cannot reduce its Hausdorff distance to `{y}`. -/
theorem hausdorffDist_singleton_mono {y : Y} {s t : Set Y}
    (hs : s.Nonempty) (hst : s ⊆ t) (hbt : Bornology.IsBounded t) :
    Metric.hausdorffDist {y} s ≤ Metric.hausdorffDist {y} t := by
  rw [hausdorffDist_singleton_left_eq_ciSup hs (hbt.subset hst)]
  have _ : Nonempty s := hs.to_subtype
  exact ciSup_le fun z ↦ dist_le_hausdorffDist_singleton_left (hst z.2) hbt

end HausdorffSingleton

/-! ### Empirical regression error -/

section EmpiricalError

variable {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}

/-- Empirical root-`p` Hausdorff regression error `\mathcal{L}(\mathcal{D}_M, \phi, p)` of a
set-valued predictor `\phi : M₂ → Set Y` over a finite dataset multiset `D`. -/
noncomputable def empiricalError (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) (p : ℝ) : ℝ :=
  ((1 / (D.card : ℝ)) *
    (D.map fun q ↦ Metric.hausdorffDist {(q.1 : Y)} (φ q.2) ^ p).sum) ^ (1 / p)

theorem empiricalError_def (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) (p : ℝ) :
    empiricalError D φ p =
      ((1 / (D.card : ℝ)) *
        (D.map fun q ↦ Metric.hausdorffDist {(q.1 : Y)} (φ q.2) ^ p).sum) ^ (1 / p) := by
  rfl

@[simp]
theorem empiricalError_datasetOfFn {M : ℕ} (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) (p : ℝ) :
    empiricalError (datasetOfFn d) φ p =
      ((1 / (M : ℝ)) *
        ∑ m : Fin M, Metric.hausdorffDist {((d m).1 : Y)} (φ (d m).2) ^ p) ^ (1 / p) := by
  simp [empiricalError]

theorem empiricalError_nonneg (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) (p : ℝ) :
    0 ≤ empiricalError D φ p := by
  apply Real.rpow_nonneg
  refine mul_nonneg (by positivity) ?_
  refine Multiset.sum_nonneg ?_
  intro r hr
  rcases Multiset.mem_map.mp hr with ⟨q, _, rfl⟩
  exact Real.rpow_nonneg Metric.hausdorffDist_nonneg p

/-- Extended-real empirical root-`p` Hausdorff regression error via `Metric.hausdorffEDist`,
capturing unbounded prediction sets without finite clamping. -/
noncomputable def empiricalEError (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) (p : ℝ) : ℝ≥0∞ :=
  ((1 / (D.card : ℝ≥0∞)) *
    (D.map fun q ↦ Metric.hausdorffEDist {(q.1 : Y)} (φ q.2) ^ p).sum) ^ (1 / p)

theorem empiricalEError_def (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) (p : ℝ) :
    empiricalEError D φ p =
      ((1 / (D.card : ℝ≥0∞)) *
        (D.map fun q ↦ Metric.hausdorffEDist {(q.1 : Y)} (φ q.2) ^ p).sum) ^ (1 / p) := by
  rfl

/-- Enlarging nonempty bounded prediction sets pointwise cannot reduce the empirical regression
loss. -/
theorem empiricalError_mono_set (D : Multiset (M₁ × M₂)) {φ₁ φ₂ : M₂ → Set Y} {p : ℝ}
    (hp : 1 ≤ p) (hne : ∀ x, (φ₁ x).Nonempty) (hsub : ∀ x, φ₁ x ⊆ φ₂ x)
    (hbdd : ∀ x, Bornology.IsBounded (φ₂ x)) :
    empiricalError D φ₁ p ≤ empiricalError D φ₂ p := by
  have hp0 : 0 ≤ p := by linarith
  have hinv : 0 ≤ 1 / p := by positivity
  apply Real.rpow_le_rpow
  · refine mul_nonneg (by positivity) (Multiset.sum_nonneg ?_)
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨q, _, rfl⟩
    exact Real.rpow_nonneg Metric.hausdorffDist_nonneg p
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Multiset.sum_map_le_sum_map _ _ fun q _ ↦
      Real.rpow_le_rpow Metric.hausdorffDist_nonneg
        (hausdorffDist_singleton_mono (hne q.2) (hsub q.2) (hbdd q.2)) hp0
  · exact hinv

end EmpiricalError

/-! ### Hemicontinuity bridges and local/global Lipschitz constants -/

section HemicontinuityAndLipschitz

/-- Upper (strong) inverse `\phi^u(A) = \{x : \phi(x) \subseteq A\}` of a set-valued map. -/
def upperInverse {α β : Type*} (φ : α → Set β) (A : Set β) : Set α :=
  {x | φ x ⊆ A}

@[simp]
theorem mem_upperInverse_iff {α β : Type*} {φ : α → Set β} {A : Set β} {x : α} :
    x ∈ upperInverse φ A ↔ φ x ⊆ A := by
  rfl

/-- Lower (weak) inverse `\phi^l(A) = \{x : (\phi(x) \cap A) \ne \emptyset\}` of a set-valued
map. -/
def lowerInverse {α β : Type*} (φ : α → Set β) (A : Set β) : Set α :=
  {x | (φ x ∩ A).Nonempty}

@[simp]
theorem mem_lowerInverse_iff {α β : Type*} {φ : α → Set β} {A : Set β} {x : α} :
    x ∈ lowerInverse φ A ↔ (φ x ∩ A).Nonempty := by
  rfl

/-- Equivalence between `UpperHemicontinuousAt` and the upper-inverse neighborhood characterization
`∀ U ∈ 𝓝ˢ (φ x), φ^u(U) ∈ 𝓝 x`. -/
theorem upperHemicontinuousAt_iff_upperInverse {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {φ : α → Set β} {x : α} :
    UpperHemicontinuousAt φ x ↔ ∀ U ∈ 𝓝ˢ (φ x), upperInverse φ U ∈ 𝓝 x := by
  rw [upperHemicontinuousAt_iff]
  constructor
  · intro h U hU
    rcases mem_nhdsSet_iff_exists.mp hU with ⟨W, hW_open, hφW, hWU⟩
    filter_upwards [h W (hW_open.mem_nhdsSet.mpr hφW)] with z hz
    exact (subset_of_mem_nhdsSet hz).trans hWU
  · intro h U hU
    rcases mem_nhdsSet_iff_exists.mp hU with ⟨W, hW_open, hφW, hWU⟩
    filter_upwards [h W (hW_open.mem_nhdsSet.mpr hφW)] with z hz
    exact Filter.mem_of_superset (hW_open.mem_nhdsSet.mpr hz) hWU

/-- Equivalence between `LowerHemicontinuousAt` and the lower-inverse neighborhood characterization
`∀ U, IsOpen U → (φ x ∩ U).Nonempty → φ^l(U) ∈ 𝓝 x`. -/
theorem lowerHemicontinuousAt_iff_lowerInverse {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {φ : α → Set β} {x : α} :
    LowerHemicontinuousAt φ x ↔
      ∀ U, IsOpen U → (φ x ∩ U).Nonempty → lowerInverse φ U ∈ 𝓝 x :=
  lowerHemicontinuousAt_iff

/-- Continuity of a set-valued map at `x` as simultaneous upper and lower hemicontinuity. -/
def SetValuedContinuousAt {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (φ : α → Set β) (x : α) : Prop :=
  UpperHemicontinuousAt φ x ∧ LowerHemicontinuousAt φ x

/-- Continuity of a set-valued map everywhere on its domain. -/
def SetValuedContinuous {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (φ : α → Set β) : Prop :=
  UpperHemicontinuous φ ∧ LowerHemicontinuous φ

@[simp]
theorem setValuedContinuous_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {φ : α → Set β} :
    SetValuedContinuous φ ↔ ∀ x, SetValuedContinuousAt φ x :=
  forall_and.symm

/-- Local `\epsilon`-Lipschitz constant `L^\epsilon(\phi, x) \in [0, \infty]` of a set-valued map
`\phi : M₂ → Set Y` at `x : M₂`. -/
noncomputable def localLipConst {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₂ : Set X}
    (φ : M₂ → Set Y) (ε : ℝ) (x : M₂) : ℝ≥0∞ :=
  ⨆ z : {z : M₂ // 0 < dist z x ∧ dist z x ≤ ε},
    ENNReal.ofReal (Metric.hausdorffDist (φ x) (φ z.val) / dist x z.val)

theorem localLipConst_def {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₂ : Set X}
    (φ : M₂ → Set Y) (ε : ℝ) (x : M₂) :
    localLipConst φ ε x =
      ⨆ z : {z : M₂ // 0 < dist z x ∧ dist z x ≤ ε},
        ENNReal.ofReal (Metric.hausdorffDist (φ x) (φ z.val) / dist x z.val) := by
  rfl

/-- Global Lipschitz constant `L(\phi) \in [0, \infty]` of a set-valued map `\phi : M₂ → Set Y`. -/
noncomputable def globalLipConst {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₂ : Set X}
    (φ : M₂ → Set Y) : ℝ≥0∞ :=
  ⨆ p : {p : M₂ × M₂ // 0 < dist p.1 p.2},
    ENNReal.ofReal (Metric.hausdorffDist (φ p.val.1) (φ p.val.2) / dist p.val.1 p.val.2)

theorem globalLipConst_def {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₂ : Set X}
    (φ : M₂ → Set Y) :
    globalLipConst φ =
      ⨆ p : {p : M₂ × M₂ // 0 < dist p.1 p.2},
        ENNReal.ofReal (Metric.hausdorffDist (φ p.val.1) (φ p.val.2) / dist p.val.1 p.val.2) := by
  rfl

theorem localLipConst_le_globalLipConst {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₂ : Set X} (φ : M₂ → Set Y) (ε : ℝ) (x : M₂) :
    localLipConst φ ε x ≤ globalLipConst φ := by
  rw [localLipConst, globalLipConst]
  refine iSup_le fun z ↦ ?_
  have hpos : 0 < dist x z.val := dist_comm z.val x ▸ z.property.1
  exact le_iSup_of_le ⟨(x, z.val), hpos⟩ le_rfl

/-- Set-valued `L`-Lipschitz regularity with respect to Hausdorff distance. -/
def IsSetLipschitz {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₂ : Set X}
    (L : ℝ) (φ : M₂ → Set Y) : Prop :=
  0 ≤ L ∧ ∀ x z : M₂, Metric.hausdorffDist (φ x) (φ z) ≤ L * dist x z

@[simp]
theorem isSetLipschitz_iff {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₂ : Set X}
    {L : ℝ} {φ : M₂ → Set Y} :
    IsSetLipschitz L φ ↔ 0 ≤ L ∧ ∀ x z : M₂, Metric.hausdorffDist (φ x) (φ z) ≤ L * dist x z := by
  rfl

theorem IsSetLipschitz.globalLipConst_le {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₂ : Set X} {L : ℝ} {φ : M₂ → Set Y} (hL : IsSetLipschitz L φ) :
    globalLipConst φ ≤ ENNReal.ofReal L := by
  rw [globalLipConst]
  refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
  exact (div_le_iff₀ p.property).mpr (hL.2 p.val.1 p.val.2)

end HemicontinuityAndLipschitz

/-! ### Threshold compatibility, feasible-set approximation algorithm, and average kernel size -/

section ConstructedAndKernelSize

/-- Output of the finite-sample feasible-set construction over `K` anchors: anchor inputs `x_k`,
feasible-set cardinalities `N(k)`, and allocated target families `{y_{k,n}}_{n=1}^{N(k)}`. -/
@[ext]
structure ConstructedDataset {X Y : Type*} (M₁ : Set Y) (M₂ : Set X) (K : ℕ) where
  /-- Anchor inputs `x_1, \dots, x_K \in M₂`. -/
  anchor : Fin K → M₂
  /-- Feasible-set sizes `N(k)` for `k \in \{1, \dots, K\}`. -/
  cardFeasible : Fin K → ℕ
  /-- Allocated target values `y_{k, n} \in M₁` for `1 \le n \le N(k)`. -/
  target : ∀ k : Fin K, Fin (cardFeasible k) → M₁

/-- Finite feasible multiset `F_{x_k}^{N(k)} = \{y_{k,n}\}_{n=1}^{N(k)}` at anchor `k`. -/
def ConstructedDataset.feasibleMultiset {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) (k : Fin K) : Multiset M₁ :=
  datasetOfFn (C.target k)

theorem ConstructedDataset.feasibleMultiset_def {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) (k : Fin K) :
    C.feasibleMultiset k = datasetOfFn (C.target k) := by
  rfl

/-- Total sample count `M' = \sum_{k=1}^K N(k)` of the constructed dataset. -/
def ConstructedDataset.totalSamples {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) : ℕ :=
  ∑ k : Fin K, C.cardFeasible k

@[simp]
theorem ConstructedDataset.totalSamples_def {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) :
    C.totalSamples = ∑ k : Fin K, C.cardFeasible k := by
  rfl

/-- Constructed dataset multiset `\mathcal{D}_{M'} = \{(y_{k,n}, x_k) : 1 \le k \le K,
1 \le n \le N(k)\}`. -/
def ConstructedDataset.toMultiset {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) : Multiset (M₁ × M₂) :=
  Finset.univ.val.bind fun k : Fin K ↦ datasetOfFn fun n ↦ (C.target k n, C.anchor k)

theorem ConstructedDataset.toMultiset_def {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) :
    C.toMultiset = Finset.univ.val.bind fun k : Fin K ↦ datasetOfFn fun n ↦
      (C.target k n, C.anchor k) := by
  rfl

@[simp]
theorem ConstructedDataset.card_toMultiset {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) :
    C.toMultiset.card = C.totalSamples := by
  simp [ConstructedDataset.toMultiset, ConstructedDataset.totalSamples, Finset.sum]

theorem ConstructedDataset.mem_toMultiset_iff {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ}
    (C : ConstructedDataset M₁ M₂ K) (q : M₁ × M₂) :
    q ∈ C.toMultiset ↔ ∃ (k : Fin K) (n : Fin (C.cardFeasible k)),
      (C.target k n, C.anchor k) = q := by
  simp [ConstructedDataset.toMultiset]

theorem ConstructedDataset.empiricalError_eq {X Y : Type*} [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {K : ℕ} (C : ConstructedDataset M₁ M₂ K)
    (φ : M₂ → Set Y) (p : ℝ) :
    empiricalError C.toMultiset φ p =
      ((1 / (C.totalSamples : ℝ)) *
        ∑ k : Fin K, ∑ n : Fin (C.cardFeasible k),
          Metric.hausdorffDist {(C.target k n : Y)} (φ (C.anchor k)) ^ p) ^ (1 / p) := by
  simp [empiricalError, ConstructedDataset.toMultiset, Multiset.map_bind, Finset.sum]

theorem ConstructedDataset.empiricalEError_eq {X Y : Type*} [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {K : ℕ} (C : ConstructedDataset M₁ M₂ K)
    (φ : M₂ → Set Y) (p : ℝ) :
    empiricalEError C.toMultiset φ p =
      ((1 / (C.totalSamples : ℝ≥0∞)) *
        ∑ k : Fin K, ∑ n : Fin (C.cardFeasible k),
          Metric.hausdorffEDist {(C.target k n : Y)} (φ (C.anchor k)) ^ p) ^ (1 / p) := by
  simp [empiricalEError, ConstructedDataset.toMultiset, Multiset.map_bind, Finset.sum]

/-- Threshold compatibility with admissibility: positive thresholds `\tau_X, \tau_Y` such that
reassignments from observed pairs in `D_M` satisfying the target-distance or input-distance
threshold criterion belong to the admissible multiset `R`. -/
def IsThresholdCompatible {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} (D_M R : Multiset (M₁ × M₂)) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) : Prop :=
  (∀ x, 0 < τ_X x) ∧ (∀ y, 0 < τ_Y y) ∧
    ∀ p q : M₁ × M₂, p ∈ D_M → q ∈ D_M →
      (dist (q.1 : Y) (p.1 : Y) ≤ τ_Y p.1 ∨ dist q.2 p.2 ≤ τ_X p.2) →
      (q.1, p.2) ∈ R

@[simp]
theorem isThresholdCompatible_iff {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {D_M R : Multiset (M₁ × M₂)} {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} :
    IsThresholdCompatible D_M R τ_X τ_Y ↔
      (∀ x, 0 < τ_X x) ∧ (∀ y, 0 < τ_Y y) ∧
        ∀ p q : M₁ × M₂, p ∈ D_M → q ∈ D_M →
          (dist (q.1 : Y) (p.1 : Y) ≤ τ_Y p.1 ∨ dist q.2 p.2 ≤ τ_X p.2) →
          (q.1, p.2) ∈ R := by
  rfl

/-- Deterministic realization of the feasible-set approximation algorithm given an indexed dataset
`d : Fin M → M₁ × M₂`, cap `N_max`, thresholds `\tau_X, \tau_Y`, without-replacement anchor indices
`ancIdx : Fin K ↪ Fin M`, and without-replacement candidate sampling orders `candOrder k`. -/
noncomputable def approxAcceptedIndices {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M) (candOrder : Fin K → List (Fin M))
    (k : Fin K) : List (Fin M) :=
  ((candOrder k).filter fun j ↦
    @decide (dist ((d j).1 : Y) ((d (ancIdx k)).1 : Y) ≤ τ_Y (d (ancIdx k)).1 ∨
      dist (d j).2 (d (ancIdx k)).2 ≤ τ_X (d (ancIdx k)).2) (Classical.propDecidable _)).take N_max

/-- Constructed dataset returned by the feasible-set approximation algorithm. -/
noncomputable def approxFeasibleSets {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) : ConstructedDataset M₁ M₂ K where
  anchor k := (d (ancIdx k)).2
  cardFeasible k := (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).length
  target k n := (d ((approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).get n)).1

@[simp]
theorem approxFeasibleSets_anchor {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) (k : Fin K) :
    (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).anchor k = (d (ancIdx k)).2 := by
  rfl

@[simp]
theorem approxFeasibleSets_cardFeasible {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) (k : Fin K) :
    (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).cardFeasible k =
      (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).length := by
  rfl

@[simp]
theorem approxFeasibleSets_target {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) (k : Fin K)
    (n : Fin ((approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).cardFeasible k)) :
    (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).target k n =
      (d ((approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).get
        (Fin.cast (approxFeasibleSets_cardFeasible d N_max τ_X τ_Y ancIdx candOrder k) n))).1 := by
  rfl

theorem approxFeasibleSets_cardFeasible_le {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) (k : Fin K) :
    (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).cardFeasible k ≤ N_max :=
  List.length_take_le _ _

theorem approxAcceptedIndices_nodup {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin K ↪ Fin M} {candOrder : Fin K → List (Fin M)}
    {k : Fin K} (hcand : (candOrder k).Nodup) :
    (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).Nodup :=
  (hcand.filter _).take

theorem mem_approxAcceptedIndices_criterion {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {M K : ℕ} {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin K ↪ Fin M} {candOrder : Fin K → List (Fin M)}
    {k : Fin K} {j : Fin M}
    (hj : j ∈ approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k) :
    j ∈ candOrder k ∧
      (dist ((d j).1 : Y) ((d (ancIdx k)).1 : Y) ≤ τ_Y (d (ancIdx k)).1 ∨
        dist (d j).2 (d (ancIdx k)).2 ≤ τ_X (d (ancIdx k)).2) := by
  have hmem := List.mem_of_mem_take hj
  rcases List.mem_filter.mp hmem with ⟨hcand, hdec⟩
  exact ⟨hcand, @of_decide_eq_true _ (Classical.propDecidable _) hdec⟩

/-- Average kernel size `\mathrm{Kersize}(\mathcal{D}_{M'}, p)_K` measuring sample-weighted
within-group average pairwise target distance across the `K` feasible sets. -/
noncomputable def averageKernelSize {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}
    {K : ℕ} (C : ConstructedDataset M₁ M₂ K) (p : ℝ) : ℝ :=
  ((1 / (C.totalSamples : ℝ)) *
    ∑ k : Fin K,
      if 1 < C.cardFeasible k then
        (2 / ((C.cardFeasible k : ℝ) - 1)) *
          ∑ q ∈ (Finset.univ : Finset (Fin (C.cardFeasible k) × Fin (C.cardFeasible k))).filter
            (fun q ↦ q.1 < q.2),
            dist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p
      else 0) ^ (1 / p)

theorem averageKernelSize_def {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}
    {K : ℕ} (C : ConstructedDataset M₁ M₂ K) (p : ℝ) :
    averageKernelSize C p =
      ((1 / (C.totalSamples : ℝ)) *
        ∑ k : Fin K,
          if 1 < C.cardFeasible k then
            (2 / ((C.cardFeasible k : ℝ) - 1)) *
              ∑ q ∈ (Finset.univ : Finset (Fin (C.cardFeasible k) × Fin (C.cardFeasible k))).filter
                (fun q ↦ q.1 < q.2),
                dist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p
          else 0) ^ (1 / p) := by
  rfl

theorem averageKernelSize_nonneg {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}
    {K : ℕ} (C : ConstructedDataset M₁ M₂ K) (p : ℝ) :
    0 ≤ averageKernelSize C p := by
  apply Real.rpow_nonneg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  split_ifs with hk
  · have hk' : (1 : ℝ) < C.cardFeasible k := Nat.one_lt_cast.mpr hk
    refine mul_nonneg (div_nonneg zero_le_two (by linarith)) ?_
    exact Finset.sum_nonneg fun q _ ↦ Real.rpow_nonneg dist_nonneg p
  · exact le_rfl

end ConstructedAndKernelSize

end Papers.arxiv_2610_22564
