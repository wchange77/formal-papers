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

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2610_22564.Defs
import PaperLib.Geometry.MetricMagnitude.HeineBorel

/-!
# Classification Target Spaces, Tie-Breaking Argmax, and Empirical Accuracy

Formalizes the probability simplex `\Delta^{C-1}` with half-`\ell_1` metric, the finite one-hot
classification decision and target space `\mathcal{Y}_C = \{e_1, \dots, e_C\}` with power-set
`\sigma`-algebra and normalized Hamming metric `d_H(e_c, e_{c'}) = \mathbf{1}_{\{c \ne c'\}}`, the
Borel-measurable tie-breaking `argmax` decision rule, and empirical classification accuracy under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.SimplexTarget`: probability simplex `\Delta^{C-1}` equipped with
  `d(y, y') = \frac{1}{2} \|y - y'\|_1`, `CompactSpace`, and `ProperSpace`.
- `Papers.arxiv_2610_22564.OneHotTarget`: finite one-hot target space `\mathcal{Y}_C` with
  normalized Hamming metric, power-set Borel `\sigma`-algebra, `ProperSpace`,
  `StandardBorelSpace`, and isometric embedding `OneHotTarget.toSimplex`.
- `Papers.arxiv_2610_22564.tieBreakArgmax`,
  `Papers.arxiv_2610_22564.measurable_tieBreakArgmax`: Borel-measurable tie-breaking `argmax`
  map from `\Delta^{C-1}` to `\mathcal{Y}_C`.
- `Papers.arxiv_2610_22564.empiricalAccuracy`: empirical classification accuracy via Hausdorff
  distance.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Equation `(1.4)`: `empiricalAccuracy`,
    `empiricalAccuracy_eq_one_sub_empiricalError`
  - Assumption `\label{as:convclassextra}`: `OneHotTarget`, `tieBreakArgmax`,
    `measurable_tieBreakArgmax`
  - Remark on classification target set extension (`\Delta^{C-1}` with `\frac{1}{2}\|\cdot\|_1`):
    `SimplexTarget`, `OneHotTarget.isometry_toSimplex`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open Metric Set

/-- Probability simplex `\Delta^{C-1} = \{p \in \mathbb{R}^C : p_i \ge 0,\ \sum_i p_i = 1\}`
equipped with half the `\ell_1` distance `d(y, y') = \frac{1}{2} \|y - y'\|_1`. -/
@[ext]
structure SimplexTarget (C : ℕ) where
  /-- Underlying probability vector in `\mathbb{R}^C`. -/
  vec : Fin C → ℝ
  /-- Coordinatewise nonnegativity `p_i \ge 0`. -/
  nonneg : ∀ i : Fin C, 0 ≤ vec i
  /-- Normalization `\sum_{i=1}^C p_i = 1`. -/
  sum_eq_one : ∑ i : Fin C, vec i = 1

/-- Equivalence between `SimplexTarget C` and `Convexity.StdSimplex ℝ (Fin C)`. -/
noncomputable def simplexTargetEquivStdSimplex (C : ℕ) :
    SimplexTarget C ≃ Convexity.StdSimplex ℝ (Fin C) where
  toFun y :=
    { weights := Finsupp.equivFunOnFinite.symm y.vec
      nonneg := fun i ↦ by simpa using y.nonneg i
      total := by simpa [Finsupp.sum_fintype] using y.sum_eq_one }
  invFun s :=
    { vec := s.weights
      nonneg := fun i ↦ s.nonneg i
      sum_eq_one := s.total_of_fintype }
  left_inv y := by ext i; simp
  right_inv s := by
    apply Convexity.StdSimplex.weights_inj.mp
    ext i
    simp

@[simp]
theorem simplexTargetEquivStdSimplex_weights_apply {C : ℕ} (y : SimplexTarget C) (i : Fin C) :
    (simplexTargetEquivStdSimplex C y).weights i = y.vec i := by
  simp [simplexTargetEquivStdSimplex]

@[simp]
theorem simplexTargetEquivStdSimplex_symm_vec {C : ℕ} (s : Convexity.StdSimplex ℝ (Fin C)) :
    ((simplexTargetEquivStdSimplex C).symm s).vec = s.weights := by
  rfl

noncomputable instance instMetricSpaceSimplexTarget (C : ℕ) : MetricSpace (SimplexTarget C) where
  dist y y' := (1 / 2 : ℝ) * ∑ i : Fin C, |y.vec i - y'.vec i|
  dist_self y := by simp
  dist_comm y y' := by simp only [abs_sub_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (x.vec i) (y.vec i) (z.vec i)
  eq_of_dist_eq_zero {x y} h := by
    have hsum : ∑ i : Fin C, |x.vec i - y.vec i| = 0 := by linarith
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin C)), |x.vec i - y.vec i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp hsum
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall i (Finset.mem_univ i)))

theorem SimplexTarget.dist_def {C : ℕ} (y y' : SimplexTarget C) :
    dist y y' = (1 / 2 : ℝ) * ∑ i : Fin C, |y.vec i - y'.vec i| := by
  rfl

/-- Subset of `\mathbb{R}^C` corresponding to `\Delta^{C-1}`. -/
def simplexSet (C : ℕ) : Set (Fin C → ℝ) :=
  {v : Fin C → ℝ | (∀ i : Fin C, 0 ≤ v i) ∧ ∑ i : Fin C, v i = 1}

/-- Homeomorphism between `SimplexTarget C` and the Euclidean subspace `simplexSet C`. -/
noncomputable def simplexTargetHomeomorph (C : ℕ) : SimplexTarget C ≃ₜ simplexSet C where
  toFun y := ⟨y.vec, y.nonneg, y.sum_eq_one⟩
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv y := by cases y; rfl
  right_inv y := by cases y; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / 2, by positivity, fun y hxy ↦ ?_⟩
    rw [Real.dist_eq]
    have hi : |y.vec i - x.vec i| ≤ ∑ j : Fin C, |y.vec j - x.vec j| :=
      Finset.single_le_sum (f := fun j : Fin C ↦ |y.vec j - x.vec j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hd : (1 / 2 : ℝ) * ∑ j : Fin C, |y.vec j - x.vec j| < ε / 2 := hxy
    linarith
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
      simpa [SimplexTarget.dist_def] using hε
    · refine ⟨ε / C, div_pos hε (Nat.cast_pos.mpr hC), fun y hxy ↦ ?_⟩
      change (1 / 2 : ℝ) * ∑ i : Fin C, |y.1 i - x.1 i| < ε
      have hcoord : ∀ j : Fin C, |y.1 j - x.1 j| < ε / C := fun j ↦ by
        have := (dist_pi_lt_iff (div_pos hε (Nat.cast_pos.mpr hC))).mp hxy j
        simpa [Real.dist_eq] using this
      have hsum : ∑ j : Fin C, |y.1 j - x.1 j| ≤ C * (ε / C) := by
        calc
          ∑ j : Fin C, |y.1 j - x.1 j| ≤ ∑ _ : Fin C, (ε / C) :=
            Finset.sum_le_sum fun j _ ↦ (hcoord j).le
          _ = C * (ε / C) := by simp
      have hCne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
      have hsum' : ∑ j : Fin C, |y.1 j - x.1 j| ≤ ε := by
        simpa [mul_div_cancel₀ _ hCne] using hsum
      have hnn : 0 ≤ ∑ j : Fin C, |y.1 j - x.1 j| :=
        Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      linarith

instance instCompactSpaceSimplexTarget (C : ℕ) : CompactSpace (SimplexTarget C) := by
  have hcomp : IsCompact (simplexSet C) := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin C ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · change IsClosed
        ({v : Fin C → ℝ | ∀ i : Fin C, 0 ≤ v i} ∩ {v : Fin C → ℝ | ∑ i : Fin C, v i = 1})
      refine IsClosed.inter ?_ ?_
      · have : {v : Fin C → ℝ | ∀ i : Fin C, 0 ≤ v i} =
            ⋂ i : Fin C, {v : Fin C → ℝ | 0 ≤ v i} := by ext; simp
        rw [this]
        exact isClosed_iInter fun i ↦ isClosed_le
          (continuous_const : Continuous fun _ : Fin C → ℝ ↦ (0 : ℝ)) (continuous_apply i)
      · exact isClosed_eq
          (by fun_prop : Continuous fun v : Fin C → ℝ ↦ ∑ i : Fin C, v i)
          (continuous_const : Continuous fun _ : Fin C → ℝ ↦ (1 : ℝ))
    · intro v hv i _
      refine ⟨hv.1 i, ?_⟩
      calc
        v i ≤ ∑ j : Fin C, v j :=
          Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)
        _ = 1 := hv.2
  have _ : CompactSpace (simplexSet C) := isCompact_iff_compactSpace.mp hcomp
  exact (simplexTargetHomeomorph C).symm.compactSpace

instance instProperSpaceSimplexTarget (C : ℕ) : ProperSpace (SimplexTarget C) :=
  Metric.properSpace_iff_isCompact_of_isClosed_isBounded.mpr fun _ hs _ ↦ hs.isCompact

/-- Canonical Borel `\sigma`-algebra on `SimplexTarget C`. -/
noncomputable instance instMeasurableSpaceSimplexTarget (C : ℕ) :
    MeasurableSpace (SimplexTarget C) :=
  borel (SimplexTarget C)

/-- `SimplexTarget C` is a Borel measurable space with respect to its half-`\ell_1` metric. -/
instance instBorelSpaceSimplexTarget (C : ℕ) : BorelSpace (SimplexTarget C) :=
  ⟨rfl⟩

/-- One-hot basis vector `e_c \in \Delta^{C-1}`. -/
def oneHotSimplex {C : ℕ} (c : Fin C) : SimplexTarget C where
  vec := Pi.single c 1
  nonneg i := by
    by_cases h : i = c
    · subst h; simp
    · simp [h]
  sum_eq_one := by simp

@[simp]
theorem oneHotSimplex_vec {C : ℕ} (c : Fin C) :
    (oneHotSimplex c).vec = Pi.single c 1 := by
  rfl

theorem dist_oneHotSimplex {C : ℕ} (c c' : Fin C) :
    dist (oneHotSimplex c) (oneHotSimplex c') = if c ≠ c' then 1 else 0 := by
  by_cases h : c = c'
  · subst h
    simp
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, SimplexTarget.dist_def]
    have hsum : ∑ i : Fin C, |(oneHotSimplex c).vec i - (oneHotSimplex c').vec i| = 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({c, c'} : Finset (Fin C)))]
      · rw [Finset.sum_pair h]
        simp only [oneHotSimplex_vec, Pi.single_eq_same, Pi.single_eq_of_ne h,
          Pi.single_eq_of_ne (Ne.symm h)]
        norm_num
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [Ne.symm hi.1, Ne.symm hi.2]
    linarith

/-- Finite classification target space `\mathcal{Y}_C = \{e_1, \dots, e_C\} \subset \Delta^{C-1}`
equipped with its power-set `\sigma`-algebra and normalized Hamming metric
`d_H(e_c, e_{c'}) = \mathbf{1}_{\{c \ne c'\}}`. -/
@[ext]
structure OneHotTarget (C : ℕ) where
  /-- Underlying class index `c \in \{0, \dots, C - 1\}` representing `e_c`. -/
  idx : Fin C
  deriving DecidableEq, Fintype

/-- Isometric embedding of `OneHotTarget C` as `{e_1, ..., e_C}` inside `SimplexTarget C`. -/
def OneHotTarget.toSimplex {C : ℕ} (y : OneHotTarget C) : SimplexTarget C :=
  oneHotSimplex y.idx

@[simp]
theorem OneHotTarget.toSimplex_vec {C : ℕ} (y : OneHotTarget C) :
    y.toSimplex.vec = Pi.single y.idx 1 := by
  rfl

noncomputable instance instMetricSpaceOneHotTarget (C : ℕ) : MetricSpace (OneHotTarget C) where
  dist y y' := if y.idx ≠ y'.idx then 1 else 0
  dist_self y := by simp
  dist_comm y y' := by
    by_cases h : y.idx = y'.idx
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxy : x.idx = y.idx <;> by_cases hyz : y.idx = z.idx <;>
      by_cases hxz : x.idx = z.idx <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_cases hxy : x.idx = y.idx
    · exact OneHotTarget.ext hxy
    · simp [hxy] at h

theorem OneHotTarget.dist_eq {C : ℕ} (y y' : OneHotTarget C) :
    dist y y' = if y.idx ≠ y'.idx then 1 else 0 := by
  rfl

theorem OneHotTarget.dist_le_one {C : ℕ} (y y' : OneHotTarget C) :
    dist y y' ≤ 1 := by
  rw [OneHotTarget.dist_eq]
  split_ifs <;> norm_num

theorem OneHotTarget.isometry_toSimplex (C : ℕ) :
    Isometry (OneHotTarget.toSimplex (C := C)) :=
  Isometry.of_dist_eq fun y y' ↦ (dist_oneHotSimplex y.idx y'.idx).trans rfl

instance instDiscreteTopologyOneHotTarget (C : ℕ) : DiscreteTopology (OneHotTarget C) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
  have hxy : y = x := by
    by_contra hne
    have hidx : y.idx ≠ x.idx := fun h ↦ hne (OneHotTarget.ext h)
    rw [Metric.mem_ball, OneHotTarget.dist_eq] at hy
    simp only [hidx, ne_eq, not_false_eq_true, ↓reduceIte] at hy
    linarith
  rwa [hxy]

instance instCompactSpaceOneHotTarget (C : ℕ) : CompactSpace (OneHotTarget C) :=
  Finite.compactSpace

instance instProperSpaceOneHotTarget (C : ℕ) : ProperSpace (OneHotTarget C) :=
  Metric.properSpace_iff_isCompact_of_isClosed_isBounded.mpr fun _ hs _ ↦ hs.isCompact

instance instMeasurableSpaceOneHotTarget (C : ℕ) : MeasurableSpace (OneHotTarget C) :=
  ⊤

instance instBorelSpaceOneHotTarget (C : ℕ) : BorelSpace (OneHotTarget C) where
  measurable_eq := le_antisymm
    (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top

instance instStandardBorelSpaceOneHotTarget (C : ℕ) : StandardBorelSpace (OneHotTarget C) := by
  have _ : PolishSpace (OneHotTarget C) := inferInstance
  infer_instance

/-- Canonical Borel-measurable tie-breaking `argmax` decision rule mapping a probability vector in
`SimplexTarget C` to the one-hot class `e_c` of smallest index attaining `\max_{c'} p_{c'}`. -/
noncomputable def tieBreakArgmax {C : ℕ} [NeZero C] (p : SimplexTarget C) : OneHotTarget C :=
  let maxVal := Finset.univ.sup' Finset.univ_nonempty fun c : Fin C ↦ p.vec c
  have hne : (Finset.univ.filter fun c : Fin C ↦ p.vec c = maxVal).Nonempty := by
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun c : Fin C ↦ p.vec c
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc.symm⟩⟩
  ⟨(Finset.univ.filter fun c : Fin C ↦ p.vec c = maxVal).min' hne⟩

theorem tieBreakArgmax_ge {C : ℕ} [NeZero C] (p : SimplexTarget C) (c : Fin C) :
    p.vec c ≤ p.vec (tieBreakArgmax p).idx := by
  unfold tieBreakArgmax
  dsimp only
  set maxVal := Finset.univ.sup' Finset.univ_nonempty fun j : Fin C ↦ p.vec j
  set S := Finset.univ.filter fun j : Fin C ↦ p.vec j = maxVal
  have hne : S.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : Fin C ↦ p.vec j
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hmem := Finset.min'_mem S hne
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.le_sup' (fun j : Fin C ↦ p.vec j) (Finset.mem_univ c)

theorem measurable_tieBreakArgmax {C : ℕ} [NeZero C] :
    Measurable (tieBreakArgmax (C := C)) := by
  have hcont_vec : ∀ j : Fin C, Continuous fun p : SimplexTarget C ↦ p.vec j := fun j ↦
    ((continuous_apply j).comp continuous_subtype_val).comp (simplexTargetHomeomorph C).continuous
  intro s _
  have hfin : s.Finite := Set.toFinite s
  have hpre : tieBreakArgmax ⁻¹' s = ⋃ y ∈ s, tieBreakArgmax ⁻¹' {y} := by
    ext p; simp
  rw [hpre]
  refine hfin.measurableSet_biUnion fun y _ ↦ ?_
  have heq : tieBreakArgmax ⁻¹' {y} =
      ({p : SimplexTarget C | ∀ c : Fin C, p.vec c ≤ p.vec y.idx} ∩
        ⋂ c ∈ (Finset.univ.filter fun c : Fin C ↦ c < y.idx),
          {p : SimplexTarget C | p.vec c < p.vec y.idx}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      refine ⟨tieBreakArgmax_ge p, fun c hc ↦ ?_⟩
      have hle := tieBreakArgmax_ge p c
      refine lt_of_le_of_ne hle fun heq' ↦ ?_
      unfold tieBreakArgmax at hc
      dsimp only at hc
      set maxVal := Finset.univ.sup' Finset.univ_nonempty fun j : Fin C ↦ p.vec j
      set S := Finset.univ.filter fun j : Fin C ↦ p.vec j = maxVal
      have hne : S.Nonempty := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : Fin C ↦ p.vec j
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
      have hmin_mem := Finset.min'_mem S hne
      have hc_mem : c ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq'.trans (Finset.mem_filter.mp hmin_mem).2⟩
      exact not_le_of_gt hc (Finset.min'_le S c hc_mem)
    · rintro ⟨hmax, hlt⟩
      ext
      unfold tieBreakArgmax
      dsimp only
      set maxVal := Finset.univ.sup' Finset.univ_nonempty fun j : Fin C ↦ p.vec j
      set S := Finset.univ.filter fun j : Fin C ↦ p.vec j = maxVal
      have hne : S.Nonempty := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : Fin C ↦ p.vec j
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
      have hy_eq : p.vec y.idx = maxVal :=
        le_antisymm (Finset.le_sup' (fun j : Fin C ↦ p.vec j) (Finset.mem_univ y.idx))
          (Finset.sup'_le Finset.univ_nonempty _ fun c _ ↦ hmax c)
      have hy_mem : y.idx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y.idx, hy_eq⟩
      apply le_antisymm
      · exact Finset.min'_le S y.idx hy_mem
      · by_contra hcontra
        have hlt_min : S.min' hne < y.idx := lt_of_not_ge hcontra
        have hmin_mem := Finset.min'_mem S hne
        have := hlt _ hlt_min
        linarith [(Finset.mem_filter.mp hmin_mem).2]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · have : {p : SimplexTarget C | ∀ c : Fin C, p.vec c ≤ p.vec y.idx} =
        ⋂ c : Fin C, {p : SimplexTarget C | p.vec c ≤ p.vec y.idx} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun c ↦
      (isClosed_le (hcont_vec c) (hcont_vec y.idx)).measurableSet
  · exact MeasurableSet.biInter (Set.toFinite _).countable fun c _ ↦
      (isOpen_lt (hcont_vec c) (hcont_vec y.idx)).measurableSet

/-- Empirical classification accuracy `\mathrm{Acc}(\mathcal{D}_M, \phi)` measured via Hausdorff
distance on the target metric space. -/
noncomputable def empiricalAccuracy {X Y : Type*} [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) : ℝ :=
  1 - (1 / (D.card : ℝ)) * (D.map fun q ↦ Metric.hausdorffDist {(q.1 : Y)} (φ q.2)).sum

theorem empiricalAccuracy_def {X Y : Type*} [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) :
    empiricalAccuracy D φ =
      1 - (1 / (D.card : ℝ)) * (D.map fun q ↦ Metric.hausdorffDist {(q.1 : Y)} (φ q.2)).sum := by
  rfl

@[simp]
theorem empiricalAccuracy_eq_one_sub_empiricalError {X Y : Type*}
    [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X} (D : Multiset (M₁ × M₂)) (φ : M₂ → Set Y) :
    empiricalAccuracy D φ = 1 - empiricalError D φ 1 := by
  simp [empiricalAccuracy, empiricalError_def]

end Papers.arxiv_2610_22564
