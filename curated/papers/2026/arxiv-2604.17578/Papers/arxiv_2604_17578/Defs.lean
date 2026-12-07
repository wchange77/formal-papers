module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Problem Setup, Carriers, and Assumptions for Continual Learning of Dependent Tasks

Defines the autoregressive continual regression setup, partial memory row/column index sets,
direct difference maps, Euclidean ball projections, concentration functionals (`QTerm`, `MTerm`,
`MtTerm`, `Bsq`), continual learning objectives (weighted replay, knowledge distillation,
data-dependent weights), and Assumptions 1–4, together with complete `@[simp]` and unfolding APIs.

## Main declarations

- `rowSet`, `colSet`, `taskSampleCount`, `nMin`, `wAvg`, `nEff`: partial trajectory index sets and
  effective weighted sample sizes.
- `trajMap`, `markovHistory`, `ballProj`, `directDiff`, `truncDirectDiff`: trajectory generation
  and truncated direct difference maps.
- `IsSubGaussianCoordVec`, `IsDataModel`, `IsRealizableBoundedParam`, `HasFiniteDirectMoments`,
  `HasUniformMomentBounds`, `IsDirectDiffLipschitz`: standing probabilistic, geometric, moment,
  and Lipschitz assumptions.
- `secondMomentSet`, `M2Val`, `kurtosisRatioSet`, `kappaVal`, `Bsq`, `QTerm`, `MTerm`, `MtTerm`:
  moment suprema and empirical-process error terms.
- `weightedReplayObj`, `distillPrevObj`, `distillTaskObj`, `IsGlobalMinimizer`: CL objectives.

## Source correspondence

Formalizes problem setup and notations from `CL_AISTATS_2026.tex`
(arXiv:2604.17578v1): `eq:regress`, `eq:dependency`, `eq:iid-task1x`, `eq:dependency-sample-level`,
`fig:data-assumption-full`, `assumption:data`, `assumption:Theta`, `eq:def-G_ft`,
`assumption:finite-moment`, `assumption:G-Lipschitz`, `eq:general-cl`, `eq:def:kappa`,
`eq:obj-distill1`, `eq:obj-distill2`, `eq:general-cl-dependent-weight`, `eq:def-M2`, `eq:def_Bsq`,
`eq:quadratic-term-Q`, `eq:residual-term-Mf`, and `eq:Mf_t`.

## Formalization notes

See `Papers/arxiv_2604_17578/README.md` (`## Formalization Notes`). In particular,
`HasUniformMomentBounds` separates uniform finiteness of `kappaVal` and `M2Val` from pointwise
finiteness (`HasFiniteDirectMoments`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_17578

/-! ## 1. Memory Matrix Row and Column Index Sets -/

section IndexSets

variable {T m : ℕ}

/-- Samples stored in memory for task `t` (`\mathcal{R}_t \subseteq [m]`). -/
def rowSet (M : Finset (Fin T × Fin m)) (t : Fin T) : Finset (Fin m) :=
  (M.filter fun p ↦ p.1 = t).image Prod.snd

/-- Tasks stored in memory for trajectory column `i` (`\mathcal{M}_i \subseteq [T]`). -/
def colSet (M : Finset (Fin T × Fin m)) (i : Fin m) : Finset (Fin T) :=
  (M.filter fun p ↦ p.2 = i).image Prod.fst

/-- Number of available samples `n_t := |\mathcal{R}_t|` for task `t`. -/
def taskSampleCount (M : Finset (Fin T × Fin m)) (t : Fin T) : ℕ :=
  (rowSet M t).card

lemma rowSet_def (M : Finset (Fin T × Fin m)) (t : Fin T) :
    rowSet M t = (M.filter fun p ↦ p.1 = t).image Prod.snd := by rfl

lemma colSet_def (M : Finset (Fin T × Fin m)) (i : Fin m) :
    colSet M i = (M.filter fun p ↦ p.2 = i).image Prod.fst := by rfl

lemma taskSampleCount_def (M : Finset (Fin T × Fin m)) (t : Fin T) :
    taskSampleCount M t = (rowSet M t).card := by rfl

@[simp]
lemma mem_rowSet (M : Finset (Fin T × Fin m)) (t : Fin T) (i : Fin m) :
    i ∈ rowSet M t ↔ (t, i) ∈ M := by
  simp only [rowSet_def, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩; exact hab
  · intro h; exact ⟨t, i, ⟨h, rfl⟩, rfl⟩

@[simp]
lemma mem_colSet (M : Finset (Fin T × Fin m)) (i : Fin m) (t : Fin T) :
    t ∈ colSet M i ↔ (t, i) ∈ M := by
  simp only [colSet_def, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩; exact hab
  · intro h; exact ⟨t, i, ⟨h, rfl⟩, rfl⟩

lemma taskSampleCount_eq_sum_indicator (M : Finset (Fin T × Fin m)) (t : Fin T) :
    (taskSampleCount M t : ℝ) = ∑ i : Fin m, if t ∈ colSet M i then (1 : ℝ) else 0 := by
  have h1 : rowSet M t = Finset.univ.filter fun i : Fin m ↦ t ∈ colSet M i := by
    ext i; simp
  rw [taskSampleCount_def, h1, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

lemma sum_mem_eq_sum_rowSet {α : Type*} [AddCommMonoid α]
    (M : Finset (Fin T × Fin m)) (φ : Fin T → Fin m → α) :
    ∑ p ∈ M, φ p.1 p.2 = ∑ t : Fin T, ∑ i ∈ rowSet M t, φ t i := by
  have h1 : ∑ p ∈ M, φ p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin T × Fin m ↦ p ∈ M), φ p.1 p.2 := by
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext p; simp
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsub : Finset.univ.filter (fun i : Fin m ↦ (t, i) ∈ M) = rowSet M t := by
    ext i; simp
  rw [← hsub, Finset.sum_filter]

lemma sum_mem_eq_sum_colSet {α : Type*} [AddCommMonoid α]
    (M : Finset (Fin T × Fin m)) (φ : Fin T → Fin m → α) :
    ∑ p ∈ M, φ p.1 p.2 = ∑ i : Fin m, ∑ t ∈ colSet M i, φ t i := by
  have h1 : ∑ p ∈ M, φ p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin T × Fin m ↦ p ∈ M), φ p.1 p.2 := by
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext p; simp
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : Finset.univ.filter (fun t : Fin T ↦ (t, i) ∈ M) = colSet M i := by
    ext t; simp
  rw [← hsub, Finset.sum_filter]

/-- Task-average weight `w_avg := (1 / T) ∑_{t ∈ [T]} w_t`. -/
def wAvg (T : ℕ) (w : Fin T → ℝ) : ℝ := (∑ t : Fin T, w t) / (T : ℝ)

lemma wAvg_def (T : ℕ) (w : Fin T → ℝ) :
    wAvg T w = (∑ t : Fin T, w t) / (T : ℝ) := by rfl

lemma wAvg_nonneg {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t) : 0 ≤ wAvg T w := by
  rw [wAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun t _ ↦ hw t) (Nat.cast_nonneg T)

/-- Minimum per-task memory count `n' := min_{t ∈ [T]} n_t` (0 when `T = 0`). -/
def nMin (M : Finset (Fin T × Fin m)) : ℕ :=
  if hT : 0 < T then Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (taskSampleCount M) else 0

lemma nMin_def (M : Finset (Fin T × Fin m)) :
    nMin M = if hT : 0 < T then
      Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (taskSampleCount M) else 0 := by rfl

lemma nMin_le (M : Finset (Fin T × Fin m)) (t : Fin T) :
    nMin M ≤ taskSampleCount M t := by
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le t.1) t.2
  simp only [nMin_def, hT, ↓reduceDIte]
  exact Finset.inf'_le (taskSampleCount M) (Finset.mem_univ t)

lemma le_nMin (hT : 0 < T) (M : Finset (Fin T × Fin m)) {k : ℕ}
    (hk : ∀ t, k ≤ taskSampleCount M t) : k ≤ nMin M := by
  simp only [nMin_def, hT, ↓reduceDIte]
  exact Finset.le_inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ _ fun t _ ↦ hk t

lemma nMin_pos_iff (hT : 0 < T) (M : Finset (Fin T × Fin m)) :
    0 < nMin M ↔ ∀ t : Fin T, 0 < taskSampleCount M t :=
  ⟨fun h t ↦ lt_of_lt_of_le h (nMin_le M t), fun h ↦ le_nMin hT M h⟩

/-- Finset of tasks with strictly positive weight. -/
def posWeightTasks (w : Fin T → ℝ) : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ 0 < w t

@[simp]
lemma mem_posWeightTasks (w : Fin T → ℝ) (t : Fin T) :
    t ∈ posWeightTasks w ↔ 0 < w t := by
  simp [posWeightTasks]

/-- Minimum weighted sample count `n'' := min_{t : w_t > 0} (n_t / w_t)`. -/
def nEff (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) : ℝ :=
  if h : (posWeightTasks w).Nonempty then
    (posWeightTasks w).inf' h (fun t ↦ (taskSampleCount M t : ℝ) / w t)
  else 0

lemma nEff_def (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) :
    nEff M w = if h : (posWeightTasks w).Nonempty then
      (posWeightTasks w).inf' h (fun t ↦ (taskSampleCount M t : ℝ) / w t) else 0 := by rfl

lemma nEff_le (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} {t : Fin T} (ht : 0 < w t) :
    nEff M w ≤ (taskSampleCount M t : ℝ) / w t := by
  have hne : (posWeightTasks w).Nonempty := ⟨t, (mem_posWeightTasks w t).mpr ht⟩
  simp only [nEff_def, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun s ↦ (taskSampleCount M s : ℝ) / w s) ((mem_posWeightTasks w t).mpr ht)

lemma le_nEff {M : Finset (Fin T × Fin m)} {w : Fin T → ℝ}
    (hne : (posWeightTasks w).Nonempty) {c : ℝ}
    (hc : ∀ t, 0 < w t → c ≤ (taskSampleCount M t : ℝ) / w t) : c ≤ nEff M w := by
  simp only [nEff_def, hne, ↓reduceDIte]
  exact Finset.le_inf' hne _ fun t ht ↦ hc t ((mem_posWeightTasks w t).mp ht)

lemma nEff_pos {M : Finset (Fin T × Fin m)} {w : Fin T → ℝ}
    (hne : (posWeightTasks w).Nonempty)
    (hcnt : ∀ t, 0 < w t → 0 < taskSampleCount M t) : 0 < nEff M w := by
  simp only [nEff_def, hne, ↓reduceDIte, Finset.lt_inf'_iff]
  intro t ht
  have hw := (mem_posWeightTasks w t).mp ht
  exact div_pos (Nat.cast_pos.mpr (hcnt t hw)) hw

lemma nEff_nonneg (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) : 0 ≤ nEff M w := by
  by_cases h : (posWeightTasks w).Nonempty
  · exact le_nEff h fun t ht ↦ div_nonneg (Nat.cast_nonneg _) ht.le
  · simp only [nEff_def, h, ↓reduceDIte, le_refl]

/-- Maximum inverse effective sample weight `max_{t ∈ [T]} (w_t / n_t)` (`theorem:general`). -/
def wRatioMax (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) : ℝ :=
  if hT : 0 < T then
    Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t ↦ w t / (taskSampleCount M t : ℝ))
  else 0

lemma wRatioMax_def (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) :
    wRatioMax M w = if hT : 0 < T then
      Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t ↦ w t / (taskSampleCount M t : ℝ))
    else 0 := by rfl

lemma le_wRatioMax (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ) (t : Fin T) :
    w t / (taskSampleCount M t : ℝ) ≤ wRatioMax M w := by
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le t.1) t.2
  simp only [wRatioMax_def, hT, ↓reduceDIte]
  exact Finset.le_sup' (fun s ↦ w s / (taskSampleCount M s : ℝ)) (Finset.mem_univ t)

lemma wRatioMax_eq_inv_nEff {M : Finset (Fin T × Fin m)} {w : Fin T → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ w t) (hne : (posWeightTasks w).Nonempty)
    (hcnt : ∀ t, 0 < w t → 0 < taskSampleCount M t) :
    wRatioMax M w = (nEff M w)⁻¹ := by
  have hT : 0 < T := by
    rcases hne with ⟨t₀, _⟩
    exact lt_of_le_of_lt (Nat.zero_le t₀.1) t₀.2
  have hnEff_pos : 0 < nEff M w := nEff_pos hne hcnt
  apply le_antisymm
  · simp only [wRatioMax_def, hT, ↓reduceDIte]
    refine Finset.sup'_le ⟨⟨0, hT⟩, Finset.mem_univ _⟩ _ fun t _ ↦ ?_
    by_cases hwt : 0 < w t
    · have hinv : ((taskSampleCount M t : ℝ) / w t)⁻¹ ≤ (nEff M w)⁻¹ :=
        inv_anti₀ hnEff_pos (nEff_le M hwt)
      rwa [inv_div] at hinv
    · have hw0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw_nonneg t)
      rw [hw0, zero_div]
      exact inv_nonneg.mpr hnEff_pos.le
  · obtain ⟨t₁, _, hmin⟩ := Finset.exists_mem_eq_inf' hne
      (fun t ↦ (taskSampleCount M t : ℝ) / w t)
    have hmin_eq : nEff M w = (taskSampleCount M t₁ : ℝ) / w t₁ := by
      simp only [nEff_def, hne, ↓reduceDIte]
      exact hmin
    rw [hmin_eq, inv_div]
    exact le_wRatioMax M w t₁

end IndexSets

/-! ## 2. Autoregressive Trajectories, Ball Projection, and Direct Difference Map -/

section Trajectories

variable {d_x d_y T : ℕ}

private def trajAux {E : Type*} {T : ℕ}
    (g : ∀ t : Fin T, (Fin t.1 → E) → E) (x₁ : E) : ∀ k : ℕ, k < T → E
  | 0, _ => x₁
  | k + 1, hk => g ⟨k + 1, hk⟩ fun s ↦ trajAux g x₁ s.1 (lt_trans s.2 hk)

/-- Deterministic autoregressive trajectory map sending initial state `x₁` to task-`t` input
`x_t = g_t(x_1, ..., x_{t-1})`, with `x_0 = x_1` (1-based `g_1 = id`). -/
def trajMap
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (t : Fin T) (x₁ : EuclideanSpace ℝ (Fin d_x)) : EuclideanSpace ℝ (Fin d_x) :=
  trajAux g x₁ t.1 t.2

@[simp]
lemma trajMap_zero
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (hT : 0 < T) (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    trajMap g ⟨0, hT⟩ x₁ = x₁ := by
  rw [trajMap, trajAux]

lemma trajMap_succ
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    {k : ℕ} (hk : k + 1 < T) (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    trajMap g ⟨k + 1, hk⟩ x₁ =
      g ⟨k + 1, hk⟩ fun s : Fin (k + 1) ↦ trajMap g ⟨s.1, lt_trans s.2 hk⟩ x₁ := by
  rw [trajMap]; simp [trajAux, trajMap]

lemma measurable_trajMap
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    (hg : ∀ t, Measurable (g t)) (t : Fin T) : Measurable (trajMap g t) := by
  obtain ⟨k, hk⟩ := t
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have heq : (trajMap g ⟨0, hk⟩) = id := funext fun x₁ ↦ trajMap_zero g hk x₁
      rw [heq]; exact measurable_id
    | succ k' =>
      have heq : (trajMap g ⟨k' + 1, hk⟩) =
          fun x₁ ↦ g ⟨k' + 1, hk⟩ fun s : Fin (k' + 1) ↦
            trajMap g ⟨s.1, lt_trans s.2 hk⟩ x₁ :=
        funext fun x₁ ↦ trajMap_succ g hk x₁
      rw [heq]
      refine (hg ⟨k' + 1, hk⟩).comp ?_
      exact Measurable.of_eval fun s ↦ ih s.1 s.2 (lt_trans s.2 hk)

/-- History-map wrapper embedding unary Markov transitions `h t : E → E` into general
autoregressive history transitions `(Fin t.1 → E) → E`. -/
def markovHistory {E : Type*} [Zero E] (h : Fin T → E → E) (t : Fin T) (xs : Fin t.1 → E) : E :=
  if ht : 0 < t.1 then h t (xs ⟨t.1 - 1, Nat.sub_lt ht Nat.one_pos⟩) else 0

lemma markovHistory_def {E : Type*} [Zero E] (h : Fin T → E → E) (t : Fin T)
    (xs : Fin t.1 → E) :
    markovHistory h t xs =
      if ht : 0 < t.1 then h t (xs ⟨t.1 - 1, Nat.sub_lt ht Nat.one_pos⟩) else 0 := by rfl

@[simp]
lemma trajMap_markovHistory_succ
    (h : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    {k : ℕ} (hk : k + 1 < T) (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    trajMap (markovHistory h) ⟨k + 1, hk⟩ x₁ =
      h ⟨k + 1, hk⟩ (trajMap (markovHistory h) ⟨k, Nat.lt_of_succ_lt hk⟩ x₁) := by
  rw [trajMap_succ, markovHistory_def]
  simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_one_sub_one]

/-- Radial Euclidean projection `P_{B_r(d)}(z)` onto the closed ball of radius `r ≥ 0` centered at
the origin. -/
def ballProj {d : ℕ} (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖z‖ ≤ r then z else (r / ‖z‖) • z

lemma ballProj_def {d : ℕ} (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ballProj r z = if ‖z‖ ≤ r then z else (r / ‖z‖) • z := by rfl

@[simp]
lemma ballProj_of_norm_le {d : ℕ} {r : ℝ} {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ r) :
    ballProj r z = z := by
  simp only [ballProj_def, hz, ↓reduceIte]

lemma ballProj_of_lt_norm {d : ℕ} {r : ℝ} {z : EuclideanSpace ℝ (Fin d)} (hz : r < ‖z‖) :
    ballProj r z = (r / ‖z‖) • z := by
  simp only [ballProj_def, not_le_of_gt hz, ↓reduceIte]

lemma norm_ballProj_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin d)) :
    ‖ballProj r z‖ ≤ r := by
  by_cases hz : ‖z‖ ≤ r
  · rw [ballProj_of_norm_le hz]; exact hz
  · have hlt : r < ‖z‖ := lt_of_not_ge hz
    have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hr hlt
    rw [ballProj_of_lt_norm hlt, norm_smul, Real.norm_of_nonneg (div_nonneg hr hzpos.le),
      div_mul_cancel₀ r hzpos.ne']

lemma norm_ballProj_sub {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {z : EuclideanSpace ℝ (Fin d)}
    (hz : r < ‖z‖) : ‖ballProj r z - z‖ = ‖z‖ - r := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hr hz
  rw [ballProj_of_lt_norm hz]
  have hsub : (r / ‖z‖) • z - z = (r / ‖z‖ - 1) • z := by
    rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr ((div_le_one hzpos).mpr hz.le)),
    neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ hzpos.ne']

lemma norm_ballProj_sub_eq_max {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin d)) :
    ‖ballProj r z - z‖ = max (‖z‖ - r) 0 := by
  by_cases hz : ‖z‖ ≤ r
  · rw [ballProj_of_norm_le hz, sub_self, norm_zero, max_eq_right (sub_nonpos.mpr hz)]
  · have hlt : r < ‖z‖ := lt_of_not_ge hz
    rw [norm_ballProj_sub hr hlt, max_eq_left (sub_nonneg.mpr hlt.le)]

lemma measurable_ballProj {d : ℕ} (r : ℝ) :
    Measurable (ballProj (d := d) r) := by
  have heq : (ballProj (d := d) r) =
      fun z ↦ if ‖z‖ ≤ r then z else (r / ‖z‖) • z :=
    funext fun z ↦ ballProj_def r z
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    ((measurable_const.div measurable_norm).smul measurable_id)

/-- Direct difference map `G_{f,t}(x_1) := (f - f^*)(g_{1:t}(x_1))` (`eq:def-G_ft`). -/
def directDiff (f fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (t : Fin T) (x₁ : EuclideanSpace ℝ (Fin d_x)) : EuclideanSpace ℝ (Fin d_y) :=
  f (trajMap g t x₁) - fStar (trajMap g t x₁)

/-- Truncated direct difference map `\tilde{G}_{f,t}(x_1) := G_{f,t}(P_{B_{r_x}(d_x)}(x_1))`. -/
def truncDirectDiff (f fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (r : ℝ) (t : Fin T) (x₁ : EuclideanSpace ℝ (Fin d_x)) : EuclideanSpace ℝ (Fin d_y) :=
  directDiff f fStar g t (ballProj r x₁)

lemma directDiff_eq (f fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (t : Fin T) (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    directDiff f fStar g t x₁ = f (trajMap g t x₁) - fStar (trajMap g t x₁) := by rfl

lemma truncDirectDiff_eq (f fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (r : ℝ) (t : Fin T) (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    truncDirectDiff f fStar g r t x₁ = directDiff f fStar g t (ballProj r x₁) := by rfl

@[simp]
lemma directDiff_self (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (t : Fin T) (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    directDiff fStar fStar g t x₁ = 0 := by
  rw [directDiff_eq, sub_self]

@[simp]
lemma truncDirectDiff_self (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (r : ℝ) (t : Fin T) (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    truncDirectDiff fStar fStar g r t x₁ = 0 := by
  rw [truncDirectDiff_eq, directDiff_self]

lemma truncDirectDiff_eq_of_norm_le
    (f fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    {r : ℝ} (t : Fin T) {x₁ : EuclideanSpace ℝ (Fin d_x)} (hx : ‖x₁‖ ≤ r) :
    truncDirectDiff f fStar g r t x₁ = directDiff f fStar g t x₁ := by
  rw [truncDirectDiff_eq, ballProj_of_norm_le hx]

end Trajectories

/-! ## 3. Probabilistic, Geometric, Moment, and Lipschitz Assumptions -/

section Assumptions

/-- A random vector in `EuclideanSpace ℝ (Fin d)` has mutually independent coordinates, each
sub-Gaussian with proxy variance `σSq ≥ 0` under `μ`. -/
def IsSubGaussianCoordVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (z : Ω → EuclideanSpace ℝ (Fin d)) (σSq : ℝ) (μ : Measure Ω) : Prop :=
  0 ≤ σSq ∧ iIndepFun (fun j ω ↦ z ω j) μ ∧
    ∀ j : Fin d, HasSubgaussianMGF (fun ω ↦ z ω j) (Real.toNNReal σSq) μ

lemma isSubGaussianCoordVec_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (z : Ω → EuclideanSpace ℝ (Fin d)) (σSq : ℝ) (μ : Measure Ω) :
    IsSubGaussianCoordVec z σSq μ =
      (0 ≤ σSq ∧ iIndepFun (fun j ω ↦ z ω j) μ ∧
        ∀ j : Fin d, HasSubgaussianMGF (fun ω ↦ z ω j) (Real.toNNReal σSq) μ) := by rfl

lemma IsSubGaussianCoordVec.aemeasurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} {σSq : ℝ} {μ : Measure Ω}
    (hz : IsSubGaussianCoordVec z σSq μ) : AEMeasurable z μ := by
  rw [isSubGaussianCoordVec_def] at hz
  have hc : ∀ j : Fin d, AEMeasurable (fun ω ↦ z ω j) μ :=
    fun j ↦ (hz.2.2 j).aemeasurable
  have heq : z = fun ω ↦ WithLp.toLp 2 (fun j ↦ z ω j) := by
    ext ω j; rfl
  rw [heq]
  have hpi : AEMeasurable (fun ω (j : Fin d) ↦ z ω j) μ := aemeasurable_pi_iff.mpr hc
  exact (WithLp.measurable_toLp (p := 2) (X := Fin d → ℝ)).comp_aemeasurable hpi

/-- Sigma-algebra generated by the task-1 sample tuple `(x_{11}, ..., x_{1m})`. -/
@[instance_reducible]
def inputSigmaAlg {Ω : Type*} {d_x m : ℕ}
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω i ↦ x₁ i ω) inferInstance

lemma inputSigmaAlg_le {Ω : Type*} [MeasurableSpace Ω] {d_x m : ℕ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)} (hx₁ : ∀ i, Measurable (x₁ i)) :
    inputSigmaAlg x₁ ≤ ‹MeasurableSpace Ω› :=
  (Measurable.of_eval hx₁).comap_le

lemma measurable_input_of_inputSigmaAlg {Ω : Type*} {d_x m : ℕ}
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (i : Fin m) :
    Measurable[inputSigmaAlg x₁] (x₁ i) :=
  (measurable_pi_apply i).comp (comap_measurable fun ω i ↦ x₁ i ω)

/-- Sigma-algebra generated by the trajectory prefix `X_{1:t} = {x_{si}}_{s ≤ t, i ∈ [m]}`. -/
@[instance_reducible]
def trajPrefixSigmaAlg {Ω : Type*} {d_x T m : ℕ}
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (t : Fin T) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω (p : { s : Fin T // s.1 ≤ t.1 } × Fin m) ↦ trajMap g p.1.1 (x₁ p.2 ω)) inferInstance

/-- Because `x_{si} = trajMap g s (x_{1i})` is a deterministic measurable function of `x_{1i}` and
includes `s = 0` (`x_{0i} = x_{1i}`), the prefix sigma-algebra `σ(X_{1:t})` equals
`inputSigmaAlg x₁` for every task `t` (`lemma:fixed_Mf`). -/
lemma trajPrefixSigmaAlg_eq_inputSigmaAlg {Ω : Type*} {d_x T m : ℕ}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    (hg : ∀ t, Measurable (g t)) (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)) (t : Fin T) :
    trajPrefixSigmaAlg g x₁ t = inputSigmaAlg x₁ := by
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le t.1) t.2
  apply le_antisymm
  · refine (@measurable_pi_iff Ω ({ s : Fin T // s.1 ≤ t.1 } × Fin m)
      (fun _ ↦ EuclideanSpace ℝ (Fin d_x)) (inputSigmaAlg x₁) _ _).mpr
      (fun p ↦ ?_) |>.comap_le
    exact (measurable_trajMap hg p.1.1).comp (measurable_input_of_inputSigmaAlg x₁ p.2)
  · refine (@measurable_pi_iff Ω (Fin m)
      (fun _ ↦ EuclideanSpace ℝ (Fin d_x)) (trajPrefixSigmaAlg g x₁ t) _ _).mpr
      (fun i ↦ ?_) |>.comap_le
    let p₀ : { s : Fin T // s.1 ≤ t.1 } × Fin m := (⟨⟨0, hT⟩, Nat.zero_le t.1⟩, i)
    have hproj : Measurable[trajPrefixSigmaAlg g x₁ t]
        (fun ω ↦ trajMap g p₀.1.1 (x₁ p₀.2 ω)) :=
      (measurable_pi_apply p₀).comp
        (comap_measurable fun ω (p : { s : Fin T // s.1 ≤ t.1 } × Fin m) ↦
          trajMap g p.1.1 (x₁ p.2 ω))
    simpa [p₀] using hproj

/-- Data generation and sub-Gaussian assumptions (`assumption:data`, `eq:regress`, `eq:dependency`,
`eq:iid-task1x`, `eq:dependency-sample-level`, plus conditional independence across `(t, i)` used in
`lemma:fixed_Mf` and `lemma:fixed_Mf_t`). -/
structure IsDataModel {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y))
    (σ ν : ℝ) : Prop where
  sigma_nonneg : 0 ≤ σ
  nu_nonneg : 0 ≤ ν
  g_meas : ∀ t, Measurable (g t)
  x₁_meas : ∀ i, Measurable (x₁ i)
  x₁_indep : iIndepFun x₁ μ
  x₁_ident : ∀ i j, IdentDistrib (x₁ i) (x₁ j) μ μ
  x₁_subG : ∀ i, IsSubGaussianCoordVec (x₁ i) (σ ^ 2 / (d_x : ℝ)) μ
  v_meas : ∀ t i, Measurable (v t i)
  v_cond_indep : ∀ᵐ ω' ∂(μ.trim (inputSigmaAlg_le x₁_meas)),
    iIndepFun (fun (p : Fin T × Fin m × Fin d_y) ω ↦ v p.1 p.2.1 ω p.2.2)
      (condExpKernel μ (inputSigmaAlg x₁) ω')
  v_cond_subG : ∀ t i j,
    HasCondSubgaussianMGF (inputSigmaAlg x₁) (inputSigmaAlg_le x₁_meas)
      (fun ω ↦ v t i ω j) (Real.toNNReal (ν ^ 2)) μ

/-- Parameter space boundedness and realizability of `f^*` (`assumption:Theta`). -/
structure IsRealizableBoundedParam {d_x d_y p : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) : Prop where
  theta_bounded : Bornology.IsBounded Θ
  realizable : ∃ θStar ∈ Θ, fParam θStar = fStar

/-- Parameterized hypothesis class `\mathcal{F} := \{f_\theta : \theta \in \Theta\}`. -/
def functionClass {d_x d_y p : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :
    Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :=
  fParam '' Θ

@[simp]
lemma mem_functionClass {d_x d_y p : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam :
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)} :
    f ∈ functionClass Θ fParam ↔ ∃ θ ∈ Θ, fParam θ = f := by
  rw [functionClass, Set.mem_image]

/-- Pointwise finite fourth-moment and positive second-moment assumption
(`assumption:finite-moment`). -/
structure HasFiniteDirectMoments {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) : Prop where
  directDiff_meas : ∀ f ∈ F, ∀ t, Measurable (directDiff f fStar g t)
  fourth_integrable : ∀ f ∈ F, ∀ t,
    Integrable (fun ω ↦ ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4) μ
  second_integrable : ∀ f ∈ F, ∀ t,
    Integrable (fun ω ↦ ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) μ
  second_pos : ∀ f ∈ F, f ≠ fStar → ∀ t,
    0 < ∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ

/-- Set of second moments `E[‖G_{f,t}(x_1)‖_2^2]` across `f ∈ \mathcal{F}` and positive-weight
tasks `t ∈ [T]`. -/
def secondMomentSet {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) : Set ℝ :=
  { r : ℝ | ∃ f ∈ F, ∃ t : Fin T, 0 < w t ∧
      r = ∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ }

@[simp]
lemma mem_secondMomentSet {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    {μ : Measure Ω} {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ} {r : ℝ} :
    r ∈ secondMomentSet μ F fStar g x₁₀ w ↔
      ∃ f ∈ F, ∃ t : Fin T, 0 < w t ∧
        r = ∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ := Iff.rfl

/-- Uniform second-moment supremum `M_2` (`eq:def-M2`). -/
def M2Val {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) : ℝ :=
  sSup (secondMomentSet μ F fStar g x₁₀ w)

/-- Set of normalized fourth-to-second moment ratios `E[‖G_{f,t}(x_1)‖_2^4]^{1/2} /
E[‖G_{f,t}(x_1)‖_2^2]` across `f ∈ \mathcal{F} \ {f^*}` and positive-weight tasks `t`. -/
def kurtosisRatioSet {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) : Set ℝ :=
  { r : ℝ | ∃ f ∈ F, f ≠ fStar ∧ ∃ t : Fin T, 0 < w t ∧
      r = Real.sqrt (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4 ∂μ) /
        (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ) }

@[simp]
lemma mem_kurtosisRatioSet {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    {μ : Measure Ω} {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ} {r : ℝ} :
    r ∈ kurtosisRatioSet μ F fStar g x₁₀ w ↔
      ∃ f ∈ F, f ≠ fStar ∧ ∃ t : Fin T, 0 < w t ∧
        r = Real.sqrt (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4 ∂μ) /
          (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ) := Iff.rfl

/-- Hypercontractivity / kurtosis constant `\kappa` (`eq:def:kappa`). -/
def kappaVal {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) : ℝ :=
  sSup (kurtosisRatioSet μ F fStar g x₁₀ w)

lemma M2Val_def {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) :
    M2Val μ F fStar g x₁₀ w = sSup (secondMomentSet μ F fStar g x₁₀ w) := by rfl

lemma kappaVal_def {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) :
    kappaVal μ F fStar g x₁₀ w = sSup (kurtosisRatioSet μ F fStar g x₁₀ w) := by rfl

/-- Uniform finiteness of `M_2` and `\kappa` (see `README.md` `## Formalization Notes` for
`lemma:finite-kappa-M2`). -/
structure HasUniformMomentBounds {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) : Prop where
  m2_bddAbove : BddAbove (secondMomentSet μ F fStar g x₁₀ w)
  kappa_bddAbove : BddAbove (kurtosisRatioSet μ F fStar g x₁₀ w)

lemma le_M2Val {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    {μ : Measure Ω} {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ}
    (hb : BddAbove (secondMomentSet μ F fStar g x₁₀ w))
    {f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)} (hf : f ∈ F)
    {t : Fin T} (ht : 0 < w t) :
    ∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ ≤ M2Val μ F fStar g x₁₀ w := by
  rw [M2Val_def]
  exact le_csSup hb ⟨f, hf, t, ht, rfl⟩

lemma M2Val_nonneg {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    {μ : Measure Ω} {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ} :
    0 ≤ M2Val μ F fStar g x₁₀ w := by
  by_cases hne : (secondMomentSet μ F fStar g x₁₀ w).Nonempty
  · obtain ⟨r, hr⟩ := hne
    rcases hr with ⟨f, hf, t, ht, rfl⟩
    by_cases hb : BddAbove (secondMomentSet μ F fStar g x₁₀ w)
    · exact le_trans (integral_nonneg fun ω ↦ sq_nonneg _) (le_M2Val hb hf ht)
    · rw [M2Val_def, Real.sSup_of_not_bddAbove hb]
  · rw [M2Val_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma le_kappaVal {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    {μ : Measure Ω} {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ}
    (hb : BddAbove (kurtosisRatioSet μ F fStar g x₁₀ w))
    {f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)} (hf : f ∈ F) (hne : f ≠ fStar)
    {t : Fin T} (ht : 0 < w t) :
    Real.sqrt (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4 ∂μ) /
      (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ) ≤ kappaVal μ F fStar g x₁₀ w := by
  rw [kappaVal_def]
  exact le_csSup hb ⟨f, hf, hne, t, ht, rfl⟩

lemma kappaVal_nonneg {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    {μ : Measure Ω} {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ} :
    0 ≤ kappaVal μ F fStar g x₁₀ w := by
  by_cases hne : (kurtosisRatioSet μ F fStar g x₁₀ w).Nonempty
  · obtain ⟨r, f, hf, hneF, t, ht, rfl⟩ := hne
    by_cases hb : BddAbove (kurtosisRatioSet μ F fStar g x₁₀ w)
    · have hnn : 0 ≤ Real.sqrt (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4 ∂μ) /
          (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ) :=
        div_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun ω ↦ sq_nonneg _)
      exact hnn.trans (le_kappaVal hb hf hneF ht)
    · rw [kappaVal_def, Real.sSup_of_not_bddAbove hb]
  · rw [kappaVal_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma one_le_kappaVal {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ}
    (hmom : HasFiniteDirectMoments μ F fStar g x₁₀)
    (hb : BddAbove (kurtosisRatioSet μ F fStar g x₁₀ w))
    {f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)} (hf : f ∈ F) (hne : f ≠ fStar)
    {t : Fin T} (ht : 0 < w t) :
    1 ≤ kappaVal μ F fStar g x₁₀ w := by
  let Z : Ω → ℝ := fun ω ↦ ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2
  have hZ_int : Integrable Z μ := hmom.second_integrable f hf t
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ := by
    have heq : (fun ω ↦ Z ω ^ 2) = fun ω ↦ ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4 := by
      ext ω; dsimp [Z]; ring
    rw [heq]; exact hmom.fourth_integrable f hf t
  have hmem2 : MemLp Z 2 μ := by
    rw [memLp_two_iff_integrable_sq hZ_int.aestronglyMeasurable]
    exact hZ2_int
  have h1mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem2 h1mem
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  have hpos : 0 < ∫ ω, Z ω ∂μ := hmom.second_pos f hf hne t
  have h1 : 1 ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂μ) / (∫ ω, Z ω ∂μ) := by
    rw [one_le_div hpos]
    exact Real.le_sqrt_of_sq_le hcs
  have heq4 : (fun ω ↦ ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4) = fun ω ↦ Z ω ^ 2 := by
    ext ω; dsimp [Z]; ring
  rw [← heq4] at h1
  exact h1.trans (le_kappaVal hb hf hne ht)

/-- Population task-averaged `L^q` seminorm `(1 / T) ∑_{t ∈ [T]} (E[∑_j |f(x_t)_j|^q])^(1/q)`
from `subsection:assumption`. -/
def lqTaskNorm {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ} (q : ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T,
    (∫ ω, (∑ j : Fin d_y, |f (trajMap g t (x₁₀ ω)) j| ^ q) ∂μ) ^ (1 / q)

lemma lqTaskNorm_def {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ} (q : ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :
    lqTaskNorm q g x₁₀ μ f = (1 / (T : ℝ)) * ∑ t : Fin T,
      (∫ ω, (∑ j : Fin d_y, |f (trajMap g t (x₁₀ ω)) j| ^ q) ∂μ) ^ (1 / q) := by rfl

lemma lqTaskNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ} (q : ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :
    0 ≤ lqTaskNorm q g x₁₀ μ f := by
  rw [lqTaskNorm_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun t _ ↦ ?_)
  exact Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _

@[simp]
lemma lqTaskNorm_neg {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ} (q : ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :
    lqTaskNorm q g x₁₀ μ (-f) = lqTaskNorm q g x₁₀ μ f := by
  simp [lqTaskNorm_def]

/-- Closed-ball supremum seminorm `sup_{z ∈ B_{r'}(d_x)} ‖f(z)‖_2`
(`lemma:assumption_example-full`). -/
def ballSupNorm {d_x d_y : ℕ} (r' : ℝ)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) : ℝ :=
  sSup { y : ℝ | ∃ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r' ∧ y = ‖f z‖ }

lemma ballSupNorm_def {d_x d_y : ℕ} (r' : ℝ)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :
    ballSupNorm r' f =
      sSup { y : ℝ | ∃ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r' ∧ y = ‖f z‖ } := by rfl

lemma ballSupNorm_nonneg {d_x d_y : ℕ} (r' : ℝ)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :
    0 ≤ ballSupNorm r' f := by
  rw [ballSupNorm_def]
  by_cases hne : { y : ℝ | ∃ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r' ∧ y = ‖f z‖ }.Nonempty
  · by_cases hb : BddAbove { y : ℝ | ∃ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r' ∧ y = ‖f z‖ }
    · obtain ⟨y, z, hz, rfl⟩ := hne
      exact (norm_nonneg (f z)).trans (le_csSup hb ⟨z, hz, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hb]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

@[simp]
lemma ballSupNorm_neg {d_x d_y : ℕ} (r' : ℝ)
    (f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :
    ballSupNorm r' (-f) = ballSupNorm r' f := by
  simp [ballSupNorm_def]

/-- Lipschitz-type assumptions on parameterized predictors and direct difference maps
(`assumption:G-Lipschitz` and `eq:f-Lipschiz`). -/
structure IsDirectDiffLipschitz {d_x d_y p T : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ)
    (L_F L_G : ℝ) (K_G : ℝ → ℝ) : Prop where
  normF_nonneg : ∀ h, 0 ≤ normF h
  normF_neg : ∀ h, normF (-h) = normF h
  L_F_pos : 0 < L_F
  L_G_pos : 0 < L_G
  K_G_nonneg : ∀ r, 0 ≤ r → 0 ≤ K_G r
  fParam_lipschitz : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, normF (fParam θ - fParam θ') ≤ L_F * ‖θ - θ'‖
  directDiff_lipschitz_z : ∀ f ∈ functionClass Θ fParam, ∀ t : Fin T,
    ∀ z z' : EuclideanSpace ℝ (Fin d_x),
      ‖directDiff f fStar g t z - directDiff f fStar g t z'‖ ≤ L_G * ‖z - z'‖
  directDiff_lipschitz_f : ∀ r : ℝ, 0 ≤ r →
    ∀ f ∈ functionClass Θ fParam, ∀ f' ∈ functionClass Θ fParam, ∀ t : Fin T,
      ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
        ‖directDiff f fStar g t z - directDiff f' fStar g t z‖ ≤ K_G r * normF (f - f')
  directDiff_sq_lipschitz_f : ∀ r : ℝ, 0 ≤ r →
    ∀ f ∈ functionClass Θ fParam, ∀ f' ∈ functionClass Θ fParam, ∀ t : Fin T,
      ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
        |‖directDiff f fStar g t z‖ ^ 2 - ‖directDiff f' fStar g t z‖ ^ 2| ≤
          K_G r * normF (f - f')

end Assumptions

/-! ## 4. Empirical Error Functionals and Continual Learning Objectives -/

section Functionals

variable {Ω : Type*} {d_x d_y T m p : ℕ}

/-- Quadratic empirical-minus-population term `Q(f, C)` (`eq:quadratic-term-Q`). -/
def QTerm [MeasurableSpace Ω] (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (μ : Measure Ω) (C : ℝ) (ω : Ω) : ℝ :=
  (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
    ((∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
      C * ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2)

lemma QTerm_def [MeasurableSpace Ω] (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (μ : Measure Ω) (C : ℝ) (ω : Ω) :
    QTerm M w g fStar f x₁₀ x₁ μ C ω =
      (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        ((∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
          C * ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by rfl

@[simp]
lemma QTerm_self [MeasurableSpace Ω] (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (μ : Measure Ω) (C : ℝ) (ω : Ω) :
    QTerm M w g fStar fStar x₁₀ x₁ μ C ω = 0 := by
  simp [QTerm_def]

/-- Noise cross-term `M(f)` (`eq:residual-term-Mf`). -/
def MTerm (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)) (ω : Ω) : ℝ :=
  (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
    (4 * inner ℝ (v q.1 q.2 ω) (directDiff f fStar g q.1 (x₁ q.2 ω)) -
      ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2)

lemma MTerm_def (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)) (ω : Ω) :
    MTerm M w g fStar f x₁ v ω =
      (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        (4 * inner ℝ (v q.1 q.2 ω) (directDiff f fStar g q.1 (x₁ q.2 ω)) -
          ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by rfl

@[simp]
lemma MTerm_self (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)) (ω : Ω) :
    MTerm M w g fStar fStar x₁ v ω = 0 := by
  simp [MTerm_def]

/-- Task-wise noise cross-term `M_t(f)` parameterized by `s` (`eq:Mf_t`, `lemma:fixed_Mf_t`). -/
def MtTerm (s : ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)) (t : Fin T) (ω : Ω) : ℝ :=
  ∑ i : Fin m, (2 * s * inner ℝ (v t i ω) (directDiff f fStar g t (x₁ i ω)) -
    (s - 1) * ‖directDiff f fStar g t (x₁ i ω)‖ ^ 2)

lemma MtTerm_def (s : ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)) (t : Fin T) (ω : Ω) :
    MtTerm s g fStar f x₁ v t ω =
      ∑ i : Fin m, (2 * s * inner ℝ (v t i ω) (directDiff f fStar g t (x₁ i ω)) -
        (s - 1) * ‖directDiff f fStar g t (x₁ i ω)‖ ^ 2) := by rfl

@[simp]
lemma MtTerm_self (s : ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x))
    (v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)) (t : Fin T) (ω : Ω) :
    MtTerm s g fStar fStar x₁ v t ω = 0 := by
  simp [MtTerm_def]

/-- Truncation bias `B_sq(r_x)` (`eq:def_Bsq`). -/
def Bsq [MeasurableSpace Ω] (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (w : Fin T → ℝ) (r_x : ℝ)
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω) : ℝ :=
  sSup { b : ℝ | ∃ f ∈ F,
    b = |(1 / (T : ℝ)) * ∑ t : Fin T, w t *
      ∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
        ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| }

lemma Bsq_def [MeasurableSpace Ω]
    (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (w : Fin T → ℝ) (r_x : ℝ)
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω) :
    Bsq F g fStar w r_x x₁₀ μ = sSup { b : ℝ | ∃ f ∈ F,
      b = |(1 / (T : ℝ)) * ∑ t : Fin T, w t *
        ∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
          ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| } := by rfl

lemma abs_diff_trunc_le_Bsq [MeasurableSpace Ω]
    {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {w : Fin T → ℝ} {r_x : ℝ} {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {μ : Measure Ω}
    (hb : BddAbove { b : ℝ | ∃ f ∈ F,
      b = |(1 / (T : ℝ)) * ∑ t : Fin T, w t *
        ∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
          ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| })
    {f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)} (hf : f ∈ F) :
    |(1 / (T : ℝ)) * ∑ t : Fin T, w t *
      ∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
        ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| ≤ Bsq F g fStar w r_x x₁₀ μ := by
  rw [Bsq_def]
  exact le_csSup hb ⟨f, hf, rfl⟩

lemma Bsq_le_of_forall [MeasurableSpace Ω]
    {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    (hF : F.Nonempty)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {w : Fin T → ℝ} {r_x : ℝ} {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {μ : Measure Ω} {B : ℝ}
    (hB : ∀ f ∈ F,
      |(1 / (T : ℝ)) * ∑ t : Fin T, w t *
        ∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
          ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| ≤ B) :
    Bsq F g fStar w r_x x₁₀ μ ≤ B := by
  rw [Bsq_def]
  refine csSup_le ?_ ?_
  · obtain ⟨f, hf⟩ := hF
    exact ⟨_, f, hf, rfl⟩
  · rintro b ⟨f, hf, rfl⟩
    exact hB f hf

/-- Weighted continual estimation error `(1/T) ∑_{t ∈ [T]} w_t E[‖f^*(x_t) - f(x_t)‖_2^2]`. -/
def weightedRecoveryError [MeasurableSpace Ω] (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, w t * ∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ

lemma weightedRecoveryError_def [MeasurableSpace Ω] (w : Fin T → ℝ)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω) :
    weightedRecoveryError w g fStar f x₁₀ μ =
      (1 / (T : ℝ)) * ∑ t : Fin T, w t * ∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ := by rfl

lemma weightedRecoveryError_nonneg [MeasurableSpace Ω] {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (μ : Measure Ω) :
    0 ≤ weightedRecoveryError w g fStar f x₁₀ μ := by
  rw [weightedRecoveryError_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw t) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Weighted experience replay objective with data-independent regularizer (`eq:general-cl` and
`eq:general-cl-dependent-weight` when `lam = 0`). -/
def weightedReplayObj (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (lam : ℝ) (reg : EuclideanSpace ℝ (Fin p) → ℝ)
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
    ‖fParam θ (x q.1 q.2) - y q.1 q.2‖ ^ 2 + lam * reg θ

lemma weightedReplayObj_def (M : Finset (Fin T × Fin m)) (w : Fin T → ℝ)
    (lam : ℝ) (reg : EuclideanSpace ℝ (Fin p) → ℝ)
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (θ : EuclideanSpace ℝ (Fin p)) :
    weightedReplayObj M w lam reg fParam x y θ =
      (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        ‖fParam θ (x q.1 q.2) - y q.1 q.2‖ ^ 2 + lam * reg θ := by rfl

/-- Knowledge distillation objective matching `f_{\hat{\theta}_{k-1}}` on stored samples
(`eq:obj-distill1`) at task step `k`. -/
def distillPrevObj (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ)
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (prevHat : EuclideanSpace ℝ (Fin p)) (k : Fin T)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  β k * ∑ i : Fin m, ‖fParam θ (x k i) - y k i‖ ^ 2 +
    ∑ t : Fin T, if t.1 < k.1 then
      ∑ i ∈ rowSet M t, β t * ‖fParam θ (x t i) - fParam prevHat (x t i)‖ ^ 2
    else 0

lemma distillPrevObj_def (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ)
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (prevHat : EuclideanSpace ℝ (Fin p)) (k : Fin T)
    (θ : EuclideanSpace ℝ (Fin p)) :
    distillPrevObj M β fParam x y prevHat k θ =
      β k * ∑ i : Fin m, ‖fParam θ (x k i) - y k i‖ ^ 2 +
        ∑ t : Fin T, if t.1 < k.1 then
          ∑ i ∈ rowSet M t, β t * ‖fParam θ (x t i) - fParam prevHat (x t i)‖ ^ 2
        else 0 := by rfl

/-- Knowledge distillation objective matching `f_{\hat{\theta}_t}` on each past task `t < k`
(`eq:obj-distill2`) at task step `k`. -/
def distillTaskObj (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ)
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (histHat : Fin T → EuclideanSpace ℝ (Fin p)) (k : Fin T)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  β k * ∑ i : Fin m, ‖fParam θ (x k i) - y k i‖ ^ 2 +
    ∑ t : Fin T, if t.1 < k.1 then
      ∑ i ∈ rowSet M t, β t * ‖fParam θ (x t i) - fParam (histHat t) (x t i)‖ ^ 2
    else 0

lemma distillTaskObj_def (M : Finset (Fin T × Fin m)) (β : Fin T → ℝ)
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x : Fin T → Fin m → EuclideanSpace ℝ (Fin d_x))
    (y : Fin T → Fin m → EuclideanSpace ℝ (Fin d_y))
    (histHat : Fin T → EuclideanSpace ℝ (Fin p)) (k : Fin T)
    (θ : EuclideanSpace ℝ (Fin p)) :
    distillTaskObj M β fParam x y histHat k θ =
      β k * ∑ i : Fin m, ‖fParam θ (x k i) - y k i‖ ^ 2 +
        ∑ t : Fin T, if t.1 < k.1 then
          ∑ i ∈ rowSet M t, β t * ‖fParam θ (x t i) - fParam (histHat t) (x t i)‖ ^ 2
        else 0 := by rfl

/-- Global minimizer predicate `θHat ∈ argmin_{θ ∈ Θ} obj θ`. -/
def IsGlobalMinimizer (obj : EuclideanSpace ℝ (Fin p) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (θHat : EuclideanSpace ℝ (Fin p)) : Prop :=
  θHat ∈ Θ ∧ ∀ θ ∈ Θ, obj θHat ≤ obj θ

lemma isGlobalMinimizer_def (obj : EuclideanSpace ℝ (Fin p) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (θHat : EuclideanSpace ℝ (Fin p)) :
    IsGlobalMinimizer obj Θ θHat = (θHat ∈ Θ ∧ ∀ θ ∈ Θ, obj θHat ≤ obj θ) := by rfl

end Functionals

end Papers.arxiv_2604_17578
