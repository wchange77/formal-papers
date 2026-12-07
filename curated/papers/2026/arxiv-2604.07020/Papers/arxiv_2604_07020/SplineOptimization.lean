module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_07020.SplineModel

/-!
# Constrained Convex Least-Squares Spline Fitting (`arXiv:2604.07020`, Section IV-B)

Formalizes the constrained least-squares optimization problem for fitting the continuous
log-distance linear spline model in Section IV-B (*Modeling via Spline Fitting*,
`\label{subsec:spline}`) of Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and
Christina Fragouli, *Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`).

## Main declarations

* `Papers.«arxiv-2604.07020».SplineContinuitySubspace`,
  `Papers.«arxiv-2604.07020».LogLinearSpline.ofSubspace`: linear subspace of bin parameters
  `(P_{o,w}, η_w)` satisfying continuity across interior knots, and conversion to
  `LogLinearSpline`.
* `Papers.«arxiv-2604.07020».splineLeastSquaresLoss`,
  `Papers.«arxiv-2604.07020».splineDesignMap`: quadratic prediction loss over labeled
  distance-RSS-bin samples and the associated linear design operator into Euclidean sample space.
* `Papers.«arxiv-2604.07020».injOn_splineDesignMap_iff_disjoint_ker`: equivalence between
  injectivity of the per-sample prediction map on `SplineContinuitySubspace` and trivial
  kernel intersection (full column rank on the continuity subspace).
* `Papers.«arxiv-2604.07020».convexOn_splineLeastSquaresLoss`,
  `Papers.«arxiv-2604.07020».strictConvexOn_splineLeastSquaresLoss`: global convexity of the
  least-squares loss and strict convexity on the continuity subspace under full column rank.
* `Papers.«arxiv-2604.07020».exists_minimizer_splineLeastSquares`,
  `Papers.«arxiv-2604.07020».unique_minimizer_splineLeastSquares`,
  `Papers.«arxiv-2604.07020».existsUnique_minimizer_splineLeastSquares`: existence, orthogonal
  projection characterization, and uniqueness of the constrained global minimizer.
* `Papers.«arxiv-2604.07020».exists_nondegenerate_fullRank_splineLeastSquares`: non-degenerate
  2-bin, 3-sample full-rank witness with distinct bin slopes and intercepts.

## Source correspondence

* Section IV-B (`\label{subsec:spline}`):
  constrained least-squares problem minimizing squared prediction error subject to linear
  continuity equality constraints at adjacent bin endpoints, yielding a convex quadratic program
  with a unique global minimizer.

-/

public section

namespace Papers.arxiv_2604_07020

open scoped Real InnerProductSpace

/-! ### Continuity-constrained parameter subspace -/

/-- Linear subspace of per-bin `(P0, η)` parameter families satisfying the continuity constraints
at all interior knots `knots ⟨w.1 + 1, _⟩`. -/
noncomputable def SplineContinuitySubspace {L : ℕ}
    (knots : Fin (L + 1) → ℝ) : Submodule ℝ (Fin L → ℝ × ℝ) where
  carrier := {θ | ∀ (w : Fin L) (hw : w.1 + 1 < L),
    splineLocalMean (θ w).1 (θ w).2 (knots ⟨w.1 + 1, by omega⟩) =
      splineLocalMean (θ ⟨w.1 + 1, hw⟩).1 (θ ⟨w.1 + 1, hw⟩).2
        (knots ⟨w.1 + 1, by omega⟩)}
  zero_mem' w hw := by simp
  add_mem' {θ₁ θ₂} h₁ h₂ w hw := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, splineLocalMean_add]
    rw [h₁ w hw, h₂ w hw]
  smul_mem' c {θ} h w hw := by
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, splineLocalMean_smul]
    rw [h w hw]

/-- Definitional equation for `SplineContinuitySubspace`. -/
lemma SplineContinuitySubspace_def {L : ℕ} (knots : Fin (L + 1) → ℝ) :
    (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)) =
      {θ | ∀ (w : Fin L) (hw : w.1 + 1 < L),
        splineLocalMean (θ w).1 (θ w).2 (knots ⟨w.1 + 1, by omega⟩) =
          splineLocalMean (θ ⟨w.1 + 1, hw⟩).1 (θ ⟨w.1 + 1, hw⟩).2
            (knots ⟨w.1 + 1, by omega⟩)} := by rfl

/-- Membership characterization for `SplineContinuitySubspace`. -/
@[simp, grind =]
lemma mem_SplineContinuitySubspace_iff {L : ℕ} {knots : Fin (L + 1) → ℝ}
    {θ : Fin L → ℝ × ℝ} :
    θ ∈ SplineContinuitySubspace knots ↔
      ∀ (w : Fin L) (hw : w.1 + 1 < L),
        splineLocalMean (θ w).1 (θ w).2 (knots ⟨w.1 + 1, by omega⟩) =
          splineLocalMean (θ ⟨w.1 + 1, hw⟩).1 (θ ⟨w.1 + 1, hw⟩).2
            (knots ⟨w.1 + 1, by omega⟩) := by rfl

/-- Construct a `LogLinearSpline` from a parameter family in `SplineContinuitySubspace knots`
together with positive knots and positive per-bin variances. -/
def LogLinearSpline.ofSubspace {L : ℕ} (knots : Fin (L + 1) → ℝ)
    (hk_pos : ∀ w, 0 < knots w) (hk_mono : StrictMono knots)
    (θ : Fin L → ℝ × ℝ) (hθ : θ ∈ SplineContinuitySubspace knots)
    (var : Fin L → ℝ) (hvar : ∀ w, 0 < var w) : LogLinearSpline L where
  knots := knots
  knot_pos := hk_pos
  knot_strictMono := hk_mono
  intercept := fun w ↦ (θ w).1
  slope := fun w ↦ (θ w).2
  var := var
  var_pos := hvar
  continuous_at_knots := mem_SplineContinuitySubspace_iff.mp hθ

/-- Definitional equation for `LogLinearSpline.ofSubspace`. -/
lemma LogLinearSpline.ofSubspace_def {L : ℕ} (knots : Fin (L + 1) → ℝ)
    (hk_pos : ∀ w, 0 < knots w) (hk_mono : StrictMono knots)
    (θ : Fin L → ℝ × ℝ) (hθ : θ ∈ SplineContinuitySubspace knots)
    (var : Fin L → ℝ) (hvar : ∀ w, 0 < var w) :
    LogLinearSpline.ofSubspace knots hk_pos hk_mono θ hθ var hvar =
      ⟨knots, hk_pos, hk_mono, fun w ↦ (θ w).1, fun w ↦ (θ w).2, var, hvar,
        mem_SplineContinuitySubspace_iff.mp hθ⟩ := by rfl

@[simp]
lemma LogLinearSpline.ofSubspace_knots {L : ℕ} (knots : Fin (L + 1) → ℝ)
    (hk_pos : ∀ w, 0 < knots w) (hk_mono : StrictMono knots)
    (θ : Fin L → ℝ × ℝ) (hθ : θ ∈ SplineContinuitySubspace knots)
    (var : Fin L → ℝ) (hvar : ∀ w, 0 < var w) :
    (LogLinearSpline.ofSubspace knots hk_pos hk_mono θ hθ var hvar).knots = knots := by rfl

@[simp]
lemma LogLinearSpline.ofSubspace_intercept {L : ℕ} (knots : Fin (L + 1) → ℝ)
    (hk_pos : ∀ w, 0 < knots w) (hk_mono : StrictMono knots)
    (θ : Fin L → ℝ × ℝ) (hθ : θ ∈ SplineContinuitySubspace knots)
    (var : Fin L → ℝ) (hvar : ∀ w, 0 < var w) :
    (LogLinearSpline.ofSubspace knots hk_pos hk_mono θ hθ var hvar).intercept =
      fun w ↦ (θ w).1 := by rfl

@[simp]
lemma LogLinearSpline.ofSubspace_slope {L : ℕ} (knots : Fin (L + 1) → ℝ)
    (hk_pos : ∀ w, 0 < knots w) (hk_mono : StrictMono knots)
    (θ : Fin L → ℝ × ℝ) (hθ : θ ∈ SplineContinuitySubspace knots)
    (var : Fin L → ℝ) (hvar : ∀ w, 0 < var w) :
    (LogLinearSpline.ofSubspace knots hk_pos hk_mono θ hθ var hvar).slope =
      fun w ↦ (θ w).2 := by rfl

@[simp]
lemma LogLinearSpline.ofSubspace_var {L : ℕ} (knots : Fin (L + 1) → ℝ)
    (hk_pos : ∀ w, 0 < knots w) (hk_mono : StrictMono knots)
    (θ : Fin L → ℝ × ℝ) (hθ : θ ∈ SplineContinuitySubspace knots)
    (var : Fin L → ℝ) (hvar : ∀ w, 0 < var w) :
    (LogLinearSpline.ofSubspace knots hk_pos hk_mono θ hθ var hvar).var = var := by rfl

/-! ### Least-squares loss and linear design operator -/

/-- Least-squares prediction loss over `N` labeled samples `(d_n, z_n, w_n)` for parameter
family `θ : Fin L → ℝ × ℝ`. -/
noncomputable def splineLeastSquaresLoss {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) (θ : Fin L → ℝ × ℝ) : ℝ :=
  ∑ n : Fin N, ((samples n).2.1 -
    splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1) ^ 2

/-- Definitional equation for `splineLeastSquaresLoss`. -/
lemma splineLeastSquaresLoss_def {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) (θ : Fin L → ℝ × ℝ) :
    splineLeastSquaresLoss samples θ =
      ∑ n : Fin N, ((samples n).2.1 -
        splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1) ^ 2 := by
  rfl

@[simp]
lemma splineLeastSquaresLoss_empty {L : ℕ}
    (samples : Fin 0 → ℝ × ℝ × Fin L) (θ : Fin L → ℝ × ℝ) :
    splineLeastSquaresLoss samples θ = 0 := by
  simp [splineLeastSquaresLoss_def]

@[simp]
lemma splineLeastSquaresLoss_zero_param {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) :
    splineLeastSquaresLoss samples 0 = ∑ n : Fin N, (samples n).2.1 ^ 2 := by
  simp [splineLeastSquaresLoss_def]

/-- The spline least-squares loss is everywhere nonnegative. -/
theorem splineLeastSquaresLoss_nonneg {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) (θ : Fin L → ℝ × ℝ) :
    0 ≤ splineLeastSquaresLoss samples θ := by
  rw [splineLeastSquaresLoss_def]
  exact Finset.sum_nonneg fun n _ ↦ sq_nonneg _

/-- On bin-consistent samples where each `(samples n).1` lies in the closed bin
`[knots w_n.castSucc, knots w_n.succ]`, `splineLeastSquaresLoss` equals the sum of squared
residuals of the globally continuous spline `splineEval` constructed via
`LogLinearSpline.ofSubspace`. -/
theorem splineLeastSquaresLoss_eq_sum_splineEval {L N : ℕ} (hL : 0 < L)
    (knots : Fin (L + 1) → ℝ) (hk_pos : ∀ w, 0 < knots w) (hk_mono : StrictMono knots)
    (samples : Fin N → ℝ × ℝ × Fin L)
    (hsamp : ∀ n, (samples n).1 ∈ Set.Icc (knots (samples n).2.2.castSucc)
      (knots (samples n).2.2.succ))
    (θ : Fin L → ℝ × ℝ) (hθ : θ ∈ SplineContinuitySubspace knots)
    (var : Fin L → ℝ) (hvar : ∀ w, 0 < var w) :
    splineLeastSquaresLoss samples θ =
      ∑ n : Fin N, ((samples n).2.1 -
        splineEval hL (LogLinearSpline.ofSubspace knots hk_pos hk_mono θ hθ var hvar)
          (samples n).1) ^ 2 := by
  rw [splineLeastSquaresLoss_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [splineEval_eq_on_closedBin hL _ (samples n).2.2 (samples n).1 (hsamp n)]
  simp

/-- Linear design operator mapping per-bin parameters `θ : Fin L → ℝ × ℝ` to the vector of
predicted local means at the `N` training samples in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def splineDesignMap {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) : (Fin L → ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun θ := WithLp.toLp 2 fun n : Fin N ↦
    splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1
  map_add' θ₁ θ₂ := by
    ext n
    simp
  map_smul' c θ := by
    ext n
    simp

/-- Definitional equation for `splineDesignMap`. -/
lemma splineDesignMap_def {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) (θ : Fin L → ℝ × ℝ) :
    splineDesignMap samples θ =
      WithLp.toLp 2 fun n : Fin N ↦
        splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1 := by
  rfl

@[simp]
lemma splineDesignMap_apply {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) (θ : Fin L → ℝ × ℝ) (n : Fin N) :
    splineDesignMap samples θ n =
      splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1 := by
  rfl

/-- The spline least-squares loss equals the squared Euclidean norm of the residual
`y - splineDesignMap samples θ`. -/
theorem splineLeastSquaresLoss_eq_norm_sq {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) (θ : Fin L → ℝ × ℝ) :
    splineLeastSquaresLoss samples θ =
      ‖(WithLp.toLp 2 fun n : Fin N ↦ (samples n).2.1) - splineDesignMap samples θ‖ ^ 2 := by
  rw [splineLeastSquaresLoss_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- Full-column-rank characterization on `SplineContinuitySubspace knots`: the per-sample
prediction map is injective on `SplineContinuitySubspace knots` if and only if the kernel of
`splineDesignMap samples` intersects `SplineContinuitySubspace knots` trivially. -/
theorem injOn_splineDesignMap_iff_disjoint_ker {L N : ℕ}
    (knots : Fin (L + 1) → ℝ) (samples : Fin N → ℝ × ℝ × Fin L) :
    Set.InjOn
        (fun (θ : Fin L → ℝ × ℝ) (n : Fin N) ↦
          splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1)
        (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)) ↔
      LinearMap.ker (splineDesignMap samples) ⊓ SplineContinuitySubspace knots = ⊥ := by
  constructor
  · intro hInj
    rw [eq_bot_iff]
    intro θ hθ
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hθ
    rcases hθ with ⟨hker, hsub⟩
    have hfun :
        (fun n : Fin N ↦
          splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1) =
        (fun n : Fin N ↦
          splineLocalMean (((0 : Fin L → ℝ × ℝ) (samples n).2.2).1)
            (((0 : Fin L → ℝ × ℝ) (samples n).2.2).2) (samples n).1) := by
      ext n
      have h0 : splineDesignMap samples θ n = 0 := by simp [hker]
      simpa using h0
    exact hInj hsub (SplineContinuitySubspace knots).zero_mem hfun
  · intro hKer θ₁ h₁ θ₂ h₂ heq
    have hsub_mem : θ₁ - θ₂ ∈ SplineContinuitySubspace knots :=
      (SplineContinuitySubspace knots).sub_mem h₁ h₂
    have hker_mem : θ₁ - θ₂ ∈ LinearMap.ker (splineDesignMap samples) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      ext n
      simpa using congr_fun heq n
    have hbot : θ₁ - θ₂ ∈ (⊥ : Submodule ℝ (Fin L → ℝ × ℝ)) := by
      rw [← hKer]
      exact ⟨hker_mem, hsub_mem⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot)

/-! ### Convexity, strict convexity, and unique global minimizer -/

private lemma splineLeastSquaresLoss_convex_comb_identity {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) (θ₁ θ₂ : Fin L → ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * splineLeastSquaresLoss samples θ₁ + b * splineLeastSquaresLoss samples θ₂ -
        splineLeastSquaresLoss samples (a • θ₁ + b • θ₂) =
      ∑ n : Fin N, a * b *
        (splineLocalMean (θ₁ (samples n).2.2).1 (θ₁ (samples n).2.2).2 (samples n).1 -
         splineLocalMean (θ₂ (samples n).2.2).1 (θ₂ (samples n).2.2).2 (samples n).1) ^ 2 := by
  simp only [splineLeastSquaresLoss_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set z := (samples n).2.1
  set d := (samples n).1
  set w := (samples n).2.2
  have hlin : splineLocalMean ((a • θ₁ + b • θ₂) w).1 ((a • θ₁ + b • θ₂) w).2 d =
      a * splineLocalMean (θ₁ w).1 (θ₁ w).2 d + b * splineLocalMean (θ₂ w).1 (θ₂ w).2 d := by
    simp
  rw [hlin]
  have hb : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb
  ring

/-- The spline least-squares loss is convex on the full parameter space. -/
theorem convexOn_splineLeastSquaresLoss {L N : ℕ}
    (samples : Fin N → ℝ × ℝ × Fin L) :
    ConvexOn ℝ Set.univ (splineLeastSquaresLoss samples) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hid := splineLeastSquaresLoss_convex_comb_identity samples θ₁ θ₂ hab
  have hnonneg : 0 ≤ ∑ n : Fin N, a * b *
      (splineLocalMean (θ₁ (samples n).2.2).1 (θ₁ (samples n).2.2).2 (samples n).1 -
       splineLocalMean (θ₂ (samples n).2.2).1 (θ₂ (samples n).2.2).2 (samples n).1) ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  linarith

/-- Under the full-column-rank condition that the design map is injective on
`SplineContinuitySubspace knots`, the spline least-squares loss is strictly convex on
`SplineContinuitySubspace knots`. -/
theorem strictConvexOn_splineLeastSquaresLoss {L N : ℕ}
    (knots : Fin (L + 1) → ℝ) (samples : Fin N → ℝ × ℝ × Fin L)
    (hRank : Set.InjOn
      (fun (θ : Fin L → ℝ × ℝ) (n : Fin N) ↦
        splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1)
      (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ))) :
    StrictConvexOn ℝ (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ))
      (splineLeastSquaresLoss samples) := by
  refine ⟨(SplineContinuitySubspace knots).convex, fun θ₁ h₁ θ₂ h₂ hne a b ha hb hab ↦ ?_⟩
  have hdiff_fun :
      (fun n : Fin N ↦
        splineLocalMean (θ₁ (samples n).2.2).1 (θ₁ (samples n).2.2).2 (samples n).1) ≠
      (fun n : Fin N ↦
        splineLocalMean (θ₂ (samples n).2.2).1 (θ₂ (samples n).2.2).2 (samples n).1) :=
    fun heq ↦ hne (hRank h₁ h₂ heq)
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hdiff_fun
  have hpos_term : 0 < a * b *
      (splineLocalMean (θ₁ (samples n₀).2.2).1 (θ₁ (samples n₀).2.2).2 (samples n₀).1 -
       splineLocalMean (θ₂ (samples n₀).2.2).1 (θ₂ (samples n₀).2.2).2 (samples n₀).1) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn₀))
  have hnonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 ≤ a * b *
      (splineLocalMean (θ₁ (samples n).2.2).1 (θ₁ (samples n).2.2).2 (samples n).1 -
       splineLocalMean (θ₂ (samples n).2.2).1 (θ₂ (samples n).2.2).2 (samples n).1) ^ 2 :=
    fun n _ ↦ mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
  have hpos_sum : 0 < ∑ n : Fin N, a * b *
      (splineLocalMean (θ₁ (samples n).2.2).1 (θ₁ (samples n).2.2).2 (samples n).1 -
       splineLocalMean (θ₂ (samples n).2.2).1 (θ₂ (samples n).2.2).2 (samples n).1) ^ 2 :=
    Finset.sum_pos' hnonneg ⟨n₀, Finset.mem_univ n₀, hpos_term⟩
  have hid := splineLeastSquaresLoss_convex_comb_identity samples θ₁ θ₂ hab
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity on `SplineContinuitySubspace knots` expressed directly via trivial kernel
intersection. -/
theorem strictConvexOn_splineLeastSquaresLoss_of_disjoint_ker {L N : ℕ}
    (knots : Fin (L + 1) → ℝ) (samples : Fin N → ℝ × ℝ × Fin L)
    (hKer : LinearMap.ker (splineDesignMap samples) ⊓ SplineContinuitySubspace knots = ⊥) :
    StrictConvexOn ℝ (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ))
      (splineLeastSquaresLoss samples) :=
  strictConvexOn_splineLeastSquaresLoss knots samples
    ((injOn_splineDesignMap_iff_disjoint_ker knots samples).mpr hKer)

/-- Orthogonal projection characterization of global minimizers of `splineLeastSquaresLoss` on
`SplineContinuitySubspace knots`. -/
theorem isMinOn_splineLeastSquares_iff_starProjection {L N : ℕ}
    (knots : Fin (L + 1) → ℝ) (samples : Fin N → ℝ × ℝ × Fin L)
    {θstar : Fin L → ℝ × ℝ} (hθstar : θstar ∈ SplineContinuitySubspace knots) :
    IsMinOn (splineLeastSquaresLoss samples)
        (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)) θstar ↔
      splineDesignMap samples θstar =
        ((SplineContinuitySubspace knots).map (splineDesignMap samples)).starProjection
          (WithLp.toLp 2 fun n : Fin N ↦ (samples n).2.1) := by
  let A := splineDesignMap samples
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (SplineContinuitySubspace knots).map A
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n : Fin N ↦ (samples n).2.1
  have hproj : W.starProjection y ∈ W := W.starProjection_apply_mem y
  have hpyth : ∀ θ ∈ SplineContinuitySubspace knots,
      ‖y - A θ‖ ^ 2 = ‖y - W.starProjection y‖ ^ 2 + ‖W.starProjection y - A θ‖ ^ 2 := by
    intro θ hθ
    have horth : ⟪y - W.starProjection y, W.starProjection y - A θ⟫_ℝ = 0 :=
      W.starProjection_inner_eq_zero y (W.starProjection y - A θ)
        (W.sub_mem hproj (Submodule.mem_map_of_mem hθ))
    have hsplit : y - A θ = (y - W.starProjection y) + (W.starProjection y - A θ) := by abel
    rw [hsplit]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  constructor
  · intro hmin
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := Submodule.mem_map.mp hproj
    have hle : splineLeastSquaresLoss samples θstar ≤ splineLeastSquaresLoss samples θ₀ :=
      hmin hθ₀_mem
    rw [splineLeastSquaresLoss_eq_norm_sq, splineLeastSquaresLoss_eq_norm_sq, hθ₀_eq] at hle
    have hstar_sq := hpyth θstar hθstar
    have hzero : ‖W.starProjection y - A θstar‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖W.starProjection y - A θstar‖]
    have hnorm0 : ‖W.starProjection y - A θstar‖ = 0 := sq_eq_zero_iff.mp hzero
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · intro heq θ hθ
    change splineLeastSquaresLoss samples θstar ≤ splineLeastSquaresLoss samples θ
    rw [splineLeastSquaresLoss_eq_norm_sq, splineLeastSquaresLoss_eq_norm_sq, heq]
    have hθ_sq := hpyth θ hθ
    linarith [sq_nonneg ‖W.starProjection y - A θ‖]

/-- Existence of a global minimizer of the spline least-squares loss over the continuity
subspace `SplineContinuitySubspace knots`. -/
theorem exists_minimizer_splineLeastSquares {L N : ℕ}
    (knots : Fin (L + 1) → ℝ) (samples : Fin N → ℝ × ℝ × Fin L) :
    ∃ θstar ∈ SplineContinuitySubspace knots,
      IsMinOn (splineLeastSquaresLoss samples)
        (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)) θstar := by
  let A := splineDesignMap samples
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (SplineContinuitySubspace knots).map A
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n : Fin N ↦ (samples n).2.1
  have hproj : W.starProjection y ∈ W := W.starProjection_apply_mem y
  obtain ⟨θstar, hθstar_mem, hθstar_eq⟩ := Submodule.mem_map.mp hproj
  refine ⟨θstar, hθstar_mem, ?_⟩
  exact (isMinOn_splineLeastSquares_iff_starProjection knots samples hθstar_mem).mpr hθstar_eq

/-- Uniqueness of the global minimizer of the spline least-squares loss on
`SplineContinuitySubspace knots` under the full-column-rank condition. -/
theorem unique_minimizer_splineLeastSquares {L N : ℕ}
    (knots : Fin (L + 1) → ℝ) (samples : Fin N → ℝ × ℝ × Fin L)
    (hRank : Set.InjOn
      (fun (θ : Fin L → ℝ × ℝ) (n : Fin N) ↦
        splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1)
      (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)))
    {θ₁ θ₂ : Fin L → ℝ × ℝ}
    (h₁ : θ₁ ∈ SplineContinuitySubspace knots)
    (h₂ : θ₂ ∈ SplineContinuitySubspace knots)
    (hmin₁ : IsMinOn (splineLeastSquaresLoss samples)
      (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)) θ₁)
    (hmin₂ : IsMinOn (splineLeastSquaresLoss samples)
      (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)) θ₂) :
    θ₁ = θ₂ :=
  (strictConvexOn_splineLeastSquaresLoss knots samples hRank).eq_of_isMinOn hmin₁ hmin₂ h₁ h₂

/-- Existence and uniqueness of the global minimizer of the spline least-squares loss on
`SplineContinuitySubspace knots` under the full-column-rank condition. -/
theorem existsUnique_minimizer_splineLeastSquares {L N : ℕ}
    (knots : Fin (L + 1) → ℝ) (samples : Fin N → ℝ × ℝ × Fin L)
    (hRank : Set.InjOn
      (fun (θ : Fin L → ℝ × ℝ) (n : Fin N) ↦
        splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1)
      (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ))) :
    ∃! θstar, θstar ∈ SplineContinuitySubspace knots ∧
      IsMinOn (splineLeastSquaresLoss samples)
        (SplineContinuitySubspace knots : Set (Fin L → ℝ × ℝ)) θstar := by
  obtain ⟨θstar, hmem, hmin⟩ := exists_minimizer_splineLeastSquares knots samples
  exact ⟨θstar, ⟨hmem, hmin⟩, fun θ ⟨hmem', hmin'⟩ ↦
    unique_minimizer_splineLeastSquares knots samples hRank hmem' hmem hmin' hmin⟩

/-! ### Non-degenerate intended-domain witness -/

/-- Intended-domain witness demonstrating that `SplineContinuitySubspace`, the full-column-rank
injectivity condition, and `unique_minimizer_splineLeastSquares` are jointly inhabited on a
non-degenerate 2-bin, 3-sample instance with distinct bin slopes and intercepts. -/
theorem exists_nondegenerate_fullRank_splineLeastSquares :
    ∃ (knots : Fin 3 → ℝ) (samples : Fin 3 → ℝ × ℝ × Fin 2)
      (θstar : Fin 2 → ℝ × ℝ),
      StrictMono knots ∧
      (∀ w, 0 < knots w) ∧
      Set.InjOn
        (fun (θ : Fin 2 → ℝ × ℝ) (n : Fin 3) ↦
          splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1)
        (SplineContinuitySubspace knots : Set (Fin 2 → ℝ × ℝ)) ∧
      θstar ∈ SplineContinuitySubspace knots ∧
      IsMinOn (splineLeastSquaresLoss samples)
        (SplineContinuitySubspace knots : Set (Fin 2 → ℝ × ℝ)) θstar ∧
      (θstar 0).2 ≠ (θstar 1).2 := by
  let knots : Fin 3 → ℝ := fun i ↦ (10 : ℝ) ^ i.1
  let samples : Fin 3 → ℝ × ℝ × Fin 2 := ![(1, 30, 0), (10, 10, 0), (100, -20, 1)]
  let θstar : Fin 2 → ℝ × ℝ := ![(30, 2), (40, 3)]
  have hlog10 : Real.logb 10 10 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog100 : Real.logb 10 100 = 2 := by
    have hpow : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hpow, Real.logb_pow, hlog10]
    norm_num
  have hk_mono : StrictMono knots := fun a b hab ↦
    pow_lt_pow_right₀ (by norm_num) hab
  have hk_pos : ∀ w, 0 < knots w := fun w ↦ by positivity
  have hRank : Set.InjOn
      (fun (θ : Fin 2 → ℝ × ℝ) (n : Fin 3) ↦
        splineLocalMean (θ (samples n).2.2).1 (θ (samples n).2.2).2 (samples n).1)
      (SplineContinuitySubspace knots : Set (Fin 2 → ℝ × ℝ)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    have h2 := congr_fun heq 2
    dsimp [samples] at h0 h1 h2
    rw [splineLocalMean_one, splineLocalMean_one] at h0
    simp only [splineLocalMean_def, hlog10, mul_one] at h1
    simp only [splineLocalMean_def, hlog100] at h2
    have hc₁ := (mem_SplineContinuitySubspace_iff.mp h₁) 0 (by omega)
    have hc₂ := (mem_SplineContinuitySubspace_iff.mp h₂) 0 (by omega)
    have hknot1 : knots ⟨(0 : Fin 2).1 + 1, by omega⟩ = 10 := by simp [knots]
    have hfin1 : (⟨(0 : Fin 2).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
    rw [hknot1, hfin1] at hc₁ hc₂
    simp only [splineLocalMean_def, hlog10, mul_one] at hc₁ hc₂
    ext w
    · fin_cases w
      · exact h0
      · dsimp; linarith
    · fin_cases w
      · dsimp; linarith
      · dsimp; linarith
  have hθ_mem : θstar ∈ SplineContinuitySubspace knots := by
    rw [mem_SplineContinuitySubspace_iff]
    intro w hw
    have hw0 : w = 0 := Fin.ext (by omega)
    subst hw0
    have hknot1 : knots ⟨(0 : Fin 2).1 + 1, by omega⟩ = 10 := by simp [knots]
    rw [hknot1]
    dsimp [θstar]
    simp only [splineLocalMean_def, hlog10]
    norm_num
  have hloss_zero : splineLeastSquaresLoss samples θstar = 0 := by
    rw [splineLeastSquaresLoss_def, Fin.sum_univ_three]
    dsimp [samples, θstar]
    rw [splineLocalMean_one]
    simp only [splineLocalMean_def, hlog10, hlog100]
    norm_num
  have hmin : IsMinOn (splineLeastSquaresLoss samples)
      (SplineContinuitySubspace knots : Set (Fin 2 → ℝ × ℝ)) θstar := by
    intro θ _
    change splineLeastSquaresLoss samples θstar ≤ splineLeastSquaresLoss samples θ
    rw [hloss_zero, splineLeastSquaresLoss_def]
    exact Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  refine ⟨knots, samples, θstar, hk_mono, hk_pos, hRank, hθ_mem, hmin, ?_⟩
  norm_num [θstar]

end Papers.arxiv_2604_07020
