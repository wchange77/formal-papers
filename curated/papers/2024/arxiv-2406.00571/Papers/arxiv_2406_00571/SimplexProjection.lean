module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisha Dayag, Kevin Bui, Fredrick Park,
   Jack Xin, "An Image Segmentation Model with Transformed Total Variation", arXiv:2406.00571
   (v1), https://arxiv.org/abs/2406.00571v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Papers.arxiv_2406_00571.DiscreteOperators

/-!
# Fuzzy Membership Simplex and Pixelwise Simplex Projection

Formalizes the discrete fuzzy membership simplex and pixelwise Euclidean simplex projection used
for the `U`-subproblem in Section 2 of Elisha Dayag, Kevin Bui, Fredrick Park, and Jack Xin,
*An Image Segmentation Model with Transformed Total Variation*, `arXiv:2406.00571v1`
(`https://arxiv.org/abs/2406.00571v1`), built directly on `Optimization.stdSimplex` and
`Optimization.projSimplex` together with the finite Chen--Ye (2011) sorting-and-thresholding
characterization.

## Main declarations

* `fuzzySimplex`, `fuzzySimplex_def`, `mem_fuzzySimplex_iff`, `mem_fuzzySimplex_iff_stdSimplex`,
  `fuzzySimplex_nonneg`, `fuzzySimplex_le_one`, `fuzzySimplex_sum_eq_one`, `nonempty_fuzzySimplex`,
  `convex_fuzzySimplex`, `isClosed_fuzzySimplex`, `isCompact_fuzzySimplex`
* `fuzzySimplexProj`, `fuzzySimplexProj_def`, `fuzzySimplexProj_apply`, `fuzzySimplexProj_mem`,
  `isMinOn_norm_sq_fuzzySimplexProj`, `eq_fuzzySimplexProj_of_isMinOn`
* `zero_mem_simplexProjActive`, `simplexProjActiveIndex`, `simplexProjActiveIndex_def`,
  `simplexProjThreshold`, `simplexProjThreshold_def`, `projSimplex_apply_eq_max_threshold`,
  `fuzzySimplexProj_apply_eq_max_threshold`

## Source correspondence

`arXiv:2406.00571v1` (`conference_101719.tex`), Section 2:

* Pixelwise fuzzy membership simplex `\mathcal{S}` (lines 127–135; matching the pixelwise phase
  simplex `\sum_{k=1}^N u_k = 1, u_k \ge 0` from  lines 100–102): `fuzzySimplex`,
  `mem_fuzzySimplex_iff_stdSimplex`.
* `U`-subproblem simplex projection `\mathrm{proj}_{\mathcal{S}}` citing `\cite{chen2011projection}`
  (lines 158–164, Algorithm  line 232): `fuzzySimplexProj`,
  `isMinOn_norm_sq_fuzzySimplexProj`, `eq_fuzzySimplexProj_of_isMinOn`,
  `projSimplex_apply_eq_max_threshold`, `fuzzySimplexProj_apply_eq_max_threshold`.

## Formalization Notes

None (note: the display for `\mathcal{S}` on line 133 omits the phase subscript `k` and writes the
sum over `(i, j)`; as established by  on lines 100–102 and the pixelwise simplex
projection on lines 158–164, `\mathcal{S}` is the pixelwise phase probability simplex
`fuzzySimplex`).
-/

@[expose] public section

namespace Papers.arxiv_2406_00571

open scoped InnerProductSpace Topology

/-! ### 1. Discrete fuzzy membership simplex -/

section FuzzySimplex

/-- The discrete `N`-phase fuzzy membership simplex `𝒮` on an `m × n` grid: at every pixel
`(i, j)`, the phase vector `k ↦ U k (i, j)` belongs to the standard probability simplex
`Optimization.stdSimplex (Fin N)`. -/
def fuzzySimplex (N m n : ℕ) : Set (Fin N → ImageSpace m n) :=
  {U | ∀ (i : Fin m) (j : Fin n),
    WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) ∈ Optimization.stdSimplex (Fin N)}

/-- Unfolding identity for `fuzzySimplex`. -/
theorem fuzzySimplex_def (N m n : ℕ) :
    fuzzySimplex N m n =
      {U | ∀ (i : Fin m) (j : Fin n),
        WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) ∈ Optimization.stdSimplex (Fin N)} :=
  rfl

/-- Pixelwise characterization of `fuzzySimplex N m n` via `Optimization.stdSimplex (Fin N)`. -/
theorem mem_fuzzySimplex_iff_stdSimplex (N m n : ℕ) (U : Fin N → ImageSpace m n) :
    U ∈ fuzzySimplex N m n ↔
      ∀ (i : Fin m) (j : Fin n),
        WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) ∈ Optimization.stdSimplex (Fin N) :=
  Iff.rfl

/-- Coordinatewise characterization of `fuzzySimplex N m n`: at every pixel `(i, j)`, the phase
weights sum to `1` and are nonnegative. -/
@[simp, grind =]
theorem mem_fuzzySimplex_iff (N m n : ℕ) (U : Fin N → ImageSpace m n) :
    U ∈ fuzzySimplex N m n ↔
      ∀ (i : Fin m) (j : Fin n),
        (∑ k : Fin N, U k (i, j) = 1) ∧ ∀ k : Fin N, 0 ≤ U k (i, j) := by
  rw [mem_fuzzySimplex_iff_stdSimplex]
  refine forall₂_congr fun i j ↦ ?_
  rw [Optimization.mem_stdSimplex_iff]
  exact and_comm

/-- Every pixel weight of an element in `fuzzySimplex N m n` is nonnegative. -/
theorem fuzzySimplex_nonneg {N m n : ℕ} {U : Fin N → ImageSpace m n}
    (hU : U ∈ fuzzySimplex N m n) (k : Fin N) (i : Fin m) (j : Fin n) :
    0 ≤ U k (i, j) :=
  ((mem_fuzzySimplex_iff N m n U).mp hU i j).2 k

/-- At every pixel `(i, j)`, the phase weights of `U ∈ fuzzySimplex N m n` sum to `1`. -/
theorem fuzzySimplex_sum_eq_one {N m n : ℕ} {U : Fin N → ImageSpace m n}
    (hU : U ∈ fuzzySimplex N m n) (i : Fin m) (j : Fin n) :
    ∑ k : Fin N, U k (i, j) = 1 :=
  ((mem_fuzzySimplex_iff N m n U).mp hU i j).1

/-- Every pixel weight of an element in `fuzzySimplex N m n` is bounded above by `1`. -/
theorem fuzzySimplex_le_one {N m n : ℕ} {U : Fin N → ImageSpace m n}
    (hU : U ∈ fuzzySimplex N m n) (k : Fin N) (i : Fin m) (j : Fin n) :
    U k (i, j) ≤ 1 := by
  calc
    U k (i, j) ≤ ∑ k' : Fin N, U k' (i, j) :=
      Finset.single_le_sum (fun k' _ ↦ fuzzySimplex_nonneg hU k' i j) (Finset.mem_univ k)
    _ = 1 := fuzzySimplex_sum_eq_one hU i j

/-- For `0 < N`, `fuzzySimplex N m n` is nonempty, witnessed by lifting
`Optimization.stdSimplex_nonempty`. -/
theorem nonempty_fuzzySimplex {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    (fuzzySimplex N m n).Nonempty := by
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨v, hv⟩ := Optimization.stdSimplex_nonempty (d := Fin N)
  refine ⟨fun k ↦ mkImage fun _ _ ↦ v k, ?_⟩
  rw [mem_fuzzySimplex_iff_stdSimplex]
  intro i j
  have heq : WithLp.toLp 2 (fun k : Fin N ↦ (mkImage fun _ _ ↦ v k : ImageSpace m n) (i, j)) =
      v := by
    ext k
    rfl
  rwa [heq]

/-- Convexity of `fuzzySimplex N m n`, inherited pixelwise from `Optimization.convex_stdSimplex`. -/
theorem convex_fuzzySimplex (N m n : ℕ) : Convex ℝ (fuzzySimplex N m n) := by
  intro U hU V hV a b ha hb hab i j
  have hlin : WithLp.toLp 2 (fun k : Fin N ↦ (a • U + b • V) k (i, j)) =
      a • WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) +
        b • WithLp.toLp 2 (fun k : Fin N ↦ V k (i, j)) := by
    ext k
    rfl
  rw [hlin]
  exact Optimization.convex_stdSimplex (hU i j) (hV i j) ha hb hab

/-- Closedness of `fuzzySimplex N m n` in `Fin N → ImageSpace m n`, inherited pixelwise from
`Optimization.isClosed_stdSimplex`. -/
theorem isClosed_fuzzySimplex (N m n : ℕ) : IsClosed (fuzzySimplex N m n) := by
  have heq : fuzzySimplex N m n =
      ⋂ (i : Fin m) (j : Fin n),
        (fun U : Fin N → ImageSpace m n ↦
          WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j))) ⁻¹' Optimization.stdSimplex (Fin N) := by
    ext U
    simp only [mem_fuzzySimplex_iff_stdSimplex, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    Optimization.isClosed_stdSimplex.preimage ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  exact (PiLp.continuous_apply 2 (fun _ : Fin m × Fin n ↦ ℝ) (i, j)).comp (continuous_apply k)

/-- Compactness of `fuzzySimplex N m n` in `Fin N → ImageSpace m n`. -/
theorem isCompact_fuzzySimplex (N m n : ℕ) : IsCompact (fuzzySimplex N m n) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Fin N → ImageSpace m n) (Real.sqrt (m * n)))
    (isClosed_fuzzySimplex N m n) ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro k
  rw [← Real.sqrt_sq (norm_nonneg (U k))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_imageSpace_eq_sum]
  calc
    ∑ i : Fin m, ∑ j : Fin n, U k (i, j) ^ 2
      ≤ ∑ _ : Fin m, ∑ _ : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h0 : 0 ≤ U k (i, j) := fuzzySimplex_nonneg hU k i j
          have h1 : U k (i, j) ≤ 1 := fuzzySimplex_le_one hU k i j
          nlinarith
    _ = (m : ℝ) * n := by simp [Finset.sum_const, nsmul_eq_mul]

end FuzzySimplex

/-! ### 2. Pixelwise Euclidean simplex projection via `Optimization.projSimplex` -/

section FuzzySimplexProjection

/-- Pixelwise Euclidean metric projection onto `fuzzySimplex N m n`, defined directly via
`Optimization.projSimplex` at each pixel `(i, j)`. -/
noncomputable def fuzzySimplexProj {N m n : ℕ}
    (W : Fin N → ImageSpace m n) : Fin N → ImageSpace m n :=
  fun k ↦ mkImage fun i j ↦ Optimization.projSimplex (WithLp.toLp 2 fun k' ↦ W k' (i, j)) k

/-- Unfolding identity for `fuzzySimplexProj`. -/
theorem fuzzySimplexProj_def {N m n : ℕ}
    (W : Fin N → ImageSpace m n) :
    fuzzySimplexProj W =
      fun k ↦ mkImage fun i j ↦
        Optimization.projSimplex (WithLp.toLp 2 fun k' ↦ W k' (i, j)) k :=
  rfl

/-- Pixelwise evaluation of `fuzzySimplexProj`. -/
@[simp]
theorem fuzzySimplexProj_apply {N m n : ℕ}
    (W : Fin N → ImageSpace m n) (k : Fin N) (i : Fin m) (j : Fin n) :
    fuzzySimplexProj W k (i, j) =
      Optimization.projSimplex (WithLp.toLp 2 fun k' ↦ W k' (i, j)) k :=
  rfl

/-- Feasibility of the pixelwise simplex projection:
`fuzzySimplexProj W ∈ fuzzySimplex N m n` when `0 < N`. -/
theorem fuzzySimplexProj_mem {N m n : ℕ} (hN : 0 < N) (W : Fin N → ImageSpace m n) :
    fuzzySimplexProj W ∈ fuzzySimplex N m n := by
  have hFin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [mem_fuzzySimplex_iff_stdSimplex]
  intro i j
  have heq : WithLp.toLp 2 (fun k : Fin N ↦ fuzzySimplexProj W k (i, j)) =
      Optimization.projSimplex (WithLp.toLp 2 fun k' : Fin N ↦ W k' (i, j)) := by
    ext k
    rfl
  rw [heq]
  exact Optimization.projSimplex_mem _

private lemma sum_norm_sq_sub_eq_pixel_sum {N m n : ℕ} (U W : Fin N → ImageSpace m n) :
    (∑ k : Fin N, ‖U k - W k‖ ^ 2) =
      ∑ i : Fin m, ∑ j : Fin n,
        ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
          WithLp.toLp 2 (fun k : Fin N ↦ W k (i, j))‖ ^ 2 := by
  simp_rw [norm_sq_imageSpace_eq_sum, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  trans ∑ i : Fin m, ∑ k : Fin N, ∑ j : Fin n, (U k (i, j) - W k (i, j)) ^ 2
  · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private lemma norm_projSimplex_sub_sq_add_le {N : ℕ} (hN : 0 < N)
    (w y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ Optimization.stdSimplex (Fin N)) :
    ‖Optimization.projSimplex w - w‖ ^ 2 + ‖y - Optimization.projSimplex w‖ ^ 2 ≤
      ‖y - w‖ ^ 2 := by
  have hne : (BoxProjection.boxSimplexSet (fun _ : Fin N ↦ (0 : ℝ)) (fun _ ↦ 1) 1).Nonempty := by
    have hFin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    exact Optimization.stdSimplex_eq_boxSimplexSet (d := Fin N) ▸
      Optimization.stdSimplex_nonempty (d := Fin N)
  exact BoxProjection.norm_boxSimplexProj_sub_sq_add_le hne w
    (Optimization.stdSimplex_eq_boxSimplexSet (d := Fin N) ▸ hy)

/-- Squared Frobenius/Euclidean distance minimality of `fuzzySimplexProj W` on
`fuzzySimplex N m n` when `0 < N`. -/
theorem isMinOn_norm_sq_fuzzySimplexProj {N m n : ℕ} (hN : 0 < N)
    (W : Fin N → ImageSpace m n) {U : Fin N → ImageSpace m n}
    (hU : U ∈ fuzzySimplex N m n) :
    ∑ k : Fin N, ‖fuzzySimplexProj W k - W k‖ ^ 2 ≤ ∑ k : Fin N, ‖U k - W k‖ ^ 2 := by
  rw [sum_norm_sq_sub_eq_pixel_sum, sum_norm_sq_sub_eq_pixel_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have heq : WithLp.toLp 2 (fun k : Fin N ↦ fuzzySimplexProj W k (i, j)) =
      Optimization.projSimplex (WithLp.toLp 2 fun k' : Fin N ↦ W k' (i, j)) := by
    ext k; rfl
  rw [heq]
  have hgap := norm_projSimplex_sub_sq_add_le hN
    (WithLp.toLp 2 fun k' : Fin N ↦ W k' (i, j))
    (WithLp.toLp 2 fun k : Fin N ↦ U k (i, j)) (hU i j)
  linarith [sq_nonneg ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
    Optimization.projSimplex (WithLp.toLp 2 fun k' : Fin N ↦ W k' (i, j))‖]

/-- Uniqueness of the Euclidean projection onto `fuzzySimplex N m n` when `0 < N`. -/
theorem eq_fuzzySimplexProj_of_isMinOn {N m n : ℕ} (hN : 0 < N)
    (W : Fin N → ImageSpace m n) {U : Fin N → ImageSpace m n}
    (hU : U ∈ fuzzySimplex N m n)
    (hmin : ∀ V ∈ fuzzySimplex N m n,
      ∑ k : Fin N, ‖U k - W k‖ ^ 2 ≤ ∑ k : Fin N, ‖V k - W k‖ ^ 2) :
    U = fuzzySimplexProj W := by
  let P := fuzzySimplexProj W
  have hle_global : (∑ k : Fin N, ‖U k - W k‖ ^ 2) ≤ ∑ k : Fin N, ‖P k - W k‖ ^ 2 :=
    hmin P (fuzzySimplexProj_mem hN W)
  rw [sum_norm_sq_sub_eq_pixel_sum, sum_norm_sq_sub_eq_pixel_sum] at hle_global
  have hgap_pix : ∀ (i : Fin m) (j : Fin n),
      ‖WithLp.toLp 2 (fun k : Fin N ↦ P k (i, j)) -
          WithLp.toLp 2 (fun k : Fin N ↦ W k (i, j))‖ ^ 2 +
        ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
          WithLp.toLp 2 (fun k : Fin N ↦ P k (i, j))‖ ^ 2 ≤
        ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
          WithLp.toLp 2 (fun k : Fin N ↦ W k (i, j))‖ ^ 2 := by
    intro i j
    have heq : WithLp.toLp 2 (fun k : Fin N ↦ P k (i, j)) =
        Optimization.projSimplex (WithLp.toLp 2 fun k' : Fin N ↦ W k' (i, j)) := by
      ext k; rfl
    rw [heq]
    exact norm_projSimplex_sub_sq_add_le hN _ _ (hU i j)
  have hsum_err_le :
      (∑ i : Fin m, ∑ j : Fin n,
        ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
          WithLp.toLp 2 (fun k : Fin N ↦ P k (i, j))‖ ^ 2) ≤ 0 := by
    have hsum_gap :
        (∑ i : Fin m, ∑ j : Fin n,
          ‖WithLp.toLp 2 (fun k : Fin N ↦ P k (i, j)) -
            WithLp.toLp 2 (fun k : Fin N ↦ W k (i, j))‖ ^ 2) +
        (∑ i : Fin m, ∑ j : Fin n,
          ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
            WithLp.toLp 2 (fun k : Fin N ↦ P k (i, j))‖ ^ 2) ≤
        ∑ i : Fin m, ∑ j : Fin n,
          ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
            WithLp.toLp 2 (fun k : Fin N ↦ W k (i, j))‖ ^ 2 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hgap_pix i j
    linarith
  have hsum_err_zero :
      (∑ i : Fin m, ∑ j : Fin n,
        ‖WithLp.toLp 2 (fun k : Fin N ↦ U k (i, j)) -
          WithLp.toLp 2 (fun k : Fin N ↦ P k (i, j))‖ ^ 2) = 0 :=
    le_antisymm hsum_err_le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsum_err_zero
  ext k ⟨i, j⟩
  have hij_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
    (hsum_err_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have heq_vec : WithLp.toLp 2 (fun k' : Fin N ↦ U k' (i, j)) =
      WithLp.toLp 2 (fun k' : Fin N ↦ P k' (i, j)) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hij_zero))
  exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v k) heq_vec

end FuzzySimplexProjection

/-! ### 3. Finite Chen--Ye (2011) sorting-and-thresholding formula for `Optimization.projSimplex` -/

section ChenYeFormula

/-- The largest sorted index `0` always belongs to the active threshold set in the Chen--Ye
algorithm because `(y_{(0)} - 1) / 1 = y_{(0)} - 1 < y_{(0)}`. -/
theorem zero_mem_simplexProjActive {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) :
    let z := y ∘ Tuple.sortDesc y
    (⟨0, hN⟩ : Fin N) ∈ Finset.univ.filter
      (fun r : Fin N ↦ ((∑ j ∈ Finset.Iic r, z j) - 1) / ((r : ℕ) + 1) < z r) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hIic : Finset.Iic (⟨0, hN⟩ : Fin N) = {⟨0, hN⟩} := by
    ext j
    simp [Fin.ext_iff, Fin.le_def]
  rw [hIic, Finset.sum_singleton]
  simp only [CharP.cast_eq_zero, zero_add, div_one, sub_lt_self_iff]
  exact zero_lt_one

/-- Largest sorted index `k̂ : Fin N` at which the Chen--Ye candidate threshold
`(∑_{j ≤ r} y_{(j)} - 1) / (r + 1)` is strictly less than `y_{(r)}`. -/
noncomputable def simplexProjActiveIndex {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) : Fin N :=
  let z := y ∘ Tuple.sortDesc y
  (Finset.univ.filter
    (fun r : Fin N ↦ ((∑ j ∈ Finset.Iic r, z j) - 1) / ((r : ℕ) + 1) < z r)).max'
    ⟨⟨0, hN⟩, zero_mem_simplexProjActive hN y⟩

/-- Unfolding identity for `simplexProjActiveIndex`. -/
theorem simplexProjActiveIndex_def {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) :
    simplexProjActiveIndex hN y =
      let z := y ∘ Tuple.sortDesc y
      (Finset.univ.filter
        (fun r : Fin N ↦ ((∑ j ∈ Finset.Iic r, z j) - 1) / ((r : ℕ) + 1) < z r)).max'
        ⟨⟨0, hN⟩, zero_mem_simplexProjActive hN y⟩ :=
  rfl

/-- The Chen--Ye threshold `θ = (∑_{j ≤ k̂} y_{(j)} - 1) / (k̂ + 1)` for `y : Fin N → ℝ` (`0 < N`),
where `y_{(0)} ≥ ⋯ ≥ y_{(N-1)}` is `y` sorted in descending order and `k̂` is
`simplexProjActiveIndex hN y`. -/
noncomputable def simplexProjThreshold {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) : ℝ :=
  let z := y ∘ Tuple.sortDesc y
  let kHat := simplexProjActiveIndex hN y
  ((∑ j ∈ Finset.Iic kHat, z j) - 1) / ((kHat : ℕ) + 1)

/-- Unfolding identity for `simplexProjThreshold`. -/
theorem simplexProjThreshold_def {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) :
    simplexProjThreshold hN y =
      let z := y ∘ Tuple.sortDesc y
      let kHat := simplexProjActiveIndex hN y
      ((∑ j ∈ Finset.Iic kHat, z j) - 1) / ((kHat : ℕ) + 1) :=
  rfl

private lemma simplexProjThreshold_lt_of_le {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) (j : Fin N)
    (hj : j ≤ simplexProjActiveIndex hN y) :
    simplexProjThreshold hN y < (y ∘ Tuple.sortDesc y) j := by
  rw [simplexProjThreshold_def]
  let z := y ∘ Tuple.sortDesc y
  let active : Finset (Fin N) := Finset.univ.filter
    (fun r : Fin N ↦ ((∑ i ∈ Finset.Iic r, z i) - 1) / ((r : ℕ) + 1) < z r)
  have hact : active.Nonempty := ⟨⟨0, hN⟩, zero_mem_simplexProjActive hN y⟩
  have hmem := Finset.max'_mem active hact
  rw [Finset.mem_filter] at hmem
  exact lt_of_lt_of_le hmem.2 (Tuple.antitone_sortDesc y hj)

private lemma apply_le_simplexProjThreshold_of_lt {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) (j : Fin N)
    (hj : simplexProjActiveIndex hN y < j) :
    (y ∘ Tuple.sortDesc y) j ≤ simplexProjThreshold hN y := by
  rw [simplexProjThreshold_def]
  let z := y ∘ Tuple.sortDesc y
  let kHat := simplexProjActiveIndex hN y
  have hk_lt_N : (kHat : ℕ) + 1 < N := Nat.lt_of_le_of_lt hj j.isLt
  let j₀ : Fin N := ⟨(kHat : ℕ) + 1, hk_lt_N⟩
  have hk_lt_j₀ : kHat < j₀ := Nat.lt_succ_self (kHat : ℕ)
  have hj₀_not_mem : j₀ ∉ Finset.univ.filter
      (fun r : Fin N ↦ ((∑ i ∈ Finset.Iic r, z i) - 1) / ((r : ℕ) + 1) < z r) := by
    intro hmem
    exact not_lt_of_ge (Finset.le_max' _ j₀ hmem) hk_lt_j₀
  rw [Finset.mem_filter, not_and, not_lt] at hj₀_not_mem
  have hle_cand := hj₀_not_mem (Finset.mem_univ j₀)
  have hIic_eq : Finset.Iic j₀ = insert j₀ (Finset.Iic kHat) := by
    ext r
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, j₀]
    omega
  have hj₀_not_Iic : j₀ ∉ Finset.Iic kHat := by
    simp [Finset.mem_Iic, Fin.le_def, j₀]
  have hsum_j₀ : ∑ i ∈ Finset.Iic j₀, z i = z j₀ + ∑ i ∈ Finset.Iic kHat, z i := by
    rw [hIic_eq, Finset.sum_insert hj₀_not_Iic]
  rw [hsum_j₀] at hle_cand
  have hj₀_val : ((j₀ : ℕ) : ℝ) + 1 = ((kHat : ℕ) : ℝ) + 2 := by
    simp only [j₀]
    push_cast
    ring
  rw [hj₀_val] at hle_cand
  have hk2_pos : (0 : ℝ) < ((kHat : ℕ) : ℝ) + 2 := by positivity
  have hk1_pos : (0 : ℝ) < ((kHat : ℕ) : ℝ) + 1 := by positivity
  have hmul2 : z j₀ * (((kHat : ℕ) : ℝ) + 2) ≤
      z j₀ + (∑ i ∈ Finset.Iic kHat, z i) - 1 :=
    (le_div_iff₀ hk2_pos).mp hle_cand
  have hmul1 : z j₀ * (((kHat : ℕ) : ℝ) + 1) ≤ (∑ i ∈ Finset.Iic kHat, z i) - 1 := by
    linarith
  have hj₀_le_thresh : z j₀ ≤ ((∑ i ∈ Finset.Iic kHat, z i) - 1) / (((kHat : ℕ) : ℝ) + 1) :=
    (le_div_iff₀ hk1_pos).mpr hmul1
  exact le_trans (Tuple.antitone_sortDesc y hj) hj₀_le_thresh

/-- Exact Chen--Ye sorting-and-thresholding evaluation of `Optimization.projSimplex` on
`EuclideanSpace ℝ (Fin N)`: every coordinate equals `max (y k - simplexProjThreshold hN y) 0`. -/
theorem projSimplex_apply_eq_max_threshold {N : ℕ} (hN : 0 < N)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    Optimization.projSimplex y k = max (y k - simplexProjThreshold hN (fun r ↦ y r)) 0 := by
  have hFin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let yFun : Fin N → ℝ := fun r ↦ y r
  let θ := simplexProjThreshold hN yFun
  let p : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun r ↦ max 0 (y r - θ))
  have hsum : ∑ r : Fin N, p r = 1 := by
    let σ := Tuple.sortDesc yFun
    let z := yFun ∘ σ
    let kHat := simplexProjActiveIndex hN yFun
    have hperm : (∑ r : Fin N, p r) = ∑ j : Fin N, max (z j - θ) 0 := by
      have hp_eq : ∀ r : Fin N, p r = max (yFun r - θ) 0 := fun r ↦ max_comm 0 (y r - θ)
      simp_rw [hp_eq]
      exact (Fintype.sum_equiv σ (fun j ↦ max (z j - θ) 0)
        (fun r ↦ max (yFun r - θ) 0) (fun _ ↦ rfl)).symm
    rw [hperm, ← Finset.sum_add_sum_compl (Finset.Iic kHat)]
    have hpos_sum : (∑ j ∈ Finset.Iic kHat, max (z j - θ) 0) = 1 := by
      have hcongr : (∑ j ∈ Finset.Iic kHat, max (z j - θ) 0) =
          ∑ j ∈ Finset.Iic kHat, (z j - θ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Iic] at hj
        exact max_eq_left (sub_nonneg.mpr (simplexProjThreshold_lt_of_le hN yFun j hj).le)
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
      have hk1_ne : (((kHat : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hθ_mul : (((kHat : ℕ) : ℝ) + 1) * θ = (∑ j ∈ Finset.Iic kHat, z j) - 1 := by
        rw [show θ = simplexProjThreshold hN yFun from rfl, simplexProjThreshold_def]
        exact mul_div_cancel₀ _ hk1_ne
      push_cast
      linarith
    have hzero_sum : (∑ j ∈ (Finset.Iic kHat)ᶜ, max (z j - θ) 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_compl, Finset.mem_Iic, not_le] at hj
      exact max_eq_right (sub_nonpos.mpr (apply_le_simplexProjThreshold_of_lt hN yFun j hj))
    linarith
  have hp_proj : p = Optimization.projSimplex y :=
    Optimization.eq_projSimplex_of_eq_max (fun _ ↦ rfl) hsum
  have hk : Optimization.projSimplex y k = p k :=
    congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v k) hp_proj.symm
  exact hk.trans (max_comm 0 (y k - θ))

/-- Explicit Chen--Ye sorting-and-thresholding formula for `fuzzySimplexProj` at pixel `(i, j)`. -/
theorem fuzzySimplexProj_apply_eq_max_threshold {N m n : ℕ} (hN : 0 < N)
    (W : Fin N → ImageSpace m n) (k : Fin N) (i : Fin m) (j : Fin n) :
    fuzzySimplexProj W k (i, j) =
      max (W k (i, j) - simplexProjThreshold hN (fun k' ↦ W k' (i, j))) 0 := by
  rw [fuzzySimplexProj_apply]
  exact projSimplex_apply_eq_max_threshold hN (WithLp.toLp 2 fun k' ↦ W k' (i, j)) k

end ChenYeFormula

end Papers.arxiv_2406_00571
