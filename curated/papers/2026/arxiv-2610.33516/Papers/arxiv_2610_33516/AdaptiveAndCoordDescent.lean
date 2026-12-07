module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.Find
public import Papers.arxiv_2610_33516.Defs

import Papers.arxiv_2610_33516.DualityAndReduction
import Papers.arxiv_2610_33516.SSCAndTaylor

/-!
# Newton Coordinate Descent, Adaptive Weak-AICN, and Weak Gradient Edge

Formalization of three extensions and comparisons of the weak-AICN framework on real Hilbert and
Euclidean spaces, proved under standard Lean axioms:

1. **Newton Coordinate Descent**: the coordinate weak-learner family `{c • e_i}` on
   `EuclideanSpace ℝ (Fin d)`, closed-form directional improvement and weak-Newton coordinate
   step, optimality on the local quadratic model, and the deterministic condition-number lower
   bound `Θ ≥ 1 / √(d κ)` in both Rayleigh-quotient and Hermitian-eigenvalue forms.
2. **Adaptive Weak-AICN (`weak-AdaAICN`)**: the backtracking acceptance condition, finite
   termination of the doubling search under semi-strong self-concordance (`cSsc ≤ C`), the
   minimal doubling count via `Nat.find`, the uniform upper bound `C_k^{acc} ≤ 2 max(C_0, cSsc)`,
   and monotone loss decrease `L(F_{k+1}) ≤ L(F_k)` for learning rates `η ∈ (0, 1]`.
3. **Weak Gradient Edge**: the implied weak gradient `g_k^w = -(H_k + λ_k I) f_{k+1}^{wGRN}` and
   the weak-GRN weak gradient edge predicate `γ = inf_k γ_k` with its uniform residual bound.

## Main declarations

* `Papers.«arxiv-2610.33516».coordWeakLearners`,
  `Papers.«arxiv-2610.33516».isScalable_coordWeakLearners`,
  `Papers.«arxiv-2610.33516».maxDirectionalImprovement_coordWeakLearners`,
  `Papers.«arxiv-2610.33516».coordNewtonStep`, and
  `Papers.«arxiv-2610.33516».isMinOn_quadraticModel_coordNewtonStep`: coordinate weak-learner
  family, maximal directional improvement, and exact 1D Newton coordinate update.
* `Papers.«arxiv-2610.33516».weakCosineAngle_coordWeakLearners_ge_of_bounds`,
  `Papers.«arxiv-2610.33516».cosineAngle_coordWeakLearners_ge_of_bounds`,
  `Papers.«arxiv-2610.33516».weakCosineAngle_coordWeakLearners_ge_eigenvalues`, and
  `Papers.«arxiv-2610.33516».cosineAngle_coordWeakLearners_ge_eigenvalues`: Rayleigh and spectral
  condition-number lower bounds for Newton Coordinate Descent.
* `Papers.«arxiv-2610.33516».adaAICNAccepts`,
  `Papers.«arxiv-2610.33516».adaAICNAccepts_of_ssc_le`,
  `Papers.«arxiv-2610.33516».adaAICNBacktrackDoublings`,
  `Papers.«arxiv-2610.33516».adaAICNAcceptedC`, and
  `Papers.«arxiv-2610.33516».AdaptiveWeakAICNSeq`: adaptive weak-AICN backtracking search,
  uniform parameter bound, and monotone loss decrease.
* `Papers.«arxiv-2610.33516».impliedWeakGradient`,
  `Papers.«arxiv-2610.33516».HasWeakGradientEdge`,
  `Papers.«arxiv-2610.33516».HasWeakGradientEdge.norm_sub_sq_le`, and
  `Papers.«arxiv-2610.33516».hasWeakGradientEdge_coordStep_nontrivial`: weak-GRN implied weak
  gradient, weak gradient edge residual inequality, and non-trivial `0 < γ < 1` witness.

## Source correspondence

Read against `references.tex` (`arXiv:2610.33516v1`):

* Section 4.2 & Appendix D (`\label{sec:NewtonCoordinateDescent}`,
  `\label{alg:NewtonCoordinateDescent}`, `\label{prop:coordinate_descent_lower_bound}`):
  `coordWeakLearners`, `directionalImprovement_single`,
  `maxDirectionalImprovement_coordWeakLearners`, `coordNewtonStep`,
  `isMinOn_quadraticModel_coordNewtonStep`, `weakCosineAngle_coordWeakLearners_ge_of_bounds`,
  `weakCosineAngle_coordWeakLearners_ge_eigenvalues`.
* Appendix D.3 (`\label{app:AdaptiveWeakAICN}`): `adaAICNAccepts`, `adaAICNAccepts_of_ssc_le`,
  `adaAICNBacktrackDoublings`, `adaAICNAcceptedC`, `AdaptiveWeakAICNSeq`,
  `AdaptiveWeakAICNSeq.acceptedC_le_two_mul_max`, `AdaptiveWeakAICNSeq.loss_succ_le`.
* Appendix E.2 (`\label{app:ExperimentsGRNComparison}`,
  `\label{defWeakGradientEdgeInAICNAppendix}`): `impliedWeakGradient`, `HasWeakGradientEdge`,
  `HasWeakGradientEdge.norm_sub_sq_le`, `hasWeakGradientEdge_coordStep_nontrivial`.
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped Gradient

noncomputable section

namespace Papers.arxiv_2610_33516

section NewtonCoordinateDescent

/-- Coordinate weak-learner family `{c • e_i : c ∈ ℝ, i : Fin d}` in `EuclideanSpace ℝ (Fin d)`. -/
def coordWeakLearners (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ (c : ℝ) (i : Fin d), v = c • EuclideanSpace.single i 1}

/-- Unfolding lemma for `coordWeakLearners`. -/
theorem coordWeakLearners_def (d : ℕ) :
    coordWeakLearners d = {v | ∃ (c : ℝ) (i : Fin d), v = c • EuclideanSpace.single i 1} := rfl

/-- Membership characterization for `coordWeakLearners`. -/
theorem mem_coordWeakLearners_iff (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ coordWeakLearners d ↔ ∃ (c : ℝ) (i : Fin d), v = c • EuclideanSpace.single i 1 := Iff.rfl

/-- The coordinate weak-learner family is closed under scalar multiplication. -/
theorem isScalable_coordWeakLearners (d : ℕ) : IsScalable (coordWeakLearners d) := by
  rintro _ ⟨c, i, rfl⟩ t
  exact ⟨t * c, i, (mul_smul t c _).symm⟩

/-- Every standard coordinate basis vector belongs to `coordWeakLearners d`. -/
theorem single_mem_coordWeakLearners {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i 1 ∈ coordWeakLearners d :=
  ⟨1, i, (one_smul _ _).symm⟩

/-- Every negated standard coordinate basis vector belongs to `coordWeakLearners d`. -/
theorem neg_single_mem_coordWeakLearners {d : ℕ} (i : Fin d) :
    -(EuclideanSpace.single i 1) ∈ coordWeakLearners d :=
  (isScalable_coordWeakLearners d).neg_mem (single_mem_coordWeakLearners i)

/-- The coordinate weak-learner family is nonempty whenever `0 < d`. -/
theorem nonempty_coordWeakLearners {d : ℕ} (hd : 0 < d) : (coordWeakLearners d).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, single_mem_coordWeakLearners ⟨0, hd⟩⟩

/-- The zero vector belongs to `coordWeakLearners d` whenever `0 < d`. -/
theorem zero_mem_coordWeakLearners {d : ℕ} (hd : 0 < d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ coordWeakLearners d :=
  zero_mem_of_isScalable (isScalable_coordWeakLearners d) (nonempty_coordWeakLearners hd)

private theorem single_one_ne_zero {d : ℕ} (i : Fin d) :
    (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h
  simp at h1

private theorem inner_single_one_right {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪g, EuclideanSpace.single i 1⟫_ℝ = g.ofLp i := by
  rw [EuclideanSpace.inner_single_right]
  simp

private theorem norm_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i

/-- For a strictly positive operator `H`, every diagonal entry `⟪H e_i, e_i⟫` is positive. -/
theorem inner_H_single_pos {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (i : Fin d) :
    0 < ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ :=
  inner_H_pos hH (single_one_ne_zero i)

/-- The Hessian norm of the `i`-th standard basis vector equals `√⟪H e_i, e_i⟫`. -/
theorem hessianNorm_single_eq_sqrt {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hessianNorm H (EuclideanSpace.single i 1) =
      Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
  rw [hessianNorm_def, hessianInner_def, real_inner_comm]

/-- Directional improvement along the `i`-th standard basis vector `e_i`. -/
theorem directionalImprovement_single {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    directionalImprovement H g (EuclideanSpace.single i 1) =
      -(g.ofLp i) / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
  rw [directionalImprovement_def, inner_single_one_right, hessianNorm_single_eq_sqrt]

/-- Directional improvement along the negated `i`-th standard basis vector `-e_i`. -/
theorem directionalImprovement_neg_single {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    directionalImprovement H g (-(EuclideanSpace.single i 1)) =
      g.ofLp i / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
  rw [directionalImprovement_neg, directionalImprovement_single, neg_div, neg_neg]

/-- Absolute directional improvement along the `i`-th standard basis vector `e_i`. -/
theorem abs_directionalImprovement_single {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |directionalImprovement H g (EuclideanSpace.single i 1)| =
      |g.ofLp i| / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
  rw [directionalImprovement_single, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Maximal directional improvement over `coordWeakLearners d` equals the maximum of
`|g_i| / √(H_{ii})` over all coordinates `i : Fin d`. -/
theorem maxDirectionalImprovement_coordWeakLearners {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (g : EuclideanSpace ℝ (Fin d)) :
    maxDirectionalImprovement H (coordWeakLearners d) g =
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun i ↦ |g.ofLp i| /
          Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) := by
  let φ : Fin d → ℝ := fun i ↦
    |g.ofLp i| / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ
  change maxDirectionalImprovement H (coordWeakLearners d) g =
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ φ
  have hne0 : (coordWeakLearners d \ {0}).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, single_mem_coordWeakLearners ⟨0, hd⟩,
      single_one_ne_zero ⟨0, hd⟩⟩
  refine le_antisymm ?_ ?_
  · rw [maxDirectionalImprovement_def]
    refine csSup_le (hne0.image _) ?_
    rintro _ ⟨v, ⟨⟨c, i, rfl⟩, hv0⟩, rfl⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv0 (zero_smul ℝ _)
    have habs_le : |directionalImprovement H g (EuclideanSpace.single i 1)| ≤ φ i := by
      dsimp only [φ]
      exact (abs_directionalImprovement_single H g i).le
    have hsup : φ i ≤ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ φ :=
      Finset.le_sup' φ (Finset.mem_univ i)
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · rw [directionalImprovement_smul_neg H g hc_neg]
      exact (neg_le_abs _).trans (habs_le.trans hsup)
    · exact False.elim (hc0 rfl)
    · rw [directionalImprovement_smul_pos H g hc_pos]
      exact (le_abs_self _).trans (habs_le.trans hsup)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    dsimp only [φ]
    rw [← abs_directionalImprovement_single H g i]
    exact abs_directionalImprovement_le_maxDirectionalImprovement hH
      (isScalable_coordWeakLearners d) (single_mem_coordWeakLearners i) (single_one_ne_zero i)

/-- Equivalence between comparing `|g_i| / √(H_{ii})` and comparing `g_i^2 / H_{ii}` when `H` is
strictly positive. -/
theorem coord_ratio_le_iff_sq_div_le {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (g : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |g.ofLp i| / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ ≤
      |g.ofLp j| / Real.sqrt ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ ↔
    (g.ofLp i) ^ 2 / ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ ≤
      (g.ofLp j) ^ 2 / ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ := by
  have hi_pos := inner_H_single_pos hH i
  have hj_pos := inner_H_single_pos hH j
  have hri : 0 ≤ |g.ofLp i| /
      Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ :=
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hrj : 0 ≤ |g.ofLp j| /
      Real.sqrt ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ :=
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsq_i :
      (|g.ofLp i| / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) ^ 2 =
        (g.ofLp i) ^ 2 / ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
    rw [div_pow, sq_abs, Real.sq_sqrt hi_pos.le]
  have hsq_j :
      (|g.ofLp j| / Real.sqrt ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ) ^ 2 =
        (g.ofLp j) ^ 2 / ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ := by
    rw [div_pow, sq_abs, Real.sq_sqrt hj_pos.le]
  rw [← hsq_i, ← hsq_j]
  exact ⟨fun h ↦ pow_le_pow_left₀ hri h 2,
    fun h ↦ (sq_le_sq₀ hri hrj).mp h⟩

/-- Maximizing `|g_i| / √(H_{ii})` over `Fin d` is equivalent to maximizing `g_i^2 / H_{ii}`. -/
theorem isMaxOn_coord_abs_iff_isMaxOn_coord_sq {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (g : EuclideanSpace ℝ (Fin d)) (iStar : Fin d) :
    IsMaxOn (fun i : Fin d ↦
        |g.ofLp i| / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ)
      Set.univ iStar ↔
    IsMaxOn (fun i : Fin d ↦
        (g.ofLp i) ^ 2 / ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ)
      Set.univ iStar := by
  constructor <;> intro h i hi
  · exact (coord_ratio_le_iff_sq_div_le hH g i iStar).mp (h hi)
  · exact (coord_ratio_le_iff_sq_div_le hH g i iStar).mpr (h hi)

/-- Newton Coordinate Descent weak-Newton update `-(g_{i*} / H_{i*, i*}) • e_{i*}`. -/
def coordNewtonStep {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (iStar : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (-(g.ofLp iStar) / ⟪H (EuclideanSpace.single iStar 1), EuclideanSpace.single iStar 1⟫_ℝ) •
    EuclideanSpace.single iStar 1

/-- Unfolding lemma for `coordNewtonStep`. -/
theorem coordNewtonStep_def {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (iStar : Fin d) :
    coordNewtonStep H g iStar =
      (-(g.ofLp iStar) / ⟪H (EuclideanSpace.single iStar 1), EuclideanSpace.single iStar 1⟫_ℝ) •
        EuclideanSpace.single iStar 1 := rfl

/-- The Newton Coordinate Descent step belongs to `coordWeakLearners d`. -/
theorem coordNewtonStep_mem_coordWeakLearners {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (iStar : Fin d) :
    coordNewtonStep H g iStar ∈ coordWeakLearners d :=
  ⟨-(g.ofLp iStar) / ⟪H (EuclideanSpace.single iStar 1), EuclideanSpace.single iStar 1⟫_ℝ,
    iStar, rfl⟩

/-- When `iStar` maximizes `|g_i| / √(H_{ii})`, `coordNewtonStep H g iStar` minimizes the local
quadratic model over `coordWeakLearners d`. -/
theorem isMinOn_quadraticModel_coordNewtonStep {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (g : EuclideanSpace ℝ (Fin d)) {iStar : Fin d}
    (hmax : IsMaxOn (fun i : Fin d ↦
      |g.ofLp i| / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ)
      Set.univ iStar) :
    IsMinOn (quadraticModel H g) (coordWeakLearners d) (coordNewtonStep H g iStar) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single iStar 1
  let hii : ℝ := ⟪H e, e⟫_ℝ
  have hhii_pos : 0 < hii := inner_H_single_pos hH iStar
  have hsqrt_pos : 0 < Real.sqrt hii := Real.sqrt_pos.mpr hhii_pos
  have hsqrt_sq : Real.sqrt hii * Real.sqrt hii = hii := Real.mul_self_sqrt hhii_pos.le
  have hbound : ∀ ψ ∈ coordWeakLearners d \ {0},
      directionalImprovement H g ψ ≤
        |g.ofLp iStar| / Real.sqrt hii := by
    rintro ψ ⟨⟨c, j, rfl⟩, hψ0⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hψ0 (zero_smul ℝ _)
    have hle_j : directionalImprovement H g (c • EuclideanSpace.single j 1) ≤
        |g.ofLp j| / Real.sqrt ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ := by
      rw [← abs_directionalImprovement_single H g j]
      rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
      · rw [directionalImprovement_smul_neg H g hc_neg]
        exact neg_le_abs _
      · exact False.elim (hc0 rfl)
      · rw [directionalImprovement_smul_pos H g hc_pos]
        exact le_abs_self _
    exact hle_j.trans (hmax (Set.mem_univ j))
  rcases le_or_gt (g.ofLp iStar) 0 with hg_nonpos | hg_pos
  · have hφ_mem : e ∈ coordWeakLearners d := single_mem_coordWeakLearners iStar
    have hφ_ne : e ≠ 0 := single_one_ne_zero iStar
    have hdir_eq : directionalImprovement H g e = |g.ofLp iStar| / Real.sqrt hii := by
      rw [directionalImprovement_single, abs_of_nonpos hg_nonpos]
    have hdir_nonneg : 0 ≤ directionalImprovement H g e := by
      rw [hdir_eq]; exact div_nonneg (abs_nonneg _) hsqrt_pos.le
    have hmax_dir : IsMaxOn (directionalImprovement H g) (coordWeakLearners d \ {0}) e := by
      intro ψ hψ
      change directionalImprovement H g ψ ≤ directionalImprovement H g e
      rw [hdir_eq]
      exact hbound ψ hψ
    have hmin_ray := (isMaxOn_directionalImprovement_iff_isMinOn_quadraticModel hH
      (isScalable_coordWeakLearners d) g hφ_mem hφ_ne hdir_nonneg).mp hmax_dir
    have hstep_eq :
        (directionalImprovement H g e / hessianNorm H e) • e = coordNewtonStep H g iStar := by
      rw [directionalImprovement_single, hessianNorm_single_eq_sqrt, div_div, hsqrt_sq,
        coordNewtonStep_def]
    rwa [hstep_eq] at hmin_ray
  · have hφ_mem : -e ∈ coordWeakLearners d := neg_single_mem_coordWeakLearners iStar
    have hφ_ne : -e ≠ 0 := neg_ne_zero.mpr (single_one_ne_zero iStar)
    have hdir_eq : directionalImprovement H g (-e) = |g.ofLp iStar| / Real.sqrt hii := by
      rw [directionalImprovement_neg_single, abs_of_pos hg_pos]
    have hdir_nonneg : 0 ≤ directionalImprovement H g (-e) := by
      rw [hdir_eq]; exact div_nonneg (abs_nonneg _) hsqrt_pos.le
    have hmax_dir : IsMaxOn (directionalImprovement H g) (coordWeakLearners d \ {0}) (-e) := by
      intro ψ hψ
      change directionalImprovement H g ψ ≤ directionalImprovement H g (-e)
      rw [hdir_eq]
      exact hbound ψ hψ
    have hmin_ray := (isMaxOn_directionalImprovement_iff_isMinOn_quadraticModel hH
      (isScalable_coordWeakLearners d) g hφ_mem hφ_ne hdir_nonneg).mp hmax_dir
    have hstep_eq :
        (directionalImprovement H g (-e) / hessianNorm H (-e)) • (-e) =
          coordNewtonStep H g iStar := by
      rw [directionalImprovement_neg_single, hessianNorm_neg, hessianNorm_single_eq_sqrt,
        div_div, hsqrt_sq, smul_neg, ← neg_smul, ← neg_div, coordNewtonStep_def]
    rwa [hstep_eq] at hmin_ray

/-- When `iStar` maximizes `g_i^2 / H_{ii}`, `coordNewtonStep H g iStar` minimizes the local
quadratic model over `coordWeakLearners d`. -/
theorem isMinOn_quadraticModel_coordNewtonStep_of_sq_max {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (g : EuclideanSpace ℝ (Fin d)) {iStar : Fin d}
    (hmax : IsMaxOn (fun i : Fin d ↦
      (g.ofLp i) ^ 2 / ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ)
      Set.univ iStar) :
    IsMinOn (quadraticModel H g) (coordWeakLearners d) (coordNewtonStep H g iStar) :=
  isMinOn_quadraticModel_coordNewtonStep hH g
    ((isMaxOn_coord_abs_iff_isMaxOn_coord_sq hH g iStar).mpr hmax)

/-- Existence of an optimal coordinate index `iStar : Fin d` for Newton Coordinate Descent
whenever `0 < d`. -/
theorem exists_coordNewtonStep_isMinOn_quadraticModel {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (g : EuclideanSpace ℝ (Fin d)) :
    ∃ iStar : Fin d, IsMinOn (quadraticModel H g) (coordWeakLearners d)
      (coordNewtonStep H g iStar) := by
  let φ : Fin d → ℝ := fun i ↦
    |g.ofLp i| / Real.sqrt ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ
  obtain ⟨iStar, _, hiStar⟩ :=
    Finset.exists_max_image Finset.univ φ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact ⟨iStar, isMinOn_quadraticModel_coordNewtonStep hH g fun j _ ↦ hiStar j (Finset.mem_univ j)⟩

private theorem isSelfAdjoint_smul_one_euclidean {d : ℕ} (μ : ℝ) :
    IsSelfAdjoint (μ • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  simp only [ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self,
    real_inner_smul_left, real_inner_smul_right]

private theorem ringInverse_smul_one_euclidean {d : ℕ} {μ : ℝ} (hμ : μ ≠ 0) :
    Ring.inverse (μ • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) =
      μ⁻¹ • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
  refine Ring.inverse_unit
    ⟨μ • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      μ⁻¹ • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)), ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ, one_smul, mul_one]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ, one_smul, mul_one]

/-- Dual-norm vs maximal-directional-improvement comparison for Newton Coordinate Descent under
Rayleigh-quotient bounds `μ ‖v‖^2 ≤ ⟪H v, v⟫ ≤ L ‖v‖^2` (valid for all `g`, including `g = 0`). -/
theorem hessianDualNorm_le_sqrt_mul_maxDirectionalImprovement_coordWeakLearners {d : ℕ}
    (hd : 0 < d) {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hlow : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (hupp : ∀ v, ⟪H v, v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (g : EuclideanSpace ℝ (Fin d)) :
    hessianDualNorm H g ≤
      Real.sqrt ((d : ℝ) * (L / μ)) * maxDirectionalImprovement H (coordWeakLearners d) g := by
  let δ : ℝ := maxDirectionalImprovement H (coordWeakLearners d) g
  have hδ_nonneg : 0 ≤ δ :=
    maxDirectionalImprovement_nonneg hH (isScalable_coordWeakLearners d) g
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hcoord_sq : ∀ i : Fin d, (g.ofLp i) ^ 2 ≤ δ ^ 2 * L := by
    intro i
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hei_pos : 0 < ⟪H ei, ei⟫_ℝ := inner_H_single_pos hH i
    have hei_le : ⟪H ei, ei⟫_ℝ ≤ L := by
      have h1 := hupp ei
      have hnorm : ‖ei‖ = 1 := norm_single_one i
      rw [hnorm, one_pow, mul_one] at h1
      exact h1
    have hsqrt_le : Real.sqrt ⟪H ei, ei⟫_ℝ ≤ Real.sqrt L := Real.sqrt_le_sqrt hei_le
    have hsqrt_ei_pos : 0 < Real.sqrt ⟪H ei, ei⟫_ℝ := Real.sqrt_pos.mpr hei_pos
    have hdiv_le : |g.ofLp i| / Real.sqrt L ≤ δ := by
      have h1 : |g.ofLp i| / Real.sqrt L ≤ |g.ofLp i| / Real.sqrt ⟪H ei, ei⟫_ℝ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hsqrt_ei_pos hsqrt_le
      have h2 : |g.ofLp i| / Real.sqrt ⟪H ei, ei⟫_ℝ ≤ δ := by
        dsimp only [δ]
        rw [maxDirectionalImprovement_coordWeakLearners hd hH g]
        exact Finset.le_sup' (fun j ↦ |g.ofLp j| /
          Real.sqrt ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ)
          (Finset.mem_univ i)
      exact h1.trans h2
    have habs_le : |g.ofLp i| ≤ δ * Real.sqrt L := (div_le_iff₀ hsqrtL_pos).mp hdiv_le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hL.le] at hsq
    exact hsq
  have hg_norm_sq : ‖g‖ ^ 2 ≤ (d : ℝ) * (δ ^ 2 * L) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin d, (g.ofLp i) ^ 2 ≤ ∑ _i : Fin d, (δ ^ 2 * L) :=
        Finset.sum_le_sum fun i _ ↦ hcoord_sq i
      _ = (d : ℝ) * (δ ^ 2 * L) := by simp
  let Mμ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := μ • 1
  have hMμ_pos : IsStrictlyPositive Mμ := by
    refine isStrictlyPositive_of_coercive (isSelfAdjoint_smul_one_euclidean μ) hμ fun v ↦ ?_
    simp only [Mμ, smul_apply, one_apply_eq_self, real_inner_smul_left,
      real_inner_self_eq_norm_sq, le_refl]
  have hMμ_le : ∀ v, ⟪Mμ v, v⟫_ℝ ≤ ⟪H v, v⟫_ℝ := by
    intro v
    simp only [Mμ, smul_apply, one_apply_eq_self, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact hlow v
  have hdual_sq : hessianDualNorm H g ^ 2 ≤ ((d : ℝ) * (L / μ)) * δ ^ 2 := by
    rw [hessianDualNorm_sq hH g, hessianInner_def, real_inner_comm]
    have hinv := loewner_inv_quadratic_le hMμ_pos hH hMμ_le g
    have hinv_Mμ :
        ⟪Ring.inverse Mμ g, g⟫_ℝ = μ⁻¹ * ‖g‖ ^ 2 := by
      dsimp only [Mμ]
      rw [ringInverse_smul_one_euclidean hμ.ne', smul_apply, one_apply_eq_self,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hinv_Mμ] at hinv
    calc
      ⟪Ring.inverse H g, g⟫_ℝ ≤ μ⁻¹ * ‖g‖ ^ 2 := hinv
      _ ≤ μ⁻¹ * ((d : ℝ) * (δ ^ 2 * L)) :=
        mul_le_mul_of_nonneg_left hg_norm_sq (inv_nonneg.mpr hμ.le)
      _ = ((d : ℝ) * (L / μ)) * δ ^ 2 := by
        rw [div_eq_mul_inv]
        ring
  have hcond_nonneg : 0 ≤ (d : ℝ) * (L / μ) :=
    mul_nonneg (Nat.cast_nonneg d) (div_nonneg hL.le hμ.le)
  have hrhs_nonneg : 0 ≤ Real.sqrt ((d : ℝ) * (L / μ)) * δ :=
    mul_nonneg (Real.sqrt_nonneg _) hδ_nonneg
  rw [← Real.sqrt_sq (hessianDualNorm_nonneg H g), ← Real.sqrt_sq hrhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt hcond_nonneg]
  exact hdual_sq

/-- Rayleigh condition-number lower bound
`1 / √(d (L / μ)) ≤ weakCosineAngle H (coordWeakLearners d) g` for Newton Coordinate Descent at
any nonzero gradient `g`. -/
theorem weakCosineAngle_coordWeakLearners_ge_of_bounds {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hlow : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (hupp : ∀ v, ⟪H v, v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    1 / Real.sqrt ((d : ℝ) * (L / μ)) ≤ weakCosineAngle H (coordWeakLearners d) g := by
  have hdual_pos : 0 < hessianDualNorm H g := hessianDualNorm_pos hH hg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) * (L / μ)) :=
    Real.sqrt_pos.mpr (mul_pos hd_pos (div_pos hL hμ))
  have hle := hessianDualNorm_le_sqrt_mul_maxDirectionalImprovement_coordWeakLearners
    hd hH hμ hL hlow hupp g
  rw [weakCosineAngle_def]
  split_ifs with h0
  · exact False.elim (hdual_pos.ne' h0)
  · rw [div_le_div_iff₀ hsqrt_pos hdual_pos, one_mul, mul_comm]
    exact hle

/-- Rayleigh condition-number lower bound
`1 / √(d (L / μ)) ≤ cosineAngle H (exactNewtonStep H g) f_wN` for any quadratic-model minimizer
`f_wN ∈ coordWeakLearners d` at a nonzero gradient `g`. -/
theorem cosineAngle_coordWeakLearners_ge_of_bounds {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hlow : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (hupp : ∀ v, ⟪H v, v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0)
    {f_wN : EuclideanSpace ℝ (Fin d)} (hf_wN : f_wN ∈ coordWeakLearners d)
    (hmin : IsMinOn (quadraticModel H g) (coordWeakLearners d) f_wN) :
    1 / Real.sqrt ((d : ℝ) * (L / μ)) ≤ cosineAngle H (exactNewtonStep H g) f_wN := by
  rw [cosineAngle_eq_weakCosineAngle_of_isMinOn_quadraticModel hH
    (isScalable_coordWeakLearners d) g hf_wN hmin]
  exact weakCosineAngle_coordWeakLearners_ge_of_bounds hd hH hμ hL hlow hupp hg

/-- The matrix representation of a strictly positive operator on `EuclideanSpace ℝ (Fin d)` in
the standard basis is Hermitian. -/
theorem isHermitian_toMatrix_of_isStrictlyPositive {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis H.toLinearMap).IsHermitian := by
  rw [LinearMap.isHermitian_toMatrix_iff (EuclideanSpace.basisFun (Fin d) ℝ)]
  intro u v
  exact hH.isSelfAdjoint.isSymmetric u v

private theorem apply_eigenvectorBasis_eq {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (j : Fin d) :
    H ((isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvectorBasis j) =
      (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvalues j •
        (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvectorBasis j := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let A := LinearMap.toMatrix b.toBasis b.toBasis H.toLinearMap
  let hA : A.IsHermitian := isHermitian_toMatrix_of_isStrictlyPositive hH
  have htoLin : Matrix.toEuclideanLin A = H.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  have hH_apply : H (hA.eigenvectorBasis j) = Matrix.toEuclideanLin A (hA.eigenvectorBasis j) :=
    (DFunLike.congr_fun htoLin (hA.eigenvectorBasis j)).symm
  rw [hH_apply, Matrix.toLpLin_apply]
  have hmul :
      Matrix.mulVec A (hA.eigenvectorBasis j).ofLp =
        hA.eigenvalues j • (hA.eigenvectorBasis j).ofLp :=
    hA.mulVec_eigenvectorBasis j
  rw [hmul]
  rfl

/-- Every eigenvalue of the standard-basis matrix of a strictly positive operator is positive. -/
theorem eigenvalues_pos_of_isStrictlyPositive {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (i : Fin d) :
    0 < (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvalues i := by
  let hA := isHermitian_toMatrix_of_isStrictlyPositive hH
  let ei := hA.eigenvectorBasis i
  have hei_ne : ei ≠ 0 := hA.eigenvectorBasis.toBasis.ne_zero i
  have hpos : 0 < ⟪H ei, ei⟫_ℝ := inner_H_pos hH hei_ne
  have heig : ⟪H ei, ei⟫_ℝ = hA.eigenvalues i := by
    rw [apply_eigenvectorBasis_eq hH i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  rwa [heig] at hpos

/-- The smallest eigenvalue of the standard-basis matrix of a strictly positive operator is
positive when `0 < d`. -/
theorem inf'_eigenvalues_pos {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) :
    0 < (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvalues :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ eigenvalues_pos_of_isStrictlyPositive hH i

/-- The smallest eigenvalue is at most the largest eigenvalue when `0 < d`. -/
theorem inf'_eigenvalues_le_sup' {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) :
    (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvalues ≤
      (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvalues :=
  (Finset.inf'_le _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))).trans
    (Finset.le_sup' _ (Finset.mem_univ (⟨0, hd⟩ : Fin d)))

private theorem inner_H_eq_sum_eigenvalues {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪H v, v⟫_ℝ =
      ∑ j : Fin d, (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvalues j *
        ((isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvectorBasis.repr v j) ^ 2 := by
  let hA := isHermitian_toMatrix_of_isStrictlyPositive hH
  let eb := hA.eigenvectorBasis
  have hv : v = ∑ j : Fin d, eb.repr v j • eb j := (eb.sum_repr v).symm
  have hHv : H v = ∑ j : Fin d, (eb.repr v j * hA.eigenvalues j) • eb j := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, apply_eigenvectorBasis_eq hH j, smul_smul]
  have hinner_eb : ∀ j k : Fin d, ⟪eb j, eb k⟫_ℝ = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp eb.orthonormal
  have hdecomp :
      ⟪H v, v⟫_ℝ =
        ⟪∑ j : Fin d, (eb.repr v j * hA.eigenvalues j) • eb j,
          ∑ k : Fin d, eb.repr v k • eb k⟫_ℝ := by
    rw [hHv]
    nth_rw 2 [hv]
  rw [hdecomp, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  simp_rw [real_inner_smul_left]
  rw [← Finset.mul_sum]
  have hsum_k :
      (∑ k : Fin d, ⟪eb j, eb.repr v k • eb k⟫_ℝ) = eb.repr v j := by
    calc
      (∑ k : Fin d, ⟪eb j, eb.repr v k • eb k⟫_ℝ)
          = ∑ k : Fin d, eb.repr v k * (if j = k then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [real_inner_smul_right, hinner_eb j k]
      _ = ∑ k : Fin d, (if j = k then eb.repr v k else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
      _ = eb.repr v j := by simp
  rw [hsum_k]
  ring

private theorem norm_sq_eq_sum_repr_sq {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 =
      ∑ j : Fin d,
        ((isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvectorBasis.repr v j) ^ 2 := by
  let eb := (isHermitian_toMatrix_of_isStrictlyPositive hH).eigenvectorBasis
  rw [← real_inner_self_eq_norm_sq, ← eb.repr.inner_map_map v v, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, sq]

/-- Spectral condition-number lower bound
`1 / √(d (λmax / λmin)) ≤ weakCosineAngle H (coordWeakLearners d) g` for Newton Coordinate
Descent at any nonzero gradient `g`. -/
theorem weakCosineAngle_coordWeakLearners_ge_eigenvalues {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis H.toLinearMap
    let hA : A.IsHermitian := isHermitian_toMatrix_of_isStrictlyPositive hH
    let lmin := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues
    let lmax := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues
    1 / Real.sqrt ((d : ℝ) * (lmax / lmin)) ≤ weakCosineAngle H (coordWeakLearners d) g := by
  dsimp only
  let hA := isHermitian_toMatrix_of_isStrictlyPositive hH
  let lmin := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues
  let lmax := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues
  have hlmin_pos : 0 < lmin := inf'_eigenvalues_pos hd hH
  have hlmin_le_max : lmin ≤ lmax := inf'_eigenvalues_le_sup' hd hH
  have hlmax_pos : 0 < lmax := lt_of_lt_of_le hlmin_pos hlmin_le_max
  have hlow : ∀ v, lmin * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
    intro v
    rw [norm_sq_eq_sum_repr_sq hH v, inner_H_eq_sum_eigenvalues hH v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
  have hupp : ∀ v, ⟪H v, v⟫_ℝ ≤ lmax * ‖v‖ ^ 2 := by
    intro v
    rw [norm_sq_eq_sum_repr_sq hH v, inner_H_eq_sum_eigenvalues hH v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ j)) (sq_nonneg _)
  exact weakCosineAngle_coordWeakLearners_ge_of_bounds hd hH hlmin_pos hlmax_pos hlow hupp hg

/-- Spectral condition-number lower bound
`1 / √(d (λmax / λmin)) ≤ cosineAngle H (exactNewtonStep H g) f_wN` for any quadratic-model
minimizer `f_wN ∈ coordWeakLearners d` at a nonzero gradient `g`. -/
theorem cosineAngle_coordWeakLearners_ge_eigenvalues {d : ℕ} (hd : 0 < d)
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : IsStrictlyPositive H) {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0)
    {f_wN : EuclideanSpace ℝ (Fin d)} (hf_wN : f_wN ∈ coordWeakLearners d)
    (hmin : IsMinOn (quadraticModel H g) (coordWeakLearners d) f_wN) :
    let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis H.toLinearMap
    let hA : A.IsHermitian := isHermitian_toMatrix_of_isStrictlyPositive hH
    let lmin := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues
    let lmax := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues
    1 / Real.sqrt ((d : ℝ) * (lmax / lmin)) ≤ cosineAngle H (exactNewtonStep H g) f_wN := by
  dsimp only
  rw [cosineAngle_eq_weakCosineAngle_of_isMinOn_quadraticModel hH
    (isScalable_coordWeakLearners d) g hf_wN hmin]
  exact weakCosineAngle_coordWeakLearners_ge_eigenvalues hd hH hg

end NewtonCoordinateDescent

section AdaptiveWeakAICN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Backtracking acceptance condition for `weak-AdaAICN`:
`L (F + α • f_wN) ≤ L F + (α * (α - 4) / 6) * δ ^ 2` where `α = weakAICNAlpha C δ`. -/
def adaAICNAccepts (L : E → ℝ) (F f_wN : E) (δ C : ℝ) : Prop :=
  let α := weakAICNAlpha C δ
  L (F + α • f_wN) ≤ L F + (α * (α - 4) / 6) * δ ^ 2

/-- Unfolding lemma for `adaAICNAccepts`. -/
theorem adaAICNAccepts_def (L : E → ℝ) (F f_wN : E) (δ C : ℝ) :
    adaAICNAccepts L F f_wN δ C ↔
      let α := weakAICNAlpha C δ
      L (F + α • f_wN) ≤ L F + (α * (α - 4) / 6) * δ ^ 2 := Iff.rfl

section Complete

variable [CompleteSpace E]

/-- Under semi-strong self-concordance with constant `cSsc`, any estimate `C ≥ cSsc` satisfies the
`weak-AdaAICN` backtracking acceptance condition. -/
theorem adaAICNAccepts_of_ssc_le {L : E → ℝ} {cSsc C : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) {F : E}
    {Fset : Set E} (hF : IsScalable Fset) {f_wN : E} (hf_wN : f_wN ∈ Fset)
    (hmin : IsMinOn (quadraticModel (TauCeti.hessianOperator L F) (∇ L F)) Fset f_wN)
    {δ : ℝ} (hδ : δ = Real.sqrt |⟪∇ L F, f_wN⟫_ℝ|) (hC : cSsc ≤ C) :
    adaAICNAccepts L F f_wN δ C := by
  rw [adaAICNAccepts_def]
  dsimp only
  let H_F := TauCeti.hessianOperator L F
  let g_F := ∇ L F
  have hH : IsStrictlyPositive H_F := hL.isStrictlyPositive_hessian F
  have hC_pos : 0 < C := lt_of_lt_of_le hL.pos hC
  have hδ_eq : δ = hessianNorm H_F f_wN := by
    rw [hδ, sqrt_abs_inner_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel
      hH hF g_F hf_wN hmin,
      hessianNorm_eq_maxDirectionalImprovement_of_isMinOn_quadraticModel hH hF g_F hf_wN hmin]
  let α := weakAICNAlpha C δ
  have htaylor := le_add_quadraticModel_add_cubic hL F (α • f_wN)
  have hcubic_le :
      cubicModel H_F g_F cSsc (α • f_wN) ≤ cubicModel H_F g_F C (α • f_wN) := by
    rw [cubicModel_def, cubicModel_def]
    have hcube_nonneg : 0 ≤ hessianNorm H_F (α • f_wN) ^ 3 :=
      pow_nonneg (hessianNorm_nonneg H_F _) 3
    have hcoeff : cSsc / 6 ≤ C / 6 := div_le_div_of_nonneg_right hC (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hcoeff hcube_nonneg]
  have hmodel_eq :
      cubicModel H_F g_F C (α • f_wN) = (α * (α - 4) / 6) * δ ^ 2 := by
    have hα_eq : α = weakAICNAlpha C (hessianNorm H_F f_wN) := by
      dsimp only [α]; rw [hδ_eq]
    have h := cubicModel_damped_weakNewton_eq hH hF g_F hC_pos.le hf_wN hmin
    rw [← hα_eq, ← hδ_eq] at h
    exact h
  calc
    L (F + α • f_wN) ≤ L F + cubicModel H_F g_F cSsc (α • f_wN) := htaylor
    _ ≤ L F + cubicModel H_F g_F C (α • f_wN) := by linarith
    _ = L F + (α * (α - 4) / 6) * δ ^ 2 := by rw [hmodel_eq]

/-- Existence of a finite doubling count `m ≥ 1` achieving `weak-AdaAICN` acceptance. -/
theorem exists_adaAICNBacktrackDoublings {L : E → ℝ} {cSsc C_in : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) {F : E}
    {Fset : Set E} (hF : IsScalable Fset) {f_wN : E} (hf_wN : f_wN ∈ Fset)
    (hmin : IsMinOn (quadraticModel (TauCeti.hessianOperator L F) (∇ L F)) Fset f_wN)
    {δ : ℝ} (hδ : δ = Real.sqrt |⟪∇ L F, f_wN⟫_ℝ|) (hCin : 0 < C_in) :
    ∃ m : ℕ, 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in) := by
  let m : ℕ := Nat.ceil (cSsc / C_in) + 1
  refine ⟨m, Nat.le_add_left 1 _, ?_⟩
  have hm_ge : cSsc ≤ (2 : ℝ) ^ m * C_in := by
    have h1 : cSsc / C_in ≤ (Nat.ceil (cSsc / C_in) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (cSsc / C_in) : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]
      exact_mod_cast Nat.le_succ _
    have h3 : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      exact_mod_cast hnat
    exact (div_le_iff₀ hCin).mp (h1.trans (h2.trans h3))
  exact adaAICNAccepts_of_ssc_le hL hF hf_wN hmin hδ hm_ge

end Complete

/-- Minimal doubling count `m ≥ 1` for `weak-AdaAICN` backtracking acceptance (defaulting to `1`
when no such `m` exists). -/
def adaAICNBacktrackDoublings (L : E → ℝ) (F f_wN : E) (δ C_in : ℝ) : ℕ :=
  @dite ℕ (∃ m : ℕ, 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in))
    (Classical.propDecidable _)
    (fun hex ↦ @Nat.find (fun m ↦ 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in))
      (Classical.decPred _) hex)
    (fun _ ↦ 1)

/-- Unfolding lemma for `adaAICNBacktrackDoublings`. -/
theorem adaAICNBacktrackDoublings_def (L : E → ℝ) (F f_wN : E) (δ C_in : ℝ) :
    adaAICNBacktrackDoublings L F f_wN δ C_in =
      @dite ℕ (∃ m : ℕ, 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in))
        (Classical.propDecidable _)
        (fun hex ↦ @Nat.find (fun m ↦ 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in))
          (Classical.decPred _) hex)
        (fun _ ↦ 1) := rfl

/-- Accepted cubic regularization parameter `C_k^{acc} = 2 ^ m * C_in` returned by the
`weak-AdaAICN` backtracking search. -/
def adaAICNAcceptedC (L : E → ℝ) (F f_wN : E) (δ C_in : ℝ) : ℝ :=
  (2 : ℝ) ^ adaAICNBacktrackDoublings L F f_wN δ C_in * C_in

/-- Unfolding lemma for `adaAICNAcceptedC`. -/
theorem adaAICNAcceptedC_def (L : E → ℝ) (F f_wN : E) (δ C_in : ℝ) :
    adaAICNAcceptedC L F f_wN δ C_in =
      (2 : ℝ) ^ adaAICNBacktrackDoublings L F f_wN δ C_in * C_in := rfl

private theorem adaAICNBacktrackDoublings_eq_find (L : E → ℝ) (F f_wN : E) (δ C_in : ℝ)
    (hex : ∃ m : ℕ, 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in)) :
    adaAICNBacktrackDoublings L F f_wN δ C_in =
      @Nat.find (fun m ↦ 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in))
        (Classical.decPred _) hex :=
  dite_eq_left hex

/-- The backtracking doubling count is always at least `1`. -/
theorem one_le_adaAICNBacktrackDoublings (L : E → ℝ) (F f_wN : E) (δ C_in : ℝ) :
    1 ≤ adaAICNBacktrackDoublings L F f_wN δ C_in := by
  by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in)
  · rw [adaAICNBacktrackDoublings_eq_find L F f_wN δ C_in hex]
    exact (@Nat.find_spec (fun m ↦ 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in))
      (Classical.decPred _) hex).1
  · rw [adaAICNBacktrackDoublings_def, dite_eq_right hex]

/-- Positivity of `adaAICNAcceptedC` whenever `0 < C_in`. -/
theorem adaAICNAcceptedC_pos (L : E → ℝ) (F f_wN : E) (δ : ℝ) {C_in : ℝ} (hCin : 0 < C_in) :
    0 < adaAICNAcceptedC L F f_wN δ C_in := by
  rw [adaAICNAcceptedC_def]
  exact mul_pos (pow_pos two_pos _) hCin

section CompleteBacktrack

variable [CompleteSpace E]

/-- The accepted parameter `adaAICNAcceptedC` satisfies the `weak-AdaAICN` acceptance condition. -/
theorem adaAICNAccepts_adaAICNAcceptedC {L : E → ℝ} {cSsc C_in : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) {F : E}
    {Fset : Set E} (hF : IsScalable Fset) {f_wN : E} (hf_wN : f_wN ∈ Fset)
    (hmin : IsMinOn (quadraticModel (TauCeti.hessianOperator L F) (∇ L F)) Fset f_wN)
    {δ : ℝ} (hδ : δ = Real.sqrt |⟪∇ L F, f_wN⟫_ℝ|) (hCin : 0 < C_in) :
    adaAICNAccepts L F f_wN δ (adaAICNAcceptedC L F f_wN δ C_in) := by
  have hex := exists_adaAICNBacktrackDoublings hL hF hf_wN hmin hδ hCin
  rw [adaAICNAcceptedC_def, adaAICNBacktrackDoublings_eq_find L F f_wN δ C_in hex]
  exact (@Nat.find_spec (fun m ↦ 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in))
    (Classical.decPred _) hex).2

/-- Single-step upper bound `adaAICNAcceptedC L F f_wN δ C_in ≤ 2 * max C_in cSsc`. -/
theorem adaAICNAcceptedC_le_two_mul_max {L : E → ℝ} {cSsc C_in : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) {F : E}
    {Fset : Set E} (hF : IsScalable Fset) {f_wN : E} (hf_wN : f_wN ∈ Fset)
    (hmin : IsMinOn (quadraticModel (TauCeti.hessianOperator L F) (∇ L F)) Fset f_wN)
    {δ : ℝ} (hδ : δ = Real.sqrt |⟪∇ L F, f_wN⟫_ℝ|) (hCin : 0 < C_in) :
    adaAICNAcceptedC L F f_wN δ C_in ≤ 2 * max C_in cSsc := by
  have hex := exists_adaAICNBacktrackDoublings hL hF hf_wN hmin hδ hCin
  rw [adaAICNAcceptedC_def, adaAICNBacktrackDoublings_eq_find L F f_wN δ C_in hex]
  let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m * C_in)
  let m : ℕ := @Nat.find P (Classical.decPred P) hex
  change (2 : ℝ) ^ m * C_in ≤ 2 * max C_in cSsc
  have hm1 : 1 ≤ m := (@Nat.find_spec P (Classical.decPred P) hex).1
  rcases eq_or_lt_of_le hm1 with hm_eq | hm_gt
  · rw [← hm_eq, pow_one]
    exact mul_le_mul_of_nonneg_left (le_max_left C_in cSsc) zero_le_two
  · let m' := m - 1
    have hm'_ge : 1 ≤ m' := by omega
    have hm'_lt : m' < m := by omega
    have hm_eq_succ : m = m' + 1 := by omega
    have hnot : ¬ (1 ≤ m' ∧ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m' * C_in)) :=
      @Nat.find_min P (Classical.decPred P) hex m' hm'_lt
    have hnot_acc : ¬ adaAICNAccepts L F f_wN δ ((2 : ℝ) ^ m' * C_in) :=
      fun hacc ↦ hnot ⟨hm'_ge, hacc⟩
    have hlt_ssc : (2 : ℝ) ^ m' * C_in < cSsc := by
      by_contra hge
      push Not at hge
      exact hnot_acc (adaAICNAccepts_of_ssc_le hL hF hf_wN hmin hδ hge)
    rw [hm_eq_succ, pow_succ', mul_assoc]
    have hle_ssc : 2 * ((2 : ℝ) ^ m' * C_in) ≤ 2 * cSsc :=
      mul_le_mul_of_nonneg_left hlt_ssc.le zero_le_two
    exact hle_ssc.trans (mul_le_mul_of_nonneg_left (le_max_right C_in cSsc) zero_le_two)

/-- Trajectory `(F_k, C_k)` of the adaptive weak-AICN algorithm (`weak-AdaAICN`) with learning rate
`η`, weak-learner family `Fset`, and loss `L`. -/
structure AdaptiveWeakAICNSeq (L : E → ℝ) (Fset : Set E) (η : ℝ) where
  /-- Iterates `F_k ∈ E`. -/
  F : ℕ → E
  /-- Regularity estimates `C_k > 0`. -/
  C : ℕ → ℝ
  /-- Weak-Newton directions `f_{k+1}^{wN} ∈ Fset` minimizing the local quadratic model. -/
  weakNewton : ℕ → E
  /-- Positivity of the initial regularity estimate `C_0 > 0`. -/
  C_zero_pos : 0 < C 0
  /-- Weak-learner membership `f_{k+1}^{wN} ∈ Fset`. -/
  weakNewton_mem : ∀ k : ℕ, weakNewton k ∈ Fset
  /-- Quadratic-model optimality of `f_{k+1}^{wN}` at iterate `F_k`. -/
  isMinOn_quadraticModel : ∀ k : ℕ,
    IsMinOn (quadraticModel (TauCeti.hessianOperator L (F k)) (∇ L (F k))) Fset (weakNewton k)
  /-- Iterate update `F_{k+1} = F_k + η • (weakAICNAlpha C_k^{acc} δ_k • f_{k+1}^{wN})`. -/
  F_succ : ∀ k : ℕ,
    let δ_k := Real.sqrt |⟪∇ L (F k), weakNewton k⟫_ℝ|
    let C_acc := adaAICNAcceptedC L (F k) (weakNewton k) δ_k (C k)
    F (k + 1) = F k + η • (weakAICNAlpha C_acc δ_k • weakNewton k)
  /-- Adaptive regularization update `C_{k+1} = C_k^{acc} / 4`. -/
  C_succ : ∀ k : ℕ,
    let δ_k := Real.sqrt |⟪∇ L (F k), weakNewton k⟫_ℝ|
    C (k + 1) = adaAICNAcceptedC L (F k) (weakNewton k) δ_k (C k) / 4

namespace AdaptiveWeakAICNSeq

/-- Stepwise directional-improvement estimate `δ_k = √|⟪∇ L (F_k), f_{k+1}^{wN}⟫|`. -/
def delta {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η) (k : ℕ) : ℝ :=
  Real.sqrt |⟪∇ L (seq.F k), seq.weakNewton k⟫_ℝ|

/-- Unfolding lemma for `AdaptiveWeakAICNSeq.delta`. -/
theorem delta_def {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) : seq.delta k = Real.sqrt |⟪∇ L (seq.F k), seq.weakNewton k⟫_ℝ| := rfl

/-- Stepwise accepted regularity parameter `C_k^{acc}`. -/
def acceptedC {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) : ℝ :=
  adaAICNAcceptedC L (seq.F k) (seq.weakNewton k) (seq.delta k) (seq.C k)

/-- Unfolding lemma for `AdaptiveWeakAICNSeq.acceptedC`. -/
theorem acceptedC_def {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) :
    seq.acceptedC k =
      adaAICNAcceptedC L (seq.F k) (seq.weakNewton k) (seq.delta k) (seq.C k) := rfl

/-- Stepwise damping factor `α_k = weakAICNAlpha (seq.acceptedC k) (seq.delta k)`. -/
def alpha {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η) (k : ℕ) : ℝ :=
  weakAICNAlpha (seq.acceptedC k) (seq.delta k)

/-- Unfolding lemma for `AdaptiveWeakAICNSeq.alpha`. -/
theorem alpha_def {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) : seq.alpha k = weakAICNAlpha (seq.acceptedC k) (seq.delta k) := rfl

/-- Recurrence `seq.F (k + 1) = seq.F k + η • (seq.alpha k • seq.weakNewton k)`. -/
theorem F_succ_eq {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) :
    seq.F (k + 1) = seq.F k + η • (seq.alpha k • seq.weakNewton k) :=
  seq.F_succ k

/-- Recurrence `seq.C (k + 1) = seq.acceptedC k / 4`. -/
theorem C_succ_eq {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) :
    seq.C (k + 1) = seq.acceptedC k / 4 :=
  seq.C_succ k

/-- Nonnegativity of `seq.delta k`. -/
theorem delta_nonneg {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) : 0 ≤ seq.delta k :=
  Real.sqrt_nonneg _

/-- Positivity of `seq.C k` for every `k : ℕ`. -/
theorem C_pos {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η) :
    ∀ k : ℕ, 0 < seq.C k
  | 0 => seq.C_zero_pos
  | k + 1 => by
      rw [seq.C_succ_eq k]
      exact div_pos (adaAICNAcceptedC_pos L _ _ _ (seq.C_pos k)) (by norm_num)

/-- Positivity of `seq.acceptedC k` for every `k : ℕ`. -/
theorem acceptedC_pos {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) : 0 < seq.acceptedC k :=
  adaAICNAcceptedC_pos L _ _ _ (seq.C_pos k)

/-- Positivity of `seq.alpha k` for every `k : ℕ`. -/
theorem alpha_pos {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) : 0 < seq.alpha k :=
  weakAICNAlpha_pos (seq.acceptedC_pos k).le (seq.delta_nonneg k)

/-- Upper bound `seq.alpha k ≤ 1` for every `k : ℕ`. -/
theorem alpha_le_one {L : E → ℝ} {Fset : Set E} {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η)
    (k : ℕ) : seq.alpha k ≤ 1 :=
  weakAICNAlpha_le_one (seq.acceptedC_pos k).le (seq.delta_nonneg k)

/-- Stepwise acceptance at `seq.acceptedC k` under semi-strong self-concordance. -/
theorem accepts {L : E → ℝ} {cSsc : ℝ} (hL : IsSemiStronglySelfConcordant L cSsc)
    {Fset : Set E} (hF : IsScalable Fset) {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η) (k : ℕ) :
    adaAICNAccepts L (seq.F k) (seq.weakNewton k) (seq.delta k) (seq.acceptedC k) :=
  adaAICNAccepts_adaAICNAcceptedC hL hF
    (seq.weakNewton_mem k) (seq.isMinOn_quadraticModel k) rfl (seq.C_pos k)

/-- Sharp uniform invariant `seq.C k ≤ max (seq.C 0) cSsc` for all `k : ℕ`. -/
theorem C_le_max {L : E → ℝ} {cSsc : ℝ} (hL : IsSemiStronglySelfConcordant L cSsc)
    {Fset : Set E} (hF : IsScalable Fset) {η : ℝ} (seq : AdaptiveWeakAICNSeq L Fset η) :
    ∀ k : ℕ, seq.C k ≤ max (seq.C 0) cSsc
  | 0 => le_max_left (seq.C 0) cSsc
  | k + 1 => by
      have ih := seq.C_le_max hL hF k
      have hacc : seq.acceptedC k ≤ 2 * max (seq.C k) cSsc :=
        adaAICNAcceptedC_le_two_mul_max hL hF
          (seq.weakNewton_mem k) (seq.isMinOn_quadraticModel k) rfl (seq.C_pos k)
      have hmax_le : max (seq.C k) cSsc ≤ max (seq.C 0) cSsc :=
        max_le ih (le_max_right (seq.C 0) cSsc)
      have hacc_le : seq.acceptedC k ≤ 2 * max (seq.C 0) cSsc :=
        hacc.trans (mul_le_mul_of_nonneg_left hmax_le zero_le_two)
      have hM_nonneg : 0 ≤ max (seq.C 0) cSsc := (seq.C_zero_pos.le).trans (le_max_left _ _)
      rw [seq.C_succ_eq k]
      linarith

/-- Uniform upper bound `seq.acceptedC k ≤ 2 * max (seq.C 0) cSsc` for all `k : ℕ`. -/
theorem acceptedC_le_two_mul_max {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) {Fset : Set E} (hF : IsScalable Fset) {η : ℝ}
    (seq : AdaptiveWeakAICNSeq L Fset η) (k : ℕ) :
    seq.acceptedC k ≤ 2 * max (seq.C 0) cSsc := by
  have hacc : seq.acceptedC k ≤ 2 * max (seq.C k) cSsc :=
    adaAICNAcceptedC_le_two_mul_max hL hF
      (seq.weakNewton_mem k) (seq.isMinOn_quadraticModel k) rfl (seq.C_pos k)
  have hmax_le : max (seq.C k) cSsc ≤ max (seq.C 0) cSsc :=
    max_le (seq.C_le_max hL hF k) (le_max_right (seq.C 0) cSsc)
  exact hacc.trans (mul_le_mul_of_nonneg_left hmax_le zero_le_two)

/-- Uniform upper bound `seq.C k ≤ 2 * max (seq.C 0) cSsc` for all `k : ℕ`. -/
theorem C_le_two_mul_max {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) {Fset : Set E} (hF : IsScalable Fset) {η : ℝ}
    (seq : AdaptiveWeakAICNSeq L Fset η) (k : ℕ) :
    seq.C k ≤ 2 * max (seq.C 0) cSsc := by
  have hM_nonneg : 0 ≤ max (seq.C 0) cSsc := (seq.C_zero_pos.le).trans (le_max_left _ _)
  linarith [seq.C_le_max hL hF k]

/-- Per-step loss decrease inequality for `weak-AdaAICN` when `0 < η` and `η ≤ 1`. -/
theorem loss_sub_le {L : E → ℝ} {cSsc : ℝ} (hL : IsSemiStronglySelfConcordant L cSsc)
    {Fset : Set E} (hF : IsScalable Fset) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (seq : AdaptiveWeakAICNSeq L Fset η) (k : ℕ) :
    L (seq.F (k + 1)) - L (seq.F k) ≤
      η * (seq.alpha k * (seq.alpha k - 4) / 6) * seq.delta k ^ 2 := by
  have hacc := seq.accepts hL hF k
  rw [adaAICNAccepts_def] at hacc
  dsimp only at hacc
  rw [← seq.alpha_def k] at hacc
  have hconv_pt :
      seq.F (k + 1) =
        (1 - η) • seq.F k + η • (seq.F k + seq.alpha k • seq.weakNewton k) := by
    rw [seq.F_succ_eq k, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have hconv := hL.convexOn.2 (Set.mem_univ (seq.F k))
    (Set.mem_univ (seq.F k + seq.alpha k • seq.weakNewton k))
    (sub_nonneg.mpr hη1) hη0.le (sub_add_cancel 1 η)
  rw [← hconv_pt, smul_eq_mul, smul_eq_mul] at hconv
  have hmul :
      η * L (seq.F k + seq.alpha k • seq.weakNewton k) ≤
        η * (L (seq.F k) + (seq.alpha k * (seq.alpha k - 4) / 6) * seq.delta k ^ 2) :=
    mul_le_mul_of_nonneg_left hacc hη0.le
  linarith

/-- Monotone loss decrease `L (seq.F (k + 1)) ≤ L (seq.F k)` for `weak-AdaAICN` when `0 < η` and
`η ≤ 1`. -/
theorem loss_succ_le {L : E → ℝ} {cSsc : ℝ} (hL : IsSemiStronglySelfConcordant L cSsc)
    {Fset : Set E} (hF : IsScalable Fset) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (seq : AdaptiveWeakAICNSeq L Fset η) (k : ℕ) :
    L (seq.F (k + 1)) ≤ L (seq.F k) := by
  have hsub := seq.loss_sub_le hL hF hη0 hη1 k
  have hα_pos : 0 < seq.alpha k := seq.alpha_pos k
  have hα_le : seq.alpha k ≤ 1 := seq.alpha_le_one k
  have hpref_nonpos : seq.alpha k * (seq.alpha k - 4) / 6 ≤ 0 := by nlinarith
  have hδ_sq : 0 ≤ seq.delta k ^ 2 := sq_nonneg _
  have hrhs_nonpos : η * (seq.alpha k * (seq.alpha k - 4) / 6) * seq.delta k ^ 2 ≤ 0 := by
    have h1 : seq.alpha k * (seq.alpha k - 4) / 6 * seq.delta k ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hpref_nonpos hδ_sq
    calc
      η * (seq.alpha k * (seq.alpha k - 4) / 6) * seq.delta k ^ 2
          = η * (seq.alpha k * (seq.alpha k - 4) / 6 * seq.delta k ^ 2) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη0.le h1
  linarith

/-- Global antitonicity of the loss values `k ↦ L (seq.F k)` along a `weak-AdaAICN` trajectory. -/
theorem antitone_loss {L : E → ℝ} {cSsc : ℝ} (hL : IsSemiStronglySelfConcordant L cSsc)
    {Fset : Set E} (hF : IsScalable Fset) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (seq : AdaptiveWeakAICNSeq L Fset η) :
    Antitone (fun k ↦ L (seq.F k)) :=
  antitone_nat_of_succ_le (seq.loss_succ_le hL hF hη0 hη1)

/-- Existence of an `AdaptiveWeakAICNSeq` trajectory from any initial point `F₀` and initial
estimate `C₀ > 0` whenever `Fset` admits a quadratic-model minimizer at every point. -/
theorem exists_of_forall_exists_min (L : E → ℝ) (Fset : Set E) (η : ℝ) (F₀ : E) {C₀ : ℝ}
    (hC₀ : 0 < C₀)
    (hmin : ∀ x : E, ∃ f ∈ Fset,
      IsMinOn (quadraticModel (TauCeti.hessianOperator L x) (∇ L x)) Fset f) :
    ∃ seq : AdaptiveWeakAICNSeq L Fset η, seq.F 0 = F₀ ∧ seq.C 0 = C₀ := by
  let chooseW : E → E := fun x ↦ Classical.choose (hmin x)
  let step : E × ℝ → E × ℝ := fun p ↦
    let f := chooseW p.1
    let δ := Real.sqrt |⟪∇ L p.1, f⟫_ℝ|
    let C_acc := adaAICNAcceptedC L p.1 f δ p.2
    (p.1 + η • (weakAICNAlpha C_acc δ • f), C_acc / 4)
  let traj : ℕ → E × ℝ := Nat.rec (F₀, C₀) (fun _ p ↦ step p)
  refine ⟨{
    F := fun k ↦ (traj k).1
    C := fun k ↦ (traj k).2
    weakNewton := fun k ↦ chooseW (traj k).1
    C_zero_pos := hC₀
    weakNewton_mem := fun k ↦ (Classical.choose_spec (hmin (traj k).1)).1
    isMinOn_quadraticModel := fun k ↦ (Classical.choose_spec (hmin (traj k).1)).2
    F_succ := fun _ ↦ rfl
    C_succ := fun _ ↦ rfl
  }, rfl, rfl⟩

/-- Existence of a `weak-AdaAICN` trajectory for Newton Coordinate Descent on
`EuclideanSpace ℝ (Fin d)` for any SSC loss `L`, dimension `d > 0`, and initial state `(F₀, C₀)`.
-/
theorem exists_coordWeakLearners {d : ℕ} (hd : 0 < d)
    {L : EuclideanSpace ℝ (Fin d) → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (η : ℝ)
    (F₀ : EuclideanSpace ℝ (Fin d)) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ seq : AdaptiveWeakAICNSeq L (coordWeakLearners d) η, seq.F 0 = F₀ ∧ seq.C 0 = C₀ := by
  refine exists_of_forall_exists_min L (coordWeakLearners d) η F₀ hC₀ fun x ↦ ?_
  obtain ⟨iStar, hiStar⟩ :=
    exists_coordNewtonStep_isMinOn_quadraticModel hd (hL.isStrictlyPositive_hessian x) (∇ L x)
  exact ⟨coordNewtonStep (TauCeti.hessianOperator L x) (∇ L x) iStar,
    coordNewtonStep_mem_coordWeakLearners _ _ iStar, hiStar⟩

end AdaptiveWeakAICNSeq

end CompleteBacktrack

end AdaptiveWeakAICN

section WeakGradientEdge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Implied weak gradient `g_k^w = -(H_k + λ_k I) f_{k+1}^{wGRN}` of a weak-GRN iterate. -/
def impliedWeakGradient (H : E →L[ℝ] E) (lam : ℝ) (f_wGRN : E) : E :=
  -((H + lam • (1 : E →L[ℝ] E)) f_wGRN)

/-- Unfolding lemma for `impliedWeakGradient`. -/
theorem impliedWeakGradient_def (H : E →L[ℝ] E) (lam : ℝ) (f_wGRN : E) :
    impliedWeakGradient H lam f_wGRN = -((H + lam • (1 : E →L[ℝ] E)) f_wGRN) := rfl

/-- Expanded evaluation of `impliedWeakGradient`. -/
theorem impliedWeakGradient_apply (H : E →L[ℝ] E) (lam : ℝ) (f_wGRN : E) :
    impliedWeakGradient H lam f_wGRN = -(H f_wGRN + lam • f_wGRN) := by
  simp [impliedWeakGradient_def]

/-- `impliedWeakGradient` vanishes when the step is `0`. -/
@[simp]
theorem impliedWeakGradient_zero_step (H : E →L[ℝ] E) (lam : ℝ) :
    impliedWeakGradient H lam 0 = 0 := by
  simp [impliedWeakGradient_def]

/-- Weak-GRN weak gradient edge condition: `γ = inf_k γ_k` with `0 < γ_k ≤ 1` and
`‖g_k^w - g_k‖^2 ≤ (1 - γ_k^2) ‖g_k‖^2` at every iteration `k`. -/
def HasWeakGradientEdge (H : ℕ → (E →L[ℝ] E)) (g f_wGRN : ℕ → E) (lam : ℕ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∃ γ_seq : ℕ → ℝ,
    (∀ k, 0 < γ_seq k ∧ γ_seq k ≤ 1) ∧
    γ = sInf (Set.range γ_seq) ∧
    ∀ k, ‖impliedWeakGradient (H k) (lam k) (f_wGRN k) - g k‖ ^ 2 ≤
      (1 - γ_seq k ^ 2) * ‖g k‖ ^ 2

/-- Unfolding lemma for `HasWeakGradientEdge`. -/
theorem hasWeakGradientEdge_def (H : ℕ → (E →L[ℝ] E)) (g f_wGRN : ℕ → E) (lam : ℕ → ℝ) (γ : ℝ) :
    HasWeakGradientEdge H g f_wGRN lam γ ↔
      0 < γ ∧ γ ≤ 1 ∧ ∃ γ_seq : ℕ → ℝ,
        (∀ k, 0 < γ_seq k ∧ γ_seq k ≤ 1) ∧
        γ = sInf (Set.range γ_seq) ∧
        ∀ k, ‖impliedWeakGradient (H k) (lam k) (f_wGRN k) - g k‖ ^ 2 ≤
          (1 - γ_seq k ^ 2) * ‖g k‖ ^ 2 := Iff.rfl

/-- Positivity of the weak gradient edge `γ > 0`. -/
theorem HasWeakGradientEdge.pos {H : ℕ → (E →L[ℝ] E)} {g f_wGRN : ℕ → E} {lam : ℕ → ℝ} {γ : ℝ}
    (h : HasWeakGradientEdge H g f_wGRN lam γ) : 0 < γ := h.1

/-- Upper bound `γ ≤ 1` on the weak gradient edge. -/
theorem HasWeakGradientEdge.le_one {H : ℕ → (E →L[ℝ] E)} {g f_wGRN : ℕ → E} {lam : ℕ → ℝ} {γ : ℝ}
    (h : HasWeakGradientEdge H g f_wGRN lam γ) : γ ≤ 1 := h.2.1

/-- Existence of the per-iteration sequence `γ_seq` witnessing `HasWeakGradientEdge`. -/
theorem HasWeakGradientEdge.exists_seq {H : ℕ → (E →L[ℝ] E)} {g f_wGRN : ℕ → E} {lam : ℕ → ℝ}
    {γ : ℝ} (h : HasWeakGradientEdge H g f_wGRN lam γ) :
    ∃ γ_seq : ℕ → ℝ,
      (∀ k, 0 < γ_seq k ∧ γ_seq k ≤ 1) ∧
      γ = sInf (Set.range γ_seq) ∧
      ∀ k, ‖impliedWeakGradient (H k) (lam k) (f_wGRN k) - g k‖ ^ 2 ≤
        (1 - γ_seq k ^ 2) * ‖g k‖ ^ 2 := h.2.2

/-- Uniform weak-gradient residual bound `‖g_k^w - g_k‖^2 ≤ (1 - γ^2) ‖g_k‖^2` for all `k`. -/
theorem HasWeakGradientEdge.norm_sub_sq_le {H : ℕ → (E →L[ℝ] E)} {g f_wGRN : ℕ → E} {lam : ℕ → ℝ}
    {γ : ℝ} (h : HasWeakGradientEdge H g f_wGRN lam γ) (k : ℕ) :
    ‖impliedWeakGradient (H k) (lam k) (f_wGRN k) - g k‖ ^ 2 ≤ (1 - γ ^ 2) * ‖g k‖ ^ 2 := by
  obtain ⟨hγ_pos, _, γ_seq, hγ_bounds, hγ_eq, h_ineq⟩ := h
  have hbdd : BddBelow (Set.range γ_seq) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (hγ_bounds j).1.le
  have hγ_le_seq : γ ≤ γ_seq k := by
    rw [hγ_eq]
    exact csInf_le hbdd ⟨k, rfl⟩
  have hsq_le : γ ^ 2 ≤ γ_seq k ^ 2 := pow_le_pow_left₀ hγ_pos.le hγ_le_seq 2
  have hfac_le : 1 - γ_seq k ^ 2 ≤ 1 - γ ^ 2 := by linarith
  have hmul_le : (1 - γ_seq k ^ 2) * ‖g k‖ ^ 2 ≤ (1 - γ ^ 2) * ‖g k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hfac_le (sq_nonneg _)
  exact (h_ineq k).trans hmul_le

/-- Exact regularized Newton steps (`g_k^w = g_k`) achieve the optimal weak gradient edge `γ = 1`.
-/
theorem hasWeakGradientEdge_one_of_implied_eq {H : ℕ → (E →L[ℝ] E)} {g f_wGRN : ℕ → E}
    {lam : ℕ → ℝ} (heq : ∀ k, impliedWeakGradient (H k) (lam k) (f_wGRN k) = g k) :
    HasWeakGradientEdge H g f_wGRN lam 1 := by
  refine ⟨zero_lt_one, le_rfl, fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, le_rfl⟩, ?_, fun k ↦ ?_⟩
  · have hrange : Set.range (fun _ : ℕ ↦ (1 : ℝ)) = {1} := by
      ext x
      simp
    rw [hrange, csInf_singleton]
  · rw [heq k, sub_self, norm_zero]
    ring_nf
    exact le_rfl

/-- Non-trivial weak gradient edge witness (`0 < γ < 1`, `γ = 1 / √2`) given by rank-1 coordinate
regularized Newton steps in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasWeakGradientEdge_coordStep_nontrivial :
    let H : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ ((k : ℝ) + 1) • 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let f_wGRN : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ EuclideanSpace.single 0 (-(1 / ((k : ℝ) + 2)))
    let lam : ℕ → ℝ := fun _ ↦ 1
    let γ : ℝ := 1 / Real.sqrt 2
    0 < γ ∧ γ < 1 ∧ HasWeakGradientEdge H g f_wGRN lam γ := by
  dsimp only
  have hsqrt_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hγ_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hγ_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt_gt
  refine ⟨hγ_pos, hγ_lt, hγ_pos, hγ_lt.le, fun _ ↦ 1 / Real.sqrt 2,
    fun _ ↦ ⟨hγ_pos, hγ_lt.le⟩, ?_, fun k ↦ ?_⟩
  · have hrange : Set.range (fun _ : ℕ ↦ 1 / Real.sqrt 2) = {1 / Real.sqrt 2} := by
      ext x; simp
    rw [hrange, csInf_singleton]
  · have himp :
        impliedWeakGradient
            (((k : ℝ) + 1) •
              (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
            1 (EuclideanSpace.single 0 (-(1 / ((k : ℝ) + 2)))) =
          EuclideanSpace.single 0 (1 : ℝ) := by
      rw [impliedWeakGradient_apply]
      ext i
      have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
      fin_cases i
      · simp
        field_simp [hk]; ring
      · simp
    rw [himp, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hdiff0 :
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - WithLp.toLp 2 ![1, 1]).ofLp 0 = 0 := by
      simp
    have hdiff1 :
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - WithLp.toLp 2 ![1, 1]).ofLp 1 = -1 := by
      simp
    have hg0 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 1 := rfl
    have hg1 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 1 := rfl
    have hsqrt_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hdiff0, hdiff1, hg0, hg1, hsqrt_sq]
    norm_num

end WeakGradientEdge

end Papers.arxiv_2610_33516
