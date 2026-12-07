module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costanza Conti, Sergio López-Ureña,
   Dionisio F. Yáñez, "Weighted least squares subdivision schemes for noisy data on triangular
   meshes", arXiv:2507.18976, https://arxiv.org/abs/2507.18976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18976.Approximation

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexample to Intermediate Multistep Bound `\eqref{eq:boundS}` in `arXiv:2507.18976`

This module formalizes, under standard Lean axioms, a counterexample on genuine paper carriers
satisfying all standing assumptions to the intermediate uniform multistep operator-norm bound
`\eqref{eq:boundS}` in Section 4.4 of Conti, López-Ureña, and Yáñez, *Weighted least squares
subdivision schemes for noisy data on triangular meshes* (`arXiv:2507.18976`).

## Main declarations

* `Papers.arxiv_2507_18976.counterexW`, `counterexW_continuous`, `counterexW_bounds`,
  `counterexW_pos_on_Ico`, `counterexW_le_one_on_Ico`: continuous piecewise-linear weight taking
  values in `[1 / 100, 1]` everywhere on `ℝ`.
* `Papers.arxiv_2507_18976.unitRightTriangulation_meshDiam_eq`,
  `unitRightTriangulation_meshDiam_lt`, `unitRightTriangulation_vertices_eq`,
  `unitRightTriangulation_converges_all_data`: exact diameter `√2 < 31 / 20` and uniform
  convergence of `(unitRightTriangulation, counterexW, 31 / 20)` (and positive rescalings) to a
  degree-$1$ polynomial for every initial datum attached to $V^0$.
* `Papers.arxiv_2507_18976.counterexF`, `counterexF_antisymm`, `counterexF_contDiff_and_bounded`:
  antisymmetric $C^2$ function on `ℝ²` with globally bounded values and first and second Fréchet
  derivatives.
* `Papers.arxiv_2507_18976.subdivIterFrom`, `subdivIterFrom_scale_invariant`,
  `mem_iterRefine_unitRight_iff`, `erratum_boundS_disproof`: multistep subdivision transitions
  from level `k₁`, exact dyadic vertex characterization on `unitRightTriangulation`, and disproof
  of uniform boundedness starting at `k₁ = 1` both at unit scale (`(13 / 10) ^ (m - 1)` growth)
  and at every scale `h ∈ (0, 1]`.

## Source correspondence

* Section 4.4 (`\label{prop:approximation}`, `\eqref{eq:boundS}`): `counterexW`, `counterexF`,
  `subdivIterFrom`, `unitRightTriangulation_converges_all_data`, `mem_iterRefine_unitRight_iff`,
  `erratum_boundS_disproof`.

## Formalization Notes

* In Section 4.4 (`\eqref{eq:boundS}`), convergence for every initial datum attached to $V^0$
  does not imply uniform boundedness of the multistep transition $\prod_{l=k_1}^k S_l$ on
  $V^{k_1}$ when $k_1 \ge 1$ (`erratum_boundS_disproof`). Proposition `\label{prop:approximation}`
  itself remains valid via level-$0$ stability and affine polynomial reproduction in
  `Papers.arxiv_2507_18976.Approximation`.
-/

public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Private planar geometry helpers -/

private lemma unitRightTriangulation_faces :
    unitRightTriangulation.faces = {({mkR2 0 0, mkR2 1 0, mkR2 0 1} : Finset R2)} := by
  rfl

private lemma mkR2_eq_iff (x₁ y₁ x₂ y₂ : ℝ) : mkR2 x₁ y₁ = mkR2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun p : R2 ↦ p 0) h,
    by simpa using congrArg (fun p : R2 ↦ p 1) h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma norm_sq_R2 (v : R2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma dist_sq_R2 (u v : R2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_R2_eq (u v : R2) : dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [← dist_sq_R2, Real.sqrt_sq dist_nonneg]

private lemma dist_R2_lt_iff (u v : R2) {r : ℝ} (hr : 0 ≤ r) :
    dist u v < r ↔ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 < r ^ 2 := by
  rw [← dist_sq_R2, ← sq_lt_sq₀ dist_nonneg hr]

/-! ### Continuous Weight, Unit Right Triangle Convergence, and Multistep Instability -/

/-- Continuous piecewise-linear weight equal to `1 / 100` on `(-∞, 13 / 20]`, ramping linearly to
`1` on `[13 / 20, 18 / 25]`, and equal to `1` on `[18 / 25, ∞)`. -/
noncomputable def counterexW (t : ℝ) : ℝ :=
  min 1 (max (1 / 100) (1 / 100 + (99 / 7) * (t - 13 / 20)))

/-- Definitional unfolding of `counterexW`. -/
theorem counterexW_def (t : ℝ) :
    counterexW t = min 1 (max (1 / 100) (1 / 100 + (99 / 7) * (t - 13 / 20))) := by
  rfl

/-- `counterexW` is continuous on all of `ℝ`. -/
theorem counterexW_continuous : Continuous counterexW := by
  have hlin : Continuous (fun t : ℝ ↦ (1 / 100 : ℝ) + (99 / 7) * (t - 13 / 20)) := by fun_prop
  rw [show counterexW = fun t ↦ min 1 (max (1 / 100) (1 / 100 + (99 / 7) * (t - 13 / 20))) from
    funext counterexW_def]
  exact continuous_const.min (continuous_const.max hlin)

/-- `counterexW` takes values in `[1 / 100, 1]` everywhere on `ℝ`. -/
theorem counterexW_bounds (t : ℝ) : 1 / 100 ≤ counterexW t ∧ counterexW t ≤ 1 := by
  rw [counterexW_def]; exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- `counterexW` is strictly positive on `[0, 1)`. -/
theorem counterexW_pos_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < counterexW t := by
  intro t _
  exact lt_of_lt_of_le (by norm_num) (counterexW_bounds t).1

/-- `counterexW` is bounded above by `1` on `[0, 1)`. -/
theorem counterexW_le_one_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, counterexW t ≤ 1 := by
  intro t _
  exact (counterexW_bounds t).2

private lemma counterexW_eq_left {t : ℝ} (ht : t ≤ 13 / 20) : counterexW t = 1 / 100 := by
  rw [counterexW_def, max_eq_left (by linarith), min_eq_right (by norm_num)]

private lemma counterexW_eq_right {t : ℝ} (ht : 18 / 25 ≤ t) : counterexW t = 1 := by
  rw [counterexW_def, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- The mesh diameter of `unitRightTriangulation` equals `√2`. -/
theorem unitRightTriangulation_meshDiam_eq : unitRightTriangulation.meshDiam = Real.sqrt 2 := by
  refine le_antisymm ?_ ?_
  · rw [FiniteTriangulation.meshDiam_le_iff]; intro t ht u hu v hv
    rw [unitRightTriangulation_faces, Finset.mem_singleton] at ht; subst ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp only [dist_self, dist_R2_eq] <;> norm_num
  · have hmem : ({mkR2 0 0, mkR2 1 0, mkR2 0 1} : Finset R2) ∈ unitRightTriangulation.faces := by
      rw [unitRightTriangulation_faces]; exact Finset.mem_singleton_self _
    have hd := unitRightTriangulation.dist_le_meshDiam_of_mem hmem (by simp : mkR2 1 0 ∈ _)
      (by simp : mkR2 0 1 ∈ _)
    rw [dist_R2_eq] at hd; norm_num at hd; exact hd

/-- `unitRightTriangulation.meshDiam < 31 / 20`, verifying the standing diameter condition. -/
theorem unitRightTriangulation_meshDiam_lt : unitRightTriangulation.meshDiam < (31 / 20 : ℝ) := by
  rw [unitRightTriangulation_meshDiam_eq, Real.sqrt_lt' (by norm_num)]; norm_num

/-- The initial vertex set of `unitRightTriangulation` is `{(0, 0), (1, 0), (0, 1)}`. -/
theorem unitRightTriangulation_vertices_eq :
    unitRightTriangulation.vertices = {mkR2 0 0, mkR2 1 0, mkR2 0 1} := by
  simp [FiniteTriangulation.vertices_def, unitRightTriangulation_faces]

private lemma subdivIter_congr_vertices (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    ∀ (k : ℕ) {z₁ z₂ : R2 → ℝ}, (∀ v ∈ T.vertices, z₁ v = z₂ v) →
      ∀ v ∈ (iterRefine T k).vertices, subdivIter T W L k z₁ v = subdivIter T W L k z₂ v
  | 0, _, _, hz, v, hv => hz v hv
  | k + 1, z₁, z₂, hz, v, _ => by
    rw [subdivIter_succ, subdivIter_succ, subdivStep_def, subdivStep_def]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [subdivIter_congr_vertices T W L k hz u ((mem_lBallStencil_iff _ L k v u).mp hu).1]

/-- The scheme `(unitRightTriangulation, counterexW, 31 / 20)` converges uniformly (in fact,
identically from `k = 0`) to a degree-$1$ polynomial for every initial datum attached to $V^0$,
and the same holds under positive rescaling `scaleTriangulation h hh unitRightTriangulation`. -/
theorem unitRightTriangulation_converges_all_data :
    (∀ z₀ : R2 → ℝ, ∃ p : Fin 3 → ℝ, Continuous (affinePolyEval p) ∧
      ∀ (k : ℕ) (v : R2), v ∈ (iterRefine unitRightTriangulation k).vertices →
        subdivIter unitRightTriangulation counterexW (31 / 20) k z₀ v = affinePolyEval p v) ∧
    (∀ (h : ℝ) (hh : 0 < h) (z₀ : R2 → ℝ), ∃ p : Fin 3 → ℝ, Continuous (affinePolyEval p) ∧
      ∀ (k : ℕ) (v : R2),
        v ∈ (iterRefine (scaleTriangulation h hh unitRightTriangulation) k).vertices →
        subdivIter (scaleTriangulation h hh unitRightTriangulation) counterexW
          (h * (31 / 20)) k z₀ v = affinePolyEval p v) := by
  have hcont_poly : ∀ p : Fin 3 → ℝ, Continuous (affinePolyEval p) := fun p ↦ by
    rw [show affinePolyEval p = fun v : R2 ↦ p 0 + p 1 * v 0 + p 2 * v 1 from
      funext (affinePolyEval_def p)]
    exact (continuous_const.add (continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).add (continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
  have hbase : ∀ z₀ : R2 → ℝ, ∃ p : Fin 3 → ℝ,
      (∀ v ∈ unitRightTriangulation.vertices, z₀ v = affinePolyEval p v) ∧
      Continuous (affinePolyEval p) ∧
      ∀ (k : ℕ) (v : R2), v ∈ (iterRefine unitRightTriangulation k).vertices →
        subdivIter unitRightTriangulation counterexW (31 / 20) k z₀ v = affinePolyEval p v := by
    intro z₀
    let p : Fin 3 → ℝ := ![z₀ (mkR2 0 0), z₀ (mkR2 1 0) - z₀ (mkR2 0 0),
      z₀ (mkR2 0 1) - z₀ (mkR2 0 0)]
    have hagree : ∀ v ∈ unitRightTriangulation.vertices, z₀ v = affinePolyEval p v := by
      intro v hv; rw [unitRightTriangulation_vertices_eq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [p, affinePolyEval_mkR2]
    refine ⟨p, hagree, hcont_poly p, fun k v hv ↦ ?_⟩
    rw [subdivIter_congr_vertices unitRightTriangulation counterexW (31 / 20) k hagree v hv]
    exact subdivIter_affine_reproduction unitRightTriangulation_meshDiam_lt
      counterexW_pos_on_Ico p k hv
  refine ⟨fun z₀ ↦ let ⟨p, _, hc, h⟩ := hbase z₀; ⟨p, hc, h⟩, fun h hh z₀ ↦ ?_⟩
  obtain ⟨p, _, _, hlim⟩ := hbase (fun u ↦ z₀ (h • u))
  let q : Fin 3 → ℝ := ![p 0, p 1 / h, p 2 / h]
  refine ⟨q, hcont_poly q, fun k v hv ↦ ?_⟩
  rw [iterRefine_scaleTriangulation, vertices_scaleTriangulation] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  rw [subdivIter_scale_invariant, hlim k u hu, affinePolyEval_def, affinePolyEval_def]
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hh.ne']

/-- Smooth, globally bounded test function with globally bounded derivatives up to order $2$,
antisymmetric across the diagonal `y = x`. -/
noncomputable def counterexF (v : R2) : ℝ :=
  (v 0 - v 1) * (6 - 7 * (v 0 + v 1)) / (1 + v 0 ^ 2 + v 1 ^ 2)

/-- Definitional unfolding of `counterexF`. -/
theorem counterexF_def (v : R2) :
    counterexF v = (v 0 - v 1) * (6 - 7 * (v 0 + v 1)) / (1 + v 0 ^ 2 + v 1 ^ 2) := by
  rfl

/-- Antisymmetry of `counterexF` under swapping the two coordinates. -/
theorem counterexF_antisymm (v : R2) : counterexF (mkR2 (v 1) (v 0)) = -counterexF v := by
  simp only [counterexF_def, mkR2_apply_zero, mkR2_apply_one]; ring

private noncomputable def coordCLM (i : Fin 2) : R2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma norm_coordCLM_le (i : Fin 2) : ‖coordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

private lemma norm_innerSL_le_one : ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm x y

private lemma norm_innerSL_pt_le (v : R2) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun y ↦ by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm v y

private lemma counterexF_abs_le (v : R2) : |counterexF v| ≤ 40 := by
  rw [counterexF_def, abs_div, abs_mul]
  have hqpos : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  rw [abs_of_pos hqpos, div_le_iff₀ hqpos]
  have h1 : |v 0 - v 1| ≤ |v 0| + |v 1| := abs_sub _ _
  have h2 : |6 - 7 * (v 0 + v 1)| ≤ 6 + 7 * (|v 0| + |v 1|) := by
    calc |6 - 7 * (v 0 + v 1)| ≤ |6| + |7 * (v 0 + v 1)| := abs_sub _ _
      _ = 6 + 7 * |v 0 + v 1| := by norm_num [abs_mul]
      _ ≤ 6 + 7 * (|v 0| + |v 1|) := by gcongr; exact abs_add_le _ _
  have hs : |v 0| + |v 1| ≤ 1 + (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (|v 0| - 1 / 2), sq_nonneg (|v 1| - 1 / 2), sq_abs (v 0), sq_abs (v 1)]
  have hs2 : (|v 0| + |v 1|) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
  calc |v 0 - v 1| * |6 - 7 * (v 0 + v 1)|
      ≤ (|v 0| + |v 1|) * (6 + 7 * (|v 0| + |v 1|)) := by gcongr
    _ = 6 * (|v 0| + |v 1|) + 7 * (|v 0| + |v 1|) ^ 2 := by ring
    _ ≤ 40 * (1 + v 0 ^ 2 + v 1 ^ 2) := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- `counterexF` is $C^2$ (in fact $C^\infty$) with globally bounded function values, first
Fréchet derivatives, and second Fréchet derivatives on all of `ℝ²`. -/
theorem counterexF_contDiff_and_bounded :
    ContDiff ℝ 2 counterexF ∧
      (∃ M₀ : ℝ, ∀ v : R2, |counterexF v| ≤ M₀) ∧
      (∃ M₁ : ℝ, ∀ v : R2, ‖fderiv ℝ counterexF v‖ ≤ M₁) ∧
      (∃ M₂ : ℝ, ∀ v : R2, ‖iteratedFDeriv ℝ 2 counterexF v‖ ≤ M₂) := by
  let c0 : R2 →L[ℝ] ℝ := coordCLM 0
  let c1 : R2 →L[ℝ] ℝ := coordCLM 1
  let L1 : R2 → ℝ := fun v ↦ (c0 - c1) v
  let L2 : R2 → ℝ := fun v ↦ 6 - 7 * (c0 + c1) v
  let N : R2 → ℝ := fun v ↦ L1 v * L2 v
  let Q : R2 → ℝ := fun v ↦ 1 + ‖v‖ ^ 2
  let invQ : R2 → ℝ := fun v ↦ (Q v)⁻¹
  have hF_eq : counterexF = fun v ↦ N v * invQ v := by
    ext v; rw [counterexF_def, div_eq_mul_inv]; dsimp [N, L1, L2, invQ, Q]
    rw [show (c0 - c1) v = v 0 - v 1 from rfl, show (c0 + c1) v = v 0 + v 1 from rfl, norm_sq_R2]
    ring
  have hQ_ge : ∀ v : R2, 1 ≤ Q v := fun v ↦ by dsimp [Q]; linarith [sq_nonneg ‖v‖]
  have hQ_pos : ∀ v : R2, 0 < Q v := fun v ↦ lt_of_lt_of_le one_pos (hQ_ge v)
  have hL1_cd : ContDiff ℝ ⊤ L1 := (c0 - c1).contDiff
  have hL2_cd : ContDiff ℝ ⊤ L2 := contDiff_const.sub (contDiff_const.mul (c0 + c1).contDiff)
  have hN_cd : ContDiff ℝ ⊤ N := hL1_cd.mul hL2_cd
  have hinvQ_cd : ContDiff ℝ ⊤ invQ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun v ↦ (hQ_pos v).ne'
  have hc_sub : ‖c0 - c1‖ ≤ 2 :=
    (norm_sub_le c0 c1).trans (by linarith [norm_coordCLM_le 0, norm_coordCLM_le 1])
  have hc_add : ‖c0 + c1‖ ≤ 2 :=
    (norm_add_le c0 c1).trans (by linarith [norm_coordCLM_le 0, norm_coordCLM_le 1])
  have hL1_n : ∀ v, ‖L1 v‖ ≤ 2 * ‖v‖ := fun v ↦
    ((c0 - c1).le_opNorm v).trans (mul_le_mul_of_nonneg_right hc_sub (norm_nonneg v))
  have hL1_d1 : ∀ v, ‖iteratedFDeriv ℝ 1 L1 v‖ ≤ 2 := fun v ↦ by
    rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; exact hc_sub
  have hL1_d2 : ∀ v, ‖iteratedFDeriv ℝ 2 L1 v‖ = 0 := fun v ↦ by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      show fderiv ℝ L1 = fun _ ↦ c0 - c1 from funext fun _ ↦ (c0 - c1).fderiv, fderiv_const_apply]
    simp
  have hL2_n : ∀ v, ‖L2 v‖ ≤ 6 + 14 * ‖v‖ := fun v ↦ by
    have h7 : ‖7 * (c0 + c1) v‖ ≤ 14 * ‖v‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
      have hle := ((c0 + c1).le_opNorm v).trans (mul_le_mul_of_nonneg_right hc_add (norm_nonneg v))
      rw [Real.norm_eq_abs] at hle; linarith
    exact (norm_sub_le _ _).trans (by rw [Real.norm_of_nonneg (by norm_num)]; linarith)
  have hL2_fd : ∀ v, HasFDerivAt L2 ((-7 : ℝ) • (c0 + c1)) v := fun v ↦ by
    refine ((hasFDerivAt_const (6 : ℝ) v).sub ((c0 + c1).hasFDerivAt.const_mul 7)).congr_fderiv ?_
    ext u; simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul]; ring
  have hL2_d1 : ∀ v, ‖iteratedFDeriv ℝ 1 L2 v‖ ≤ 14 := fun v ↦ by
    rw [norm_iteratedFDeriv_one, (hL2_fd v).fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num)]; linarith
  have hL2_d2 : ∀ v, ‖iteratedFDeriv ℝ 2 L2 v‖ = 0 := fun v ↦ by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      show fderiv ℝ L2 = fun _ ↦ (-7 : ℝ) • (c0 + c1) from funext fun x ↦ (hL2_fd x).fderiv,
      fderiv_const_apply]; simp
  have hv_le_Q : ∀ v : R2, ‖v‖ ≤ Q v := fun v ↦ by dsimp [Q]; nlinarith [norm_nonneg v]
  have hN_d0 : ∀ v, ‖N v‖ ≤ 40 * Q v := fun v ↦ by
    rw [show N v = L1 v * L2 v from rfl, norm_mul]
    have h1 := hL1_n v; have h2 := hL2_n v; have hQ : ‖v‖ ^ 2 ≤ Q v := by dsimp [Q]; linarith
    calc ‖L1 v‖ * ‖L2 v‖ ≤ (2 * ‖v‖) * (6 + 14 * ‖v‖) := by gcongr
      _ = 12 * ‖v‖ + 28 * ‖v‖ ^ 2 := by ring
      _ ≤ 40 * Q v := by linarith [hv_le_Q v]
  have hN_d1 : ∀ v, ‖iteratedFDeriv ℝ 1 N v‖ ≤ 68 * (1 + ‖v‖) := fun v ↦ by
    have hmul := norm_iteratedFDeriv_mul_le (hL1_cd.of_le (by simp)) (hL2_cd.of_le (by simp)) v
      (n := 1) le_rfl
    change ‖iteratedFDeriv ℝ 1 N v‖ ≤ _ at hmul
    rw [Finset.sum_range_succ, Finset.sum_range_one, show (1 - 0 : ℕ) = 1 from rfl,
      show (1 - 1 : ℕ) = 0 from rfl] at hmul
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      norm_iteratedFDeriv_zero] at hmul
    have hle1 := mul_le_mul (hL1_n v) (hL2_d1 v) (norm_nonneg _) (by positivity)
    have hle2 := mul_le_mul (hL1_d1 v) (hL2_n v) (norm_nonneg _) (by positivity)
    linarith [norm_nonneg v]
  have hN_d2 : ∀ v, ‖iteratedFDeriv ℝ 2 N v‖ ≤ 56 := fun v ↦ by
    have hmul := norm_iteratedFDeriv_mul_le (hL1_cd.of_le (by simp)) (hL2_cd.of_le (by simp)) v
      (n := 2) le_rfl
    change ‖iteratedFDeriv ℝ 2 N v‖ ≤ _ at hmul
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (2 - 0 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
      show (2 - 2 : ℕ) = 0 from rfl] at hmul
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      norm_iteratedFDeriv_zero, hL1_d2, hL2_d2, mul_zero, zero_mul, add_zero, zero_add,
      show (2 : ℕ).choose 1 = 2 from rfl, Nat.cast_ofNat] at hmul
    have hle : 2 * ‖iteratedFDeriv ℝ 1 L1 v‖ * ‖iteratedFDeriv ℝ 1 L2 v‖ ≤ 2 * 2 * 14 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hL1_d1 v) (by norm_num)) (hL2_d1 v)
        (norm_nonneg _) (by norm_num)
    linarith
  have hinvQ_fd : ∀ v : R2, HasFDerivAt invQ ((-(2 * (Q v ^ 2)⁻¹)) • innerSL ℝ v) v := fun v ↦ by
    have hq : HasFDerivAt Q (2 • innerSL ℝ v) v := by
      simpa [Q] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1
    exact ((hasDerivAt_inv (hQ_pos v).ne').comp_hasFDerivAt v hq).congr_fderiv
      (by ext u; simp; ring)
  have hinvQ_d0 : ∀ v, ‖invQ v‖ = (Q v)⁻¹ := fun v ↦
    Real.norm_of_nonneg (inv_nonneg.mpr (hQ_pos v).le)
  have hinvQ_d1 : ∀ v, ‖iteratedFDeriv ℝ 1 invQ v‖ ≤ 2 * ‖v‖ / Q v ^ 2 := fun v ↦ by
    rw [norm_iteratedFDeriv_one, (hinvQ_fd v).fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    calc 2 * (Q v ^ 2)⁻¹ * ‖innerSL ℝ v‖ ≤ 2 * (Q v ^ 2)⁻¹ * ‖v‖ :=
          mul_le_mul_of_nonneg_left (norm_innerSL_pt_le v) (by positivity)
      _ = 2 * ‖v‖ / Q v ^ 2 := by ring
  have hinvQ_d2 : ∀ v, ‖iteratedFDeriv ℝ 2 invQ v‖ ≤ 10 / Q v ^ 2 := fun v ↦ by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    let g : R2 → ℝ := fun x ↦ -(2 * (Q x ^ 2)⁻¹)
    have hfd_eq : fderiv ℝ invQ = g • ⇑(innerSL ℝ) := funext fun x ↦ (hinvQ_fd x).fderiv
    have hq : HasFDerivAt Q (2 • innerSL ℝ v) v := by
      simpa [Q] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1
    have hq2 : HasFDerivAt (fun x ↦ Q x ^ 2) ((4 * Q v) • innerSL ℝ v) v :=
      (hq.pow 2).congr_fderiv (by ext u; simp; ring)
    have hqne : Q v ≠ 0 := (hQ_pos v).ne'
    have hg : HasFDerivAt g (((8 / Q v ^ 3) : ℝ) • innerSL ℝ v) v :=
      ((((hasDerivAt_inv (pow_ne_zero 2 hqne)).comp_hasFDerivAt v hq2).const_mul
        (2 : ℝ)).neg).congr_fderiv (by ext u; simp; field_simp [hqne]; ring)
    have hsmul := hg.smul ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ).hasFDerivAt)
    rw [hfd_eq, hsmul.fderiv]
    have h1 : ‖(((8 / Q v ^ 3 : ℝ) • innerSL ℝ v).smulRight (innerSL ℝ v))‖ ≤
        (8 / Q v ^ 3) * ‖v‖ ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (8 / Q v ^ 3) * ‖innerSL ℝ v‖ * ‖innerSL ℝ v‖ ≤ (8 / Q v ^ 3) * ‖v‖ * ‖v‖ := by
            gcongr <;> exact norm_innerSL_pt_le v
        _ = (8 / Q v ^ 3) * ‖v‖ ^ 2 := by ring
    have hgn : ‖g v‖ = 2 / Q v ^ 2 := by
      change |-(2 * (Q v ^ 2)⁻¹)| = 2 / Q v ^ 2
      rw [abs_neg, abs_of_nonneg (by positivity), div_eq_mul_inv]
    have h2 : ‖g v • (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ 2 / Q v ^ 2 := by
      rw [norm_smul, hgn]
      calc (2 / Q v ^ 2) * ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ (2 / Q v ^ 2) * 1 := by
            gcongr; exact norm_innerSL_le_one
        _ = 2 / Q v ^ 2 := by ring
    have h3 : (8 / Q v ^ 3) * ‖v‖ ^ 2 ≤ 8 / Q v ^ 2 := by
      have hv2 : ‖v‖ ^ 2 ≤ Q v := by dsimp [Q]; linarith
      calc (8 / Q v ^ 3) * ‖v‖ ^ 2 ≤ (8 / Q v ^ 3) * Q v := by gcongr
        _ = 8 / Q v ^ 2 := by field_simp [hqne]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add h2 (h1.trans h3)).trans_eq (by ring)
  refine ⟨by rw [hF_eq]; exact (hN_cd.mul hinvQ_cd).of_le (by simp), ⟨40, counterexF_abs_le⟩,
    ⟨216, fun v ↦ ?_⟩, ⟨1000, fun v ↦ ?_⟩⟩
  · rw [hF_eq, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have hmul := norm_iteratedFDeriv_mul_le (hN_cd.of_le (by simp)) (hinvQ_cd.of_le (by simp)) v
      (n := 1) le_rfl
    rw [Finset.sum_range_succ, Finset.sum_range_one, show (1 - 0 : ℕ) = 1 from rfl,
      show (1 - 1 : ℕ) = 0 from rfl] at hmul
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      norm_iteratedFDeriv_zero, hinvQ_d0] at hmul
    have hqp := hQ_pos v
    have hterm1 : ‖N v‖ * ‖iteratedFDeriv ℝ 1 invQ v‖ ≤ 80 := by
      calc ‖N v‖ * ‖iteratedFDeriv ℝ 1 invQ v‖
          ≤ (40 * Q v) * (2 * ‖v‖ / Q v ^ 2) :=
            mul_le_mul (hN_d0 v) (hinvQ_d1 v) (norm_nonneg _) (by positivity)
        _ = 80 * (‖v‖ / Q v) := by field_simp [hqp.ne']; ring
        _ ≤ 80 := by nlinarith [(div_le_one hqp).mpr (hv_le_Q v)]
    have hterm2 : ‖iteratedFDeriv ℝ 1 N v‖ * (Q v)⁻¹ ≤ 136 := by
      have h1v : 1 + ‖v‖ ≤ 2 * Q v := by linarith [hv_le_Q v, hQ_ge v]
      calc ‖iteratedFDeriv ℝ 1 N v‖ * (Q v)⁻¹ ≤ (68 * (2 * Q v)) * (Q v)⁻¹ := by
            gcongr; exact (hN_d1 v).trans (mul_le_mul_of_nonneg_left h1v (by norm_num))
        _ = 136 := by field_simp [hqp.ne']; ring
    linarith
  · rw [hF_eq]
    have hmul := norm_iteratedFDeriv_mul_le (hN_cd.of_le (by simp)) (hinvQ_cd.of_le (by simp)) v
      (n := 2) le_rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (2 - 0 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
      show (2 - 2 : ℕ) = 0 from rfl] at hmul
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      norm_iteratedFDeriv_zero, hinvQ_d0, show (2 : ℕ).choose 1 = 2 from rfl] at hmul
    have hqp := hQ_pos v
    have hterm1 : ‖N v‖ * ‖iteratedFDeriv ℝ 2 invQ v‖ ≤ 400 := by
      calc ‖N v‖ * ‖iteratedFDeriv ℝ 2 invQ v‖
          ≤ (40 * Q v) * (10 / Q v ^ 2) :=
            mul_le_mul (hN_d0 v) (hinvQ_d2 v) (norm_nonneg _) (by positivity)
        _ = 400 / Q v := by field_simp [hqp.ne']; ring
        _ ≤ 400 := (div_le_iff₀ hqp).mpr (by linarith [hQ_ge v])
    have hterm2 : 2 * ‖iteratedFDeriv ℝ 1 N v‖ * ‖iteratedFDeriv ℝ 1 invQ v‖ ≤ 544 := by
      have h1v : ‖iteratedFDeriv ℝ 1 N v‖ ≤ 68 * (2 * Q v) :=
        (hN_d1 v).trans (by linarith [hv_le_Q v, hQ_ge v])
      have h2v : ‖iteratedFDeriv ℝ 1 invQ v‖ ≤ 2 * Q v / Q v ^ 2 :=
        (hinvQ_d1 v).trans (div_le_div_of_nonneg_right (by linarith [hv_le_Q v]) (by positivity))
      calc 2 * ‖iteratedFDeriv ℝ 1 N v‖ * ‖iteratedFDeriv ℝ 1 invQ v‖
          ≤ 2 * (68 * (2 * Q v)) * (2 * Q v / Q v ^ 2) :=
            mul_le_mul (by linarith) h2v (norm_nonneg _) (by positivity)
        _ = 544 := by field_simp [hqp.ne']; norm_num
    have hterm3 : ‖iteratedFDeriv ℝ 2 N v‖ * (Q v)⁻¹ ≤ 56 :=
      (mul_le_mul (hN_d2 v) (inv_le_one_of_one_le₀ (hQ_ge v)) (by positivity)
        (by norm_num)).trans_eq (by ring)
    linarith

/-- Sequential application of `subdivStep T W L l` from level `k₁` through level `k`, producing
values on `(iterRefine T (k + 1)).vertices` when `k₁ ≤ k` (and returning `z` when `k < k₁`). -/
noncomputable def subdivIterFrom (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k₁ : ℕ) :
    ℕ → (R2 → ℝ) → (R2 → ℝ)
  | 0, z => if k₁ ≤ 0 then subdivStep T W L 0 z else z
  | k + 1, z =>
    if k₁ ≤ k + 1 then subdivStep T W L (k + 1) (subdivIterFrom T W L k₁ k z) else z

/-- When `k < k₁`, `subdivIterFrom` acts as the identity. -/
@[simp]
theorem subdivIterFrom_of_lt (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) {k₁ k : ℕ}
    (hk : k < k₁) (z : R2 → ℝ) : subdivIterFrom T W L k₁ k z = z := by
  cases k with
  | zero => simp [subdivIterFrom, Nat.not_le.mpr hk]
  | succ k => simp [subdivIterFrom, Nat.not_le.mpr hk]

/-- When `k₁ ≤ k + 1`, `subdivIterFrom` satisfies the one-step recurrence. -/
theorem subdivIterFrom_succ (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) {k₁ k : ℕ}
    (hk : k₁ ≤ k + 1) (z : R2 → ℝ) :
    subdivIterFrom T W L k₁ (k + 1) z =
      subdivStep T W L (k + 1) (subdivIterFrom T W L k₁ k z) := by
  simp [subdivIterFrom, hk]

/-- Starting at `k₁ = 0`, `subdivIterFrom` agrees with `subdivIter T W L (k + 1)`. -/
theorem subdivIterFrom_zero (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (z : R2 → ℝ) : subdivIterFrom T W L 0 k z = subdivIter T W L (k + 1) z := by
  induction k with
  | zero => simp [subdivIterFrom]
  | succ k ih => rw [subdivIterFrom_succ _ _ _ (Nat.zero_le _), ih, ← subdivIter_succ]

/-- `0`-homogeneity of `subdivIterFrom` under uniform scaling of mesh and bandwidth. -/
theorem subdivIterFrom_scale_invariant (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    (k₁ k : ℕ) (z : R2 → ℝ) (vHat : R2) {h : ℝ} (hh : 0 < h) :
    subdivIterFrom (scaleTriangulation h hh T) W (h * L) k₁ k z (h • vHat) =
      subdivIterFrom T W L k₁ k (fun u ↦ z (h • u)) vHat := by
  induction k generalizing vHat with
  | zero => by_cases hk : k₁ ≤ 0 <;> simp [subdivIterFrom, hk, subdivStep_scale_invariant]
  | succ k ih =>
    by_cases hk : k₁ ≤ k + 1
    · rw [subdivIterFrom_succ _ _ _ hk, subdivIterFrom_succ _ _ _ hk, subdivStep_scale_invariant]
      congr 1; ext u; exact ih u
    · rw [subdivIterFrom_of_lt _ _ _ (Nat.lt_of_not_ge hk),
        subdivIterFrom_of_lt _ _ _ (Nat.lt_of_not_ge hk)]

private noncomputable def dyadicPt (k i j : ℕ) : R2 :=
  mkR2 ((i : ℝ) / 2 ^ k) ((j : ℝ) / 2 ^ k)
private noncomputable def upTri (k i j : ℕ) : Finset R2 :=
  {dyadicPt k i j, dyadicPt k (i + 1) j, dyadicPt k i (j + 1)}
private noncomputable def downTri (k i j : ℕ) : Finset R2 :=
  {dyadicPt k (i + 1) j, dyadicPt k i (j + 1), dyadicPt k (i + 1) (j + 1)}

private lemma dyadicPt_inj {k i₁ j₁ i₂ j₂ : ℕ}
    (h : dyadicPt k i₁ j₁ = dyadicPt k i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [dyadicPt, dyadicPt, mkR2_eq_iff, div_left_inj₀ h2, div_left_inj₀ h2] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private lemma refineFace_corner_triple {a b c : R2} (hab : a ≠ b) (hac : a ≠ c) :
    {a, midpoint ℝ a b, midpoint ℝ a c} ∈ refineFace {a, b, c} := by
  classical
  rw [refineFace_def, Finset.mem_union]; left; refine Finset.mem_image.mpr ⟨a, by simp, ?_⟩
  ext x; simp only [cornerSubtriangle_def, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
    Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨u, ⟨hne, hu⟩, rfl⟩)
    · exact Or.inl rfl
    · rcases hu with rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨b, ⟨hab.symm, Or.inr (Or.inl rfl)⟩, rfl⟩
    · exact Or.inr ⟨c, ⟨hac.symm, Or.inr (Or.inr rfl)⟩, rfl⟩

private lemma refineFace_center_triple {a b c : R2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {midpoint ℝ a b, midpoint ℝ a c, midpoint ℝ b c} ∈ refineFace {a, b, c} := by
  classical
  rw [refineFace_def, Finset.mem_union]; right; rw [Finset.mem_singleton]
  ext x; simp only [centerSubtriangle_def, Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨(a, b), ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩, rfl⟩
    · exact ⟨(a, c), ⟨Or.inl rfl, Or.inr (Or.inr rfl), hac⟩, rfl⟩
    · exact ⟨(b, c), ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩, rfl⟩
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩; dsimp only at hp hq hpq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [midpoint_comm]; exact Or.inl rfl
    · exact absurd rfl hpq
    · exact Or.inr (Or.inr rfl)
    · rw [midpoint_comm]; exact Or.inr (Or.inl rfl)
    · rw [midpoint_comm]; exact Or.inr (Or.inr rfl)
    · exact absurd rfl hpq

private lemma refineFace_corner_b {a b c : R2} (hab : a ≠ b) (hbc : b ≠ c) :
    {b, midpoint ℝ a b, midpoint ℝ b c} ∈ refineFace {a, b, c} := by
  rw [show ({a, b, c} : Finset R2) = {b, a, c} by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, midpoint_comm a b]
  exact refineFace_corner_triple hab.symm hbc

private lemma refineFace_corner_c {a b c : R2} (hac : a ≠ c) (hbc : b ≠ c) :
    {c, midpoint ℝ a c, midpoint ℝ b c} ∈ refineFace {a, b, c} := by
  rw [show ({a, b, c} : Finset R2) = {c, a, b} by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    midpoint_comm a c, midpoint_comm b c]
  exact refineFace_corner_triple hac.symm hbc.symm

private lemma dyadicPt_mid (k a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (h1 : a₁ = a₂ + a₃ := by omega) (h2 : b₁ = b₂ + b₃ := by omega) :
    midpoint ℝ (dyadicPt k a₂ b₂) (dyadicPt k a₃ b₃) = dyadicPt (k + 1) a₁ b₁ := by
  subst h1 h2
  simp only [dyadicPt, midpoint_eq_smul_add, mkR2_add, mkR2_smul, invOf_eq_inv, mkR2_eq_iff,
    Nat.cast_add, pow_succ, div_eq_mul_inv, mul_inv]
  constructor <;> ring

private lemma dyadicPt_double (k i j : ℕ) :
    dyadicPt k i j = dyadicPt (k + 1) (2 * i) (2 * j) := by
  ext c; fin_cases c <;> simp [dyadicPt, pow_succ] <;> ring

private lemma up_down_mem_iterRefine_faces (k : ℕ) :
    (∀ i j : ℕ, i + j < 2 ^ k → upTri k i j ∈ (iterRefine unitRightTriangulation k).faces) ∧
    (∀ i j : ℕ, i + j + 1 < 2 ^ k →
      downTri k i j ∈ (iterRefine unitRightTriangulation k).faces) := by
  induction k with
  | zero =>
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ by omega⟩
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
    rw [iterRefine_zero, unitRightTriangulation_faces, Finset.mem_singleton]; simp [upTri, dyadicPt]
  | succ k ih =>
    have hup : ∀ i j : ℕ, i + j < 2 ^ k →
        upTri (k + 1) (2 * i) (2 * j) ∈ (iterRefine unitRightTriangulation (k + 1)).faces ∧
        upTri (k + 1) (2 * i + 1) (2 * j) ∈ (iterRefine unitRightTriangulation (k + 1)).faces ∧
        upTri (k + 1) (2 * i) (2 * j + 1) ∈ (iterRefine unitRightTriangulation (k + 1)).faces ∧
        downTri (k + 1) (2 * i) (2 * j) ∈ (iterRefine unitRightTriangulation (k + 1)).faces := by
      intro i j hij
      have h01 : dyadicPt k i j ≠ dyadicPt k (i + 1) j := fun h ↦ by
        have := (dyadicPt_inj h).1; omega
      have h02 : dyadicPt k i j ≠ dyadicPt k i (j + 1) := fun h ↦ by
        have := (dyadicPt_inj h).2; omega
      have h12 : dyadicPt k (i + 1) j ≠ dyadicPt k i (j + 1) := fun h ↦ by
        have := (dyadicPt_inj h).1; omega
      rw [iterRefine_succ]
      have hmem : ∀ s ∈ refineFace (upTri k i j),
          s ∈ (refineMesh (iterRefine unitRightTriangulation k)).faces := fun s hs ↦
        (mem_refineMesh_faces_iff _ s).mpr ⟨upTri k i j, ih.1 i j hij, hs⟩
      refine ⟨hmem _ ?_, hmem _ ?_, hmem _ ?_, hmem _ ?_⟩
      · rw [show upTri (k + 1) (2 * i) (2 * j) = _ from by conv_lhs =>
          rw [upTri, ← dyadicPt_double k i j,
            ← dyadicPt_mid k (2 * i + 1) (2 * j) i j (i + 1) j,
            ← dyadicPt_mid k (2 * i) (2 * j + 1) i j i (j + 1)]]
        exact refineFace_corner_triple h01 h02
      · rw [show upTri (k + 1) (2 * i + 1) (2 * j) = {dyadicPt k (i + 1) j,
            midpoint ℝ (dyadicPt k i j) (dyadicPt k (i + 1) j),
            midpoint ℝ (dyadicPt k (i + 1) j) (dyadicPt k i (j + 1))} from by
          conv_lhs => rw [upTri, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
            ← dyadicPt_double k (i + 1) j, ← dyadicPt_mid k (2 * i + 1) (2 * j) i j (i + 1) j,
            ← dyadicPt_mid k (2 * i + 1) (2 * j + 1) (i + 1) j i (j + 1)]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact refineFace_corner_b h01 h12
      · rw [show upTri (k + 1) (2 * i) (2 * j + 1) = {dyadicPt k i (j + 1),
            midpoint ℝ (dyadicPt k i j) (dyadicPt k i (j + 1)),
            midpoint ℝ (dyadicPt k (i + 1) j) (dyadicPt k i (j + 1))} from by
          conv_lhs => rw [upTri, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
            ← dyadicPt_double k i (j + 1), ← dyadicPt_mid k (2 * i) (2 * j + 1) i j i (j + 1),
            ← dyadicPt_mid k (2 * i + 1) (2 * j + 1) (i + 1) j i (j + 1)]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact refineFace_corner_c h02 h12
      · rw [show downTri (k + 1) (2 * i) (2 * j) = _ from by conv_lhs =>
          rw [downTri, ← dyadicPt_mid k (2 * i + 1) (2 * j) i j (i + 1) j,
            ← dyadicPt_mid k (2 * i) (2 * j + 1) i j i (j + 1),
            ← dyadicPt_mid k (2 * i + 1) (2 * j + 1) (i + 1) j i (j + 1)]]
        exact refineFace_center_triple h01 h02 h12
    have hdn : ∀ i j : ℕ, i + j + 1 < 2 ^ k →
        downTri (k + 1) (2 * i + 1) (2 * j) ∈
          (iterRefine unitRightTriangulation (k + 1)).faces ∧
        downTri (k + 1) (2 * i) (2 * j + 1) ∈
          (iterRefine unitRightTriangulation (k + 1)).faces ∧
        downTri (k + 1) (2 * i + 1) (2 * j + 1) ∈
          (iterRefine unitRightTriangulation (k + 1)).faces ∧
        upTri (k + 1) (2 * i + 1) (2 * j + 1) ∈
          (iterRefine unitRightTriangulation (k + 1)).faces := by
      intro i j hij
      have h12 : dyadicPt k (i + 1) j ≠ dyadicPt k i (j + 1) := fun h ↦ by
        have := (dyadicPt_inj h).1; omega
      have h13 : dyadicPt k (i + 1) j ≠ dyadicPt k (i + 1) (j + 1) := fun h ↦ by
        have := (dyadicPt_inj h).2; omega
      have h23 : dyadicPt k i (j + 1) ≠ dyadicPt k (i + 1) (j + 1) := fun h ↦ by
        have := (dyadicPt_inj h).1; omega
      rw [iterRefine_succ]
      have hmem : ∀ s ∈ refineFace (downTri k i j),
          s ∈ (refineMesh (iterRefine unitRightTriangulation k)).faces := fun s hs ↦
        (mem_refineMesh_faces_iff _ s).mpr ⟨downTri k i j, ih.2 i j hij, hs⟩
      refine ⟨hmem _ ?_, hmem _ ?_, hmem _ ?_, hmem _ ?_⟩
      · rw [show downTri (k + 1) (2 * i + 1) (2 * j) = _ from by conv_lhs =>
          rw [downTri, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, ← dyadicPt_double k (i + 1) j,
            ← dyadicPt_mid k (2 * i + 1) (2 * j + 1) (i + 1) j i (j + 1),
            ← dyadicPt_mid k (2 * (i + 1)) (2 * j + 1) (i + 1) j (i + 1) (j + 1)]]
        exact refineFace_corner_triple h12 h13
      · rw [show downTri (k + 1) (2 * i) (2 * j + 1) = {dyadicPt k i (j + 1),
            midpoint ℝ (dyadicPt k (i + 1) j) (dyadicPt k i (j + 1)),
            midpoint ℝ (dyadicPt k i (j + 1)) (dyadicPt k (i + 1) (j + 1))} from by
          conv_lhs => rw [downTri, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
            ← dyadicPt_double k i (j + 1),
            ← dyadicPt_mid k (2 * i + 1) (2 * j + 1) (i + 1) j i (j + 1),
            ← dyadicPt_mid k (2 * i + 1) (2 * (j + 1)) i (j + 1) (i + 1) (j + 1)]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact refineFace_corner_b h12 h23
      · rw [show downTri (k + 1) (2 * i + 1) (2 * j + 1) = {dyadicPt k (i + 1) (j + 1),
            midpoint ℝ (dyadicPt k (i + 1) j) (dyadicPt k (i + 1) (j + 1)),
            midpoint ℝ (dyadicPt k i (j + 1)) (dyadicPt k (i + 1) (j + 1))} from by
          conv_lhs => rw [downTri, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
            show 2 * j + 1 + 1 = 2 * (j + 1) by omega, ← dyadicPt_double k (i + 1) (j + 1),
            ← dyadicPt_mid k (2 * (i + 1)) (2 * j + 1) (i + 1) j (i + 1) (j + 1),
            ← dyadicPt_mid k (2 * i + 1) (2 * (j + 1)) i (j + 1) (i + 1) (j + 1)]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact refineFace_corner_c h13 h23
      · rw [show upTri (k + 1) (2 * i + 1) (2 * j + 1) = _ from by conv_lhs =>
          rw [upTri, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
            show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
            ← dyadicPt_mid k (2 * i + 1) (2 * j + 1) (i + 1) j i (j + 1),
            ← dyadicPt_mid k (2 * (i + 1)) (2 * j + 1) (i + 1) j (i + 1) (j + 1),
            ← dyadicPt_mid k (2 * i + 1) (2 * (j + 1)) i (j + 1) (i + 1) (j + 1)]]
        exact refineFace_center_triple h12 h13 h23
    constructor
    · intro i' j' hij'; have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rcases Nat.mod_two_eq_zero_or_one i' with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j' with hj | hj
      · rw [show i' = 2 * (i' / 2) by omega, show j' = 2 * (j' / 2) by omega]
        exact (hup (i' / 2) (j' / 2) (by omega)).1
      · rw [show i' = 2 * (i' / 2) by omega, show j' = 2 * (j' / 2) + 1 by omega]
        exact (hup (i' / 2) (j' / 2) (by omega)).2.2.1
      · rw [show i' = 2 * (i' / 2) + 1 by omega, show j' = 2 * (j' / 2) by omega]
        exact (hup (i' / 2) (j' / 2) (by omega)).2.1
      · rw [show i' = 2 * (i' / 2) + 1 by omega, show j' = 2 * (j' / 2) + 1 by omega]
        exact (hdn (i' / 2) (j' / 2) (by omega)).2.2.2
    · intro i' j' hij'; have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rcases Nat.mod_two_eq_zero_or_one i' with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j' with hj | hj
      · rw [show i' = 2 * (i' / 2) by omega, show j' = 2 * (j' / 2) by omega]
        exact (hup (i' / 2) (j' / 2) (by omega)).2.2.2
      · rw [show i' = 2 * (i' / 2) by omega, show j' = 2 * (j' / 2) + 1 by omega]
        exact (hdn (i' / 2) (j' / 2) (by omega)).2.1
      · rw [show i' = 2 * (i' / 2) + 1 by omega, show j' = 2 * (j' / 2) by omega]
        exact (hdn (i' / 2) (j' / 2) (by omega)).1
      · rw [show i' = 2 * (i' / 2) + 1 by omega, show j' = 2 * (j' / 2) + 1 by omega]
        exact (hdn (i' / 2) (j' / 2) (by omega)).2.2.1

/-- Exact vertex characterization of `iterRefine unitRightTriangulation k`: a point belongs to
`(iterRefine unitRightTriangulation k).vertices` iff it is `mkR2 (i / 2 ^ k) (j / 2 ^ k)` with
`i + j ≤ 2 ^ k`. -/
theorem mem_iterRefine_unitRight_iff (k : ℕ) (v : R2) :
    v ∈ (iterRefine unitRightTriangulation k).vertices ↔
      ∃ i j : ℕ, i + j ≤ 2 ^ k ∧ v = mkR2 ((i : ℝ) / 2 ^ k) ((j : ℝ) / 2 ^ k) := by
  constructor
  · intro hv
    obtain ⟨t, ht, n, hsum, hv_eq, _⟩ := exists_face_barycentric_of_mem_iterRefine _ k hv
    rw [unitRightTriangulation_faces, Finset.mem_singleton] at ht; subst ht
    have h10 : mkR2 1 0 ≠ mkR2 0 1 := by simp [mkR2_eq_iff]
    have h00_10 : mkR2 0 0 ≠ mkR2 1 0 := by simp [mkR2_eq_iff]
    have h00_01 : mkR2 0 0 ≠ mkR2 0 1 := by simp [mkR2_eq_iff]
    refine ⟨n (mkR2 1 0), n (mkR2 0 1), ?_, ?_⟩
    · rw [Finset.sum_insert (by simp [h00_10, h00_01]), Finset.sum_pair h10] at hsum; omega
    · rw [hv_eq, Finset.sum_insert (by simp [h00_10, h00_01]), Finset.sum_pair h10]
      ext c; fin_cases c <;> simp
  · rintro ⟨i, j, hij, rfl⟩
    change dyadicPt k i j ∈ (iterRefine unitRightTriangulation k).vertices
    by_cases hlt : i + j < 2 ^ k
    · exact ((iterRefine unitRightTriangulation k).mem_vertices_iff _).mpr
        ⟨upTri k i j, (up_down_mem_iterRefine_faces k).1 i j hlt, by simp [upTri]⟩
    · by_cases hi : 0 < i
      · exact ((iterRefine unitRightTriangulation k).mem_vertices_iff _).mpr
          ⟨upTri k (i - 1) j, (up_down_mem_iterRefine_faces k).1 (i - 1) j (by omega),
            by rw [show i = (i - 1) + 1 by omega]; simp [upTri]⟩
      · have hj : 0 < j := by have hp : 0 < 2 ^ k := Nat.two_pow_pos k; omega
        exact ((iterRefine unitRightTriangulation k).mem_vertices_iff _).mpr
          ⟨upTri k i (j - 1), (up_down_mem_iterRefine_faces k).1 i (j - 1) (by omega),
            by rw [show j = (j - 1) + 1 by omega]; simp [upTri]⟩

private noncomputable def swapR2 (v : R2) : R2 := mkR2 (v 1) (v 0)
private lemma swapR2_involutive (v : R2) : swapR2 (swapR2 v) = v := by ext c; fin_cases c <;> rfl
private lemma swapR2_injective : Function.Injective swapR2 := fun u v h ↦ by
  have := congrArg swapR2 h; rwa [swapR2_involutive, swapR2_involutive] at this
private lemma swapR2_dist (u v : R2) : dist (swapR2 u) (swapR2 v) = dist u v := by
  rw [dist_R2_eq, dist_R2_eq]; simp [swapR2, add_comm]
private lemma swapR2_det3Pts (a b c : R2) :
    det3Pts (swapR2 a) (swapR2 b) (swapR2 c) = -det3Pts a b c := by
  simp only [det3Pts_eq, swapR2, mkR2_apply_zero, mkR2_apply_one]; ring

private lemma mem_iterRefine_unitRight_swap {k : ℕ} {v : R2} :
    swapR2 v ∈ (iterRefine unitRightTriangulation k).vertices ↔
      v ∈ (iterRefine unitRightTriangulation k).vertices := by
  simp only [mem_iterRefine_unitRight_iff]
  constructor
  · rintro ⟨i, j, hij, h⟩; refine ⟨j, i, by omega, ?_⟩
    have := congrArg swapR2 h; rw [swapR2_involutive] at this; simpa [swapR2] using this
  · rintro ⟨i, j, hij, rfl⟩; exact ⟨j, i, by omega, by simp [swapR2]⟩

private lemma lBallStencil_unitRight_swap (L : ℝ) (k : ℕ) (vHat : R2) :
    lBallStencil (iterRefine unitRightTriangulation k).vertices L k (swapR2 vHat) =
      (lBallStencil (iterRefine unitRightTriangulation k).vertices L k vHat).image swapR2 := by
  ext u; simp only [mem_lBallStencil_iff, Finset.mem_image]
  constructor
  · rintro ⟨hu, hdist⟩
    refine ⟨swapR2 u, ⟨mem_iterRefine_unitRight_swap.mp (by simpa [swapR2_involutive] using hu),
      ?_⟩, swapR2_involutive u⟩
    rw [← swapR2_dist (swapR2 u) vHat, swapR2_involutive]; exact hdist
  · rintro ⟨v, ⟨hv, hdist⟩, rfl⟩; exact ⟨mem_iterRefine_unitRight_swap.mpr hv, by rwa [swapR2_dist]⟩

private lemma lBallAlpha_unitRight_swap (W : ℝ → ℝ) (L : ℝ) (k : ℕ) (vHat v : R2) :
    lBallAlpha (iterRefine unitRightTriangulation k).vertices W L k (swapR2 vHat) (swapR2 v) =
      lBallAlpha (iterRefine unitRightTriangulation k).vertices W L k vHat v := by
  rw [lBallAlpha_def, lBallAlpha_def, lBallStencil_unitRight_swap]
  let S := lBallStencil (iterRefine unitRightTriangulation k).vertices L k vHat
  have himg_w : ∀ u, lBallWeight W L k (swapR2 vHat) (swapR2 u) = lBallWeight W L k vHat u :=
    fun u ↦ by rw [lBallWeight_def, lBallWeight_def, swapR2_dist]
  have hmu : ∀ u, muCoeff (S.image swapR2) (fun x ↦ x - swapR2 vHat)
      (lBallWeight W L k (swapR2 vHat)) (swapR2 u) =
      muCoeff S (fun x ↦ x - vHat) (lBallWeight W L k vHat) u := fun u ↦ by
    rw [muCoeff_shifted_eq_unshifted, muCoeff_shifted_eq_unshifted]; congr 1
    rw [Finset.sum_image (fun _ _ _ _ h ↦ swapR2_injective h)]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ swapR2_injective h)]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [himg_w j₁, himg_w j₂, swapR2_det3Pts, swapR2_det3Pts]; ring
  have hden : wlsDenom (S.image swapR2) (fun x ↦ x - swapR2 vHat)
      (lBallWeight W L k (swapR2 vHat)) =
      wlsDenom S (fun x ↦ x - vHat) (lBallWeight W L k vHat) := by
    rw [wlsDenom_def, wlsDenom_def, Finset.sum_image (fun _ _ _ _ h ↦ swapR2_injective h)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [himg_w j, hmu j]
  rw [wlsAlpha_def, wlsAlpha_def, himg_w v, hmu v, hden]

private lemma subdivStep_unitRight_antisymm (W : ℝ → ℝ) (L : ℝ) (k : ℕ) {z : R2 → ℝ}
    (hz : ∀ v ∈ (iterRefine unitRightTriangulation k).vertices, z (swapR2 v) = -z v)
    {vHat : R2} :
    subdivStep unitRightTriangulation W L k z (swapR2 vHat) =
      -subdivStep unitRightTriangulation W L k z vHat := by
  rw [subdivStep_def, subdivStep_def, lBallStencil_unitRight_swap,
    Finset.sum_image (fun _ _ _ _ h ↦ swapR2_injective h), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [lBallAlpha_unitRight_swap, hz v ((mem_lBallStencil_iff _ L k vHat v).mp hv).1, mul_neg]

private lemma unitRight_stencil_one (m : ℕ) (hm : 1 ≤ m) :
    lBallStencil (iterRefine unitRightTriangulation m).vertices (31 / 20) m
        (mkR2 (1 / 2 ^ (m + 1)) 0) =
      ({mkR2 0 0, mkR2 0 (1 / 2 ^ m), mkR2 (1 / 2 ^ m) 0,
        mkR2 (1 / 2 ^ m) (1 / 2 ^ m), mkR2 (2 / 2 ^ m) 0} : Finset R2) := by
  ext v; rw [mem_lBallStencil_iff, mem_iterRefine_unitRight_iff]
  have h2m : (2 : ℕ) ≤ 2 ^ m := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hr : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m * (31 / 20) := by positivity
  have hd_iff : ∀ a b : ℝ,
      dist (mkR2 (a / 2 ^ m) (b / 2 ^ m)) (mkR2 (1 / 2 ^ (m + 1)) 0) <
        (2⁻¹ : ℝ) ^ m * (31 / 20) ↔ (2 * a - 1) ^ 2 + (2 * b) ^ 2 < 961 / 100 := fun a b ↦ by
    rw [dist_R2_lt_iff _ _ hr, mkR2_apply_zero, mkR2_apply_one, mkR2_apply_zero, mkR2_apply_one]
    have hsq_pos : (0 : ℝ) < ((2⁻¹ : ℝ) ^ (m + 1)) ^ 2 := by positivity
    have hlhs : (a / 2 ^ m - 1 / 2 ^ (m + 1)) ^ 2 + (b / 2 ^ m - 0) ^ 2 =
        ((2⁻¹ : ℝ) ^ (m + 1)) ^ 2 * ((2 * a - 1) ^ 2 + (2 * b) ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, pow_succ]; ring
    have hrhs : ((2⁻¹ : ℝ) ^ m * (31 / 20)) ^ 2 = ((2⁻¹ : ℝ) ^ (m + 1)) ^ 2 * (961 / 100) := by
      rw [pow_succ]; ring
    rw [hlhs, hrhs, mul_lt_mul_iff_right₀ hsq_pos]
  constructor
  · rintro ⟨⟨i, j, hij, rfl⟩, hdist⟩; rw [hd_iff] at hdist
    have hint : 100 * ((2 * (i : ℤ) - 1) ^ 2 + 4 * (j : ℤ) ^ 2) < 961 := by
      exact_mod_cast (by push_cast; linarith :
        (100 : ℝ) * (((2 * (i : ℤ) - 1) ^ 2 + 4 * (j : ℤ) ^ 2 : ℤ) : ℝ) < 961)
    have hbound : (2 * (i : ℤ) - 1) ^ 2 + 4 * (j : ℤ) ^ 2 ≤ 9 := by omega
    have hj_le : j ≤ 1 := by
      by_contra hj2; have h2j : (2 : ℤ) ≤ j := by omega
      nlinarith [sq_nonneg (2 * (i : ℤ) - 1)]
    have hi_le : i ≤ 2 := by
      by_contra hi3; have h3i : (3 : ℤ) ≤ i := by omega
      nlinarith [sq_nonneg (j : ℤ)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases i <;> interval_cases j <;> simp_all
  · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, 0, by omega, by simp⟩, by simpa using (hd_iff 0 0).mpr (by norm_num)⟩
    · exact ⟨⟨0, 1, by omega, by simp⟩, by simpa using (hd_iff 0 1).mpr (by norm_num)⟩
    · exact ⟨⟨1, 0, by omega, by simp⟩, by simpa using (hd_iff 1 0).mpr (by norm_num)⟩
    · exact ⟨⟨1, 1, by omega, by simp⟩, by simpa using (hd_iff 1 1).mpr (by norm_num)⟩
    · exact ⟨⟨2, 0, by omega, by simp⟩, by simpa using (hd_iff 2 0).mpr (by norm_num)⟩

private lemma unitRight_stencil_two (m : ℕ) (hm : 1 ≤ m) :
    lBallStencil (iterRefine unitRightTriangulation m).vertices (31 / 20) m (mkR2 (1 / 2 ^ m) 0) =
      if m = 1 then
        ({mkR2 0 0, mkR2 0 (1 / 2 ^ m), mkR2 (1 / 2 ^ m) 0,
          mkR2 (1 / 2 ^ m) (1 / 2 ^ m), mkR2 (2 / 2 ^ m) 0} : Finset R2)
      else
        ({mkR2 0 0, mkR2 0 (1 / 2 ^ m), mkR2 (1 / 2 ^ m) 0,
          mkR2 (1 / 2 ^ m) (1 / 2 ^ m), mkR2 (2 / 2 ^ m) 0,
          mkR2 (2 / 2 ^ m) (1 / 2 ^ m)} : Finset R2) := by
  ext v; rw [mem_lBallStencil_iff, mem_iterRefine_unitRight_iff]
  have h2m : (2 : ℕ) ≤ 2 ^ m := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hr : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m * (31 / 20) := by positivity
  have hd_iff : ∀ i j : ℕ,
      dist (mkR2 ((i : ℝ) / 2 ^ m) ((j : ℝ) / 2 ^ m)) (mkR2 (1 / 2 ^ m) 0) <
        (2⁻¹ : ℝ) ^ m * (31 / 20) ↔ ((i : ℤ) - 1) ^ 2 + (j : ℤ) ^ 2 ≤ 2 := fun i j ↦ by
    rw [dist_R2_lt_iff _ _ hr, mkR2_apply_zero, mkR2_apply_one, mkR2_apply_zero, mkR2_apply_one]
    have hsq_pos : (0 : ℝ) < ((2⁻¹ : ℝ) ^ m) ^ 2 := by positivity
    have hlhs : ((i : ℝ) / 2 ^ m - 1 / 2 ^ m) ^ 2 + ((j : ℝ) / 2 ^ m - 0) ^ 2 =
        ((2⁻¹ : ℝ) ^ m) ^ 2 * (((i : ℝ) - 1) ^ 2 + (j : ℝ) ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
    have hrhs : ((2⁻¹ : ℝ) ^ m * (31 / 20)) ^ 2 = ((2⁻¹ : ℝ) ^ m) ^ 2 * (961 / 400) := by ring
    rw [hlhs, hrhs, mul_lt_mul_iff_right₀ hsq_pos]
    constructor
    · intro h
      have hint : 400 * (((i : ℤ) - 1) ^ 2 + (j : ℤ) ^ 2) < 961 := by
        exact_mod_cast (by push_cast; linarith :
          (400 : ℝ) * (((((i : ℤ) - 1) ^ 2 + (j : ℤ) ^ 2 : ℤ) : ℝ)) < 961)
      omega
    · intro h
      have hreal : ((((i : ℤ) - 1) ^ 2 + (j : ℤ) ^ 2 : ℤ) : ℝ) ≤ 2 := by exact_mod_cast h
      push_cast at hreal; linarith
  split_ifs with hm1
  · subst hm1; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, j, hij, rfl⟩, hdist⟩; have hbd := (hd_iff i j).mp hdist
      have hi_le : i ≤ 2 := by omega
      have hj_le : j ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> simp_all
    · intro hv; rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, 0, by norm_num, by simp⟩, by simpa using (hd_iff 0 0).mpr (by norm_num)⟩
      · exact ⟨⟨0, 1, by norm_num, by simp⟩, by simpa using (hd_iff 0 1).mpr (by norm_num)⟩
      · exact ⟨⟨1, 0, by norm_num, by simp⟩, by simp⟩
      · exact ⟨⟨1, 1, by norm_num, by simp⟩, by simpa using (hd_iff 1 1).mpr (by norm_num)⟩
      · exact ⟨⟨2, 0, by norm_num, by simp⟩, by simpa using (hd_iff 2 0).mpr (by norm_num)⟩
  · have hm2 : 2 ≤ m := by omega
    have h4m : (4 : ℕ) ≤ 2 ^ m := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, j, hij, rfl⟩, hdist⟩; have hbd := (hd_iff i j).mp hdist
      have hj_le : j ≤ 1 := by
        by_contra hj2; have h2j : (2 : ℤ) ≤ j := by omega
        nlinarith [sq_nonneg ((i : ℤ) - 1)]
      have hi_le : i ≤ 2 := by
        by_contra hi3; have h3i : (3 : ℤ) ≤ i := by omega
        nlinarith [sq_nonneg (j : ℤ)]
      interval_cases i <;> interval_cases j <;> simp_all
    · intro hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, 0, by omega, by simp⟩, by simpa using (hd_iff 0 0).mpr (by norm_num)⟩
      · exact ⟨⟨0, 1, by omega, by simp⟩, by simpa using (hd_iff 0 1).mpr (by norm_num)⟩
      · exact ⟨⟨1, 0, by omega, by simp⟩, by simp⟩
      · exact ⟨⟨1, 1, by omega, by simp⟩, by simpa using (hd_iff 1 1).mpr (by norm_num)⟩
      · exact ⟨⟨2, 0, by omega, by simp⟩, by simpa using (hd_iff 2 0).mpr (by norm_num)⟩
      · exact ⟨⟨2, 1, by omega, by simp⟩, by simpa using (hd_iff 2 1).mpr (by norm_num)⟩

private lemma wlsAlpha_image_bij {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) (j : ι) :
    wlsAlpha (s.image f) v w (f j) = wlsAlpha s (v ∘ f) (w ∘ f) j := by
  have hnm : normalMatrix (s.image f) v w = normalMatrix s (v ∘ f) (w ∘ f) := by
    simp only [normalMatrix_def, Function.comp_apply, Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
  have hmu : ∀ i, muCoeff (s.image f) v w (f i) = muCoeff s (v ∘ f) (w ∘ f) i := fun i ↦ by
    simp only [muCoeff_def, hnm, Function.comp_apply]
  have hden : wlsDenom (s.image f) v w = wlsDenom s (v ∘ f) (w ∘ f) := by
    simp only [wlsDenom_def, Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hmu i]; rfl
  rw [wlsAlpha_def, wlsAlpha_def, hmu j, hden]; rfl

private lemma lBallAlpha_scale_bij {n : ℕ} (V : Finset R2) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (vHat : R2) (pts base : Fin n → R2) (ws : Fin n → ℝ)
    (hpts_inj : Function.Injective pts) (himg : lBallStencil V L k vHat = Finset.univ.image pts)
    {sc : ℝ} (hsc : sc ≠ 0) (hbase : ∀ i, sc • (pts i - vHat) = base i)
    (hws : ∀ i, lBallWeight W L k vHat (pts i) = ws i) (i : Fin n) :
    lBallAlpha V W L k vHat (pts i) = wlsAlpha Finset.univ base ws i := by
  rw [lBallAlpha_def, himg, wlsAlpha_image_bij Finset.univ pts hpts_inj,
    ← wlsAlpha_homog_scale Finset.univ _ _ hsc i]
  have hcv : (fun j ↦ sc • ((fun u ↦ u - vHat) ∘ pts) j) = base := by
    ext j c; exact congrArg (fun p : R2 ↦ p c) (hbase j)
  have hcw : lBallWeight W L k vHat ∘ pts = ws := funext hws
  rw [hcv, hcw]

private lemma unitRight_alpha_one (m : ℕ) (hm : 1 ≤ m) :
    let Vm := (iterRefine unitRightTriangulation m).vertices
    let vHat := mkR2 (1 / 2 ^ (m + 1)) 0
    lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 0 0) = 701 / 11202 ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 0 (1 / 2 ^ m)) = 2500 / 1867 ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 (1 / 2 ^ m) 0) = 401 / 11202 ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 (1 / 2 ^ m) (1 / 2 ^ m)) = -(2500 / 1867) ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 (2 / 2 ^ m) 0) = 5050 / 5601 := by
  intro Vm vHat
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  let xs : Fin 5 → ℝ := ![0, 0, 1, 1, 2]; let ys : Fin 5 → ℝ := ![0, 1, 0, 1, 0]
  let pts : Fin 5 → R2 := fun i ↦ mkR2 (xs i / 2 ^ m) (ys i / 2 ^ m)
  have hpts_inj : Function.Injective pts := fun a b h ↦ by
    have h0 := congrArg (fun p : R2 ↦ p 0) h; have h1 := congrArg (fun p : R2 ↦ p 1) h
    fin_cases a <;> fin_cases b <;> dsimp [pts, xs, ys] at h0 h1 <;>
      first | rfl | (exfalso; field_simp [h2m_ne] at h0 h1; linarith)
  have himg : lBallStencil Vm (31 / 20) m vHat = Finset.univ.image pts := by
    rw [unitRight_stencil_one m hm]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, by rintro ⟨i, rfl⟩; fin_cases i <;> simp [pts, xs, ys]⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by simp [pts, xs, ys]⟩, ⟨1, by simp [pts, xs, ys]⟩,
      ⟨2, by simp [pts, xs, ys]⟩, ⟨3, by simp [pts, xs, ys]⟩, ⟨4, by simp [pts, xs, ys]⟩]
  let base : Fin 5 → R2 := ![mkR2 (-1) 0, mkR2 (-1) 2, mkR2 1 0, mkR2 1 2, mkR2 3 0]
  have hbase_eq : ∀ i : Fin 5, (2 : ℝ) ^ (m + 1) • (pts i - vHat) = base i := fun i ↦ by
    fin_cases i <;> ext c <;> fin_cases c <;>
      simp [pts, xs, ys, base, vHat, pow_succ] <;> field_simp [h2m_ne] <;> ring
  let ws : Fin 5 → ℝ := ![1 / 100, 1, 1 / 100, 1, 1]
  have hw_eq : ∀ i : Fin 5, lBallWeight counterexW (31 / 20) m vHat (pts i) = ws i := fun i ↦ by
    rw [lBallWeight_def]
    have harg : ∀ (a b : ℝ),
        dist (mkR2 (a / 2 ^ m) (b / 2 ^ m)) (mkR2 (1 / 2 ^ (m + 1)) 0) /
          ((2⁻¹ : ℝ) ^ m * (31 / 20)) = Real.sqrt ((2 * a - 1) ^ 2 + (2 * b) ^ 2) / (31 / 10) :=
      fun a b ↦ by
        rw [dist_R2_eq, mkR2_apply_zero, mkR2_apply_one, mkR2_apply_zero, mkR2_apply_one]
        have hsq : ((a / 2 ^ m - 1 / 2 ^ (m + 1)) ^ 2 + (b / 2 ^ m - 0) ^ 2) =
            ((2⁻¹ : ℝ) ^ (m + 1)) ^ 2 * ((2 * a - 1) ^ 2 + (2 * b) ^ 2) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, pow_succ]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), pow_succ]
        have hpow_ne : (2⁻¹ : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpow_ne]; ring
    have h1_le : (10 / 31 : ℝ) ≤ 13 / 20 := by norm_num
    have h5_ge : (18 / 25 : ℝ) ≤ Real.sqrt 5 / (31 / 10) := by
      rw [le_div_iff₀ (by norm_num), ← sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg 5),
        Real.sq_sqrt (by norm_num)]; norm_num
    have h9_ge : (18 / 25 : ℝ) ≤ Real.sqrt 9 / (31 / 10) := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    fin_cases i <;> (dsimp [pts, xs, ys, ws]; rw [harg]; norm_num)
    exacts [counterexW_eq_left h1_le, counterexW_eq_right h5_ge, counterexW_eq_left h1_le,
      counterexW_eq_right h5_ge, counterexW_eq_right h9_ge]
  have hm_mat : normalMatrix Finset.univ base ws =
      Matrix.of ![![151 / 50, 3, 4], ![3, 551 / 50, 0], ![4, 0, 8]] := by
    rw [normalMatrix_def]
    ext r c; fin_cases r <;> fin_cases c <;>
      dsimp [base, ws] <;> simp [Fin.sum_univ_five] <;> norm_num
  have hden : wlsDenom Finset.univ base ws = 11202 / 625 := by
    rw [← det_normalMatrix_eq_wlsDenom, hm_mat, Matrix.det_fin_three]; norm_num
  have halpha : ∀ i : Fin 5, wlsAlpha Finset.univ base ws i =
      ![701 / 11202, 2500 / 1867, 401 / 11202, -(2500 / 1867), 5050 / 5601] i := fun i ↦ by
    rw [wlsAlpha_def, muCoeff_def, hm_mat, hden]
    fin_cases i <;> (dsimp [base, ws]; rw [Matrix.det_fin_three]; simp; norm_num)
  have hstep := lBallAlpha_scale_bij Vm counterexW (31 / 20) m vHat pts base ws hpts_inj himg
    (pow_ne_zero (m + 1) (by norm_num)) hbase_eq hw_eq
  exact ⟨by simpa [pts, xs, ys] using (hstep 0).trans (halpha 0),
    by simpa [pts, xs, ys] using (hstep 1).trans (halpha 1),
    by simpa [pts, xs, ys] using (hstep 2).trans (halpha 2),
    by simpa [pts, xs, ys] using (hstep 3).trans (halpha 3),
    by simpa [pts, xs, ys] using (hstep 4).trans (halpha 4)⟩

private lemma unitRight_alpha_two (m : ℕ) (hm : 1 ≤ m) :
    let Vm := (iterRefine unitRightTriangulation m).vertices
    let vHat := mkR2 (1 / 2 ^ m) 0
    lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 0 0) = 1 / 3 ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 0 (1 / 2 ^ m)) = 0 ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 (1 / 2 ^ m) 0) = 1 / 3 ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 (1 / 2 ^ m) (1 / 2 ^ m)) = 0 ∧
      lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 (2 / 2 ^ m) 0) = 1 / 3 ∧
      (m ≠ 1 → lBallAlpha Vm counterexW (31 / 20) m vHat (mkR2 (2 / 2 ^ m) (1 / 2 ^ m)) = 0) := by
  intro Vm vHat
  have hst := unitRight_stencil_two m hm
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have harg : ∀ (a b : ℝ),
      dist (mkR2 (a / 2 ^ m) (b / 2 ^ m)) (mkR2 (1 / 2 ^ m) 0) / ((2⁻¹ : ℝ) ^ m * (31 / 20)) =
        Real.sqrt ((a - 1) ^ 2 + b ^ 2) / (31 / 20) := fun a b ↦ by
    rw [dist_R2_eq, mkR2_apply_zero, mkR2_apply_one, mkR2_apply_zero, mkR2_apply_one]
    have hsq : ((a / 2 ^ m - 1 / 2 ^ m) ^ 2 + (b / 2 ^ m - 0) ^ 2) =
        ((2⁻¹ : ℝ) ^ m) ^ 2 * ((a - 1) ^ 2 + b ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hpow_ne : (2⁻¹ : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpow_ne]
  have h0_le : (0 : ℝ) ≤ 13 / 20 := by norm_num
  have h1_le : (20 / 31 : ℝ) ≤ 13 / 20 := by norm_num
  have h2_ge : (18 / 25 : ℝ) ≤ Real.sqrt 2 / (31 / 20) := by
    rw [le_div_iff₀ (by norm_num), ← sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num)]; norm_num
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte] at hst
    let xs : Fin 5 → ℝ := ![0, 0, 1, 1, 2]; let ys : Fin 5 → ℝ := ![0, 1, 0, 1, 0]
    let pts : Fin 5 → R2 := fun i ↦ mkR2 (xs i / 2 ^ 1) (ys i / 2 ^ 1)
    have hpts_inj : Function.Injective pts := fun a b h ↦ by
      have h0 := congrArg (fun p : R2 ↦ p 0) h; have h1 := congrArg (fun p : R2 ↦ p 1) h
      fin_cases a <;> fin_cases b <;> dsimp [pts, xs, ys] at h0 h1 <;>
        first | rfl | (exfalso; linarith)
    have himg : lBallStencil Vm (31 / 20) 1 vHat = Finset.univ.image pts := by
      rw [hst]; ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨?_, by rintro ⟨i, rfl⟩; fin_cases i <;> simp [pts, xs, ys]⟩
      rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, by simp [pts, xs, ys]⟩, ⟨1, by simp [pts, xs, ys]⟩,
        ⟨2, by simp [pts, xs, ys]⟩, ⟨3, by simp [pts, xs, ys]⟩, ⟨4, by simp [pts, xs, ys]⟩]
    let base : Fin 5 → R2 := ![mkR2 (-1) 0, mkR2 (-1) 1, mkR2 0 0, mkR2 0 1, mkR2 1 0]
    have hbase_eq : ∀ i : Fin 5, (2 : ℝ) ^ 1 • (pts i - vHat) = base i := fun i ↦ by
      fin_cases i <;> ext c <;> fin_cases c <;> simp [pts, xs, ys, base, vHat]; ring
    let ws : Fin 5 → ℝ := ![1 / 100, 1, 1 / 100, 1 / 100, 1 / 100]
    have hw_eq : ∀ i : Fin 5, lBallWeight counterexW (31 / 20) 1 vHat (pts i) = ws i := fun i ↦ by
      rw [lBallWeight_def]; fin_cases i <;> (dsimp [pts, xs, ys, ws]; rw [harg]; norm_num)
      exacts [counterexW_eq_left h1_le, counterexW_eq_right h2_ge, counterexW_eq_left h0_le,
        counterexW_eq_left h1_le, counterexW_eq_left h1_le]
    have hm_mat : normalMatrix Finset.univ base ws =
        Matrix.of ![![26 / 25, -1, 101 / 100], ![-1, 51 / 50, -1],
          ![101 / 100, -1, 101 / 100]] := by
      rw [normalMatrix_def]
      ext r c; fin_cases r <;> fin_cases c <;>
        dsimp [base, ws] <;> simp [Fin.sum_univ_five] <;> norm_num
    have hden : wlsDenom Finset.univ base ws = 453 / 500000 := by
      rw [← det_normalMatrix_eq_wlsDenom, hm_mat, Matrix.det_fin_three]; norm_num
    have halpha : ∀ i : Fin 5, wlsAlpha Finset.univ base ws i = ![1 / 3, 0, 1 / 3, 0, 1 / 3] i :=
      fun i ↦ by
        rw [wlsAlpha_def, muCoeff_def, hm_mat, hden]
        fin_cases i <;> (dsimp [base, ws]; rw [Matrix.det_fin_three]; simp; norm_num)
    have hstep := lBallAlpha_scale_bij Vm counterexW (31 / 20) 1 vHat pts base ws hpts_inj himg
      (by norm_num) hbase_eq hw_eq
    exact ⟨by simpa [pts, xs, ys] using (hstep 0).trans (halpha 0),
      by simpa [pts, xs, ys] using (hstep 1).trans (halpha 1),
      by simpa [pts, xs, ys] using (hstep 2).trans (halpha 2),
      by simpa [pts, xs, ys] using (hstep 3).trans (halpha 3),
      by simpa [pts, xs, ys] using (hstep 4).trans (halpha 4), fun hne ↦ absurd rfl hne⟩
  · simp only [hm1, ↓reduceIte] at hst
    let xs : Fin 6 → ℝ := ![0, 0, 1, 1, 2, 2]; let ys : Fin 6 → ℝ := ![0, 1, 0, 1, 0, 1]
    let pts : Fin 6 → R2 := fun i ↦ mkR2 (xs i / 2 ^ m) (ys i / 2 ^ m)
    have hpts_inj : Function.Injective pts := fun a b h ↦ by
      have h0 := congrArg (fun p : R2 ↦ p 0) h; have h1 := congrArg (fun p : R2 ↦ p 1) h
      fin_cases a <;> fin_cases b <;> dsimp [pts, xs, ys] at h0 h1 <;>
        first | rfl | (exfalso; field_simp [h2m_ne] at h0 h1; linarith)
    have himg : lBallStencil Vm (31 / 20) m vHat = Finset.univ.image pts := by
      rw [hst]; ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨?_, by rintro ⟨i, rfl⟩; fin_cases i <;> simp [pts, xs, ys]⟩
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, by simp [pts, xs, ys]⟩, ⟨1, by simp [pts, xs, ys]⟩,
        ⟨2, by simp [pts, xs, ys]⟩, ⟨3, by simp [pts, xs, ys]⟩,
        ⟨4, by simp [pts, xs, ys]⟩, ⟨5, by simp [pts, xs, ys]⟩]
    let base : Fin 6 → R2 := ![mkR2 (-1) 0, mkR2 (-1) 1, mkR2 0 0, mkR2 0 1, mkR2 1 0, mkR2 1 1]
    have hbase_eq : ∀ i : Fin 6, (2 : ℝ) ^ m • (pts i - vHat) = base i := fun i ↦ by
      fin_cases i <;> ext c <;> fin_cases c <;>
        simp [pts, xs, ys, base, vHat] <;> field_simp [h2m_ne] <;> ring
    let ws : Fin 6 → ℝ := ![1 / 100, 1, 1 / 100, 1 / 100, 1 / 100, 1]
    have hw_eq : ∀ i : Fin 6, lBallWeight counterexW (31 / 20) m vHat (pts i) = ws i := fun i ↦ by
      rw [lBallWeight_def]; fin_cases i <;> (dsimp [pts, xs, ys, ws]; rw [harg]; norm_num)
      exacts [counterexW_eq_left h1_le, counterexW_eq_right h2_ge, counterexW_eq_left h0_le,
        counterexW_eq_left h1_le, counterexW_eq_left h1_le, counterexW_eq_right h2_ge]
    have hm_mat : normalMatrix Finset.univ base ws =
        Matrix.of ![![51 / 25, 0, 201 / 100], ![0, 101 / 50, 0], ![201 / 100, 0, 201 / 100]] := by
      rw [normalMatrix_def]
      ext r c; fin_cases r <;> fin_cases c <;>
        dsimp [base, ws] <;> simp [Fin.sum_univ_succ] <;> norm_num
    have hden : wlsDenom Finset.univ base ws = 60903 / 500000 := by
      rw [← det_normalMatrix_eq_wlsDenom, hm_mat, Matrix.det_fin_three]; norm_num
    have halpha : ∀ i : Fin 6, wlsAlpha Finset.univ base ws i = ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0] i :=
      fun i ↦ by
        rw [wlsAlpha_def, muCoeff_def, hm_mat, hden]
        fin_cases i <;> (dsimp [base, ws]; rw [Matrix.det_fin_three]; simp; norm_num)
    have hstep := lBallAlpha_scale_bij Vm counterexW (31 / 20) m vHat pts base ws hpts_inj himg
      h2m_ne hbase_eq hw_eq
    exact ⟨by simpa [pts, xs, ys] using (hstep 0).trans (halpha 0),
      by simpa [pts, xs, ys] using (hstep 1).trans (halpha 1),
      by simpa [pts, xs, ys] using (hstep 2).trans (halpha 2),
      by simpa [pts, xs, ys] using (hstep 3).trans (halpha 3),
      by simpa [pts, xs, ys] using (hstep 4).trans (halpha 4),
      fun _ ↦ by simpa [pts, xs, ys] using (hstep 5).trans (halpha 5)⟩

private lemma unitRight_recurrence (z₁ : R2 → ℝ)
    (hz₁ : ∀ v ∈ (iterRefine unitRightTriangulation 1).vertices, z₁ (swapR2 v) = -z₁ v) :
    let seq : ℕ → R2 → ℝ :=
      fun m ↦ subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 m z₁
    let a : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ (m + 1) * seq (m - 1) (mkR2 (1 / 2 ^ m) 0)
    let b : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * seq (m - 1) (mkR2 (2 / 2 ^ m) 0)
    (∀ m, 1 ≤ m → ∀ v ∈ (iterRefine unitRightTriangulation m).vertices,
      seq (m - 1) (swapR2 v) = -seq (m - 1) v) ∧
    (∀ m, 1 ≤ m →
      a (m + 1) = (14599 / 11202 : ℝ) * a m + (5050 / 5601 : ℝ) * b m ∧
      b (m + 1) = (1 / 3 : ℝ) * a m - (1 / 3 : ℝ) * b m ∧
      a (m + 1) + (1 / 2 : ℝ) * b (m + 1) = (8233 / 5601 : ℝ) * (a m + (1 / 2 : ℝ) * b m)) := by
  intro seq a b
  have hanti : ∀ m, 1 ≤ m → ∀ v ∈ (iterRefine unitRightTriangulation m).vertices,
      seq (m - 1) (swapR2 v) = -seq (m - 1) v := by
    intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simpa [seq] using hz₁
    | succ d ih =>
      intro v _
      have ih' : ∀ u ∈ (iterRefine unitRightTriangulation (d + 1)).vertices,
          seq d (swapR2 u) = -seq d u := by simpa [Nat.add_comm 1 d] using ih (by omega)
      rw [show 1 + (d + 1) - 1 = d + 1 by omega]
      change subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (d + 1) z₁ (swapR2 v) =
        -subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (d + 1) z₁ v
      rw [subdivIterFrom_succ _ _ _ (by omega)]
      exact subdivStep_unitRight_antisymm counterexW (31 / 20) (d + 1) ih'
  refine ⟨hanti, fun m hm ↦ ?_⟩
  have h2m_ge : 2 ≤ 2 ^ m := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h0_ne_2m : (0 : ℝ) ≠ 2 ^ m := h2m_ne.symm
  have h0_ne_2div : (0 : ℝ) ≠ 2 / 2 ^ m := (div_ne_zero two_ne_zero h2m_ne).symm
  have h12 : ((2 : ℝ) ^ m)⁻¹ ≠ 2 / 2 ^ m := fun h ↦ by field_simp [h2m_ne] at h; linarith
  have h00_zero : seq (m - 1) (mkR2 0 0) = 0 := by
    have h := hanti m hm (mkR2 0 0)
      ((mem_iterRefine_unitRight_iff m _).mpr ⟨0, 0, by omega, by simp⟩)
    rw [show swapR2 (mkR2 0 0) = mkR2 0 0 by ext c; fin_cases c <;> simp [swapR2]] at h; linarith
  have hmm_zero : seq (m - 1) (mkR2 (1 / 2 ^ m) (1 / 2 ^ m)) = 0 := by
    have h := hanti m hm (mkR2 (1 / 2 ^ m) (1 / 2 ^ m))
      ((mem_iterRefine_unitRight_iff m _).mpr ⟨1, 1, by omega, by simp⟩)
    rw [show swapR2 (mkR2 (1 / 2 ^ m) (1 / 2 ^ m)) = mkR2 (1 / 2 ^ m) (1 / 2 ^ m) by
      ext c; fin_cases c <;> simp [swapR2]] at h; linarith
  have h01_val : seq (m - 1) (mkR2 0 (1 / 2 ^ m)) = -seq (m - 1) (mkR2 (1 / 2 ^ m) 0) := by
    rw [show mkR2 0 (1 / 2 ^ m) = swapR2 (mkR2 (1 / 2 ^ m) 0) by
      ext c; fin_cases c <;> simp [swapR2]]
    exact hanti m hm (mkR2 (1 / 2 ^ m) 0)
      ((mem_iterRefine_unitRight_iff m _).mpr ⟨1, 0, by omega, by simp⟩)
  have hseq_m : seq m = subdivStep unitRightTriangulation counterexW (31 / 20) m (seq (m - 1)) := by
    obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    subst hd; simp only [seq, Nat.add_sub_cancel]; exact subdivIterFrom_succ _ _ _ (by omega) z₁
  have ha_rec : a (m + 1) = (14599 / 11202 : ℝ) * a m + (5050 / 5601 : ℝ) * b m := by
    dsimp [a, b]; rw [hseq_m, subdivStep_def, unitRight_stencil_one m hm]
    have hal := unitRight_alpha_one m hm
    rw [Finset.sum_insert (by simp [mkR2_eq_iff, h0_ne_2m, h0_ne_2div]),
      Finset.sum_insert (by simp [mkR2_eq_iff, h0_ne_2m]),
      Finset.sum_insert (by simp [mkR2_eq_iff, h12, h0_ne_2m]),
      Finset.sum_pair (by simp [mkR2_eq_iff]),
      hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2, h00_zero, h01_val, hmm_zero,
      show (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) by rw [pow_succ]; ring,
      show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by rw [pow_succ]; ring]; ring
  have hb_rec : b (m + 1) = (1 / 3 : ℝ) * a m - (1 / 3 : ℝ) * b m := by
    dsimp [a, b]
    have hpt : mkR2 (2 / 2 ^ (m + 1)) 0 = mkR2 (1 / 2 ^ m) 0 := by
      ext c; fin_cases c <;> simp [pow_succ]; ring
    rw [hpt, hseq_m, subdivStep_def, unitRight_stencil_two m hm]
    have hal := unitRight_alpha_two m hm
    have hsum_val :
        ∑ v ∈ (if m = 1 then ({mkR2 0 0, mkR2 0 (1 / 2 ^ m), mkR2 (1 / 2 ^ m) 0,
            mkR2 (1 / 2 ^ m) (1 / 2 ^ m), mkR2 (2 / 2 ^ m) 0} : Finset R2)
          else ({mkR2 0 0, mkR2 0 (1 / 2 ^ m), mkR2 (1 / 2 ^ m) 0,
            mkR2 (1 / 2 ^ m) (1 / 2 ^ m), mkR2 (2 / 2 ^ m) 0,
            mkR2 (2 / 2 ^ m) (1 / 2 ^ m)} : Finset R2)),
            lBallAlpha (iterRefine unitRightTriangulation m).vertices counterexW (31 / 20) m
              (mkR2 (1 / 2 ^ m) 0) v * seq (m - 1) v =
          (1 / 3) * seq (m - 1) (mkR2 0 0) + (1 / 3) * seq (m - 1) (mkR2 (1 / 2 ^ m) 0) +
            (1 / 3) * seq (m - 1) (mkR2 (2 / 2 ^ m) 0) := by
      split_ifs with hm1
      · rw [Finset.sum_insert (by simp [mkR2_eq_iff, h0_ne_2m, h0_ne_2div]),
          Finset.sum_insert (by simp [mkR2_eq_iff, h2m_ne, h0_ne_2m]),
          Finset.sum_insert (by simp [mkR2_eq_iff, h12, h0_ne_2m]),
          Finset.sum_pair (by simp [mkR2_eq_iff]),
          hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1]; ring
      · rw [Finset.sum_insert (by simp [mkR2_eq_iff, h0_ne_2m, h0_ne_2div]),
          Finset.sum_insert (by simp [mkR2_eq_iff, h2m_ne, h0_ne_2m, h0_ne_2div]),
          Finset.sum_insert (by simp [mkR2_eq_iff, h12, h0_ne_2m]),
          Finset.sum_insert (by simp [mkR2_eq_iff, h12]),
          Finset.sum_pair (by simp [mkR2_eq_iff, h0_ne_2m]),
          hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2 hm1]; ring
    rw [hsum_val, h00_zero, show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by rw [pow_succ]; ring]
    ring
  exact ⟨ha_rec, hb_rec, by rw [ha_rec, hb_rec]; ring⟩

/-- Disproof of a uniform multistep operator-norm bound across all starting levels `k₁ ≤ k` on
`unitRightTriangulation` with continuous positive weight `counterexW`, bandwidth `31 / 20`, and
smooth bounded-derivative function `counterexF`, both at unit scale (with explicit
`(13 / 10) ^ (m - 1)` lower bound starting at `k₁ = 1`) and for every small scale `h ∈ (0, 1]`. -/
theorem erratum_boundS_disproof :
    (∀ m : ℕ, 1 ≤ m →
      (13 / 10 : ℝ) ^ (m - 1) ≤
        |subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (m - 1) counterexF
          (mkR2 (1 / 2 ^ m) 0)|) ∧
    (¬ ∃ D : ℝ, 1 ≤ D ∧ ∀ (k₁ k : ℕ), k₁ ≤ k →
      ∀ v ∈ (iterRefine unitRightTriangulation (k + 1)).vertices,
        |subdivIterFrom unitRightTriangulation counterexW (31 / 20) k₁ k counterexF v| ≤
          D * ((iterRefine unitRightTriangulation k₁).vertices.sup'
            (iterRefine_vertices_nonempty unitRightTriangulation k₁)
            (fun u ↦ |counterexF u|))) ∧
    (∀ (h : ℝ) (hh : 0 < h), h ≤ 1 →
      ¬ ∃ D : ℝ, 1 ≤ D ∧ ∀ (k₁ k : ℕ), k₁ ≤ k →
        ∀ v ∈ (iterRefine (scaleTriangulation h hh unitRightTriangulation) (k + 1)).vertices,
          |subdivIterFrom (scaleTriangulation h hh unitRightTriangulation) counterexW
            (h * (31 / 20)) k₁ k counterexF v| ≤
            D * ((iterRefine (scaleTriangulation h hh unitRightTriangulation) k₁).vertices.sup'
              (iterRefine_vertices_nonempty _ k₁) (fun u ↦ |counterexF u|))) := by
  have hcone_unscaled : ∀ m : ℕ, 1 ≤ m →
      0 ≤ (-1 : ℝ) ^ m * subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (m - 1)
        counterexF (mkR2 (2 / 2 ^ m) 0) ∧
      (-1 : ℝ) ^ m * subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (m - 1)
        counterexF (mkR2 (2 / 2 ^ m) 0) ≤
        (-1 : ℝ) ^ (m + 1) * subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (m - 1)
          counterexF (mkR2 (1 / 2 ^ m) 0) ∧
      (13 / 10 : ℝ) ^ (m - 1) ≤
        (-1 : ℝ) ^ (m + 1) * subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (m - 1)
          counterexF (mkR2 (1 / 2 ^ m) 0) := by
    have hrec := unitRight_recurrence counterexF (fun v _ ↦ counterexF_antisymm v)
    intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_self, subdivIterFrom_of_lt _ _ _ (by norm_num : 0 < 1)]
      have ha1 : (-1 : ℝ) ^ (1 + 1) * counterexF (mkR2 (1 / 2 ^ 1) 0) = 1 := by
        rw [counterexF_def]; norm_num
      have hb1 : (-1 : ℝ) ^ 1 * counterexF (mkR2 (2 / 2 ^ 1) 0) = 1 / 2 := by
        rw [counterexF_def]; norm_num
      rw [ha1, hb1]; norm_num
    | succ d ih =>
      have h1d : 1 ≤ 1 + d := by omega
      obtain ⟨hb0, hba, hpow⟩ := ih h1d; obtain ⟨ha_s, hb_s, _⟩ := hrec.2 (1 + d) h1d
      dsimp only at ha_s hb_s; rw [show 1 + (d + 1) = (1 + d) + 1 by omega] at *
      refine ⟨by rw [hb_s]; linarith, by rw [ha_s, hb_s]; linarith, ?_⟩
      rw [ha_s, show (1 + d) + 1 - 1 = (1 + d - 1) + 1 by omega, pow_succ]; nlinarith
  have hbound1 : ∀ m : ℕ, 1 ≤ m → (13 / 10 : ℝ) ^ (m - 1) ≤
      |subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (m - 1) counterexF
        (mkR2 (1 / 2 ^ m) 0)| := fun m hm ↦ by
    obtain ⟨_, _, hpow⟩ := hcone_unscaled m hm
    calc (13 / 10 : ℝ) ^ (m - 1)
        ≤ |(-1 : ℝ) ^ (m + 1) * subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1
            (m - 1) counterexF (mkR2 (1 / 2 ^ m) 0)| := le_trans hpow (le_abs_self _)
      _ = |subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 (m - 1) counterexF
            (mkR2 (1 / 2 ^ m) 0)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hneg1 : ¬ ∃ D : ℝ, 1 ≤ D ∧ ∀ (k₁ k : ℕ), k₁ ≤ k →
      ∀ v ∈ (iterRefine unitRightTriangulation (k + 1)).vertices,
        |subdivIterFrom unitRightTriangulation counterexW (31 / 20) k₁ k counterexF v| ≤
          D * ((iterRefine unitRightTriangulation k₁).vertices.sup'
            (iterRefine_vertices_nonempty unitRightTriangulation k₁)
            (fun u ↦ |counterexF u|)) := by
    rintro ⟨D, hD1, hD⟩
    have hsup : ((iterRefine unitRightTriangulation 1).vertices.sup'
        (iterRefine_vertices_nonempty unitRightTriangulation 1)
        (fun u ↦ |counterexF u|)) ≤ 40 := Finset.sup'_le _ _ fun u _ ↦ counterexF_abs_le u
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 13 / 10)) (D * 40 + 1)
    let k := max N 1
    have hmem : mkR2 (1 / 2 ^ (k + 1)) 0 ∈ (iterRefine unitRightTriangulation (k + 1)).vertices :=
      (mem_iterRefine_unitRight_iff (k + 1) _).mpr ⟨1, 0, Nat.one_le_two_pow, by simp⟩
    have hstep := hD 1 k (le_max_right N 1) (mkR2 (1 / 2 ^ (k + 1)) 0) hmem
    have hb := hbound1 (k + 1) (by omega); simp only [Nat.add_sub_cancel] at hb
    linarith [hstep.trans (mul_le_mul_of_nonneg_left hsup (by linarith)), hN k (le_max_left N 1)]
  have hneg_scaled : ∀ (h : ℝ) (hh : 0 < h), h ≤ 1 →
      ¬ ∃ D : ℝ, 1 ≤ D ∧ ∀ (k₁ k : ℕ), k₁ ≤ k →
        ∀ v ∈ (iterRefine (scaleTriangulation h hh unitRightTriangulation) (k + 1)).vertices,
          |subdivIterFrom (scaleTriangulation h hh unitRightTriangulation) counterexW
            (h * (31 / 20)) k₁ k counterexF v| ≤
            D * ((iterRefine (scaleTriangulation h hh unitRightTriangulation) k₁).vertices.sup'
              (iterRefine_vertices_nonempty _ k₁) (fun u ↦ |counterexF u|)) := by
    intro h hh hh1 ⟨D, hD1, hD⟩
    let fh : R2 → ℝ := fun u ↦ counterexF (h • u)
    have hrec := unitRight_recurrence fh (fun v _ ↦ by
      dsimp [fh]; rw [show h • swapR2 v = mkR2 ((h • v) 1) ((h • v) 0) by
        ext c; fin_cases c <;> simp [swapR2]]
      exact counterexF_antisymm (h • v))
    let seq := fun m ↦ subdivIterFrom unitRightTriangulation counterexW (31 / 20) 1 m fh
    let a := fun m ↦ (-1 : ℝ) ^ (m + 1) * seq (m - 1) (mkR2 (1 / 2 ^ m) 0)
    let b := fun m ↦ (-1 : ℝ) ^ m * seq (m - 1) (mkR2 (2 / 2 ^ m) 0)
    have hphi : ∀ m : ℕ, 1 ≤ m →
        a m + (1 / 2 : ℝ) * b m = (8233 / 5601 : ℝ) ^ (m - 1) * (a 1 + (1 / 2 : ℝ) * b 1) := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero => simp
      | succ d ih =>
        have h1d : 1 ≤ 1 + d := by omega
        obtain ⟨_, _, hstep⟩ := hrec.2 (1 + d) h1d
        rw [show 1 + (d + 1) = (1 + d) + 1 by omega] at *
        rw [hstep, ih h1d, show (1 + d) + 1 - 1 = (1 + d - 1) + 1 by omega, pow_succ']; ring
    have hphi1 : a 1 + (1 / 2 : ℝ) * b 1 =
        h ^ 2 * (14 + 18 * h - 7 * h ^ 2) / (2 * (4 + h ^ 2) * (1 + h ^ 2)) := by
      dsimp [a, b, seq]
      simp only [subdivIterFrom_of_lt _ _ _ (by norm_num : 0 < 1), fh, counterexF_def,
        PiLp.smul_apply, smul_eq_mul, mkR2_apply_zero, mkR2_apply_one, pow_one, mul_zero]
      have hd1 : 4 + h ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + h ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hphi1_pos : 0 < a 1 + (1 / 2 : ℝ) * b 1 := by
      rw [hphi1]; exact div_pos (mul_pos (sq_pos_of_pos hh) (by nlinarith)) (by positivity)
    have hsup : ((iterRefine (scaleTriangulation h hh unitRightTriangulation) 1).vertices.sup'
        (iterRefine_vertices_nonempty _ 1) (fun u ↦ |counterexF u|)) ≤ 40 :=
      Finset.sup'_le _ _ fun u _ ↦ counterexF_abs_le u
    let B : ℝ := (3 / 2) * (D * 40) / (a 1 + (1 / 2 : ℝ) * b 1)
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8233 / 5601)) (B + 1)
    let n := max N 1
    have hphi_gt : (3 / 2 : ℝ) * (D * 40) < a (n + 1) + (1 / 2 : ℝ) * b (n + 1) := by
      rw [hphi (n + 1) (by omega), Nat.add_sub_cancel]
      have hm := mul_lt_mul_of_pos_right (show B < (8233 / 5601 : ℝ) ^ n by
        linarith [hN n (le_max_left N 1)]) hphi1_pos
      dsimp [B] at hm; rwa [div_mul_cancel₀ _ hphi1_pos.ne'] at hm
    have hmax_gt : D * 40 < max |a (n + 1)| |b (n + 1)| := by
      have h1 := le_trans (le_abs_self (a (n + 1))) (le_max_left _ |b (n + 1)|)
      have h2 := le_trans (le_abs_self (b (n + 1))) (le_max_right |a (n + 1)| _)
      linarith
    have hmem1 : h • mkR2 (1 / 2 ^ (n + 1)) 0 ∈
        (iterRefine (scaleTriangulation h hh unitRightTriangulation) (n + 1)).vertices := by
      rw [iterRefine_scaleTriangulation, vertices_scaleTriangulation]
      exact Finset.mem_image.mpr ⟨_, (mem_iterRefine_unitRight_iff (n + 1) _).mpr
        ⟨1, 0, Nat.one_le_two_pow, by simp⟩, rfl⟩
    have hmem2 : h • mkR2 (2 / 2 ^ (n + 1)) 0 ∈
        (iterRefine (scaleTriangulation h hh unitRightTriangulation) (n + 1)).vertices := by
      rw [iterRefine_scaleTriangulation, vertices_scaleTriangulation]
      exact Finset.mem_image.mpr ⟨_, (mem_iterRefine_unitRight_iff (n + 1) _).mpr
        ⟨2, 0, by calc 2 + 0 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega),
          by simp⟩, rfl⟩
    have ha_le : |a (n + 1)| ≤ D * 40 := by
      have hsc := hD 1 n (le_max_right N 1) _ hmem1; rw [subdivIterFrom_scale_invariant] at hsc
      rw [show |a (n + 1)| = |seq n (mkR2 (1 / 2 ^ (n + 1)) 0)| by
        dsimp [a]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]]
      exact hsc.trans (mul_le_mul_of_nonneg_left hsup (by linarith))
    have hb_le : |b (n + 1)| ≤ D * 40 := by
      have hsc := hD 1 n (le_max_right N 1) _ hmem2; rw [subdivIterFrom_scale_invariant] at hsc
      rw [show |b (n + 1)| = |seq n (mkR2 (2 / 2 ^ (n + 1)) 0)| by
        dsimp [b]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]]
      exact hsc.trans (mul_le_mul_of_nonneg_left hsup (by linarith))
    linarith [max_le ha_le hb_le]
  exact ⟨hbound1, hneg1, hneg_scaled⟩

end Papers.arxiv_2507_18976
