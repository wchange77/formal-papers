module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Kadu, Tristan van Leeuwen, K Joost
   Batenburg, "CoShaRP: a convex program for single-shot tomographic shape sensing",
   arXiv:2012.04551, https://arxiv.org/abs/2012.04551, DOI:
   https://doi.org/10.1088/1361-6420/ac1776. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2012_04551.Algorithm

/-!
# Verified Counterexamples to Compiled-Source Claims for CoShaRP

Self-contained counterexamples on canonical CoShaRP carriers (`HasRayCoverage`, `ShapeDictionary`,
`kSimplex`, `IsCosharpSolution`, `cosharpPDIter`, `waterFillResidual`, `activeIntervalIndices`,
`imageFormation`, and `Set.extremePoints`) certifying the four mathematical discrepancies in the
compiled source of Kadu, van Leeuwen, and Batenburg, "CoShaRP: a convex program for single-shot
tomographic shape sensing" (`arXiv:2012.04551`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04551.erratum_stepsize_not_convergent`: a single-ray, two-voxel CoShaRP
  instance ($A = \begin{pmatrix} 4 & -3 \end{pmatrix}$ with `HasRayCoverage A`, identity voxel
  dictionary $\boldsymbol{\Psi} = I_2$ realized by a compactly supported 2D `ShapeDictionary`,
  $\|A \boldsymbol{\Psi}\| = 5$, $\gamma = 1$, $\tau = 1/5$ satisfying
  $\gamma \tau = \|A \boldsymbol{\Psi}\|^{-1}$) admitting the unique solution
  $z^\star = (1/2, 1/2) \in \Delta_2^1$, for which `cosharpPDIter` from $((1, 0), (1))$ oscillates
  in a strict period-$2$ cycle $((1, 0), (1)) \leftrightarrow ((0, 1), (-1))$ and fails to
  converge.
* `Papers.arxiv_2012_04551.erratum_newton_deriv_sign`: on $\Delta_2^1$ ($K = 1$) at
  $x = (1/2, 1/2)$ and $\mu = 0$, the active ramp set has cardinality $|\mathcal{I}(0)| = 2$ away
  from all breakpoints, while `deriv (waterFillResidual x 1) 0 = -2 ≠ |I(0)|`.
* `Papers.arxiv_2012_04551.erratum_alg2_while_condition`: for $p = 2$, $K = 1$, $A = I_2$
  (`HasRayCoverage A`), and disjoint nonnegative unit basis shapes, the unedited loop guard
  $(s \le K) \vee (i \le p)$ remains `True` after exhausting all $p$ sorted indices and its
  $s \le K$ acceptance condition admits $2 > K$ shapes, whereas `imageFormation` ($s < K$ over
  `Fin p`) terminates in $p$ steps with count $1 \le K$.
* `Papers.arxiv_2012_04551.erratum_ksimplex_not_regular`: for $p = 5$ and $K = 2$, the
  $K$-simplex $\Delta_5^2$ is vertex-transitive under coordinate permutations yet its proper
  exposed coordinate facets $z_0 = 0$ and $z_0 = 1$ have $6 \ne 4$ extreme points (octahedral vs.
  tetrahedral) and are not affinely equivalent.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04551

open Filter Set Topology
open scoped NNReal RealInnerProductSpace Matrix

/-! ### 1. Primal–dual step-size bound counterexample -/

section StepsizeCounterexample

private noncomputable def erratumDict2D : ShapeDictionary 2 2 1 where
  shapes := ![radialHat2D (1 / 2), radialHat2D (1 / 2)]
  rotations := ![![rotMatrix2D 0], ![rotMatrix2D 0]]
  shifts := ![![0], ![!₂[(-3 : ℝ), 0]]]

private noncomputable def erratumVoxels2D : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, !₂[(3 : ℝ), 0]]

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma finProdFinEquiv_symm_zero :
    (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin 2).symm 0 = (0, 0) := by decide

private lemma finProdFinEquiv_symm_one :
    (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin 2).symm 1 = (1, 0) := by decide

private lemma erratumDict2D_voxelMatrix_entry (v j : Fin 2) :
    erratumDict2D.voxelMatrix erratumVoxels2D v
        ((finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin 2).symm j) = if v = j then 1 else 0 := by
  rw [ShapeDictionary.voxelMatrix_apply]
  fin_cases v <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [finProdFinEquiv_symm_zero, ShapeDictionary.atom_apply, rotoTranslate_apply]
    simp [erratumDict2D, erratumVoxels2D]
  · rw [finProdFinEquiv_symm_one, ShapeDictionary.atom_apply, rotoTranslate_apply]
    have hnorm : ‖(!₂[(-3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    suffices 1 ≤ ‖(!₂[(-3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ / (1 / 2) by
      simpa [erratumDict2D, erratumVoxels2D, radialHat2D_apply]
    rw [hnorm]; norm_num
  · rw [finProdFinEquiv_symm_zero, ShapeDictionary.atom_apply, rotoTranslate_apply]
    have hnorm : ‖(!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    suffices 1 ≤ ‖(!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ / (1 / 2) by
      simpa [erratumDict2D, erratumVoxels2D, radialHat2D_apply]
    rw [hnorm]; norm_num
  · rw [finProdFinEquiv_symm_one, ShapeDictionary.atom_apply, rotoTranslate_apply]
    have hzero : (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + !₂[(-3 : ℝ), 0] = 0 := by
      ext c; fin_cases c <;> simp
    simp [erratumDict2D, erratumVoxels2D, hzero]

/-- Concrete CoShaRP counterexample refuting convergence under the un-squared step-size condition
$\gamma \tau \le \|A \boldsymbol{\Psi}\|^{-1}$: for $A = \begin{pmatrix} 4 & -3 \end{pmatrix}$
(satisfying `HasRayCoverage A` since both voxel columns are nonzero) and identity voxel dictionary
$\boldsymbol{\Psi} = I_2$ realized by a compactly supported 2D `ShapeDictionary`, the composite
operator $M = A \boldsymbol{\Psi}$ has norm $\|M\| = 5$, step sizes $\gamma = 1$ and $\tau = 1/5$
satisfy $\gamma \tau = 1/5 = \|M\|^{-1}$ (while $\gamma \tau \|M\|^2 = 5 > 1$), and
$z^\star = (1/2, 1/2)$ is the unique CoShaRP solution on $\Delta_2^1$ for $y = (1/2)$, yet
`cosharpPDIter` initialized at $((1, 0), (1))$ alternates in a period-$2$ cycle between
$((1, 0), (1))$ and $((0, 1), (-1))$ and fails to converge to any limit. -/
theorem erratum_stepsize_not_convergent :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![(4 : ℝ), -3]
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (A * Ψ).toEuclideanLin.toContinuousLinearMap
    let y : EuclideanSpace ℝ (Fin 1) := !₂[(1 / 2 : ℝ)]
    let γ : ℝ≥0 := 1
    let τ : ℝ≥0 := 1 / 5
    let zStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 2]
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let u₀ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    HasRayCoverage A ∧
    (∃ (dict : ShapeDictionary 2 2 1) (voxels : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, Continuous (dict.shapes i) ∧ HasCompactSupport (dict.shapes i)) ∧
      Matrix.of (fun (v j : Fin 2) ↦
        dict.voxelMatrix voxels v ((finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin 2).symm j)) = Ψ ∧
      M = (dictionaryMeasurementMap A dict voxels).comp
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin 2)).symm.toContinuousLinearMap) ∧
    0 < γ ∧ 0 < τ ∧ ‖M‖ = 5 ∧
    (γ : ℝ) * (τ : ℝ) = ‖M‖⁻¹ ∧
    1 < (γ : ℝ) * (τ : ℝ) * ‖M‖ ^ 2 ∧
    (∀ z, IsCosharpSolution M y 1 z ↔ z = zStar) ∧
    (∀ k : ℕ,
      cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k) = (!₂[(1 : ℝ), 0], !₂[(1 : ℝ)]) ∧
      cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k + 1) = (!₂[(0 : ℝ), 1], !₂[(-1 : ℝ)])) ∧
    ∀ z : EuclideanSpace ℝ (Fin 2),
      ¬ Tendsto (fun t ↦ (cosharpPDIter M y 1 γ τ z₀ u₀ t).1) atTop (𝓝 z) := by
  intro A Ψ M y γ τ zStar z₀ u₀
  let z₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let u₁ : EuclideanSpace ℝ (Fin 1) := !₂[(-1 : ℝ)]
  have hcov : HasRayCoverage A := by
    rw [hasRayCoverage_iff]; intro j; fin_cases j <;> exact ⟨0, by norm_num [A]⟩
  have hM_apply : ∀ z : EuclideanSpace ℝ (Fin 2), M z 0 = 4 * z 0 - 3 * z 1 := fun z ↦ by
    simp [M, A, Ψ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring
  have hM_norm : ‖M‖ = 5 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound M (by norm_num) fun z ↦ ?_) ?_
    · have hsq : ‖M z‖ ^ 2 ≤ (5 * ‖z‖) ^ 2 := by
        rw [norm_fin1_eq_abs (M z), hM_apply z, sq_abs, mul_pow,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (3 * z 0 + 4 * z 1)]
      exact Real.le_sqrt_of_sq_le hsq |>.trans_eq
        (Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg z)))
    · let w : EuclideanSpace ℝ (Fin 2) := !₂[(4 / 5 : ℝ), -3 / 5]
      have hw_norm : ‖w‖ = 1 := by
        rw [← Real.sqrt_sq zero_le_one, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        congr 1; simp [w]; norm_num
      have hMw_norm : ‖M w‖ = 5 := by rw [norm_fin1_eq_abs (M w), hM_apply w]; simp [w]; norm_num
      have hle := M.le_opNorm w; rwa [hw_norm, mul_one, hMw_norm] at hle
  have hMadj : ∀ u : EuclideanSpace ℝ (Fin 1), M.adjoint u = !₂[4 * u 0, -3 * u 0] := fun u ↦ by
    apply ext_inner_right ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, hM_apply z]
    simp; ring
  have hstep0 : cosharpPDStep M y 1 γ τ (z₀, u₀) = (z₁, u₁) := by
    have harg1 : z₀ - (γ : ℝ) • M.adjoint u₀ = !₂[(-3 : ℝ), 3] := by
      rw [hMadj u₀]; ext i; fin_cases i <;> simp [z₀, u₀, γ]; norm_num
    have hsum1 : BoxProjection.waterFillSum (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
        !₂[(-3 : ℝ), 3] 2 = 1 := by
      simp [BoxProjection.waterFillSum_def, BoxProjection.waterFillVec_apply, Fin.sum_univ_two]
      norm_num
    have hfst : (cosharpPDStep M y 1 γ τ (z₀, u₀)).1 = z₁ := by
      rw [cosharpPDStep_fst, harg1,
        ← BoxProjection.waterFillVec_eq_boxSimplexProj (fun _ ↦ zero_le_one) hsum1]
      ext i; fin_cases i <;> simp [BoxProjection.waterFillVec_apply, z₁] <;> norm_num
    refine Prod.ext hfst ?_
    have hsnd := cosharpPDStep_snd_eq_div_max M y 1 γ τ (z₀, u₀); dsimp only at hsnd
    rw [hsnd, hfst]
    have hw : u₀ - (τ : ℝ) • (M (z₀ - (2 : ℝ) • z₁) + y) = !₂[(-11 / 10 : ℝ)] := by
      ext i; rw [Subsingleton.elim i 0]
      simp [PiLp.sub_apply, hM_apply, z₀, z₁, u₀, y, τ]; norm_num
    rw [hw, norm_fin1_eq_abs !₂[(-11 / 10 : ℝ)]]
    ext i; rw [Subsingleton.elim i 0]; simp [u₁]; norm_num
  have hstep1 : cosharpPDStep M y 1 γ τ (z₁, u₁) = (z₀, u₀) := by
    have harg1 : z₁ - (γ : ℝ) • M.adjoint u₁ = !₂[(4 : ℝ), -2] := by
      rw [hMadj u₁]; ext i; fin_cases i <;> simp [z₁, u₁, γ]; norm_num
    have hsum1 : BoxProjection.waterFillSum (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
        !₂[(4 : ℝ), -2] 3 = 1 := by
      simp [BoxProjection.waterFillSum_def, BoxProjection.waterFillVec_apply, Fin.sum_univ_two]
      norm_num
    have hfst : (cosharpPDStep M y 1 γ τ (z₁, u₁)).1 = z₀ := by
      rw [cosharpPDStep_fst, harg1,
        ← BoxProjection.waterFillVec_eq_boxSimplexProj (fun _ ↦ zero_le_one) hsum1]
      ext i; fin_cases i <;> simp [BoxProjection.waterFillVec_apply, z₀] <;> norm_num
    refine Prod.ext hfst ?_
    have hsnd := cosharpPDStep_snd_eq_div_max M y 1 γ τ (z₁, u₁); dsimp only at hsnd
    rw [hsnd, hfst]
    have hw : u₁ - (τ : ℝ) • (M (z₁ - (2 : ℝ) • z₀) + y) = !₂[(11 / 10 : ℝ)] := by
      ext i; rw [Subsingleton.elim i 0]
      simp [PiLp.sub_apply, hM_apply, z₀, z₁, u₁, y, τ]; norm_num
    rw [hw, norm_fin1_eq_abs !₂[(11 / 10 : ℝ)]]
    ext i; rw [Subsingleton.elim i 0]; simp [u₀]; norm_num
  have hcycle : ∀ k : ℕ, cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k) = (z₀, u₀) ∧
      cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k + 1) = (z₁, u₁) := fun k ↦ by
    induction k with
    | zero => exact ⟨by simp, by simp [hstep0]⟩
    | succ s ih =>
      have heven : cosharpPDIter M y 1 γ τ z₀ u₀ (2 * (s + 1)) = (z₀, u₀) := by
        rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, cosharpPDIter_succ, ih.2, hstep1]
      exact ⟨heven, by rw [cosharpPDIter_succ, heven, hstep0]⟩
  have hzStar_mem : zStar ∈ kSimplex 2 1 := mem_kSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [zStar] <;> norm_num,
      by simp [zStar, Fin.sum_univ_two]; norm_num⟩
  have hMzStar : M zStar = y := by
    ext i; rw [Subsingleton.elim i 0, hM_apply]; simp [zStar, y]; norm_num
  have hinj : ∀ z ∈ kSimplex 2 1, M z = y → z = zStar := fun z hz hMz ↦ by
    rw [mem_kSimplex_iff, Fin.sum_univ_two] at hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hMz
    rw [hM_apply] at h0; simp only [y, Matrix.cons_val_zero] at h0
    ext i; fin_cases i <;> simp [zStar] <;> linarith [hz.2]
  have huniq := isCosharpSolution_of_eq_and_inj hzStar_mem hMzStar hinj
  refine ⟨hcov, ?_, by norm_num [γ], by norm_num [τ], hM_norm,
    by rw [hM_norm]; push_cast [γ, τ]; norm_num,
    by rw [hM_norm]; push_cast [γ, τ]; norm_num,
    fun z ↦ ⟨huniq.2 z, fun h ↦ h ▸ huniq.1⟩, hcycle, fun zLim htend ↦ ?_⟩
  · let eqv : Fin 2 × Fin 1 ≃ Fin 2 := finProdFinEquiv
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv
    refine ⟨erratumDict2D, erratumVoxels2D,
      fun i ↦ by fin_cases i <;>
        exact ⟨continuous_radialHat2D _, hasCompactSupport_radialHat2D (by norm_num)⟩,
      by ext v j; rw [Matrix.of_apply, erratumDict2D_voxelMatrix_entry]
         simp [Ψ, Matrix.one_apply],
      ?_⟩
    have hΨ_col : ∀ w : EuclideanSpace ℝ (Fin 2),
        (erratumDict2D.voxelMatrix erratumVoxels2D).toEuclideanLin.toContinuousLinearMap
          (e.symm w) = w := fun w ↦ by
      ext v
      have hmul :
          (erratumDict2D.voxelMatrix erratumVoxels2D).toEuclideanLin.toContinuousLinearMap
            (e.symm w) v =
          ∑ idx : Fin 2 × Fin 1,
            erratumDict2D.voxelMatrix erratumVoxels2D v idx * (e.symm w) idx := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hmul, ← eqv.symm.sum_comp]
      have hterm : ∀ j : Fin 2,
          erratumDict2D.voxelMatrix erratumVoxels2D v (eqv.symm j) *
            (e.symm w) (eqv.symm j) = (if v = j then 1 else 0) * w j := fun j ↦ by
        rw [erratumDict2D_voxelMatrix_entry]; congr 1
        simp [e, LinearIsometryEquiv.piLpCongrLeft_symm]
      simp_rw [hterm]; simp
    ext w i
    have hMw : ((dictionaryMeasurementMap A erratumDict2D erratumVoxels2D).comp
        e.symm.toContinuousLinearMap) w = A.toEuclideanLin.toContinuousLinearMap w := by
      rw [show ((dictionaryMeasurementMap A erratumDict2D erratumVoxels2D).comp
          e.symm.toContinuousLinearMap) w =
        dictionaryMeasurementMap A erratumDict2D erratumVoxels2D (e.symm w) from rfl,
        dictionaryMeasurementMap_apply, hΨ_col w]
    change M w i = ((dictionaryMeasurementMap A erratumDict2D erratumVoxels2D).comp
      e.symm.toContinuousLinearMap) w i
    rw [hMw]; simp [M, Ψ]
  · have heven_tend : Tendsto (fun k : ℕ ↦ (cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k)).1)
        atTop (𝓝 zLim) := htend.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
    have hodd_tend : Tendsto (fun k : ℕ ↦ (cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k + 1)).1)
        atTop (𝓝 zLim) := htend.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
    rw [show (fun k : ℕ ↦ (cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k)).1) = fun _ ↦ z₀ from
      funext fun k ↦ congrArg Prod.fst (hcycle k).1] at heven_tend
    rw [show (fun k : ℕ ↦ (cosharpPDIter M y 1 γ τ z₀ u₀ (2 * k + 1)).1) = fun _ ↦ z₁ from
      funext fun k ↦ congrArg Prod.fst (hcycle k).2] at hodd_tend
    have hz01 : z₀ = z₁ := (tendsto_nhds_unique tendsto_const_nhds heven_tend).trans
      (tendsto_nhds_unique hodd_tend tendsto_const_nhds)
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz01; simp [z₀, z₁] at hc

end StepsizeCounterexample

/-! ### 2. Water-filling Newton derivative sign counterexample -/

section NewtonDerivCounterexample

/-- Concrete counterexample on $\Delta_2^1$ ($K = 1$) refuting the un-negated derivative formula
$\phi'(\mu) = |\mathcal{I}(\mu)|$ for the non-increasing water-filling dual residual: at
$x = (1/2, 1/2)$ and $\mu = 0$, the feasible set `kSimplex 2 1` is nonempty, $\mu = 0$ avoids all
breakpoints $\{x_i, x_i - 1\}$ with $|\mathcal{I}(0)| = 2$, and the true derivative is
`deriv (waterFillResidual x 1) 0 = -2 ≠ |I(0)|`. -/
theorem erratum_newton_deriv_sign :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 2]
    let K : ℝ := (1 : ℕ)
    let μ : ℝ := 0
    (kSimplex 2 K).Nonempty ∧
    waterFillResidual x K μ = 0 ∧
    (activeIntervalIndices x μ).card = 2 ∧
    (∀ i : Fin 2, μ ≠ x i ∧ μ ≠ x i - 1) ∧
    HasDerivAt (waterFillResidual x K) (-2) μ ∧
    deriv (waterFillResidual x K) μ = -2 ∧
    deriv (waterFillResidual x K) μ ≠ ((activeIntervalIndices x μ).card : ℝ) := by
  intro x K μ
  have hact : activeIntervalIndices x μ = Finset.univ := by
    ext i; fin_cases i <;> simp [mem_activeIntervalIndices_iff, x, μ] <;> norm_num
  have hcard : (activeIntervalIndices x μ).card = 2 := by rw [hact, Finset.card_fin]
  have hreg : ∀ i : Fin 2, μ ≠ x i ∧ μ ≠ x i - 1 := by
    intro i; fin_cases i <;> simp [x, μ] <;> norm_num
  have hderivAt : HasDerivAt (waterFillResidual x K) (-2) μ := by
    simpa [hcard] using hasDerivAt_waterFillResidual x K μ hreg
  refine ⟨by rw [kSimplex_nonempty_iff]; simp [K],
    by simp [waterFillResidual_apply, Fin.sum_univ_two, x, K, μ]; norm_num,
    hcard, hreg, hderivAt, hderivAt.deriv, ?_⟩
  rw [hderivAt.deriv, hcard]; norm_num

end NewtonDerivCounterexample

/-! ### 3. Greedy image formation loop-guard counterexample -/

section Alg2WhileCounterexample

/-- Concrete CoShaRP counterexample ($p = 2$, $K = 1$, $A = I_2$ satisfying `HasRayCoverage A`,
and disjoint nonnegative basis shapes $\psi_0 = (1, 0)$, $\psi_1 = (0, 1)$) exhibiting both
failure modes of the unedited greedy image-formation guard $(s \le K) \vee (i \le p)$:
1. at $i = p = 2$ (and $i = p + 1 = 3$) with $s = 0 \le K$, the disjunction $(s \le K) \vee
   (i \le p)$ remains `True` after all $p$ sorted atom indices `Fin p` are exhausted (`¬ i < p`);
2. iterating the unedited $s \le K$ acceptance rule across `Fin p` accepts both $\psi_0$ and
   $\psi_1$, terminating at count $s = 2 > 1 = K$, whereas `imageFormation` ($s < K$ over `Fin p`)
   terminates in $p$ steps with count $1 \le K$. -/
theorem erratum_alg2_while_condition :
    let p : ℕ := 2
    let K : ℕ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      A.toEuclideanLin.toContinuousLinearMap
    let Ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    let z : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let uneditedStep : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℕ → EuclideanSpace ℝ (Fin 2) × ℕ :=
      fun idx st ↦
        if st.2 ≤ K ∧ ‖A_clm (st.1 + Ψ idx) - y‖ ≤ ‖A_clm st.1 - y‖ ∧ ⟪st.1, Ψ idx⟫ ≤ 0 then
          (st.1 + Ψ idx, st.2 + 1)
        else st
    let uneditedRun : EuclideanSpace ℝ (Fin 2) × ℕ :=
      Fin.foldl 2 (fun st i ↦ uneditedStep (sortDescIndices z i) st) (0, 0)
    HasRayCoverage A ∧
    (∀ idx v, 0 ≤ Ψ idx v) ∧
    ⟪Ψ 0, Ψ 1⟫ = 0 ∧
    z ∈ kSimplex 2 (K : ℝ) ∧
    (((0 : ℕ) ≤ K ∨ p ≤ p) ∧ ¬ p < p) ∧
    (((0 : ℕ) ≤ K ∨ p + 1 ≤ p) ∧ ¬ p + 1 < p) ∧
    uneditedRun = (!₂[(1 : ℝ), 1], 2) ∧
    K < uneditedRun.2 ∧
    imageFormation A_clm Ψ y K z = (!₂[(1 : ℝ), 0], 1) ∧
    (imageFormation A_clm Ψ y K z).2 ≤ K := by
  intro p K A A_clm Ψ y z uneditedStep uneditedRun
  have hcov : HasRayCoverage A := by
    rw [hasRayCoverage_iff]; intro j; fin_cases j
    · exact ⟨0, by simp [A]⟩
    · exact ⟨1, by simp [A]⟩
  have hΨ_orth : ⟪Ψ 0, Ψ 1⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Ψ]
  have hAclm : ∀ x : EuclideanSpace ℝ (Fin 2), A_clm x = x := fun x ↦ by
    ext i; simp [A_clm, A, Matrix.toEuclideanLin]
  have hsort0 : sortDescIndices z 0 = 0 := by
    have hant := sortDescIndices_antitone z (by decide : (0 : Fin 2) ≤ 1)
    dsimp only at hant
    rcases Fin.eq_zero_or_eq_succ (sortDescIndices z 0) with h0 | ⟨j, hj⟩
    · exact h0
    · rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one] at hj
      have h1 : sortDescIndices z 1 = 0 := by
        rcases Fin.eq_zero_or_eq_succ (sortDescIndices z 1) with h10 | ⟨k, hk⟩
        · exact h10
        · rw [Subsingleton.elim k 0, Fin.succ_zero_eq_one] at hk
          exact absurd (hj.trans hk.symm)
            ((sortDescIndices z).injective.ne (by decide : (0 : Fin 2) ≠ 1))
      rw [hj, h1] at hant; simp [z] at hant; norm_num at hant
  have hsort1 : sortDescIndices z 1 = 1 := by
    rcases Fin.eq_zero_or_eq_succ (sortDescIndices z 1) with h10 | ⟨k, hk⟩
    · exact absurd (hsort0.trans h10.symm)
        ((sortDescIndices z).injective.ne (by decide : (0 : Fin 2) ≠ 1))
    · rwa [Subsingleton.elim k 0, Fin.succ_zero_eq_one] at hk
  have hres_step0 : ‖A_clm ((0 : EuclideanSpace ℝ (Fin 2)) + Ψ 0) - y‖ ≤
      ‖A_clm (0 : EuclideanSpace ℝ (Fin 2)) - y‖ := by
    rw [hAclm, hAclm, zero_add]
    have hsq : ‖Ψ 0 - y‖ ^ 2 ≤ ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp [Ψ, y]
    exact Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hres_step1 : ‖A_clm (!₂[(1 : ℝ), 0] + Ψ 1) - y‖ ≤ ‖A_clm !₂[(1 : ℝ), 0] - y‖ := by
    rw [hAclm, hAclm]
    have hsum_eq : !₂[(1 : ℝ), 0] + Ψ 1 = y := by ext i; fin_cases i <;> simp [Ψ, y]
    rw [hsum_eq, sub_self, norm_zero]; exact norm_nonneg _
  have hinner0 : ⟪(0 : EuclideanSpace ℝ (Fin 2)), Ψ 0⟫ ≤ 0 := by simp
  have hinner1 : ⟪!₂[(1 : ℝ), 0], Ψ 1⟫ ≤ 0 := by change ⟪Ψ 0, Ψ 1⟫ ≤ 0; rw [hΨ_orth]
  have huned : uneditedRun = (!₂[(1 : ℝ), 1], 2) := by
    change Fin.foldl 2 (fun st i ↦ uneditedStep (sortDescIndices z i) st) (0, 0) = _
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    change uneditedStep (sortDescIndices z 1) (uneditedStep (sortDescIndices z 0) (0, 0)) = _
    rw [hsort0, hsort1]
    have hs1 : uneditedStep 0 (0, 0) = (!₂[(1 : ℝ), 0], 1) := by
      dsimp only [uneditedStep]
      have hc0 : (0 : ℕ) ≤ K ∧
          ‖A_clm ((0 : EuclideanSpace ℝ (Fin 2)) + Ψ 0) - y‖ ≤ ‖A_clm 0 - y‖ ∧
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), Ψ 0⟫ ≤ 0 := ⟨by omega, hres_step0, hinner0⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc0 h, zero_add]; rfl
    rw [hs1]; dsimp only [uneditedStep]
    have hc1 : (1 : ℕ) ≤ K ∧ ‖A_clm (!₂[(1 : ℝ), 0] + Ψ 1) - y‖ ≤ ‖A_clm !₂[(1 : ℝ), 0] - y‖ ∧
        ⟪!₂[(1 : ℝ), 0], Ψ 1⟫ ≤ 0 := ⟨by omega, hres_step1, hinner1⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h]
    refine Prod.ext (by ext i; fin_cases i <;> simp [Ψ]) rfl
  have hrep : imageFormation A_clm Ψ y K z = (!₂[(1 : ℝ), 0], 1) := by
    rw [imageFormation_apply, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    change imageFormationStep A_clm Ψ y K (sortDescIndices z 1)
      (imageFormationStep A_clm Ψ y K (sortDescIndices z 0) (0, 0)) = _
    rw [hsort0, hsort1]
    have hs0 : imageFormationStep A_clm Ψ y K 0 (0, 0) = (!₂[(1 : ℝ), 0], 1) := by
      rw [imageFormationStep_apply]
      have hc0 : (0 : ℕ) < K ∧
          ‖A_clm ((0 : EuclideanSpace ℝ (Fin 2)) + Ψ 0) - y‖ ≤ ‖A_clm 0 - y‖ ∧
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), Ψ 0⟫ ≤ 0 := ⟨by omega, hres_step0, hinner0⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc0 h, zero_add]; rfl
    rw [hs0, imageFormationStep_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)]
  refine ⟨hcov, fun idx v ↦ by fin_cases idx <;> fin_cases v <;> simp [Ψ], hΨ_orth,
    mem_kSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [z], by simp [z, K, Fin.sum_univ_two]⟩,
    ⟨Or.inl (by omega), by omega⟩, ⟨Or.inl (by omega), by omega⟩,
    huned, by rw [huned]; omega, hrep, by rw [hrep]⟩

end Alg2WhileCounterexample

/-! ### 4. Facet asymmetry of the $K$-simplex (non-regularity for $p = 5$, $K = 2$) -/

section KSimplexNonRegularCounterexample

private lemma affineEquiv_image_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (s : Set E) :
    e '' Set.extremePoints ℝ s = Set.extremePoints ℝ (e '' s) := by
  have himg_seg : ∀ x y : E, e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) := fun x y ↦ by
    simpa using image_openSegment ℝ e.toAffineMap x y
  ext b; obtain ⟨a, rfl⟩ := e.surjective b
  rw [e.injective.mem_set_image, mem_extremePoints, mem_extremePoints, e.injective.mem_set_image]
  refine and_congr_right fun _ ↦ ⟨fun h x₁ hx₁ x₂ hx₂ hseg ↦ ?_, fun h x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  · obtain ⟨y₁, hy₁, rfl⟩ := hx₁; obtain ⟨y₂, hy₂, rfl⟩ := hx₂
    rw [← himg_seg, e.injective.mem_set_image] at hseg
    obtain ⟨rfl, rfl⟩ := h y₁ hy₁ y₂ hy₂ hseg; exact ⟨rfl, rfl⟩
  · have hseg' : e a ∈ openSegment ℝ (e x₁) (e x₂) :=
      (himg_seg x₁ x₂) ▸ Set.mem_image_of_mem e hseg
    obtain ⟨h1, h2⟩ :=
      h (e x₁) (Set.mem_image_of_mem e hx₁) (e x₂) (Set.mem_image_of_mem e hx₂) hseg'
    exact ⟨e.injective h1, e.injective h2⟩

/-- Concrete counterexample refuting regularity of the $K$-simplex $\Delta_p^K$ at $p = 5$,
$K = 2$: although $\Delta_5^2$ has $\binom{5}{2} = 10$ extreme points and is vertex-transitive
under Euclidean coordinate permutations (`BoxProjection.permLinearIsometry`), the supporting
functionals $z \mapsto 1 - z_0$ and $z \mapsto z_0$ cut out nonempty proper exposed coordinate
facets $F_0 = \Delta_5^2 \cap \{z \mid z_0 = 0\}$ and $F_1 = \Delta_5^2 \cap \{z \mid z_0 = 1\}$
having $6$ (octahedral) and $4$ (tetrahedral) extreme points respectively, so no affine
equivalence (and in particular no Euclidean symmetry) of $\mathbb{R}^5$ maps $F_0$ onto $F_1$. -/
theorem erratum_ksimplex_not_regular :
    let P : Set (EuclideanSpace ℝ (Fin 5)) := kSimplex 5 2
    let F₀ : Set (EuclideanSpace ℝ (Fin 5)) := P ∩ {z | z 0 = 0}
    let F₁ : Set (EuclideanSpace ℝ (Fin 5)) := P ∩ {z | z 0 = 1}
    (Set.extremePoints ℝ P).ncard = 10 ∧
    (∀ u ∈ Set.extremePoints ℝ P, ∀ v ∈ Set.extremePoints ℝ P,
      ∃ σ : Equiv.Perm (Fin 5), BoxProjection.permLinearIsometry σ u = v) ∧
    F₀.Nonempty ∧ F₀ ⊂ P ∧ IsExposed ℝ P F₀ ∧
    F₀ = {z ∈ P | ∀ w ∈ P, 1 - w 0 ≤ 1 - z 0} ∧
    F₁.Nonempty ∧ F₁ ⊂ P ∧ IsExposed ℝ P F₁ ∧
    F₁ = {z ∈ P | ∀ w ∈ P, w 0 ≤ z 0} ∧
    (Set.extremePoints ℝ P ∩ {z | z 0 = 0}).ncard = 6 ∧
    (Set.extremePoints ℝ P ∩ {z | z 0 = 1}).ncard = 4 ∧
    (Set.extremePoints ℝ F₀).ncard = 6 ∧
    (Set.extremePoints ℝ F₁).ncard = 4 ∧
    (Set.extremePoints ℝ P ∩ {z | z 0 = 0}).ncard ≠
      (Set.extremePoints ℝ P ∩ {z | z 0 = 1}).ncard ∧
    ¬ ∃ e : EuclideanSpace ℝ (Fin 5) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 5), e '' F₀ = F₁ := by
  intro P F₀ F₁
  let w₀ : EuclideanSpace ℝ (Fin 5) := !₂[(0 : ℝ), 1, 1, 0, 0]
  let w₁ : EuclideanSpace ℝ (Fin 5) := !₂[(1 : ℝ), 1, 0, 0, 0]
  have hw₀P : w₀ ∈ P := mem_kSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [w₀], by simp [w₀, Fin.sum_univ_five]; norm_num⟩
  have hw₁P : w₁ ∈ P := mem_kSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [w₁], by simp [w₁, Fin.sum_univ_five]; norm_num⟩
  have hF₀_ssub : F₀ ⊂ P := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun hEq ↦ by
    have hc : (1 : ℝ) = 0 := (hEq ▸ hw₁P : w₁ ∈ F₀).2; norm_num at hc⟩
  have hF₁_ssub : F₁ ⊂ P := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun hEq ↦ by
    have hc : (0 : ℝ) = 1 := (hEq ▸ hw₀P : w₀ ∈ F₁).2; norm_num at hc⟩
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin 5)) :=
    innerSL ℝ (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))
  have hl_apply : ∀ z : EuclideanSpace ℝ (Fin 5), l z = z 0 := fun z ↦ by
    simp [l, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hF₀_sup : F₀ = {z ∈ P | ∀ w ∈ P, 1 - w 0 ≤ 1 - z 0} := by
    ext z; simp only [F₀, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hzP, hz0⟩ ↦ ⟨hzP, fun w hwP ↦ by linarith [((mem_kSimplex_iff.mp hwP).1 0).1]⟩,
      fun ⟨hzP, hmax⟩ ↦ ⟨hzP, ?_⟩⟩
    have hle := hmax w₀ hw₀P; simp only [w₀, Matrix.cons_val_zero] at hle
    linarith [((mem_kSimplex_iff.mp hzP).1 0).1]
  have hF₁_sup : F₁ = {z ∈ P | ∀ w ∈ P, w 0 ≤ z 0} := by
    ext z; simp only [F₁, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hzP, hz1⟩ ↦ ⟨hzP, fun w hwP ↦ by linarith [((mem_kSimplex_iff.mp hwP).1 0).2]⟩,
      fun ⟨hzP, hmax⟩ ↦ ⟨hzP, ?_⟩⟩
    have hge := hmax w₁ hw₁P; simp only [w₁, Matrix.cons_val_zero] at hge
    linarith [((mem_kSimplex_iff.mp hzP).1 0).2]
  have hF₀_exp : IsExposed ℝ P F₀ := fun _ ↦ ⟨-l, by
    rw [hF₀_sup]; ext z; simp only [Set.mem_ofPred_eq, neg_apply, hl_apply]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  have hF₁_exp : IsExposed ℝ P F₁ := fun _ ↦ ⟨l, by
    rw [hF₁_sup]; ext z; simp only [Set.mem_ofPred_eq, hl_apply]⟩
  have hncard0 : (Set.extremePoints ℝ P ∩ {z | z 0 = 0}).ncard = 6 := by
    simpa [P, kSimplex_def] using
      BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_zero
  have hncard1 : (Set.extremePoints ℝ P ∩ {z | z 0 = 1}).ncard = 4 := by
    simpa [P, kSimplex_def] using
      BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_one
  have hext_F₀ : Set.extremePoints ℝ F₀ = Set.extremePoints ℝ P ∩ {z | z 0 = 0} := by
    rw [hF₀_exp.isExtreme.extremePoints_eq]; ext z; simp only [F₀, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨_, hz0⟩, hzE⟩ ↦ ⟨hzE, hz0⟩, fun ⟨hzE, hz0⟩ ↦ ⟨⟨hzE.1, hz0⟩, hzE⟩⟩
  have hext_F₁ : Set.extremePoints ℝ F₁ = Set.extremePoints ℝ P ∩ {z | z 0 = 1} := by
    rw [hF₁_exp.isExtreme.extremePoints_eq]; ext z; simp only [F₁, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨_, hz1⟩, hzE⟩ ↦ ⟨hzE, hz1⟩, fun ⟨hzE, hz1⟩ ↦ ⟨⟨hzE.1, hz1⟩, hzE⟩⟩
  have hncard_F₀ : (Set.extremePoints ℝ F₀).ncard = 6 := hext_F₀ ▸ hncard0
  have hncard_F₁ : (Set.extremePoints ℝ F₁).ncard = 4 := hext_F₁ ▸ hncard1
  refine ⟨by rw [show P = kSimplex 5 (2 : ℕ) by norm_num [P], ncard_extremePoints_kSimplex]
             decide,
    fun u hu v hv ↦ exists_permLinearIsometry_eq_of_mem_extremePoints_kSimplex
      (by rwa [show P = kSimplex 5 (2 : ℕ) by norm_num [P]] at hu)
      (by rwa [show P = kSimplex 5 (2 : ℕ) by norm_num [P]] at hv),
    ⟨w₀, hw₀P, by simp [w₀]⟩, hF₀_ssub, hF₀_exp, hF₀_sup, ⟨w₁, hw₁P, by simp [w₁]⟩, hF₁_ssub,
    hF₁_exp, hF₁_sup, hncard0, hncard1, hncard_F₀, hncard_F₁,
    by rw [hncard0, hncard1]; decide, ?_⟩
  rintro ⟨e, he⟩
  have himg : e '' Set.extremePoints ℝ F₀ = Set.extremePoints ℝ F₁ := by
    rw [affineEquiv_image_extremePoints, he]
  have hcard_eq : (Set.extremePoints ℝ F₀).ncard = (Set.extremePoints ℝ F₁).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  rw [hncard_F₀, hncard_F₁] at hcard_eq; omega

end KSimplexNonRegularCounterexample

end Papers.arxiv_2012_04551

end
end
