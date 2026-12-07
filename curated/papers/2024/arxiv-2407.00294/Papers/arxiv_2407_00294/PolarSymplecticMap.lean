module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qing He and Wei Cai,
"Deep Neural Networks with Symplectic Preservation Properties", arXiv:2407.00294 (v1),
https://arxiv.org/abs/2407.00294v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00294.SymplectoNet
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Nonlinear Symplectic Mapping and Five-Block SymplectoNet Architecture

This module formalizes the mathematical properties of the polar nonlinear transformation and the
five-layer SymplectoNet architecture studied in Section 5.1 of He and Cai
(`arXiv:2407.00294v1`, lines 379–432):

1. **Polar symplectic transformation (`polarMap`, `polarSymplecticMap`)**:
   - The nonlinear coordinate transformation $(q, p) \mapsto (\sqrt{2q}\cos p, \sqrt{2q}\sin p)$
     on $\mathbb{R}^2$ and on $1$-degree-of-freedom phase space
     $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1) \times
     \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$.
   - Smoothness ($C^\infty$) on the open right half-plane $\{ (q, p) \mid 0 < q \}$, exact
     Jacobian determinant $\det J(q, p) = \cos^2 p + \sin^2 p = 1$, symplectic matrix condition
     $J(q, p)^\top \Omega J(q, p) = \Omega$, and pointwise symplecticity
     `isSymplecticAt_polarSymplecticMap` for every $q > 0$.
2. **Coordinate singularity at $q = 0$**:
   - Non-differentiability of `polarMap` at $(0, 0)$ (`not_differentiableAt_polarMap_zero`),
     explaining the boundary singularity along $q = 0$ noted in Figure 4.
3. **Domain injectivity dichotomy**:
   - Periodicity in $p$ with period $2\pi$ (`polarMap_periodic_p`), failure of injectivity on
     $[0, 1] \times [0, 2\pi]$ and $[1/2, 3/2] \times [0, 2\pi]$, and resulting obstruction that
     no globally invertible `SpNN 1` can match `polarSymplecticMap` on any domain containing
     both $(q, 0)$ and $(q, 2\pi)$.
   - Strict injectivity of `polarMap` on $\{ q \mid 0 < q \} \times [0, 2\pi)$ and in particular
     on $[1/2, 3/2] \times [0, 3\pi/2]$ (`injOn_polarMap_halfPlane`,
     `injOn_polarMap_annularSector`).
4. **Five-block SymplectoNet architecture (`fiveBlockSpNN`)**:
   - Composition $\mathrm{qSh}_{F_1} \circ \mathrm{pSh}_{G_1} \circ \mathrm{St}_\Phi \circ
     \mathrm{qSh}_{F_2} \circ \mathrm{pSh}_{G_2}$, its explicit inverse, global symplecticity,
     and `Real.tanh`-activated `ANNSpNN` instantiation with hidden layer widths `(20, 10)` and
     `(10)` (`exists_fiveBlockANNSpNN_tanh`).

## Main declarations

- `polarMap`, `polarSymplecticMap`, `contDiffAt_polarMap`, `contDiffAt_polarSymplecticMap`,
  `isSymplecticAt_polarSymplecticMap`, `det_phaseJacobian_polarSymplecticMap_eq_one`.
- `not_differentiableAt_polarMap_zero`.
- `polarMap_periodic_p`, `not_injOn_polarMap_Icc_two_pi`, `no_spNN_eq_polarSymplecticMap_two_pi`,
  `injOn_polarMap_halfPlane`, `injOn_polarMap_annularSector`.
- `fiveBlockSpNN`, `fiveBlockSpNN_eval`, `fiveBlockSpNN_inv`, `isSymplecticMap_fiveBlockSpNN`,
  `exists_fiveBlockANNSpNN_tanh`.

## Source correspondence

- `main.tex` (`arXiv:2407.00294v1`):
  - Section 5.1, Eq. (30) (lines 382–385): `polarMap`,
    `polarSymplecticMap`, `isSymplecticAt_polarSymplecticMap`,
    `det_phaseJacobian_polarSymplecticMap_eq_one`.
  - Section 5.1, Figure 4 caption & lines 427–432:
    `not_differentiableAt_polarMap_zero`, `not_injOn_polarMap_Icc_two_pi`,
    `no_spNN_eq_polarSymplecticMap_two_pi`, `injOn_polarMap_halfPlane`,
    `injOn_polarMap_annularSector`.
  - Section 5.1 (lines 385–389): five-block architecture
    $\mathrm{qSh}_{F_1} \circ \mathrm{pSh}_{G_1} \circ \mathrm{St}_\Phi \circ
    \mathrm{qSh}_{F_2} \circ \mathrm{pSh}_{G_2}$ (`fiveBlockSpNN`, `exists_fiveBlockANNSpNN_tanh`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff Gradient InnerProductSpace Manifold

namespace Papers.arxiv_2407_00294

/-! ### Polar Nonlinear Symplectic Mapping -/

section PolarMap

/-- Polar nonlinear coordinate map $(q, p) \mapsto (\sqrt{2q}\cos p, \sqrt{2q}\sin p)$ on
$\mathbb{R} \times \mathbb{R}$. -/
@[expose]
noncomputable def polarMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (2 * z.1) * Real.cos z.2, Real.sqrt (2 * z.1) * Real.sin z.2)

/-- Definitional equation for `polarMap`. -/
lemma polarMap_def (z : ℝ × ℝ) :
    polarMap z = (Real.sqrt (2 * z.1) * Real.cos z.2, Real.sqrt (2 * z.1) * Real.sin z.2) := rfl

/-- First coordinate of `polarMap`: $Q = \sqrt{2q}\cos p$. -/
@[simp, grind =]
lemma polarMap_fst (z : ℝ × ℝ) :
    (polarMap z).1 = Real.sqrt (2 * z.1) * Real.cos z.2 := rfl

/-- Second coordinate of `polarMap`: $P = \sqrt{2q}\sin p$. -/
@[simp, grind =]
lemma polarMap_snd (z : ℝ × ℝ) :
    (polarMap z).2 = Real.sqrt (2 * z.1) * Real.sin z.2 := rfl

/-- Phase-space lift of `polarMap` on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$. -/
@[expose]
noncomputable def polarSymplecticMap
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 (fun _ : Fin 1 ↦ (polarMap (z.1.ofLp 0, z.2.ofLp 0)).1),
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (polarMap (z.1.ofLp 0, z.2.ofLp 0)).2))

/-- First coordinate of `polarSymplecticMap`. -/
@[simp, grind =]
lemma polarSymplecticMap_fst_apply
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (polarSymplecticMap z).1.ofLp 0 =
      Real.sqrt (2 * z.1.ofLp 0) * Real.cos (z.2.ofLp 0) := rfl

/-- Second coordinate of `polarSymplecticMap`. -/
@[simp, grind =]
lemma polarSymplecticMap_snd_apply
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (polarSymplecticMap z).2.ofLp 0 =
      Real.sqrt (2 * z.1.ofLp 0) * Real.sin (z.2.ofLp 0) := rfl

/-- Smoothness ($C^\infty$) of `polarMap` at every point `(q, p)` in the open half-plane `0 < q`. -/
theorem contDiffAt_polarMap {z : ℝ × ℝ} (hq : 0 < z.1) :
    ContDiffAt ℝ ∞ polarMap z := by
  have h2q : 2 * z.1 ≠ 0 := by linarith
  have hsqrt_eq : (fun w : ℝ × ℝ ↦ Real.sqrt (2 * w.1)) =
      fun w : ℝ × ℝ ↦ (2 * w.1) ^ (1 / 2 : ℝ) :=
    funext fun w ↦ Real.sqrt_eq_rpow (2 * w.1)
  have hsqrt : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ Real.sqrt (2 * w.1)) z := by
    rw [hsqrt_eq]
    exact ((contDiff_const.mul contDiff_fst).contDiffAt).rpow_const_of_ne h2q
  have hcos : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ Real.cos w.2) z :=
    (Real.contDiff_cos.comp contDiff_snd).contDiffAt
  have hsin : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ Real.sin w.2) z :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffAt
  exact (hsqrt.mul hcos).prodMk (hsqrt.mul hsin)

/-- Smoothness ($C^\infty$) of `polarSymplecticMap` at every phase-space point `z` with
`0 < z.1.ofLp 0`. -/
theorem contDiffAt_polarSymplecticMap
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hq : 0 < z.1.ofLp 0) :
    ContDiffAt ℝ ∞ polarSymplecticMap z := by
  let proj : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (ℝ × ℝ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).prod
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
  let embed : (ℝ × ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hcomp : polarSymplecticMap = fun w ↦ embed (polarMap (proj w)) := by
    funext w
    ext i <;> fin_cases i <;> rfl
  rw [hcomp]
  exact embed.contDiff.contDiffAt.comp z
    ((contDiffAt_polarMap hq).comp z proj.contDiff.contDiffAt)

private theorem hasFDerivAt_polarMap {z : ℝ × ℝ} (hq : 0 < z.1) :
    HasFDerivAt polarMap
      (((Real.cos z.2 / Real.sqrt (2 * z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (Real.sqrt (2 * z.1) * Real.sin z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((Real.sin z.2 / Real.sqrt (2 * z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.sqrt (2 * z.1) * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have h2q : 2 * z.1 ≠ 0 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * z.1) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x)) (1 / Real.sqrt (2 * z.1)) z.1 := by
    have hsqrt_eq : (fun x : ℝ ↦ Real.sqrt (2 * x)) = fun x : ℝ ↦ (2 * x) ^ (1 / 2 : ℝ) :=
      funext fun x ↦ Real.sqrt_eq_rpow (2 * x)
    rw [hsqrt_eq]
    have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl h2q)).comp z.1
      ((hasDerivAt_id z.1).const_mul 2)
    refine h1.congr_deriv ?_
    have hne : Real.sqrt (2 * z.1) ≠ 0 := hsqrt_pos.ne'
    have hrpow : (2 * z.1) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (2 * z.1))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith),
        ← Real.sqrt_eq_rpow]
    rw [hrpow]
    field_simp [hne]
  have hsqrt : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt (2 * w.1))
      ((1 / Real.sqrt (2 * z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hsqrt_deriv.hasFDerivAt.comp z hasFDerivAt_fst).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm])
  have hcos : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.cos w.2)
      ((-Real.sin z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    ((Real.hasDerivAt_cos z.2).hasFDerivAt.comp z hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm])
  have hsin : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sin w.2)
      ((Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    ((Real.hasDerivAt_sin z.2).hasFDerivAt.comp z hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm])
  have hfst : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt (2 * w.1) * Real.cos w.2)
      ((Real.cos z.2 / Real.sqrt (2 * z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (Real.sqrt (2 * z.1) * Real.sin z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hsqrt.mul hcos).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring)
  have hsnd : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt (2 * w.1) * Real.sin w.2)
      ((Real.sin z.2 / Real.sqrt (2 * z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sqrt (2 * z.1) * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hsqrt.mul hsin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring)
  exact hfst.prodMk hsnd

/-- **Pointwise symplecticity of the polar nonlinear mapping**: at every phase-space point
$z = (q, p)$ with $q > 0$, `polarSymplecticMap` preserves the standard symplectic form
($\mathrm{d}Q \wedge \mathrm{d}P = \mathrm{d}q \wedge \mathrm{d}p$). -/
theorem isSymplecticAt_polarSymplecticMap
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hq : 0 < z.1.ofLp 0) :
    IsSymplecticAt polarSymplecticMap z := by
  let proj : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (ℝ × ℝ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).prod
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
  let embed : (ℝ × ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hcomp : polarSymplecticMap = embed ∘ polarMap ∘ proj := by
    funext w
    ext i <;> fin_cases i <;> rfl
  have hf := embed.hasFDerivAt.comp z ((hasFDerivAt_polarMap hq).comp z proj.hasFDerivAt)
  rw [hcomp]
  refine ⟨hf.differentiableAt, fun u v ↦ ?_⟩
  rw [hf.fderiv, TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  set q := z.1.ofLp 0
  set p := z.2.ofLp 0
  have hsqrt_ne : Real.sqrt (2 * q) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have htrig : Real.cos p ^ 2 + Real.sin p ^ 2 = 1 := Real.cos_sq_add_sin_sq p
  simp only [embed, proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    EuclideanSpace.coe_proj, add_apply, sub_apply, smul_apply, smul_eq_mul, Real.inner_apply]
  calc
    (Real.cos p / Real.sqrt (2 * q) * u.1.ofLp 0 -
        Real.sqrt (2 * q) * Real.sin p * u.2.ofLp 0) *
      (Real.sin p / Real.sqrt (2 * q) * v.1.ofLp 0 +
        Real.sqrt (2 * q) * Real.cos p * v.2.ofLp 0) -
    (Real.sin p / Real.sqrt (2 * q) * u.1.ofLp 0 +
        Real.sqrt (2 * q) * Real.cos p * u.2.ofLp 0) *
      (Real.cos p / Real.sqrt (2 * q) * v.1.ofLp 0 -
        Real.sqrt (2 * q) * Real.sin p * v.2.ofLp 0)
      = (Real.cos p ^ 2 + Real.sin p ^ 2) *
          (u.1.ofLp 0 * v.2.ofLp 0 - u.2.ofLp 0 * v.1.ofLp 0) := by
        field_simp [hsqrt_ne]
        ring
    _ = u.1.ofLp 0 * v.2.ofLp 0 - u.2.ofLp 0 * v.1.ofLp 0 := by rw [htrig, one_mul]

/-- Volume preservation of `polarSymplecticMap` on the open half-plane `0 < q`:
$\det J(q, p) = 1$. -/
theorem det_phaseJacobian_polarSymplecticMap_eq_one
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hq : 0 < z.1.ofLp 0) :
    (phaseJacobian polarSymplecticMap z).det = 1 :=
  (isSymplecticAt_polarSymplecticMap hq).det_phaseJacobian_eq_one

end PolarMap

/-! ### Singularity at `q = 0` and Domain Injectivity Dichotomy -/

section SingularityAndInjectivity

/-- **Singularity at `q = 0`** (He & Cai, Figure 4):
`polarMap` is not differentiable at `(0, 0)` because $\frac{\sqrt{2t}}{t} = \sqrt{2/t} \to \infty$
as $t \to 0^+$. -/
theorem not_differentiableAt_polarMap_zero :
    ¬ DifferentiableAt ℝ polarMap (0, 0) := by
  intro h
  have hray : HasDerivAt (fun t : ℝ ↦ t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ)))
      ((1 : ℝ), (0 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).add_const
      ((0 : ℝ), (0 : ℝ))
  have h0pt : (0 : ℝ) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ)) = (0, 0) := by simp
  have hcomp :=
    (HasFDerivAt.comp (g := polarMap)
      (f := fun t : ℝ ↦ t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ))) (0 : ℝ)
      (h0pt ▸ h.hasFDerivAt) hray.hasFDerivAt).hasDerivAt
  have hfst := (hasFDerivAt_fst.comp (0 : ℝ) hcomp.hasFDerivAt).hasDerivAt
  have hfun : ((Prod.fst) ∘
      (polarMap ∘ fun t : ℝ ↦ t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ)))) =
      fun t : ℝ ↦ Real.sqrt (2 * t) := by
    funext t
    simp [polarMap]
  rw [hfun] at hfst
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, ContinuousLinearMap.coe_fst'] at hfst
  set c := (fderiv ℝ polarMap ((0 : ℝ) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ)))
    ((1 : ℝ), (0 : ℝ))).1
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds] at hfst
  have hev := hfst 1 zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let M : ℝ := |c| + 2
  have hM_pos : 0 < M := by positivity
  let t : ℝ := min (δ / 2) (1 / (2 * M ^ 2))
  have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_ne : t ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := ht_pos.ne'
  have hdist := hδ ht_lt_δ ht_ne
  simp only [slope_def_field, Real.sqrt_zero, mul_zero, sub_zero, Real.dist_eq] at hdist
  have hle_M : t ≤ 1 / (2 * M ^ 2) := min_le_right _ _
  have hsq_le : (M * t) ^ 2 ≤ 2 * t := by
    have hMt : M ^ 2 * t ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hle_M (sq_nonneg M)
      have h2 : M ^ 2 * (1 / (2 * M ^ 2)) = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    nlinarith
  have hsqrt_ge : M * t ≤ Real.sqrt (2 * t) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M * t)]
    exact Real.sqrt_le_sqrt hsq_le
  have hslope_ge : M ≤ Real.sqrt (2 * t) / t :=
    (le_div_iff₀ ht_pos).mpr hsqrt_ge
  have habs_ge : M - |c| ≤ |Real.sqrt (2 * t) / t - c| := by
    have htri : |Real.sqrt (2 * t) / t| - |c| ≤ |Real.sqrt (2 * t) / t - c| :=
      abs_sub_abs_le_abs_sub _ _
    have hpos_slope : 0 ≤ Real.sqrt (2 * t) / t := div_nonneg (Real.sqrt_nonneg _) ht_pos.le
    rw [abs_of_nonneg hpos_slope] at htri
    linarith
  linarith

/-- $2\pi$-periodicity of `polarMap` in the angle coordinate $p$. -/
@[simp, grind =]
theorem polarMap_periodic_p (q p : ℝ) :
    polarMap (q, p + 2 * Real.pi) = polarMap (q, p) := by
  simp [polarMap, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Failure of injectivity on $[0, 1] \times [0, 2\pi]$ and $[1/2, 3/2] \times [0, 2\pi]$
(He & Cai, Section 5.1, line 431). -/
theorem not_injOn_polarMap_Icc_two_pi {a b : ℝ} (hab : a ≤ b) :
    ¬ Set.InjOn polarMap (Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  intro hinj
  have hmem0 : (a, (0 : ℝ)) ∈ Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi) :=
    ⟨Set.left_mem_Icc.mpr hab, Set.left_mem_Icc.mpr (by positivity)⟩
  have hmem2pi : (a, 2 * Real.pi) ∈ Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi) :=
    ⟨Set.left_mem_Icc.mpr hab, Set.right_mem_Icc.mpr (by positivity)⟩
  have heq : polarMap (a, 0) = polarMap (a, 2 * Real.pi) := by
    simpa using (polarMap_periodic_p a 0).symm
  have hpt := hinj hmem0 hmem2pi heq
  have h0 := congrArg Prod.snd hpt
  linarith [Real.pi_pos]

/-- **Invertible neural network obstruction on $p \in [0, 2\pi]$**: because every SymplectoNet
`net : SpNN 1` is globally injective, no `SpNN 1` can match `polarSymplecticMap` on any domain
containing both $(q, 0)$ and $(q, 2\pi)$. -/
theorem no_spNN_eq_polarSymplecticMap_two_pi (net : SpNN 1) (q : ℝ) :
    let z₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ q), WithLp.toLp 2 (fun _ : Fin 1 ↦ 0))
    let z₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ q), WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * Real.pi))
    z₀ ≠ z₁ ∧
    polarSymplecticMap z₀ = polarSymplecticMap z₁ ∧
    (net.eval z₀ ≠ polarSymplecticMap z₀ ∨ net.eval z₁ ≠ polarSymplecticMap z₁) := by
  intro z₀ z₁
  have hne : z₀ ≠ z₁ := by
    intro h
    have hp := congrArg (fun w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      w.2.ofLp 0) h
    simp only [z₀, z₁] at hp
    linarith [Real.pi_pos]
  have hpolar : polarSymplecticMap z₀ = polarSymplecticMap z₁ := by
    ext i <;> fin_cases i <;>
      simp [z₀, z₁, polarSymplecticMap, Real.cos_two_pi, Real.sin_two_pi]
  refine ⟨hne, hpolar, ?_⟩
  by_cases h0 : net.eval z₀ = polarSymplecticMap z₀
  · right
    intro h1
    apply hne
    apply net.injective_eval
    rw [h0, h1, hpolar]
  · exact Or.inl h0

/-- **Strict injectivity of `polarMap` on $\{ q \mid 0 < q \} \times [0, 2\pi)$**:
polar symplectic coordinates uniquely determine $(q, p)$ whenever $q > 0$ and $p \in [0, 2\pi)$. -/
theorem injOn_polarMap_halfPlane :
    Set.InjOn polarMap ({q : ℝ | 0 < q} ×ˢ Set.Ico 0 (2 * Real.pi)) := by
  rintro ⟨q₁, p₁⟩ ⟨hq₁, hp₁_lo, hp₁_hi⟩ ⟨q₂, p₂⟩ ⟨hq₂, hp₂_lo, hp₂_hi⟩ heq
  dsimp at hq₁ hp₁_lo hp₁_hi hq₂ hp₂_lo hp₂_hi
  have hfst : Real.sqrt (2 * q₁) * Real.cos p₁ = Real.sqrt (2 * q₂) * Real.cos p₂ :=
    congrArg Prod.fst heq
  have hsnd : Real.sqrt (2 * q₁) * Real.sin p₁ = Real.sqrt (2 * q₂) * Real.sin p₂ :=
    congrArg Prod.snd heq
  have hsq : 2 * q₁ = 2 * q₂ := by
    have hsum :
        (Real.sqrt (2 * q₁) * Real.cos p₁) ^ 2 + (Real.sqrt (2 * q₁) * Real.sin p₁) ^ 2 =
          (Real.sqrt (2 * q₂) * Real.cos p₂) ^ 2 + (Real.sqrt (2 * q₂) * Real.sin p₂) ^ 2 := by
      rw [hfst, hsnd]
    have hlhs :
        (Real.sqrt (2 * q₁) * Real.cos p₁) ^ 2 + (Real.sqrt (2 * q₁) * Real.sin p₁) ^ 2 =
          2 * q₁ := by
      calc
        (Real.sqrt (2 * q₁) * Real.cos p₁) ^ 2 + (Real.sqrt (2 * q₁) * Real.sin p₁) ^ 2
          = Real.sqrt (2 * q₁) ^ 2 * (Real.cos p₁ ^ 2 + Real.sin p₁ ^ 2) := by ring
        _ = (2 * q₁) * 1 := by
          rw [Real.sq_sqrt (by linarith), Real.cos_sq_add_sin_sq]
        _ = 2 * q₁ := mul_one _
    have hrhs :
        (Real.sqrt (2 * q₂) * Real.cos p₂) ^ 2 + (Real.sqrt (2 * q₂) * Real.sin p₂) ^ 2 =
          2 * q₂ := by
      calc
        (Real.sqrt (2 * q₂) * Real.cos p₂) ^ 2 + (Real.sqrt (2 * q₂) * Real.sin p₂) ^ 2
          = Real.sqrt (2 * q₂) ^ 2 * (Real.cos p₂ ^ 2 + Real.sin p₂ ^ 2) := by ring
        _ = (2 * q₂) * 1 := by
          rw [Real.sq_sqrt (by linarith), Real.cos_sq_add_sin_sq]
        _ = 2 * q₂ := mul_one _
    linarith
  have hq_eq : q₁ = q₂ := by linarith
  subst hq_eq
  have hsqrt_ne : Real.sqrt (2 * q₁) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hcos : Real.cos p₁ = Real.cos p₂ := mul_left_cancel₀ hsqrt_ne hfst
  have hsin : Real.sin p₁ = Real.sin p₂ := mul_left_cancel₀ hsqrt_ne hsnd
  have hexp : Complex.exp ((p₁ : ℂ) * Complex.I) = Complex.exp ((p₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact congrArg₂ (fun x y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) hcos hsin
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : p₁ = p₂ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.add_im] at him
    linarith
  have hk_zero : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ (-1) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)
      linarith
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have hmul : (1 : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hk_ge (by positivity)
      linarith
  subst hk_zero
  simp only [Int.cast_zero, zero_mul, add_zero] at hk_real
  exact Prod.ext rfl hk_real

/-- Strict injectivity of `polarMap` on the experimental annular sector domain
$[1/2, 3/2] \times [0, 3\pi/2]$ (He & Cai, Section 5.1, line 429). -/
theorem injOn_polarMap_annularSector :
    Set.InjOn polarMap (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc 0 (3 * Real.pi / 2)) := by
  refine injOn_polarMap_halfPlane.mono ?_
  rintro ⟨q, p⟩ ⟨⟨hq_lo, _⟩, hp_lo, hp_hi⟩
  simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Ico] at hq_lo hp_lo hp_hi ⊢
  exact ⟨by linarith, hp_lo, by linarith [Real.pi_pos]⟩

end SingularityAndInjectivity

/-! ### Five-Block SymplectoNet Architecture (`Section 5.1`) -/

section FiveBlockArchitecture

/-- Five-block SymplectoNet architecture
$\mathrm{qSh}_{F_1} \circ \mathrm{pSh}_{G_1} \circ \mathrm{St}_\Phi \circ
\mathrm{qSh}_{F_2} \circ \mathrm{pSh}_{G_2}$ used in He & Cai, Section 5.1 (line 387). -/
@[expose]
def fiveBlockSpNN {n : ℕ}
    (F₁ G₁ Φ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ) : SpNN n :=
  ⟨[.qSh F₁, .pSh G₁, .st Φ, .qSh F₂, .pSh G₂]⟩

/-- Evaluation of `fiveBlockSpNN F₁ G₁ Φ F₂ G₂`. -/
@[simp, grind =]
theorem fiveBlockSpNN_eval {n : ℕ}
    (F₁ G₁ Φ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (fiveBlockSpNN F₁ G₁ Φ F₂ G₂).eval z =
      qShear F₁ (pShear G₁ (symplecticStretch Φ (qShear F₂ (pShear G₂ z)))) := rfl

/-- Explicit inverse of `fiveBlockSpNN F₁ G₁ Φ F₂ G₂` is
$\mathrm{pSh}_{-G_2} \circ \mathrm{qSh}_{-F_2} \circ \mathrm{St}_{-\Phi} \circ
\mathrm{pSh}_{-G_1} \circ \mathrm{qSh}_{-F_1}$. -/
@[simp, grind =]
theorem fiveBlockSpNN_inv {n : ℕ}
    (F₁ G₁ Φ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fiveBlockSpNN F₁ G₁ Φ F₂ G₂).inv =
      ⟨[.pSh (-G₂), .qSh (-F₂), .st (-Φ), .pSh (-G₁), .qSh (-F₁)]⟩ := rfl

/-- Global symplecticity of `fiveBlockSpNN` when all five potentials are $C^2$. -/
theorem isSymplecticMap_fiveBlockSpNN {n : ℕ}
    {F₁ G₁ Φ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₁ : ContDiff ℝ 2 F₁) (hG₁ : ContDiff ℝ 2 G₁) (hΦ : ContDiff ℝ 2 Φ)
    (hF₂ : ContDiff ℝ 2 F₂) (hG₂ : ContDiff ℝ 2 G₂) :
    IsSymplecticMap (fiveBlockSpNN F₁ G₁ Φ F₂ G₂).eval := by
  refine SpNN.isSymplecticMap_eval fun L hL ↦ ?_
  simp only [fiveBlockSpNN, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl
  · exact hF₁
  · exact hG₁
  · exact hΦ
  · exact hF₂
  · exact hG₂

/-- Concrete neural instantiation of the Section 5.1 five-block SymplectoNet architecture
for every positive configuration dimension `0 < n`: four `(n, 20, 10, 1)` dense networks
$F_1, G_1, F_2, G_2$ and one `(n, 10, 1)` dense network $\Phi$ with `Real.tanh` activation
form a `HasPosDims`, $C^\infty$, globally invertible symplectomorphism. -/
theorem exists_fiveBlockANNSpNN_tanh {n : ℕ} (hn : 0 < n) :
    ∃ net : ANNSpNN n,
      ∃ (F₁ G₁ Φ F₂ G₂ : NeuralNetwork.ANN)
        (hF₁_in : F₁.inDim = n) (hF₁_out : F₁.outDim = 1)
        (hG₁_in : G₁.inDim = n) (hG₁_out : G₁.outDim = 1)
        (hΦ_in : Φ.inDim = n) (hΦ_out : Φ.outDim = 1)
        (hF₂_in : F₂.inDim = n) (hF₂_out : F₂.outDim = 1)
        (hG₂_in : G₂.inDim = n) (hG₂_out : G₂.outDim = 1),
        net.layers =
          [.qSh F₁ hF₁_in hF₁_out, .pSh G₁ hG₁_in hG₁_out, .st Φ hΦ_in hΦ_out,
            .qSh F₂ hF₂_in hF₂_out, .pSh G₂ hG₂_in hG₂_out] ∧
        F₁.dims = [n, 20, 10, 1] ∧ G₁.dims = [n, 20, 10, 1] ∧
        Φ.dims = [n, 10, 1] ∧
        F₂.dims = [n, 20, 10, 1] ∧ G₂.dims = [n, 20, 10, 1] ∧
        net.HasPosDims ∧
        IsSymplecticMap (net.eval Real.tanh) ∧
        ∃ z, net.eval Real.tanh z ≠ z := by
  let i₀ : Fin n := ⟨0, hn⟩
  let W₁ : Matrix (Fin 20) (Fin n) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = i₀ then 1 else 0
  let W₂ : Matrix (Fin 10) (Fin 20) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  let W₃ : Matrix (Fin 1) (Fin 10) ℝ := Matrix.of fun _ c ↦ if c = 0 then 1 else 0
  let annF₁ : NeuralNetwork.ANN :=
    ⟨n, 1,
      NeuralNetwork.ANNChain.cons ⟨W₁, 0⟩
        (NeuralNetwork.ANNChain.cons ⟨W₂, 0⟩
          (NeuralNetwork.ANNChain.single ⟨W₃, 0⟩))⟩
  let annShearing : NeuralNetwork.ANN :=
    ⟨n, 1,
      NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer n 20)
        (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 20 10)
          (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 10 1)))⟩
  let annStretch : NeuralNetwork.ANN :=
    ⟨n, 1,
      NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer n 10)
        (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 10 1))⟩
  have hposF₁ : annF₁.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, by norm_num, by norm_num, Nat.zero_lt_one⟩
  have hposSh : annShearing.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, by norm_num, by norm_num, Nat.zero_lt_one⟩
  have hposSt : annStretch.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, by norm_num, Nat.zero_lt_one⟩
  let net : ANNSpNN n :=
    ⟨[.qSh annF₁ rfl rfl, .pSh annShearing rfl rfl, .st annStretch rfl rfl,
      .qSh annShearing rfl rfl, .pSh annShearing rfl rfl]⟩
  refine ⟨net, annF₁, annShearing, annStretch, annShearing, annShearing,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, net.isSymplecticMap_eval_tanh, ?_⟩
  · intro L hL
    simp only [net, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl
    · exact hposF₁
    · exact hposSh
    · exact hposSt
    · exact hposSh
    · exact hposSh
  · refine ⟨(0, 0), fun heq ↦ ?_⟩
    have hsnd := congrArg (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      w.2.ofLp i₀) heq
    have hzeroSh : annShearing.realizeEuclidScalar Real.tanh rfl rfl = 0 := by
      ext q
      rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_rfl]
      simp [annShearing, NeuralNetwork.AffineLayer.eval_apply]
    have hzeroSt : annStretch.realizeEuclidScalar Real.tanh rfl rfl = 0 := by
      ext q
      rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_rfl]
      simp [annStretch, NeuralNetwork.AffineLayer.eval_apply]
    have heval : net.eval Real.tanh (0, 0) =
        qShear (annF₁.realizeEuclidScalar Real.tanh rfl rfl)
          (pShear (annShearing.realizeEuclidScalar Real.tanh rfl rfl)
            (symplecticStretch (annStretch.realizeEuclidScalar Real.tanh rfl rfl)
              (qShear (annShearing.realizeEuclidScalar Real.tanh rfl rfl)
                (pShear (annShearing.realizeEuclidScalar Real.tanh rfl rfl) (0, 0))))) := rfl
    rw [heval, hzeroSh, hzeroSt] at hsnd
    simp only [pShear_zero, qShear_zero, symplecticStretch_zero, qShear_snd, PiLp.zero_apply,
      zero_add] at hsnd
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    have hdiffF₁ : DifferentiableAt ℝ (annF₁.realizeEuclidScalar Real.tanh rfl rfl) 0 :=
      (annF₁.contDiff_realizeEuclidScalar
        (NeuralNetwork.contDiff_tanh.of_le le_top) rfl rfl).differentiable
        (n := ∞) (by simp) 0
    have hgrad : (∇ (annF₁.realizeEuclidScalar Real.tanh rfl rfl) 0).ofLp i₀ =
        fderiv ℝ (annF₁.realizeEuclidScalar Real.tanh rfl rfl) 0 e₀ := by
      have hf := hdiffF₁.hasGradientAt.hasFDerivAt.fderiv
      have hi := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L e₀) hf
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
        EuclideanSpace.inner_single_left] at hi
      simpa [e₀] using hi.symm
    rw [hgrad] at hsnd
    have h1d : HasDerivAt (fun t : ℝ ↦ annF₁.realizeEuclidScalar Real.tanh rfl rfl (t • e₀))
        (fderiv ℝ (annF₁.realizeEuclidScalar Real.tanh rfl rfl) 0 e₀) 0 := by
      have hdiffF0 : DifferentiableAt ℝ (annF₁.realizeEuclidScalar Real.tanh rfl rfl)
          ((0 : ℝ) • e₀) := by simpa using hdiffF₁
      have hray : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (0 : ℝ) hdiffF0.hasFDerivAt hray.hasFDerivAt).hasDerivAt
    have hformula : (fun t : ℝ ↦ annF₁.realizeEuclidScalar Real.tanh rfl rfl (t • e₀)) =
        fun t : ℝ ↦ Real.tanh (Real.tanh t) := by
      ext t
      rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_rfl]
      simp only [annF₁, NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
        NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def, add_zero]
      have hsum1 : ∀ r : Fin 20, W₁.mulVec (t • e₀.ofLp) r = if r = 0 then t else 0 := by
        intro r
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i₀]
        · by_cases hr : r = 0 <;> simp [W₁, e₀, hr, Pi.smul_apply, smul_eq_mul]
        · intro c _ hc
          simp [W₁, hc]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      have hsum2 : ∀ r : Fin 10,
          W₂.mulVec (NeuralNetwork.multidimAct Real.tanh (W₁.mulVec (t • e₀.ofLp))) r =
            if r = 0 then Real.tanh t else 0 := by
        intro r
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (0 : Fin 20)]
        · by_cases hr : r = 0 <;> simp [W₂, hsum1, hr]
        · intro c _ hc
          simp [W₂, hc]
        · intro hmem
          exact absurd (Finset.mem_univ (0 : Fin 20)) hmem
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · simp [W₃, hsum2]
      · intro c _ hc
        simp [W₃, hc]
      · intro hmem
        exact absurd (Finset.mem_univ (0 : Fin 10)) hmem
    rw [hformula] at h1d
    have hasDeriv_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
      have hfun : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [hfun]
      refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
        (Real.cosh_pos x).ne').congr_deriv ?_
      have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
      field_simp [hch]
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.tanh (Real.tanh t)) 1 0 := by
      have h0 : HasDerivAt Real.tanh 1 0 := by simpa using hasDeriv_tanh 0
      have h0' : HasDerivAt Real.tanh 1 (Real.tanh 0) := by simpa using h0
      simpa [Function.comp_def] using h0'.comp (0 : ℝ) h0
    have hval := h1d.unique hcomp
    linarith

end FiveBlockArchitecture

end Papers.arxiv_2407_00294
end
