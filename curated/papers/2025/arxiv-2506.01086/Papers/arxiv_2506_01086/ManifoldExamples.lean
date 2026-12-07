module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Baran, Ronny Bergmann, "A geometric perspective of state estimation using Kalman filters",
arXiv:2506.01086 (v1), https://arxiv.org/abs/2506.01086v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Geometry.Sphere.Slerp
public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2506_01086.ManifoldFoundations
public import TauCeti.Topology.Algebra.Quaternion.Unitary
import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Algebra.Algebra.Rat
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Manifold Examples and Lie Group Operations (`arXiv:2506.01086v1`)

Formalization of Appendix A (lines 795–885, Tables I & II, rows 1–4: Euclidean space
$\mathbb{R}^n$, unit sphere $S^n$, special orthogonal group $\mathrm{SO}(n)$, and unit
quaternions $\mathrm{U}(1, \mathbb{H})$) of Mateusz Baran and Ronny Bergmann, *A geometric
perspective of state estimation using Kalman filters* (`arXiv:2506.01086v1`,
`content.tex`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Euclidean space $\mathbb{R}^n$ (Tables I & II, row 1)**:
  - `Papers.arxiv_2506_01086.finrank_euclideanSpace`,
    `Papers.arxiv_2506_01086.euclideanExp`, `Papers.arxiv_2506_01086.hasDerivAt_euclideanExp`,
    `Papers.arxiv_2506_01086.euclideanLog`, `Papers.arxiv_2506_01086.euclideanPT`,
    `Papers.arxiv_2506_01086.euclideanLog_euclideanExp`,
    `Papers.arxiv_2506_01086.euclideanExp_euclideanLog`,
    `Papers.arxiv_2506_01086.euclideanExpLogMaps`.
- **Unit sphere $S^n$ (Tables I & II, row 2)**:
  - `Papers.arxiv_2506_01086.UnitSphere`, `Papers.arxiv_2506_01086.SphereTangent`,
    `Papers.arxiv_2506_01086.IsSphereTangent`, `Papers.arxiv_2506_01086.isSphereTangent_iff`,
    `Papers.arxiv_2506_01086.finrank_sphereTangent`,
    `Papers.arxiv_2506_01086.sphereExpVec`,
    `Papers.arxiv_2506_01086.hasDerivAt_sphereExpVec_zero`,
    `Papers.arxiv_2506_01086.sphereExp`, `Papers.arxiv_2506_01086.sphereLog`,
    `Papers.arxiv_2506_01086.sphereLog_eq_arccos_div_norm`,
    `Papers.arxiv_2506_01086.spherePT`, `Papers.arxiv_2506_01086.isSphereTangent_sphereLog`,
    `Papers.arxiv_2506_01086.sphereLog_sphereExp`,
    `Papers.arxiv_2506_01086.sphereExp_sphereLog`,
    `Papers.arxiv_2506_01086.isSphereTangent_spherePT`,
    `Papers.arxiv_2506_01086.inner_spherePT`,
    `Papers.arxiv_2506_01086.sphereExpLogMaps`.
- **Special orthogonal group $\mathrm{SO}(n)$ (Tables I & II, row 3)**:
  - `Papers.arxiv_2506_01086.IsSkewSymmMatrix`,
    `Papers.arxiv_2506_01086.skewSymmSubmodule`,
    `Papers.arxiv_2506_01086.finrank_skewSymmSubmodule`,
    `Papers.arxiv_2506_01086.exp_mem_specialOrthogonalGroup`,
    `Papers.arxiv_2506_01086.soExp`, `Papers.arxiv_2506_01086.soLog`,
    `Papers.arxiv_2506_01086.soLog_soExp`,
    `Papers.arxiv_2506_01086.isSkewSymm_soLog_of_norm_sub_one_lt`,
    `Papers.arxiv_2506_01086.soExp_soLog_of_norm_sub_one_lt`,
    `Papers.arxiv_2506_01086.lieGroupZeroPT`,
    `Papers.arxiv_2506_01086.isSkewSymm_lieGroupZeroPT`,
    `Papers.arxiv_2506_01086.frobeniusInner_lieGroupZeroPT`.
- **Unit quaternions $\mathrm{U}(1, \mathbb{H})$ (Tables I & II, row 4)**:
  - `Papers.arxiv_2506_01086.UnitQuaternion`,
    `Papers.arxiv_2506_01086.mem_unitary_quaternion_iff`,
    `Papers.arxiv_2506_01086.IsPureImagQuat`,
    `Papers.arxiv_2506_01086.pureImagQuatSubmodule`,
    `Papers.arxiv_2506_01086.finrank_pureImagQuatSubmodule`,
    `Papers.arxiv_2506_01086.quatImagInner`,
    `Papers.arxiv_2506_01086.quatImagInner_eq_neg_mul_re`,
    `Papers.arxiv_2506_01086.quatImagInner_lieGroupZeroPT`,
    `Papers.arxiv_2506_01086.exp_mem_unitary_quaternion`,
    `Papers.arxiv_2506_01086.quatExp`, `Papers.arxiv_2506_01086.quatLog`,
    `Papers.arxiv_2506_01086.quatLog_quatExp`,
    `Papers.arxiv_2506_01086.quatExp_quatLog`,
    `Papers.arxiv_2506_01086.isPureImag_lieGroupZeroPT`.

## Source correspondence

`content.tex`:
- Appendix A, Tables I & II (`\label{tab:manifolds-basics}`,
  lines 795–885, rows 1–4): Euclidean $\mathbb{R}^n$, Sphere $S^n$, Rotations $\mathrm{SO}(n)$,
  and Unit quaternions $\mathrm{U}(1, \mathbb{H})$.

## Formalization notes

In Appendix A, Table II (line 865 of `content.tex`), the torsion-free
parallel transport formula for the sphere $S^n$ is printed as
$X - \frac{\langle Y, X \rangle_p}{\|Y\|} (Y + \log_{\exp_p X} p)$ with $\|Y\|$ instead of
$\|Y\|^2$ in the denominator and $\exp_p X$ instead of $\exp_p Y$ in the logarithm basepoint.
`spherePT` formalizes the true Levi-Civita parallel transport
$X - \frac{\langle Y, X \rangle}{\|Y\|^2} (Y + \log_{\exp_p Y} p)$, which is proven to preserve
tangency (`isSphereTangent_spherePT`) and the Riemannian inner product (`inner_spherePT`).
-/

public section

namespace Papers.arxiv_2506_01086

open scoped Matrix RealInnerProductSpace

section EuclideanManifold

/-- Real dimension $\dim_{\mathbb{R}} \mathbb{R}^n = n$ (Table I, row 1). -/
theorem finrank_euclideanSpace (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
  finrank_euclideanSpace_fin

/-- Euclidean exponential map $\exp_p X = p + X$ on $\mathbb{R}^n$ (Table II, row 1). -/
def euclideanExp {n : ℕ} (p X : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  p + X

/-- Definitional expansion of `euclideanExp`. -/
theorem euclideanExp_def {n : ℕ} (p X : EuclideanSpace ℝ (Fin n)) :
    euclideanExp p X = p + X := by
  rw [euclideanExp]

/-- Evaluation of `euclideanExp`. -/
@[simp]
theorem euclideanExp_apply {n : ℕ} (p X : EuclideanSpace ℝ (Fin n)) :
    euclideanExp p X = p + X := by
  rw [euclideanExp]

/-- Directional derivative of `euclideanExp p` at `0` equals `X`:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \exp_p(tX) = X$. -/
theorem hasDerivAt_euclideanExp {n : ℕ} (p X : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ euclideanExp p (t • X)) X 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ p + t • X) ((1 : ℝ) • X) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add p
  simpa [euclideanExp_def] using h

/-- Euclidean logarithmic map $\log_p q = q - p$ on $\mathbb{R}^n$ (Table II, row 1). -/
def euclideanLog {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  q - p

/-- Definitional expansion of `euclideanLog`. -/
theorem euclideanLog_def {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    euclideanLog p q = q - p := by
  rw [euclideanLog]

/-- Evaluation of `euclideanLog`. -/
@[simp]
theorem euclideanLog_apply {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    euclideanLog p q = q - p := by
  rw [euclideanLog]

/-- Euclidean parallel transport $\mathrm{PT}_{p, Y} X = X$ on $\mathbb{R}^n$
(Table II, row 1). -/
def euclideanPT {n : ℕ} (_p _Y X : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  X

/-- Definitional expansion of `euclideanPT`. -/
theorem euclideanPT_def {n : ℕ} (p Y X : EuclideanSpace ℝ (Fin n)) :
    euclideanPT p Y X = X := by
  rw [euclideanPT]

/-- Evaluation of `euclideanPT`. -/
@[simp]
theorem euclideanPT_apply {n : ℕ} (p Y X : EuclideanSpace ℝ (Fin n)) :
    euclideanPT p Y X = X := by
  rw [euclideanPT]

/-- Left-inverse identity $\log_p(\exp_p X) = X$ on Euclidean space $\mathbb{R}^n$. -/
theorem euclideanLog_euclideanExp {n : ℕ} (p X : EuclideanSpace ℝ (Fin n)) :
    euclideanLog p (euclideanExp p X) = X := by
  simp

/-- Right-inverse identity $\exp_p(\log_p q) = q$ on Euclidean space $\mathbb{R}^n$. -/
theorem euclideanExp_euclideanLog {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    euclideanExp p (euclideanLog p q) = q := by
  simp

/-- Canonical `ExpLogMaps` structure for Euclidean space $\mathbb{R}^n$. -/
def euclideanExpLogMaps (n : ℕ) :
    ExpLogMaps (EuclideanSpace ℝ (Fin n)) (fun _ ↦ EuclideanSpace ℝ (Fin n)) where
  exp := euclideanExp
  log := euclideanLog
  domain := fun _ ↦ Set.univ
  vecDomain := fun _ ↦ Set.univ
  mem_domain_self := fun _ ↦ Set.mem_univ _
  zero_mem_vecDomain := fun _ ↦ Set.mem_univ _
  exp_zero := fun p ↦ add_zero p
  log_self := fun p ↦ sub_self p
  exp_log := fun {_ _} _ ↦ euclideanExp_euclideanLog _ _
  log_exp := fun {_ _} _ ↦ euclideanLog_euclideanExp _ _

end EuclideanManifold

section SphereManifold

/-- Unit sphere $S^n = \{p \in \mathbb{R}^{n+1} \mid \|p\| = 1\}$ (Table I, row 2). -/
noncomputable abbrev UnitSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Every point `p : UnitSphere n` has Euclidean norm `1`. -/
theorem UnitSphere.norm_val {n : ℕ} (p : UnitSphere n) : ‖p.1‖ = 1 := by
  simp

/-- Every point `p : UnitSphere n` satisfies $\langle p, p \rangle = 1$. -/
theorem UnitSphere.inner_self_val {n : ℕ} (p : UnitSphere n) : inner ℝ p.1 p.1 = 1 := by
  rw [real_inner_self_eq_norm_sq, UnitSphere.norm_val, one_pow]

/-- Tangent space $T_p S^n = \{X \in \mathbb{R}^{n+1} \mid \langle p, X \rangle = 0\}$
recalling `Metric.sphereTangentSpace` (Table I, row 2). -/
noncomputable abbrev SphereTangent {n : ℕ} (p : UnitSphere n) :=
  Metric.sphereTangentSpace p

/-- Tangency condition $X \in T_p S^n$ (Table I, row 2). -/
abbrev IsSphereTangent {n : ℕ} (p : UnitSphere n) (X : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  X ∈ Metric.sphereTangentSpace p

/-- Tangency to $S^n$ at `p` is equivalent to orthogonality $\langle p, X \rangle = 0$. -/
theorem isSphereTangent_iff {n : ℕ} (p : UnitSphere n) (X : EuclideanSpace ℝ (Fin (n + 1))) :
    IsSphereTangent p X ↔ inner ℝ p.1 X = 0 :=
  Metric.mem_sphereTangentSpace

/-- The zero vector is tangent to $S^n$ at every point `p`. -/
theorem isSphereTangent_zero {n : ℕ} (p : UnitSphere n) : IsSphereTangent p 0 :=
  (isSphereTangent_iff p 0).mpr (inner_zero_right p.1)

/-- Real dimension $\dim_{\mathbb{R}} T_p S^n = n$ (Table I, row 2). -/
theorem finrank_sphereTangent {n : ℕ} (p : UnitSphere n) :
    Module.finrank ℝ (SphereTangent p) = n := by
  have hp0 : p.1 ≠ 0 := by
    intro h
    have h1 := UnitSphere.norm_val p
    simp [h] at h1
  have hspan : Module.finrank ℝ (ℝ ∙ p.1) = 1 := finrank_span_singleton hp0
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p.1)
  rw [← Metric.sphereTangentSpace_def p, hspan,
    finrank_euclideanSpace_fin (n := n + 1)] at horth
  change 1 + Module.finrank ℝ (SphereTangent p) = n + 1 at horth
  omega

/-- Ambient vector formula $\cos(\|X\|) p + \frac{\sin(\|X\|)}{\|X\|} X$ for the sphere
exponential map (returning $p$ when $X = 0$, Table II, row 2). -/
noncomputable def sphereExpVec {n : ℕ} (p : UnitSphere n)
    (X : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.cos ‖X‖ • p.1 + (Real.sin ‖X‖ / ‖X‖) • X

/-- Definitional expansion of `sphereExpVec`. -/
theorem sphereExpVec_def {n : ℕ} (p : UnitSphere n) (X : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereExpVec p X = Real.cos ‖X‖ • p.1 + (Real.sin ‖X‖ / ‖X‖) • X := by
  rw [sphereExpVec]

/-- Evaluating `sphereExpVec p` at `0` yields `p.1`. -/
@[simp]
theorem sphereExpVec_zero {n : ℕ} (p : UnitSphere n) : sphereExpVec p 0 = p.1 := by
  simp [sphereExpVec_def]

/-- Directional derivative of `sphereExpVec p` at `0` equals `X`:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \exp_p(tX) = X$. -/
theorem hasDerivAt_sphereExpVec_zero {n : ℕ} (p : UnitSphere n)
    (X : EuclideanSpace ℝ (Fin (n + 1))) :
    HasDerivAt (fun t : ℝ ↦ sphereExpVec p (t • X)) X 0 := by
  by_cases h0 : X = 0
  · subst h0
    simp only [smul_zero, sphereExpVec_zero]
    exact hasDerivAt_const 0 p.1
  · set r : ℝ := ‖X‖
    have hr : r ≠ 0 := norm_ne_zero_iff.mpr h0
    have hfun : (fun t : ℝ ↦ sphereExpVec p (t • X)) =
        fun t : ℝ ↦ Real.cos (t * r) • p.1 + (Real.sin (t * r) / r) • X := by
      funext t
      rw [sphereExpVec_def]
      have hnorm : ‖t • X‖ = |t| * r := by rw [norm_smul, Real.norm_eq_abs]
      have hcos : Real.cos ‖t • X‖ = Real.cos (t * r) := by
        rw [hnorm]
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht, neg_mul, Real.cos_neg]
      have hsin : (Real.sin ‖t • X‖ / ‖t • X‖) • (t • X) = (Real.sin (t * r) / r) • X := by
        rw [hnorm]
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [abs_of_neg ht, neg_mul, Real.sin_neg, smul_smul]
          congr 1; field_simp [ne_of_lt ht, hr]
        · simp
        · rw [abs_of_pos ht, smul_smul]
          congr 1; field_simp [ne_of_gt ht, hr]
      rw [hcos, hsin]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * r) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
    have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (t * r)) 0 0 := by
      simpa using hlin.cos
    have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (t * r) / r) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t * r)) r 0 := by
        simpa using hlin.sin
      simpa [hr] using h1.div_const r
    have hg : HasDerivAt
        (fun t : ℝ ↦ Real.cos (t * r) • p.1 + (Real.sin (t * r) / r) • X)
        ((0 : ℝ) • p.1 + (1 : ℝ) • X) 0 :=
      (hcos_d.smul_const p.1).add (hsin_d.smul_const X)
    rw [zero_smul, one_smul, zero_add] at hg
    rwa [hfun]

/-- For every tangent vector `X ∈ T_p S^n`, `sphereExpVec p X` has norm `1` and lies on $S^n$. -/
theorem sphereExpVec_mem_sphere {n : ℕ} {p : UnitSphere n} {X : EuclideanSpace ℝ (Fin (n + 1))}
    (hX : IsSphereTangent p X) : sphereExpVec p X ∈ UnitSphere n := by
  rw [mem_sphere_zero_iff_norm]
  have hpX : inner ℝ p.1 X = 0 := (isSphereTangent_iff p X).mp hX
  have hXp : inner ℝ X p.1 = 0 := by rw [real_inner_comm, hpX]
  have hXX : inner ℝ X X = ‖X‖ ^ 2 := real_inner_self_eq_norm_sq X
  have hsin : (Real.sin ‖X‖ / ‖X‖) ^ 2 * ‖X‖ ^ 2 = Real.sin ‖X‖ ^ 2 := by
    by_cases h0 : ‖X‖ = 0
    · simp [h0]
    · field_simp [h0]
  have hsq : ‖sphereExpVec p X‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, sphereExpVec_def]
    calc
      inner ℝ (Real.cos ‖X‖ • p.1 + (Real.sin ‖X‖ / ‖X‖) • X)
          (Real.cos ‖X‖ • p.1 + (Real.sin ‖X‖ / ‖X‖) • X)
        = Real.cos ‖X‖ ^ 2 + (Real.sin ‖X‖ / ‖X‖) ^ 2 * ‖X‖ ^ 2 := by
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              conj_trivial, UnitSphere.inner_self_val, hpX, hXp, hXX]
            ring
      _ = Real.cos ‖X‖ ^ 2 + Real.sin ‖X‖ ^ 2 := by rw [hsin]
      _ = 1 := Real.cos_sq_add_sin_sq ‖X‖
  nlinarith [norm_nonneg (sphereExpVec p X)]

/-- Exponential map $\exp_p \colon T_p S^n \to S^n$ on the unit sphere (Table II, row 2). -/
noncomputable def sphereExp {n : ℕ} (p : UnitSphere n)
    (X : EuclideanSpace ℝ (Fin (n + 1))) : UnitSphere n := by
  classical
  exact if hX : IsSphereTangent p X then ⟨sphereExpVec p X, sphereExpVec_mem_sphere hX⟩ else p

/-- Definitional expansion of `sphereExp`. -/
theorem sphereExp_def {n : ℕ} (p : UnitSphere n) (X : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereExp p X =
      by
        classical
        exact if hX : IsSphereTangent p X then
          ⟨sphereExpVec p X, sphereExpVec_mem_sphere hX⟩
        else p := by
  rw [sphereExp]

/-- Ambient vector value of `sphereExp p X` when `X` is tangent to $S^n$ at `p`. -/
@[simp]
theorem sphereExp_val_of_tangent {n : ℕ} {p : UnitSphere n} {X : EuclideanSpace ℝ (Fin (n + 1))}
    (hX : IsSphereTangent p X) : (sphereExp p X).1 = sphereExpVec p X := by
  classical
  simp [sphereExp_def, hX]

/-- Evaluating `sphereExp p` at `0` returns `p`. -/
@[simp]
theorem sphereExp_zero {n : ℕ} (p : UnitSphere n) : sphereExp p 0 = p := by
  ext
  simp [sphereExp_val_of_tangent]

/-- Logarithmic map $\log_p q$ on $S^n$, recalling `Metric.sphereLog` (Table II, row 2). -/
noncomputable abbrev sphereLog {n : ℕ} (p q : UnitSphere n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  Metric.sphereLog p q

/-- Logarithmic map on $S^n$ sends `p` to `0`. -/
theorem sphereLog_self {n : ℕ} (p : UnitSphere n) : sphereLog p p = 0 :=
  Metric.sphereLog_self p

/-- For all $p, q \in S^n$, $\log_p q$ is tangent to $S^n$ at `p`. -/
theorem isSphereTangent_sphereLog {n : ℕ} (p q : UnitSphere n) :
    IsSphereTangent p (sphereLog p q) :=
  Metric.mem_sphereTangentSpace_sphereLog p q

/-- Closed-form formula $\log_p q = \arccos(\langle p, q \rangle)
\frac{q - \langle p, q \rangle p}{\|q - \langle p, q \rangle p\|}$ on $S^n \setminus \{-p\}$
(Table II, row 2). -/
theorem sphereLog_eq_arccos_div_norm {n : ℕ} {p q : UnitSphere n} (hq : q ≠ -p) :
    sphereLog p q =
      (Real.arccos (inner ℝ p.1 q.1) / ‖q.1 - inner ℝ p.1 q.1 • p.1‖) •
        (q.1 - inner ℝ p.1 q.1 • p.1) := by
  by_cases hpq : p = q
  · subst hpq
    simp
  · have hneg : p ≠ -q := fun h ↦ hq (by rw [h, neg_neg])
    rw [sphereLog, Metric.sphereLog_of_ne_of_ne_neg hpq hneg]
    set c := inner ℝ p.1 q.1
    set u := q.1 - c • p.1
    have hnorm_u_sq : ‖u‖ ^ 2 = 1 - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hqp : inner ℝ q.1 p.1 = c := real_inner_comm p.1 q.1
      simp only [u, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, UnitSphere.inner_self_val, hqp]
      ring
    have hsin : Real.sin (Real.arccos c) = ‖u‖ := by
      rw [Real.sin_arccos, ← hnorm_u_sq, Real.sqrt_sq (norm_nonneg u)]
    rw [hsin]

/-- Left-inverse identity $\log_p(\exp_p X) = X$ on $S^n$ for $X \in T_p S^n$ with
$\|X\| < \pi$. -/
theorem sphereLog_sphereExp {n : ℕ} {p : UnitSphere n} {X : EuclideanSpace ℝ (Fin (n + 1))}
    (hX : IsSphereTangent p X) (hX_lt : ‖X‖ < Real.pi) :
    sphereLog p (sphereExp p X) = X := by
  by_cases h0 : X = 0
  · subst h0
    simp
  · have hnorm_pos : 0 < ‖X‖ := norm_pos_iff.mpr h0
    have hsin_pos : 0 < Real.sin ‖X‖ := Real.sin_pos_of_pos_of_lt_pi hnorm_pos hX_lt
    have hq : (sphereExp p X).1 = Real.cos ‖X‖ • p.1 + (Real.sin ‖X‖ / ‖X‖) • X := by
      rw [sphereExp_val_of_tangent hX, sphereExpVec_def]
    have hpX : inner ℝ p.1 X = 0 := (isSphereTangent_iff p X).mp hX
    have hc : inner ℝ p.1 (sphereExp p X).1 = Real.cos ‖X‖ := by
      rw [hq, inner_add_right, inner_smul_right, inner_smul_right, UnitSphere.inner_self_val, hpX]
      ring
    have hne_neg : sphereExp p X ≠ -p := by
      intro hneg
      have hc1 : inner ℝ p.1 (sphereExp p X).1 = -1 := by
        have hval : (sphereExp p X).1 = -p.1 := congrArg Subtype.val hneg
        rw [hval, inner_neg_right, UnitSphere.inner_self_val]
      have hcos_lt : Real.cos Real.pi < Real.cos ‖X‖ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg X) le_rfl hX_lt
      rw [Real.cos_pi] at hcos_lt
      linarith
    have hu : (sphereExp p X).1 - inner ℝ p.1 (sphereExp p X).1 • p.1 =
        (Real.sin ‖X‖ / ‖X‖) • X := by
      rw [hc, hq]; abel
    have hnu : ‖(sphereExp p X).1 - inner ℝ p.1 (sphereExp p X).1 • p.1‖ = Real.sin ‖X‖ := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsin_pos hnorm_pos)]
      field_simp [ne_of_gt hnorm_pos]
    rw [sphereLog_eq_arccos_div_norm hne_neg, hnu, hu, hc,
      Real.arccos_cos (norm_nonneg X) (le_of_lt hX_lt), smul_smul]
    have hcoef : (‖X‖ / Real.sin ‖X‖) * (Real.sin ‖X‖ / ‖X‖) = 1 := by
      field_simp [ne_of_gt hnorm_pos, ne_of_gt hsin_pos]
    rw [hcoef, one_smul]

/-- Right-inverse identity $\exp_p(\log_p q) = q$ on $S^n \setminus \{-p\}$. -/
theorem sphereExp_sphereLog {n : ℕ} {p q : UnitSphere n} (hq : q.1 ≠ -p.1) :
    sphereExp p (sphereLog p q) = q := by
  by_cases hpq : q = p
  · subst hpq
    simp
  · have hq_ne : q ≠ -p := fun h ↦ hq (congrArg Subtype.val h)
    ext
    rw [sphereExp_val_of_tangent (isSphereTangent_sphereLog p q), sphereExpVec_def,
      sphereLog_eq_arccos_div_norm hq_ne]
    set c := inner ℝ p.1 q.1
    set u := q.1 - c • p.1
    have hnorm_u_sq : ‖u‖ ^ 2 = 1 - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hqp : inner ℝ q.1 p.1 = c := real_inner_comm p.1 q.1
      simp only [u, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, UnitSphere.inner_self_val, hqp]
      ring
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hc_sq : c ^ 2 = 1 := by
        have h0 : ‖u‖ ^ 2 = 0 := by simp [hu0]
        linarith
      rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
      · have hdiff : ‖q.1 - p.1‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          have hqp : inner ℝ q.1 p.1 = c := real_inner_comm p.1 q.1
          simp only [inner_sub_left, inner_sub_right, UnitSphere.inner_self_val, hqp]
          have hc1' : inner ℝ p.1 q.1 = 1 := hc1
          linarith
        exact hpq (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))))
      · have hsum : ‖q.1 + p.1‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          have hqp : inner ℝ q.1 p.1 = c := real_inner_comm p.1 q.1
          simp only [inner_add_left, inner_add_right, UnitSphere.inner_self_val, hqp]
          have hcm1' : inner ℝ p.1 q.1 = -1 := hcm1
          linarith
        exact hq (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)))
    have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hc_bounds : -1 ≤ c ∧ c ≤ 1 :=
      abs_le.mp (by simpa [c] using abs_real_inner_le_norm p.1 q.1)
    have hc_lt_one : c < 1 := by
      refine lt_of_le_of_ne hc_bounds.2 fun h1 ↦ ?_
      have : ‖u‖ ^ 2 = 0 := by rw [hnorm_u_sq, h1]; ring
      exact ne_of_gt hnu_pos (sq_eq_zero_iff.mp this)
    have hθ_pos : 0 < Real.arccos c := Real.arccos_pos.mpr hc_lt_one
    have hθ_norm : ‖(Real.arccos c / ‖u‖) • u‖ = Real.arccos c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hθ_pos hnu_pos)]
      field_simp [ne_of_gt hnu_pos]
    have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_bounds.1 hc_bounds.2
    have hsin : Real.sin (Real.arccos c) = ‖u‖ := by
      rw [Real.sin_arccos, ← hnorm_u_sq, Real.sqrt_sq (le_of_lt hnu_pos)]
    rw [hθ_norm, hcos, hsin, smul_smul]
    have hcoef : (‖u‖ / Real.arccos c) * (Real.arccos c / ‖u‖) = 1 := by
      field_simp [ne_of_gt hθ_pos, ne_of_gt hnu_pos]
    rw [hcoef, one_smul]
    simp [u]

/-- Closed-form identity $\log_{\exp_p Y}(p) = \|Y\|\sin(\|Y\|) p - \cos(\|Y\|) Y$ for
$Y \in T_p S^n$ with $\|Y\| < \pi$. -/
private theorem sphereLog_sphereExp_self {n : ℕ} {p : UnitSphere n}
    {Y : EuclideanSpace ℝ (Fin (n + 1))} (hY : IsSphereTangent p Y) (hY_lt : ‖Y‖ < Real.pi) :
    sphereLog (sphereExp p Y) p = (‖Y‖ * Real.sin ‖Y‖) • p.1 - Real.cos ‖Y‖ • Y := by
  by_cases h0 : Y = 0
  · subst h0
    simp
  · have hnorm_pos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
    have hsin_pos : 0 < Real.sin ‖Y‖ := Real.sin_pos_of_pos_of_lt_pi hnorm_pos hY_lt
    set q := sphereExp p Y
    have hq : q.1 = Real.cos ‖Y‖ • p.1 + (Real.sin ‖Y‖ / ‖Y‖) • Y := by
      rw [sphereExp_val_of_tangent hY, sphereExpVec_def]
    have hpY : inner ℝ p.1 Y = 0 := (isSphereTangent_iff p Y).mp hY
    have hYp : inner ℝ Y p.1 = 0 := by rw [real_inner_comm, hpY]
    have hc : inner ℝ q.1 p.1 = Real.cos ‖Y‖ := by
      rw [hq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
        UnitSphere.inner_self_val, hYp]
      ring
    have hp_ne_neg : p ≠ -q := by
      intro hneg
      have hc1 : inner ℝ q.1 p.1 = -1 := by
        have hval : p.1 = -q.1 := congrArg Subtype.val hneg
        rw [hval, inner_neg_right, UnitSphere.inner_self_val]
      have hcos_lt : Real.cos Real.pi < Real.cos ‖Y‖ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg Y) le_rfl hY_lt
      rw [Real.cos_pi] at hcos_lt
      linarith
    set w := Real.sin ‖Y‖ • p.1 - (Real.cos ‖Y‖ / ‖Y‖) • Y
    have hw_norm : ‖w‖ = 1 := by
      have hYY : inner ℝ Y Y = ‖Y‖ ^ 2 := real_inner_self_eq_norm_sq Y
      have hcos_sq : (Real.cos ‖Y‖ / ‖Y‖) ^ 2 * ‖Y‖ ^ 2 = Real.cos ‖Y‖ ^ 2 := by
        field_simp [ne_of_gt hnorm_pos]
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        calc
          inner ℝ w w = Real.sin ‖Y‖ ^ 2 + (Real.cos ‖Y‖ / ‖Y‖) ^ 2 * ‖Y‖ ^ 2 := by
            simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
              conj_trivial, UnitSphere.inner_self_val, hpY, hYp, hYY]
            ring
          _ = Real.sin ‖Y‖ ^ 2 + Real.cos ‖Y‖ ^ 2 := by rw [hcos_sq]
          _ = 1 := Real.sin_sq_add_cos_sq ‖Y‖
      nlinarith [norm_nonneg w]
    have hu : p.1 - inner ℝ q.1 p.1 • q.1 = Real.sin ‖Y‖ • w := by
      rw [hc, hq]
      ext i
      simp only [w, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hpythag := Real.cos_sq_add_sin_sq ‖Y‖
      calc
        p.1 i - Real.cos ‖Y‖ * (Real.cos ‖Y‖ * p.1 i + Real.sin ‖Y‖ / ‖Y‖ * Y i)
          = (1 - Real.cos ‖Y‖ ^ 2) * p.1 i - Real.sin ‖Y‖ * (Real.cos ‖Y‖ / ‖Y‖ * Y i) := by ring
        _ = Real.sin ‖Y‖ ^ 2 * p.1 i - Real.sin ‖Y‖ * (Real.cos ‖Y‖ / ‖Y‖ * Y i) := by
            have : 1 - Real.cos ‖Y‖ ^ 2 = Real.sin ‖Y‖ ^ 2 := by linarith
            rw [this]
        _ = Real.sin ‖Y‖ * (Real.sin ‖Y‖ * p.1 i - Real.cos ‖Y‖ / ‖Y‖ * Y i) := by ring
    have hnu : ‖p.1 - inner ℝ q.1 p.1 • q.1‖ = Real.sin ‖Y‖ := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos hsin_pos, hw_norm, mul_one]
    rw [sphereLog_eq_arccos_div_norm hp_ne_neg, hnu, hu, hc,
      Real.arccos_cos (norm_nonneg Y) (le_of_lt hY_lt), smul_smul]
    have hcoef : (‖Y‖ / Real.sin ‖Y‖) * Real.sin ‖Y‖ = ‖Y‖ := by
      field_simp [ne_of_gt hsin_pos]
    rw [hcoef]
    ext i
    simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hmul : ‖Y‖ * (Real.cos ‖Y‖ / ‖Y‖ * Y i) = Real.cos ‖Y‖ * Y i := by
      field_simp [ne_of_gt hnorm_pos]
    linarith

/-- Torsion-free Levi-Civita parallel transport
$\mathrm{PT}_{p, Y} X = X - \frac{\langle Y, X \rangle}{\|Y\|^2}(Y + \log_{\exp_p Y} p)$
along the geodesic $\exp_p(t Y)$ on $S^n$ (Table II, row 2, corrected). -/
noncomputable def spherePT {n : ℕ} (p : UnitSphere n)
    (Y X : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  X - (inner ℝ Y X / ‖Y‖ ^ 2) • (Y + sphereLog (sphereExp p Y) p)

/-- Definitional expansion of `spherePT`. -/
theorem spherePT_def {n : ℕ} (p : UnitSphere n) (Y X : EuclideanSpace ℝ (Fin (n + 1))) :
    spherePT p Y X = X - (inner ℝ Y X / ‖Y‖ ^ 2) • (Y + sphereLog (sphereExp p Y) p) := by
  rw [spherePT]

/-- Parallel transport along the zero vector `Y = 0` is the identity. -/
@[simp]
theorem spherePT_zero {n : ℕ} (p : UnitSphere n) (X : EuclideanSpace ℝ (Fin (n + 1))) :
    spherePT p 0 X = X := by
  simp [spherePT_def]

/-- Torsion-free parallel transport on $S^n$ maps $T_p S^n$ into $T_{\exp_p Y} S^n$ for
$\|Y\| < \pi$. -/
theorem isSphereTangent_spherePT {n : ℕ} {p : UnitSphere n}
    {Y X : EuclideanSpace ℝ (Fin (n + 1))} (hY : IsSphereTangent p Y)
    (hX : IsSphereTangent p X) (hY_lt : ‖Y‖ < Real.pi) :
    IsSphereTangent (sphereExp p Y) (spherePT p Y X) := by
  by_cases h0 : Y = 0
  · subst h0
    simpa using hX
  · have hnorm_ne : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [isSphereTangent_iff, spherePT_def, sphereLog_sphereExp_self hY hY_lt,
      sphereExp_val_of_tangent hY, sphereExpVec_def]
    rw [isSphereTangent_iff] at hY hX
    have hYY : inner ℝ Y Y = ‖Y‖ ^ 2 := real_inner_self_eq_norm_sq Y
    have hYp : inner ℝ Y p.1 = 0 := by rw [real_inner_comm, hY]
    have hqX : inner ℝ (Real.cos ‖Y‖ • p.1 + (Real.sin ‖Y‖ / ‖Y‖) • Y) X =
        (Real.sin ‖Y‖ / ‖Y‖) * inner ℝ Y X := by
      simp only [inner_add_left, inner_smul_left, conj_trivial, hX]; ring
    have hqV : inner ℝ (Real.cos ‖Y‖ • p.1 + (Real.sin ‖Y‖ / ‖Y‖) • Y)
        (Y + ((‖Y‖ * Real.sin ‖Y‖) • p.1 - Real.cos ‖Y‖ • Y)) = ‖Y‖ * Real.sin ‖Y‖ := by
      have hraw : inner ℝ (Real.cos ‖Y‖ • p.1 + (Real.sin ‖Y‖ / ‖Y‖) • Y)
          (Y + ((‖Y‖ * Real.sin ‖Y‖) • p.1 - Real.cos ‖Y‖ • Y)) =
          Real.cos ‖Y‖ * (‖Y‖ * Real.sin ‖Y‖) +
            (Real.sin ‖Y‖ / ‖Y‖) * ‖Y‖ ^ 2 -
            (Real.sin ‖Y‖ / ‖Y‖) * (Real.cos ‖Y‖ * ‖Y‖ ^ 2) := by
        simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left,
          inner_smul_right, conj_trivial, UnitSphere.inner_self_val, hY, hYp, hYY]
        ring
      have h1 : (Real.sin ‖Y‖ / ‖Y‖) * ‖Y‖ ^ 2 = ‖Y‖ * Real.sin ‖Y‖ := by field_simp [hnorm_ne]
      have h2 : (Real.sin ‖Y‖ / ‖Y‖) * (Real.cos ‖Y‖ * ‖Y‖ ^ 2) =
          Real.cos ‖Y‖ * (‖Y‖ * Real.sin ‖Y‖) := by field_simp [hnorm_ne]
      linarith
    rw [inner_sub_right, inner_smul_right, hqX, hqV]
    field_simp [hnorm_ne]
    ring

/-- Torsion-free parallel transport on $S^n$ preserves the Riemannian inner product on $T_p S^n$
for $\|Y\| < \pi$. -/
theorem inner_spherePT {n : ℕ} {p : UnitSphere n}
    {Y X Z : EuclideanSpace ℝ (Fin (n + 1))} (hY : IsSphereTangent p Y)
    (hX : IsSphereTangent p X) (hZ : IsSphereTangent p Z) (hY_lt : ‖Y‖ < Real.pi) :
    inner ℝ (spherePT p Y X) (spherePT p Y Z) = inner ℝ X Z := by
  by_cases h0 : Y = 0
  · subst h0
    simp
  · have hnorm_ne : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [spherePT_def, spherePT_def, sphereLog_sphereExp_self hY hY_lt]
    rw [isSphereTangent_iff] at hY hX hZ
    set V := Y + ((‖Y‖ * Real.sin ‖Y‖) • p.1 - Real.cos ‖Y‖ • Y)
    have hYY : inner ℝ Y Y = ‖Y‖ ^ 2 := real_inner_self_eq_norm_sq Y
    have hYp : inner ℝ Y p.1 = 0 := by rw [real_inner_comm, hY]
    have hXp : inner ℝ X p.1 = 0 := by rw [real_inner_comm, hX]
    have hZp : inner ℝ Z p.1 = 0 := by rw [real_inner_comm, hZ]
    have hXV : inner ℝ X V = (1 - Real.cos ‖Y‖) * inner ℝ Y X := by
      have hXY : inner ℝ X Y = inner ℝ Y X := real_inner_comm Y X
      simp only [V, inner_add_right, inner_sub_right, inner_smul_right, hXp, hXY]; ring
    have hZV : inner ℝ Z V = (1 - Real.cos ‖Y‖) * inner ℝ Y Z := by
      have hZY : inner ℝ Z Y = inner ℝ Y Z := real_inner_comm Y Z
      simp only [V, inner_add_right, inner_sub_right, inner_smul_right, hZp, hZY]; ring
    have hVV : inner ℝ V V = 2 * (1 - Real.cos ‖Y‖) * ‖Y‖ ^ 2 := by
      have hpythag : Real.sin ‖Y‖ ^ 2 + Real.cos ‖Y‖ ^ 2 = 1 := Real.sin_sq_add_cos_sq ‖Y‖
      have hraw : inner ℝ V V =
          (‖Y‖ * Real.sin ‖Y‖) ^ 2 + (1 - Real.cos ‖Y‖) ^ 2 * ‖Y‖ ^ 2 := by
        simp only [V, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, conj_trivial, UnitSphere.inner_self_val,
          hY, hYp, hYY]
        ring
      rw [hraw]
      calc
        (‖Y‖ * Real.sin ‖Y‖) ^ 2 + (1 - Real.cos ‖Y‖) ^ 2 * ‖Y‖ ^ 2
          = (Real.sin ‖Y‖ ^ 2 + Real.cos ‖Y‖ ^ 2 + 1 - 2 * Real.cos ‖Y‖) * ‖Y‖ ^ 2 := by ring
        _ = 2 * (1 - Real.cos ‖Y‖) * ‖Y‖ ^ 2 := by rw [hpythag]; ring
    have hVX : inner ℝ V X = inner ℝ X V := real_inner_comm X V
    have hVZ : inner ℝ V Z = inner ℝ Z V := real_inner_comm Z V
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      hVZ, hXV, hZV, hVV]
    field_simp [hnorm_ne]
    ring

/-- Counterexample showing that the literal printed formula
$X - \frac{\langle Y, X \rangle}{\|Y\|}(Y + \log_{\exp_p X} p)$ in Table II (line 865 of
`content.tex`, using $\|Y\|$ instead of $\|Y\|^2$ and $\exp_p X$
instead of $\exp_p Y$) fails to produce a tangent vector in $T_{\exp_p Y} S^2$: for $n = 2$,
$p = (1, 0, 0)$, and $Y = X = (0, 1 / 2, 0) \in T_p S^2$, the printed expression has inner
product $\frac{1}{4} \sin(1 / 2) \ne 0$ with $\exp_p Y$, whereas `spherePT p Y X` is tangent. -/
theorem spherePT_printed_formula_counterexample :
    ∃ (p : UnitSphere 2) (Y X : EuclideanSpace ℝ (Fin 3)),
      IsSphereTangent p Y ∧ IsSphereTangent p X ∧ ‖Y‖ < Real.pi ∧
        ¬ IsSphereTangent (sphereExp p Y)
          (X - (inner ℝ Y X / ‖Y‖) • (Y + sphereLog (sphereExp p X) p)) := by
  let pVec : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  have hpMem : pVec ∈ UnitSphere 2 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [pVec, Fin.sum_univ_three]
  let p : UnitSphere 2 := ⟨pVec, hpMem⟩
  let Y : EuclideanSpace ℝ (Fin 3) := !₂[0, (1 / 2 : ℝ), 0]
  have hY : IsSphereTangent p Y := by
    rw [isSphereTangent_iff, PiLp.inner_apply]
    simp [p, pVec, Y, Fin.sum_univ_three]
  have hYnorm : ‖Y‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Y, Fin.sum_univ_three]
  have hYlt : ‖Y‖ < Real.pi := by linarith [Real.two_le_pi]
  refine ⟨p, Y, Y, hY, hY, hYlt, ?_⟩
  rw [isSphereTangent_iff, sphereExp_val_of_tangent hY, sphereExpVec_def,
    sphereLog_sphereExp_self hY hYlt, hYnorm]
  have hYY : inner ℝ Y Y = 1 / 4 := by
    rw [real_inner_self_eq_norm_sq, hYnorm]; norm_num
  rw [hYY, PiLp.inner_apply]
  intro hzero
  simp [Fin.sum_univ_three, p, pVec, Y] at hzero
  have hsin : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  nlinarith [Real.cos_sq_add_sin_sq (1 / 2 : ℝ)]

/-- Canonical `ExpLogMaps` structure on the unit sphere $S^n$. -/
noncomputable def sphereExpLogMaps (n : ℕ) :
    ExpLogMaps (UnitSphere n) (fun p ↦ SphereTangent p) where
  exp := fun p X ↦ sphereExp p X.1
  log := fun p q ↦ ⟨sphereLog p q, isSphereTangent_sphereLog p q⟩
  domain := fun p ↦ {q | q.1 ≠ -p.1}
  vecDomain := fun _ ↦ {X | ‖X.1‖ < Real.pi}
  mem_domain_self := fun p h ↦ by
    have h2 : (2 : ℝ) • p.1 = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    have hp0 : p.1 = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 := UnitSphere.norm_val p
    simp [hp0] at h1
  zero_mem_vecDomain := fun _ ↦ by
    change ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ < Real.pi
    simpa using Real.pi_pos
  exp_zero := fun p ↦ sphereExp_zero p
  log_self := fun p ↦ Subtype.ext (sphereLog_self p)
  exp_log := fun {_ _} hq ↦ sphereExp_sphereLog hq
  log_exp := fun {_ X} hX ↦ Subtype.ext (sphereLog_sphereExp X.2 hX)

end SphereManifold

section SpecialOrthogonalManifold

/-- Skew-symmetric Lie algebra predicate $X \in \mathfrak{so}(n) \iff X^{\mathrm{T}} = -X$
(Table I, row 3). -/
def IsSkewSymmMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Xᵀ = -X

/-- Definitional expansion of `IsSkewSymmMatrix`. -/
theorem isSkewSymmMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmMatrix X ↔ Xᵀ = -X := by
  rw [IsSkewSymmMatrix]

/-- The zero matrix is skew-symmetric. -/
@[simp]
theorem isSkewSymmMatrix_zero {n : ℕ} : IsSkewSymmMatrix (0 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [isSkewSymmMatrix_def]

/-- Lie algebra $\mathfrak{so}(n) = \{X \in \mathbb{R}^{n \times n} \mid X^{\mathrm{T}} = -X\}$
as a real submodule of $\mathbb{R}^{n \times n}$ (Table I, row 3). -/
def skewSymmSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | IsSkewSymmMatrix X}
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, isSkewSymmMatrix_def, Matrix.transpose_add]
    rw [Set.mem_ofPred_eq, isSkewSymmMatrix_def] at hX hY
    rw [hX, hY, neg_add]
  zero_mem' := isSkewSymmMatrix_zero
  smul_mem' c {X} hX := by
    rw [Set.mem_ofPred_eq, isSkewSymmMatrix_def, Matrix.transpose_smul]
    rw [Set.mem_ofPred_eq, isSkewSymmMatrix_def] at hX
    rw [hX, smul_neg]

/-- Membership in `skewSymmSubmodule n` is equivalent to `IsSkewSymmMatrix`. -/
@[simp]
theorem mem_skewSymmSubmodule_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ skewSymmSubmodule n ↔ IsSkewSymmMatrix X :=
  Iff.rfl

private def skewUpperEquiv (n : ℕ) :
    skewSymmSubmodule n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j ↦
        if hij : i < j then f ⟨(i, j), hij⟩
        else if hji : j < i then -f ⟨(j, i), hji⟩
        else 0, by
      rw [mem_skewSymmSubmodule_iff, isSkewSymmMatrix_def]
      ext i j
      rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply]
      split_ifs with h1 h2 h3 <;> first | rfl | simp | omega⟩
  left_inv X := by
    ext i j
    dsimp only
    rw [Matrix.of_apply]
    have hX : X.1ᵀ = -X.1 := X.2
    split_ifs with h1 h2
    · rfl
    · have hji : X.1 j i = -X.1 i j := congrFun (congrFun hX i) j
      linarith
    · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hij
      have hii : X.1 i i = -X.1 i i := congrFun (congrFun hX i) i
      linarith
  right_inv f := by
    ext p
    dsimp only
    rw [Matrix.of_apply, dite_eq_left p.2]

private theorem card_strictUpperPairs :
    ∀ n : ℕ, Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2
  | 0 => by
    have : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | n + 1 => by
    let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ≃
        Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} :=
      { toFun
          | ⟨(⟨0, _⟩, ⟨j + 1, hj⟩), _⟩ => Sum.inl ⟨j, Nat.lt_of_succ_lt_succ hj⟩
          | ⟨(⟨i + 1, hi⟩, ⟨j + 1, hj⟩), hij⟩ =>
              Sum.inr ⟨(⟨i, Nat.lt_of_succ_lt_succ hi⟩, ⟨j, Nat.lt_of_succ_lt_succ hj⟩),
                Nat.lt_of_succ_lt_succ hij⟩
          | ⟨(⟨_, _⟩, ⟨0, _⟩), hij⟩ => absurd hij (Fin.not_lt_zero _)
        invFun
          | Sum.inl j => ⟨(0, j.succ), Fin.succ_pos j⟩
          | Sum.inr q => ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_lt_succ_iff.mpr q.2⟩
        left_inv
          | ⟨(⟨0, _⟩, ⟨_ + 1, _⟩), _⟩ => rfl
          | ⟨(⟨_ + 1, _⟩, ⟨_ + 1, _⟩), _⟩ => rfl
          | ⟨(⟨_, _⟩, ⟨0, _⟩), hij⟩ => absurd hij (Fin.not_lt_zero _)
        right_inv
          | Sum.inl ⟨_, _⟩ => rfl
          | Sum.inr ⟨(⟨_, _⟩, ⟨_, _⟩), _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, card_strictUpperPairs n]
    rcases n with _ | n
    · simp
    · have hmul : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + (n + 1) * 2 := by
        simp only [Nat.add_sub_cancel]; ring
      rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
      omega

/-- Real dimension $\dim_{\mathbb{R}} \mathfrak{so}(n) = \frac{n(n-1)}{2}$ (Table I, row 3). -/
theorem finrank_skewSymmSubmodule (n : ℕ) :
    Module.finrank ℝ (skewSymmSubmodule n) = n * (n - 1) / 2 := by
  rw [(skewUpperEquiv n).finrank_eq, Module.finrank_pi, card_strictUpperPairs]

/-- Every skew-symmetric real matrix has trace `0`. -/
theorem trace_eq_zero_of_isSkewSymmMatrix {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSkewSymmMatrix X) : Matrix.trace X = 0 := by
  have htr : Matrix.trace Xᵀ = Matrix.trace (-X) := congrArg Matrix.trace hX
  rw [Matrix.trace_transpose, Matrix.trace_neg] at htr
  linarith

/-- The matrix exponential of a skew-symmetric matrix $X \in \mathfrak{so}(n)$ belongs to the
special orthogonal group $\mathrm{SO}(n)$ (Table II, row 3). -/
theorem exp_mem_specialOrthogonalGroup {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSkewSymmMatrix X) :
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (NormedSpace.exp X) = (NormedSpace.exp X)ᵀ := by
      simp [Matrix.star_eq_conjTranspose]
    have hcomm : Commute X (-X) := (Commute.refl X).neg_right
    rw [hstar, ← Matrix.exp_transpose, hX, ← Matrix.exp_add_of_commute X (-X) hcomm,
      add_neg_cancel, NormedSpace.exp_zero]
  · rw [Matrix.det_exp, trace_eq_zero_of_isSkewSymmMatrix hX, NormedSpace.exp_zero]

/-- Exponential map $\exp_p X = p \exp(X)$ on $\mathrm{SO}(n)$ (Table II, row 3). -/
noncomputable def soExp {n : ℕ} (p : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  classical
  exact if hX : IsSkewSymmMatrix X then p * ⟨NormedSpace.exp X, exp_mem_specialOrthogonalGroup hX⟩
  else p

/-- Definitional expansion of `soExp`. -/
theorem soExp_def {n : ℕ} (p : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    soExp p X =
      by
        classical
        exact if hX : IsSkewSymmMatrix X then
          p * ⟨NormedSpace.exp X, exp_mem_specialOrthogonalGroup hX⟩
        else p := by
  rw [soExp]

/-- Underlying matrix of `soExp p X` when `X` is skew-symmetric. -/
@[simp]
theorem soExp_val_of_isSkewSymm {n : ℕ} (p : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSkewSymmMatrix X) :
    (soExp p X).1 = p.1 * NormedSpace.exp X := by
  rw [soExp_def]
  split_ifs
  rfl

/-- Logarithmic map $\log_p q = \log(p^{\mathrm{T}} q)$ on $\mathrm{SO}(n)$, defined via
`LieAlgebra.principalRealMatrixLog` (Table II, row 3). -/
noncomputable def soLog {n : ℕ} (p q : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  PaperLib.LieAlgebra.principalRealMatrixLog (p.1ᵀ * q.1)

/-- Definitional expansion of `soLog`. -/
theorem soLog_def {n : ℕ} (p q : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    soLog p q = PaperLib.LieAlgebra.principalRealMatrixLog (p.1ᵀ * q.1) := by
  rw [soLog]

/-- Logarithmic map on $\mathrm{SO}(n)$ sends `p` to `0`. -/
@[simp]
theorem soLog_self {n : ℕ} (p : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    soLog p p = 0 := by
  have hp : p.1ᵀ * p.1 = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp p.2.1
    simpa [Matrix.star_eq_conjTranspose] using hu
  rw [soLog_def, hp, PaperLib.LieAlgebra.principalRealMatrixLog_one]

section SpecialOrthogonalOperatorNorm

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

/-- Left-inverse identity $\log_p(\exp_p X) = X$ on $\mathrm{SO}(n)$ for $X \in \mathfrak{so}(n)$
with $\|X\| < \pi$. -/
theorem soLog_soExp {n : ℕ} (p : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSkewSymmMatrix X) (hX_lt : ‖X‖ < Real.pi) :
    soLog p (soExp p X) = X := by
  have hp : p.1ᵀ * p.1 = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp p.2.1
    simpa [Matrix.star_eq_conjTranspose] using hu
  rw [soLog_def, soExp_val_of_isSkewSymm p hX, ← Matrix.mul_assoc, hp, Matrix.one_mul]
  exact PaperLib.LieAlgebra.principalRealMatrixLog_exp_of_norm_lt_pi hX_lt

private lemma norm_pow_succ_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, ‖B ^ (k + 1)‖ ≤ ‖B‖ ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_succ_le B k) (norm_nonneg B))

private lemma transpose_normedSpace_log {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ‖1 - A‖ < 1) :
    (NormedSpace.log A)ᵀ = NormedSpace.log Aᵀ := by
  have hsum : Summable fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1) :=
    NormedSpace.summable_inv_add_one_smul_one_sub_pow hA
  rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow A,
    NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow Aᵀ]
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul
      cont := by
        rw [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
        exact continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply i).comp (continuous_apply j) }
  change trCLM (-∑' j : ℕ, ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)) =
    -∑' j : ℕ, ((j + 1 : ℚ)⁻¹) • (1 - Aᵀ) ^ (j + 1)
  rw [map_neg, trCLM.map_tsum hsum]
  congr 1
  refine tsum_congr fun j ↦ ?_
  change (((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1))ᵀ = ((j + 1 : ℚ)⁻¹) • (1 - Aᵀ) ^ (j + 1)
  rw [← algebraMap_smul ℝ ((j + 1 : ℚ)⁻¹), ← algebraMap_smul ℝ ((j + 1 : ℚ)⁻¹),
    Matrix.transpose_smul, Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one]

private lemma norm_normedSpace_log_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A - 1‖ < 1 / 2) :
    ‖NormedSpace.log A‖ < 1 := by
  have h1A : ‖1 - A‖ < 1 / 2 := by rwa [norm_sub_rev]
  have h1A_lt1 : ‖1 - A‖ < 1 := by linarith
  rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow A, norm_neg]
  have hsum_norm : Summable fun j : ℕ ↦ ‖((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)‖ :=
    NormedSpace.summable_norm_inv_add_one_smul_one_sub_pow h1A_lt1
  have hgeom : Summable fun j : ℕ ↦ ‖1 - A‖ ^ (j + 1) := by
    have hg := (summable_geometric_of_lt_one (norm_nonneg (1 - A)) h1A_lt1).mul_left ‖1 - A‖
    simpa [pow_succ'] using hg
  have hle_sum : ‖∑' j : ℕ, ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)‖ ≤
      ∑' j : ℕ, ‖1 - A‖ ^ (j + 1) := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum (fun j ↦ ?_) hgeom)
    rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
    simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, abs_inv]
    have hge1 : (1 : ℝ) ≤ |(j + 1 : ℝ)| := by
      have hpos : (0 : ℝ) ≤ (j + 1 : ℝ) := by positivity
      rw [abs_of_nonneg hpos]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
    calc
      (|(j + 1 : ℝ)|)⁻¹ * ‖(1 - A) ^ (j + 1)‖
        ≤ 1 * ‖1 - A‖ ^ (j + 1) :=
          mul_le_mul (inv_le_one_of_one_le₀ hge1) (norm_pow_succ_le (1 - A) j)
            (norm_nonneg _) zero_le_one
      _ = ‖1 - A‖ ^ (j + 1) := one_mul _
  have hval : (∑' j : ℕ, ‖1 - A‖ ^ (j + 1)) = ‖1 - A‖ * (1 - ‖1 - A‖)⁻¹ := by
    have hg : (∑' j : ℕ, ‖1 - A‖ ^ (j + 1)) = ∑' j : ℕ, ‖1 - A‖ * ‖1 - A‖ ^ j :=
      tsum_congr fun j ↦ by rw [pow_succ']
    rw [hg, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg (1 - A)) h1A_lt1]
  have hpos : 0 < 1 - ‖1 - A‖ := by linarith
  have hlt1 : ‖1 - A‖ * (1 - ‖1 - A‖)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hpos]; linarith
  linarith

private lemma norm_transpose_sub_one_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hAT_mul : Aᵀ * A = 1) (hA : ‖A - 1‖ < 1 / 2) :
    ‖Aᵀ - 1‖ < 1 := by
  set B : Matrix (Fin n) (Fin n) ℝ := 1 - A
  have hB : ‖B‖ < 1 / 2 := by dsimp [B]; rwa [norm_sub_rev]
  have hB1 : ‖B‖ < 1 := by linarith
  have hgeom0 : Summable fun k : ℕ ↦ ‖B‖ ^ k :=
    summable_geometric_of_lt_one (norm_nonneg B) hB1
  have hnorm_one : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ by simp [Matrix.one_apply, apply_ite nnNorm]
  have hsum : Summable fun k : ℕ ↦ B ^ k :=
    Summable.of_norm_bounded hgeom0 fun k ↦ by
      rcases k with _ | k
      · simpa using hnorm_one
      · exact norm_pow_succ_le B k
  have hsplit : (∑' k : ℕ, B ^ k) = 1 + B * (∑' k : ℕ, B ^ k) := by
    calc
      (∑' k : ℕ, B ^ k) = B ^ 0 + ∑' k : ℕ, B ^ (k + 1) := hsum.tsum_eq_zero_add
      _ = 1 + ∑' k : ℕ, B * B ^ k := by simp [pow_succ']
      _ = 1 + B * (∑' k : ℕ, B ^ k) := by rw [hsum.tsum_mul_left]
  have hAS : A * (∑' k : ℕ, B ^ k) = 1 := by
    have hsub : (1 - B) * (∑' k : ℕ, B ^ k) = 1 := by
      rw [sub_mul, one_mul]; nth_rw 1 [hsplit]; abel
    have h1B : 1 - B = A := sub_sub_cancel 1 A
    rwa [h1B] at hsub
  have hAT_eq : Aᵀ = ∑' k : ℕ, B ^ k := by
    calc
      Aᵀ = Aᵀ * (A * (∑' k : ℕ, B ^ k)) := by rw [hAS, Matrix.mul_one]
      _ = (Aᵀ * A) * (∑' k : ℕ, B ^ k) := by rw [Matrix.mul_assoc]
      _ = ∑' k : ℕ, B ^ k := by rw [hAT_mul, Matrix.one_mul]
  have hdiff : Aᵀ - 1 = ∑' k : ℕ, B ^ (k + 1) := by
    rw [hAT_eq, hsum.tsum_eq_zero_add, pow_zero, add_sub_cancel_left]
  have hgeom : Summable fun k : ℕ ↦ ‖B‖ ^ (k + 1) := by
    simpa [pow_succ'] using hgeom0.mul_left ‖B‖
  have hsum_shift : Summable fun k : ℕ ↦ ‖B ^ (k + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_pow_succ_le B) hgeom
  rw [hdiff]
  have hle1 : ‖∑' k : ℕ, B ^ (k + 1)‖ ≤ ∑' k : ℕ, ‖B‖ ^ (k + 1) :=
    (norm_tsum_le_tsum_norm hsum_shift).trans
      (hsum_shift.tsum_le_tsum (norm_pow_succ_le B) hgeom)
  have hval : (∑' k : ℕ, ‖B‖ ^ (k + 1)) = ‖B‖ * (1 - ‖B‖)⁻¹ := by
    have hg : (∑' k : ℕ, ‖B‖ ^ (k + 1)) = ∑' k : ℕ, ‖B‖ * ‖B‖ ^ k :=
      tsum_congr fun k ↦ by rw [pow_succ']
    rw [hg, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg B) hB1]
  have hpos : 0 < 1 - ‖B‖ := by linarith
  have hlt1 : ‖B‖ * (1 - ‖B‖)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hpos]; linarith
  linarith

/-- For $p, q \in \mathrm{SO}(n)$ with $\|p^{\mathrm{T}} q - I_n\| < 1 / 2$, $\log_p q$ lies in the
skew-symmetric Lie algebra $\mathfrak{so}(n)$ (Table II, row 3). -/
theorem isSkewSymm_soLog_of_norm_sub_one_lt {n : ℕ}
    {p q : Matrix.specialOrthogonalGroup (Fin n) ℝ} (h : ‖p.1ᵀ * q.1 - 1‖ < 1 / 2) :
    IsSkewSymmMatrix (soLog p q) := by
  set A := p.1ᵀ * q.1
  have hA1 : ‖A - 1‖ < 1 := by linarith
  have h1A : ‖1 - A‖ < 1 := by rwa [norm_sub_rev]
  have hexpA : NormedSpace.exp (NormedSpace.log A) = A :=
    NormedSpace.exp_log_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hA1)
  have hAT_mul : Aᵀ * A = 1 := by
    have hp : p.1 * p.1ᵀ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp p.2.1
      simpa [Matrix.star_eq_conjTranspose] using hu
    have hq : q.1ᵀ * q.1 = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff'.mp q.2.1
      simpa [Matrix.star_eq_conjTranspose] using hu
    calc
      (p.1ᵀ * q.1)ᵀ * (p.1ᵀ * q.1) = q.1ᵀ * ((p.1 * p.1ᵀ) * q.1) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hp, Matrix.one_mul, hq]
  set L := NormedSpace.log A
  have hAT_eq : Aᵀ = NormedSpace.exp (-L) := by
    have hcomm : Commute L (-L) := (Commute.refl L).neg_right
    calc
      Aᵀ = Aᵀ * (NormedSpace.exp L * NormedSpace.exp (-L)) := by
        rw [← NormedSpace.exp_add_of_commute hcomm, add_neg_cancel, NormedSpace.exp_zero,
          Matrix.mul_one]
      _ = (Aᵀ * A) * NormedSpace.exp (-L) := by rw [hexpA, ← Matrix.mul_assoc]
      _ = NormedSpace.exp (-L) := by rw [hAT_mul, Matrix.one_mul]
  have hlog_lt_pi : ‖-L‖ < Real.pi := by
    rw [norm_neg]
    have hlt1 := norm_normedSpace_log_lt_one h
    linarith [Real.two_le_pi]
  have hAT_sub : ‖Aᵀ - 1‖ < 1 := norm_transpose_sub_one_lt_one hAT_mul h
  rw [isSkewSymmMatrix_def, soLog_def,
    PaperLib.LieAlgebra.principalRealMatrixLog_eq_log_of_norm_sub_one_lt hA1,
    transpose_normedSpace_log A h1A,
    ← PaperLib.LieAlgebra.principalRealMatrixLog_eq_log_of_norm_sub_one_lt hAT_sub,
    hAT_eq, PaperLib.LieAlgebra.principalRealMatrixLog_exp_of_norm_lt_pi hlog_lt_pi]

/-- Right-inverse identity $\exp_p(\log_p q) = q$ on $\mathrm{SO}(n)$ for
$\|p^{\mathrm{T}} q - I_n\| < 1 / 2$. -/
theorem soExp_soLog_of_norm_sub_one_lt {n : ℕ}
    {p q : Matrix.specialOrthogonalGroup (Fin n) ℝ} (h : ‖p.1ᵀ * q.1 - 1‖ < 1 / 2) :
    soExp p (soLog p q) = q := by
  have hA1 : ‖p.1ᵀ * q.1 - 1‖ < 1 := by linarith
  have hskew : IsSkewSymmMatrix (soLog p q) := isSkewSymm_soLog_of_norm_sub_one_lt h
  have hp : p.1 * p.1ᵀ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp p.2.1
    simpa [Matrix.star_eq_conjTranspose] using hu
  have hexp_log : NormedSpace.exp (soLog p q) = p.1ᵀ * q.1 := by
    rw [soLog_def, PaperLib.LieAlgebra.principalRealMatrixLog_eq_log_of_norm_sub_one_lt hA1]
    exact NormedSpace.exp_log_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hA1)
  ext1
  rw [soExp_val_of_isSkewSymm p hskew]
  change p.1 * NormedSpace.exp (soLog p q) = q.1
  rw [hexp_log, ← Matrix.mul_assoc, hp, Matrix.one_mul]

end SpecialOrthogonalOperatorNorm

/-- Cartan–Schouten 0-connection torsion-free parallel transport
$\mathrm{PT}_{p, Y} X = \exp(-Y/2)\, X\, \exp(Y/2)$ on Lie groups
(Table II, rows 3–5). -/
noncomputable def lieGroupZeroPT {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    [IsTopologicalRing A] (Y X : A) : A :=
  NormedSpace.exp (-(1 / 2 : ℝ) • Y) * X * NormedSpace.exp ((1 / 2 : ℝ) • Y)

/-- Definitional expansion of `lieGroupZeroPT`. -/
theorem lieGroupZeroPT_def {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    [IsTopologicalRing A] (Y X : A) :
    lieGroupZeroPT Y X =
      NormedSpace.exp (-(1 / 2 : ℝ) • Y) * X * NormedSpace.exp ((1 / 2 : ℝ) • Y) := by
  rw [lieGroupZeroPT]

/-- Cartan–Schouten 0-connection parallel transport along `Y = 0` is the identity. -/
@[simp]
theorem lieGroupZeroPT_zero {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    [IsTopologicalRing A] (X : A) :
    lieGroupZeroPT (0 : A) X = X := by
  simp [lieGroupZeroPT_def]

/-- On $\mathrm{SO}(n)$, `lieGroupZeroPT Y` preserves the Lie algebra $\mathfrak{so}(n)$ of
skew-symmetric matrices whenever $Y \in \mathfrak{so}(n)$. -/
theorem isSkewSymm_lieGroupZeroPT {n : ℕ} {Y X : Matrix (Fin n) (Fin n) ℝ}
    (hY : IsSkewSymmMatrix Y) (hX : IsSkewSymmMatrix X) :
    IsSkewSymmMatrix (lieGroupZeroPT Y X) := by
  rw [isSkewSymmMatrix_def, lieGroupZeroPT_def, Matrix.transpose_mul, Matrix.transpose_mul,
    ← Matrix.exp_transpose, ← Matrix.exp_transpose]
  have hY1 : (-(1 / 2 : ℝ) • Y)ᵀ = (1 / 2 : ℝ) • Y := by
    rw [Matrix.transpose_smul, hY, smul_neg, neg_smul, neg_neg]
  have hY2 : ((1 / 2 : ℝ) • Y)ᵀ = -(1 / 2 : ℝ) • Y := by
    rw [Matrix.transpose_smul, hY, smul_neg, neg_smul]
  rw [hY1, hY2, hX, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- On $\mathrm{SO}(n)$, `lieGroupZeroPT Y` preserves the Frobenius inner product
$\langle X, Z \rangle = \mathrm{tr}(X^{\mathrm{T}} Z)$ (Table I, row 3). -/
theorem frobeniusInner_lieGroupZeroPT {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : IsSkewSymmMatrix Y) (X Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace ((lieGroupZeroPT Y X)ᵀ * lieGroupZeroPT Y Z) = Matrix.trace (Xᵀ * Z) := by
  set E₁ := NormedSpace.exp (-(1 / 2 : ℝ) • Y)
  set E₂ := NormedSpace.exp ((1 / 2 : ℝ) • Y)
  have hE₁_tr : E₁ᵀ = E₂ := by
    dsimp [E₁, E₂]
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hY, smul_neg, neg_smul, neg_neg]
  have hE₂_tr : E₂ᵀ = E₁ := by
    dsimp [E₁, E₂]
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hY, smul_neg, neg_smul]
  have hcomm : Commute ((1 / 2 : ℝ) • Y) (-(1 / 2 : ℝ) • Y) :=
    ((Commute.refl Y).smul_left (1 / 2 : ℝ)).smul_right (-(1 / 2 : ℝ))
  have hE₂E₁ : E₂ * E₁ = 1 := by
    dsimp [E₁, E₂]
    have hzero : (1 / 2 : ℝ) • Y + -(1 / 2 : ℝ) • Y = 0 := by module
    rw [← Matrix.exp_add_of_commute ((1 / 2 : ℝ) • Y) (-(1 / 2 : ℝ) • Y) hcomm,
      hzero, NormedSpace.exp_zero]
  have hprod : (lieGroupZeroPT Y X)ᵀ * lieGroupZeroPT Y Z = E₁ * ((Xᵀ * Z) * E₂) := by
    rw [lieGroupZeroPT_def, lieGroupZeroPT_def]
    change (E₁ * X * E₂)ᵀ * (E₁ * Z * E₂) = E₁ * ((Xᵀ * Z) * E₂)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hE₁_tr, hE₂_tr]
    calc
      E₁ * (Xᵀ * E₂) * (E₁ * Z * E₂)
        = E₁ * (Xᵀ * ((E₂ * E₁) * Z) * E₂) := by simp only [Matrix.mul_assoc]
      _ = E₁ * ((Xᵀ * Z) * E₂) := by rw [hE₂E₁, Matrix.one_mul, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, Matrix.mul_assoc, hE₂E₁, Matrix.mul_one]

end SpecialOrthogonalManifold

section UnitQuaternionManifold

/-- Unit quaternion group $\mathrm{U}(1, \mathbb{H}) = \{q \in \mathbb{H} \mid \|q\|^2 = 1\}$,
recalling `unitary (Quaternion ℝ)` (Table I, row 4). -/
abbrev UnitQuaternion :=
  unitary (Quaternion ℝ)

/-- A quaternion $q \in \mathbb{H}$ belongs to `unitary (Quaternion ℝ)` if and only if
$\|q\|^2 = 1$ (Table I, row 4). -/
theorem mem_unitary_quaternion_iff (q : Quaternion ℝ) :
    q ∈ unitary (Quaternion ℝ) ↔ Quaternion.normSq q = 1 := by
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, and_self]
  exact ⟨fun h ↦ by simpa using congrArg (fun x : Quaternion ℝ ↦ x.re) h, fun h ↦ by simp [h]⟩

/-- Pure imaginary quaternion Lie algebra predicate
$X \in \mathfrak{u}(1, \mathbb{H}) \iff \mathrm{Re}(X) = 0$ (Table I, row 4). -/
def IsPureImagQuat (X : Quaternion ℝ) : Prop :=
  X.re = 0

/-- Definitional expansion of `IsPureImagQuat`. -/
theorem isPureImagQuat_def (X : Quaternion ℝ) : IsPureImagQuat X ↔ X.re = 0 := by
  rw [IsPureImagQuat]

/-- The zero quaternion is pure imaginary. -/
@[simp]
theorem isPureImagQuat_zero : IsPureImagQuat (0 : Quaternion ℝ) := by
  rw [IsPureImagQuat]; rfl

/-- Lie algebra $\mathfrak{u}(1, \mathbb{H}) = \{X \in \mathbb{H} \mid \mathrm{Re}(X) = 0\}$
as a real submodule of $\mathbb{H}$ (Table I, row 4). -/
def pureImagQuatSubmodule : Submodule ℝ (Quaternion ℝ) where
  carrier := {X | IsPureImagQuat X}
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, isPureImagQuat_def, Quaternion.re_add]
    rw [Set.mem_ofPred_eq, isPureImagQuat_def] at hX hY
    rw [hX, hY, add_zero]
  zero_mem' := isPureImagQuat_zero
  smul_mem' c {X} hX := by
    rw [Set.mem_ofPred_eq, isPureImagQuat_def, Quaternion.re_smul, smul_eq_mul]
    rw [Set.mem_ofPred_eq, isPureImagQuat_def] at hX
    rw [hX, mul_zero]

/-- Membership in `pureImagQuatSubmodule` is equivalent to `IsPureImagQuat`. -/
@[simp]
theorem mem_pureImagQuatSubmodule_iff (X : Quaternion ℝ) :
    X ∈ pureImagQuatSubmodule ↔ IsPureImagQuat X :=
  Iff.rfl

private def pureImagQuatEquiv : pureImagQuatSubmodule ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![X.1.imI, X.1.imJ, X.1.imK]
  map_add' X Y := by ext i; fin_cases i <;> simp
  map_smul' c X := by ext i; fin_cases i <;> simp
  invFun c := ⟨⟨0, c 0, c 1, c 2⟩, rfl⟩
  left_inv X := by
    apply Subtype.ext
    ext
    · exact X.2.symm
    · simp
    · simp
    · simp
  right_inv c := by ext i; fin_cases i <;> simp

/-- Real dimension $\dim_{\mathbb{R}} \mathfrak{u}(1, \mathbb{H}) = 3$ (Table I, row 4). -/
theorem finrank_pureImagQuatSubmodule :
    Module.finrank ℝ pureImagQuatSubmodule = 3 := by
  rw [pureImagQuatEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Euclidean inner product $\langle X, Y \rangle = X_i Y_i + X_j Y_j + X_k Y_k$ on the Lie
algebra $\mathfrak{u}(1, \mathbb{H})$ of pure imaginary quaternions (Table I, row 4). -/
def quatImagInner (X Y : Quaternion ℝ) : ℝ :=
  X.imI * Y.imI + X.imJ * Y.imJ + X.imK * Y.imK

/-- Definitional expansion of `quatImagInner`. -/
theorem quatImagInner_def (X Y : Quaternion ℝ) :
    quatImagInner X Y = X.imI * Y.imI + X.imJ * Y.imJ + X.imK * Y.imK := by
  rw [quatImagInner]

/-- For pure imaginary quaternions $X, Y \in \mathfrak{u}(1, \mathbb{H})$,
$\langle X, Y \rangle = -\mathrm{Re}(X Y)$. -/
theorem quatImagInner_eq_neg_mul_re {X Y : Quaternion ℝ}
    (hX : IsPureImagQuat X) (hY : IsPureImagQuat Y) :
    quatImagInner X Y = -(X * Y).re := by
  rw [isPureImagQuat_def] at hX hY
  rw [quatImagInner_def, Quaternion.re_mul, hX, hY]
  ring

private theorem star_eq_neg_of_isPureImagQuat {X : Quaternion ℝ} (hX : IsPureImagQuat X) :
    star X = -X := by
  rw [isPureImagQuat_def] at hX
  ext <;> simp [hX]

private theorem star_smul_quat (r : ℝ) (q : Quaternion ℝ) : star (r • q) = r • star q := by
  ext <;> simp

private theorem star_exp_of_isPureImagQuat {X : Quaternion ℝ} (hX : IsPureImagQuat X) :
    star (NormedSpace.exp X) = NormedSpace.exp (-X) := by
  rw [isPureImagQuat_def] at hX
  have hnegX : (-X).re = 0 := by simp [hX]
  rw [Quaternion.exp_of_re_eq_zero X hX, Quaternion.exp_of_re_eq_zero (-X) hnegX,
    star_add, Quaternion.star_coe, star_smul_quat,
    star_eq_neg_of_isPureImagQuat hX, norm_neg]

/-- Cartan–Schouten 0-connection parallel transport $\exp(-Y/2)\, X\, \exp(Y/2)$ preserves the
Lie algebra $\mathfrak{u}(1, \mathbb{H})$ of pure imaginary quaternions (Table II, row 4). -/
theorem isPureImag_lieGroupZeroPT {Y X : Quaternion ℝ}
    (hY : IsPureImagQuat Y) (hX : IsPureImagQuat X) :
    IsPureImagQuat (lieGroupZeroPT Y X) := by
  rw [isPureImagQuat_def] at hY
  have hY1 : IsPureImagQuat (-(1 / 2 : ℝ) • Y) := by simp [isPureImagQuat_def, hY]
  have hY2 : IsPureImagQuat ((1 / 2 : ℝ) • Y) := by simp [isPureImagQuat_def, hY]
  have hstar : star (lieGroupZeroPT Y X) = -lieGroupZeroPT Y X := by
    rw [lieGroupZeroPT_def, star_mul, star_mul, star_exp_of_isPureImagQuat hY1,
      star_exp_of_isPureImagQuat hY2, star_eq_neg_of_isPureImagQuat hX]
    simp [mul_assoc]
  have hre : (star (lieGroupZeroPT Y X)).re = (-lieGroupZeroPT Y X).re :=
    congrArg (fun q : Quaternion ℝ ↦ q.re) hstar
  have hre' : (lieGroupZeroPT Y X).re = -((lieGroupZeroPT Y X).re) := by simpa using hre
  rw [isPureImagQuat_def]
  linarith

/-- On $\mathrm{U}(1, \mathbb{H})$, `lieGroupZeroPT Y` preserves the inner product
`quatImagInner` on $\mathfrak{u}(1, \mathbb{H})$ (Table I, row 4). -/
theorem quatImagInner_lieGroupZeroPT {Y X Z : Quaternion ℝ}
    (hY : IsPureImagQuat Y) (hX : IsPureImagQuat X) (hZ : IsPureImagQuat Z) :
    quatImagInner (lieGroupZeroPT Y X) (lieGroupZeroPT Y Z) = quatImagInner X Z := by
  rw [quatImagInner_eq_neg_mul_re (isPureImag_lieGroupZeroPT hY hX)
    (isPureImag_lieGroupZeroPT hY hZ), quatImagInner_eq_neg_mul_re hX hZ]
  congr 1
  set E₁ := NormedSpace.exp (-(1 / 2 : ℝ) • Y)
  set E₂ := NormedSpace.exp ((1 / 2 : ℝ) • Y)
  have hcomm : Commute ((1 / 2 : ℝ) • Y) (-(1 / 2 : ℝ) • Y) :=
    Commute.smul_right (Commute.smul_left (Commute.refl Y) (1 / 2 : ℝ)) (-(1 / 2 : ℝ))
  have hE₂E₁ : E₂ * E₁ = 1 := by
    let _ : NormedAlgebra ℚ (Quaternion ℝ) := TauCeti.normedAlgebraRatOfReal
    dsimp [E₁, E₂]
    have hzero : (1 / 2 : ℝ) • Y + -(1 / 2 : ℝ) • Y = 0 := by module
    rw [← NormedSpace.exp_add_of_commute hcomm, hzero, NormedSpace.exp_zero]
  have hre_comm : ∀ a b : Quaternion ℝ, (a * b).re = (b * a).re := by
    intro a b; simp only [Quaternion.re_mul]; ring
  rw [lieGroupZeroPT_def, lieGroupZeroPT_def]
  change (E₁ * X * E₂ * (E₁ * Z * E₂)).re = (X * Z).re
  have hprod : E₁ * X * E₂ * (E₁ * Z * E₂) = E₁ * ((X * Z) * E₂) := by
    calc
      E₁ * X * E₂ * (E₁ * Z * E₂)
        = E₁ * (X * ((E₂ * E₁) * Z) * E₂) := by simp only [mul_assoc]
      _ = E₁ * ((X * Z) * E₂) := by rw [hE₂E₁, one_mul, mul_assoc]
  rw [hprod, hre_comm E₁ ((X * Z) * E₂), mul_assoc, hE₂E₁, mul_one]

/-- The exponential of a pure imaginary quaternion $X$ with $\mathrm{Re}(X) = 0$ belongs to
`unitary (Quaternion ℝ)` (Table II, row 4). -/
theorem exp_mem_unitary_quaternion {X : Quaternion ℝ} (hX : IsPureImagQuat X) :
    NormedSpace.exp X ∈ unitary (Quaternion ℝ) := by
  rw [mem_unitary_quaternion_iff, Quaternion.normSq_exp, hX, NormedSpace.exp_zero, one_pow]

/-- Exponential map $\exp_p X = p \exp(X)$ on $\mathrm{U}(1, \mathbb{H})$ (Table II, row 4). -/
noncomputable def quatExp (p : unitary (Quaternion ℝ)) (X : Quaternion ℝ) :
    unitary (Quaternion ℝ) := by
  classical
  exact if hX : IsPureImagQuat X then p * ⟨NormedSpace.exp X, exp_mem_unitary_quaternion hX⟩
  else p

/-- Definitional expansion of `quatExp`. -/
theorem quatExp_def (p : unitary (Quaternion ℝ)) (X : Quaternion ℝ) :
    quatExp p X =
      by
        classical
        exact if hX : IsPureImagQuat X then
          p * ⟨NormedSpace.exp X, exp_mem_unitary_quaternion hX⟩
        else p := by
  rw [quatExp]

/-- Underlying quaternion value of `quatExp p X` when `X` is pure imaginary. -/
@[simp]
theorem quatExp_val_of_pureImag (p : unitary (Quaternion ℝ)) {X : Quaternion ℝ}
    (hX : IsPureImagQuat X) :
    (quatExp p X : Quaternion ℝ) = (p : Quaternion ℝ) * NormedSpace.exp X := by
  classical
  simp [quatExp_def, hX]

/-- Evaluating `quatExp p` at `0` returns `p`. -/
@[simp]
theorem quatExp_zero (p : unitary (Quaternion ℝ)) : quatExp p 0 = p := by
  ext1
  simp [quatExp_val_of_pureImag]

/-- Logarithmic map $\log_p q = \log(p^{-1} q)$ on $\mathrm{U}(1, \mathbb{H})$ (Table II, row 4). -/
noncomputable def quatLog (p q : unitary (Quaternion ℝ)) : Quaternion ℝ :=
  let u : Quaternion ℝ := (p⁻¹ * q : unitary (Quaternion ℝ))
  let v : Quaternion ℝ := ⟨0, u.imI, u.imJ, u.imK⟩
  (Real.arccos u.re / ‖v‖) • v

/-- Definitional expansion of `quatLog`. -/
theorem quatLog_def (p q : unitary (Quaternion ℝ)) :
    quatLog p q =
      let u : Quaternion ℝ := (p⁻¹ * q : unitary (Quaternion ℝ))
      let v : Quaternion ℝ := ⟨0, u.imI, u.imJ, u.imK⟩
      (Real.arccos u.re / ‖v‖) • v := by
  rw [quatLog]

/-- For all $p, q \in \mathrm{U}(1, \mathbb{H})$, $\log_p q$ is pure imaginary. -/
theorem isPureImag_quatLog (p q : unitary (Quaternion ℝ)) :
    IsPureImagQuat (quatLog p q) := by
  simp [isPureImagQuat_def, quatLog_def]

/-- Logarithmic map on $\mathrm{U}(1, \mathbb{H})$ sends `p` to `0`. -/
@[simp]
theorem quatLog_self (p : unitary (Quaternion ℝ)) : quatLog p p = 0 := by
  simp [quatLog_def]

/-- Left-inverse identity $\log_p(\exp_p X) = X$ on $\mathrm{U}(1, \mathbb{H})$ for
$X \in \mathfrak{u}(1, \mathbb{H})$ with $\|X\| < \pi$. -/
theorem quatLog_quatExp {p : unitary (Quaternion ℝ)} {X : Quaternion ℝ}
    (hX : IsPureImagQuat X) (hX_lt : ‖X‖ < Real.pi) :
    quatLog p (quatExp p X) = X := by
  by_cases h0 : X = 0
  · subst h0
    simp
  · have hnorm_pos : 0 < ‖X‖ := norm_pos_iff.mpr h0
    have hsin_pos : 0 < Real.sin ‖X‖ := Real.sin_pos_of_pos_of_lt_pi hnorm_pos hX_lt
    have hXre : X.re = 0 := hX
    have hu_eq : ((p⁻¹ * quatExp p X : unitary (Quaternion ℝ)) : Quaternion ℝ) =
        NormedSpace.exp X := by
      have hq_eq : quatExp p X = p * ⟨NormedSpace.exp X, exp_mem_unitary_quaternion hX⟩ :=
        Subtype.ext (quatExp_val_of_pureImag p hX)
      rw [hq_eq, inv_mul_cancel_left]
    have hexp : NormedSpace.exp X =
        ↑(Real.cos ‖X‖) + (Real.sin ‖X‖ / ‖X‖) • X :=
      Quaternion.exp_of_re_eq_zero X hXre
    have hre : ((p⁻¹ * quatExp p X : unitary (Quaternion ℝ)) : Quaternion ℝ).re =
        Real.cos ‖X‖ := by
      rw [hu_eq, hexp]
      simp [hXre]
    have hv_eq : (⟨0, ((p⁻¹ * quatExp p X : unitary (Quaternion ℝ)) : Quaternion ℝ).imI,
        ((p⁻¹ * quatExp p X : unitary (Quaternion ℝ)) : Quaternion ℝ).imJ,
        ((p⁻¹ * quatExp p X : unitary (Quaternion ℝ)) : Quaternion ℝ).imK⟩ : Quaternion ℝ) =
        (Real.sin ‖X‖ / ‖X‖) • X := by
      rw [hu_eq, hexp]
      ext <;> simp [hXre]
    have hnv : ‖(Real.sin ‖X‖ / ‖X‖) • X‖ = Real.sin ‖X‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsin_pos hnorm_pos)]
      field_simp [ne_of_gt hnorm_pos]
    rw [quatLog_def]
    dsimp only
    rw [hre, hv_eq, hnv, Real.arccos_cos (norm_nonneg X) (le_of_lt hX_lt), smul_smul]
    have hcoef : (‖X‖ / Real.sin ‖X‖) * (Real.sin ‖X‖ / ‖X‖) = 1 := by
      field_simp [ne_of_gt hnorm_pos, ne_of_gt hsin_pos]
    rw [hcoef, one_smul]

/-- Right-inverse identity $\exp_p(\log_p q) = q$ on
$\mathrm{U}(1, \mathbb{H}) \setminus \{-p\}$. -/
theorem quatExp_quatLog {p q : unitary (Quaternion ℝ)}
    (hq : (q : Quaternion ℝ) ≠ -(p : Quaternion ℝ)) :
    quatExp p (quatLog p q) = q := by
  by_cases hpq : q = p
  · subst hpq
    simp
  · set u : Quaternion ℝ := ((p⁻¹ * q : unitary (Quaternion ℝ)) : Quaternion ℝ)
    set v : Quaternion ℝ := ⟨0, u.imI, u.imJ, u.imK⟩
    have hu_mem : Quaternion.normSq u = 1 :=
      (mem_unitary_quaternion_iff u).mp (p⁻¹ * q).2
    have hu_sq : u.re ^ 2 + ‖v‖ ^ 2 = 1 := by
      have hns_u : Quaternion.normSq u = u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 :=
        Quaternion.normSq_def' u
      have hns_v : Quaternion.normSq v = ‖v‖ * ‖v‖ := Quaternion.normSq_eq_norm_mul_self v
      have hns_v' : Quaternion.normSq v = u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 := by
        rw [Quaternion.normSq_def' v]; simp [v]
      nlinarith
    have hu_decomp : u = ↑u.re + v := by ext <;> simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hre_sq : u.re ^ 2 = 1 := by
        have : ‖v‖ = 0 := by simp [hv0]
        nlinarith
      rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
      · have hu1 : u = 1 := by rw [hu_decomp, hv0, h1]; simp
        exact hpq (inv_mul_eq_one.mp (Subtype.ext hu1)).symm
      · have hum1 : u = -1 := by rw [hu_decomp, hv0, hm1]; simp
        have hpqm1 : (p : Quaternion ℝ) * u = -(p : Quaternion ℝ) := by rw [hum1, mul_neg_one]
        have hpu : (p : Quaternion ℝ) * u = (q : Quaternion ℝ) :=
          congrArg Subtype.val (mul_inv_cancel_left p q)
        exact hq (hpu.symm.trans hpqm1)
    have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hre_bounds : -1 ≤ u.re ∧ u.re ≤ 1 := by
      have hsq : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v‖]
      exact ⟨by nlinarith, by nlinarith⟩
    have hre_lt_one : u.re < 1 := by
      refine lt_of_le_of_ne hre_bounds.2 fun h1 ↦ ?_
      have : ‖v‖ ^ 2 = 0 := by nlinarith
      exact ne_of_gt hnv_pos (sq_eq_zero_iff.mp this)
    have hθ_pos : 0 < Real.arccos u.re := Real.arccos_pos.mpr hre_lt_one
    set X : Quaternion ℝ := (Real.arccos u.re / ‖v‖) • v
    have hX_re : X.re = 0 := by simp [X, v]
    have hX_norm : ‖X‖ = Real.arccos u.re := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hθ_pos hnv_pos)]
      field_simp [ne_of_gt hnv_pos]
    have hexpX : NormedSpace.exp X = u := by
      rw [Quaternion.exp_of_re_eq_zero X hX_re, hX_norm,
        Real.cos_arccos hre_bounds.1 hre_bounds.2, Real.sin_arccos]
      have hsin_val : Real.sqrt (1 - u.re ^ 2) = ‖v‖ := by
        have : 1 - u.re ^ 2 = ‖v‖ ^ 2 := by linarith
        rw [this, Real.sqrt_sq (le_of_lt hnv_pos)]
      rw [hsin_val, smul_smul]
      have hcoef : (‖v‖ / Real.arccos u.re) * (Real.arccos u.re / ‖v‖) = 1 := by
        field_simp [ne_of_gt hθ_pos, ne_of_gt hnv_pos]
      rw [hcoef, one_smul, ← hu_decomp]
    ext1
    have hlog_eq : quatLog p q = X := rfl
    rw [hlog_eq, quatExp_val_of_pureImag p hX_re, hexpX]
    exact congrArg Subtype.val (mul_inv_cancel_left p q)

end UnitQuaternionManifold

end Papers.arxiv_2506_01086
