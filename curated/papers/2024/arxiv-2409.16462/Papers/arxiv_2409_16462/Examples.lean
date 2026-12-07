module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Bernal and Jim Lawrence, "Partial Elastic Shape Registration of 3D Surfaces using Dynamic
Programming", arXiv:2409.16462v1, https://arxiv.org/abs/2409.16462v1 (2023 NIST Technical Note
2274, DOI: 10.6028/NIST.TN.2274). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Benchmark Surfaces, Perturbations, and Mesh Area Scaling

Formalization of the computational-experiment mathematical objects, exact rotational symmetries,
perturbation bijections, and triangle-mesh area-scaling identities from Section 8 of Javier Bernal
and Jim Lawrence, *Partial Elastic Shape Registration of 3D Surfaces using Dynamic Programming*
(`arXiv:2409.16462v1`).

## Main declarations

- **Cyclic coordinate permutation rotation**: `Papers.arxiv_2409_16462.cyclicPermRotMatrix`,
  `Papers.arxiv_2409_16462.cyclicPermRotMatrix_apply`,
  `Papers.arxiv_2409_16462.cyclicPermRotMatrix_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2409_16462.cyclicPermRot`, `Papers.arxiv_2409_16462.coe_cyclicPermRot`,
  `Papers.arxiv_2409_16462.toEuclideanLin_cyclicPermRotMatrix`.
- **Sine benchmark surfaces (types 1 and 2)**: `Papers.arxiv_2409_16462.sineSurfaceType1`,
  `Papers.arxiv_2409_16462.sineSurfaceType1_def`,
  `Papers.arxiv_2409_16462.sineSurfaceType2`, `Papers.arxiv_2409_16462.sineSurfaceType2_def`,
  `Papers.arxiv_2409_16462.contDiff_sineSurfaceType1`,
  `Papers.arxiv_2409_16462.contDiff_sineSurfaceType2`,
  `Papers.arxiv_2409_16462.injective_sineSurfaceType1`,
  `Papers.arxiv_2409_16462.injective_sineSurfaceType2`,
  `Papers.arxiv_2409_16462.cyclicPermRotMatrix_mul_sineSurfaceType2`,
  `Papers.arxiv_2409_16462.hasDerivAt_sineSurfaceType1_fst`,
  `Papers.arxiv_2409_16462.hasDerivAt_sineSurfaceType1_snd`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_sineSurfaceType1`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_sineSurfaceType1_ne_zero`,
  `Papers.arxiv_2409_16462.hasDerivAt_sineSurfaceType2_fst`,
  `Papers.arxiv_2409_16462.hasDerivAt_sineSurfaceType2_snd`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_sineSurfaceType2`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_sineSurfaceType2_ne_zero`.
- **Helicoid benchmark surfaces (types 1 and 2)**:
  `Papers.arxiv_2409_16462.helicoidSurfaceType1`,
  `Papers.arxiv_2409_16462.helicoidSurfaceType1_def`,
  `Papers.arxiv_2409_16462.helicoidSurfaceType2`,
  `Papers.arxiv_2409_16462.helicoidSurfaceType2_def`,
  `Papers.arxiv_2409_16462.contDiff_helicoidSurfaceType1`,
  `Papers.arxiv_2409_16462.contDiff_helicoidSurfaceType2`,
  `Papers.arxiv_2409_16462.injective_helicoidSurfaceType1`,
  `Papers.arxiv_2409_16462.injective_helicoidSurfaceType2`,
  `Papers.arxiv_2409_16462.cyclicPermRotMatrix_mul_helicoidSurfaceType2`,
  `Papers.arxiv_2409_16462.hasDerivAt_helicoidSurfaceType1_fst`,
  `Papers.arxiv_2409_16462.hasDerivAt_helicoidSurfaceType1_snd`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_helicoidSurfaceType1`,
  `Papers.arxiv_2409_16462.norm_sq_crossProduct_deriv_helicoidSurfaceType1`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_helicoidSurfaceType1_ne_zero`,
  `Papers.arxiv_2409_16462.hasDerivAt_helicoidSurfaceType2_fst`,
  `Papers.arxiv_2409_16462.hasDerivAt_helicoidSurfaceType2_snd`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_helicoidSurfaceType2`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_helicoidSurfaceType2_ne_zero`.
- **Cosine-sine benchmark surfaces (types 1 and 2)**:
  `Papers.arxiv_2409_16462.cosSinSurfaceType1`,
  `Papers.arxiv_2409_16462.cosSinSurfaceType1_def`,
  `Papers.arxiv_2409_16462.cosSinSurfaceType2`, `Papers.arxiv_2409_16462.cosSinSurfaceType2_def`,
  `Papers.arxiv_2409_16462.contDiff_cosSinSurfaceType1`,
  `Papers.arxiv_2409_16462.contDiff_cosSinSurfaceType2`,
  `Papers.arxiv_2409_16462.injective_cosSinSurfaceType1`,
  `Papers.arxiv_2409_16462.injective_cosSinSurfaceType2`,
  `Papers.arxiv_2409_16462.cyclicPermRotMatrix_mul_cosSinSurfaceType2`,
  `Papers.arxiv_2409_16462.hasDerivAt_cosSinSurfaceType1_fst`,
  `Papers.arxiv_2409_16462.hasDerivAt_cosSinSurfaceType1_snd`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_cosSinSurfaceType1`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_cosSinSurfaceType1_ne_zero`,
  `Papers.arxiv_2409_16462.hasDerivAt_cosSinSurfaceType2_fst`,
  `Papers.arxiv_2409_16462.hasDerivAt_cosSinSurfaceType2_snd`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_cosSinSurfaceType2`,
  `Papers.arxiv_2409_16462.crossProduct_deriv_cosSinSurfaceType2_ne_zero`.
- **Unit-square perturbation maps**: `Papers.arxiv_2409_16462.rPowerPerturb`,
  `Papers.arxiv_2409_16462.rPowerPerturb_def`, `Papers.arxiv_2409_16462.rPowerPerturb_fst`,
  `Papers.arxiv_2409_16462.rPowerPerturb_snd`, `Papers.arxiv_2409_16462.rPowerPerturb_zero_left`,
  `Papers.arxiv_2409_16462.rPowerPerturb_one_left`,
  `Papers.arxiv_2409_16462.rtPowerPerturb`, `Papers.arxiv_2409_16462.rtPowerPerturb_def`,
  `Papers.arxiv_2409_16462.rtPowerPerturb_fst`, `Papers.arxiv_2409_16462.rtPowerPerturb_snd`,
  `Papers.arxiv_2409_16462.bijOn_rPowerPerturb_unitSquare`,
  `Papers.arxiv_2409_16462.bijOn_rtPowerPerturb_unitSquare`,
  `Papers.arxiv_2409_16462.deriv_rpow_five_fourths`,
  `Papers.arxiv_2409_16462.deriv_rpow_five_fourths_pos`.
- **Triangle-mesh surface area and scaling normalization**: `Papers.arxiv_2409_16462.triangleArea`,
  `Papers.arxiv_2409_16462.triangleArea_def`, `Papers.arxiv_2409_16462.meshSurfaceArea`,
  `Papers.arxiv_2409_16462.meshSurfaceArea_def`, `Papers.arxiv_2409_16462.triangleArea_nonneg`,
  `Papers.arxiv_2409_16462.meshSurfaceArea_nonneg`, `Papers.arxiv_2409_16462.triangleArea_smul`,
  `Papers.arxiv_2409_16462.meshSurfaceArea_smul`,
  `Papers.arxiv_2409_16462.meshSurfaceArea_normalize_correct`,
  `Papers.arxiv_2409_16462.meshSurfaceArea_div_sqrt_half_eq_two`,
  `Papers.arxiv_2409_16462.unitSquareMesh`,
  `Papers.arxiv_2409_16462.meshSurfaceArea_unitSquareMesh`,
  `Papers.arxiv_2409_16462.meshSurfaceArea_unitSquareMesh_div_sqrt_half`.

## Source correspondence

Corresponds to Section 8 of `arXiv:2409.16462v1` (`paper_shape_3d_surf.tex`, lines 860–1290):
- Cyclic permutation rotation matrix in `SO(3)` (lines 930, 979, 1047, 1090, 1122, 1202, 1235).
- Sine surfaces of type 1 and type 2 (lines 924–931).
- Helicoid surfaces of type 1 and type 2 (lines 1084–1091).
- Cosine-sine surfaces of type 1 and type 2 (lines 1196–1203).
- Perturbation bijections `(r, t) ↦ (r^{5/4}, t)` and `(r, t) ↦ (r^{5/4}, t^{5/4})` on
  `[0, 1] × [0, 1]` (lines 965, 1042, 1113, 1152, 1226, 1263).
- Triangle-mesh area approximation and scaling normalization (lines 877–884).

## Formalization notes

In Section 8 (`arXiv:2409.16462v1`, lines 881–884), the prose states that to normalize a
discretized surface to approximate area `1`, each point is divided by the square root of half the
approximate area (`√(A / 2)`). Because triangle-mesh area scales quadratically in the vertex
coordinates (`meshSurfaceArea_smul`), dividing every vertex by `√(A / 2)` yields approximate area
`2` rather than `1` (`meshSurfaceArea_div_sqrt_half_eq_two`, witnessed concretely by
`meshSurfaceArea_unitSquareMesh_div_sqrt_half`); normalizing to area `1` requires dividing every
vertex by `√A` (`meshSurfaceArea_normalize_correct`).
-/

public section

open Matrix

namespace Papers.arxiv_2409_16462

/-! ### Private helpers for `EuclideanSpace ℝ (Fin 3)` -/

private lemma hasDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) x := by
  have hpi : HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt x hpi

private lemma contDiff_toLp_fin3 {f₀ f₁ f₂ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (WithLp.toLp 2 ![f₀ p, f₁ p, f₂ p] : EuclideanSpace ℝ (Fin 3))) := by
  refine contDiff_piLp' 2 (fun i ↦ ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-! ### Cyclic Permutation Rotation Matrix -/

/-- The `3 × 3` cyclic coordinate-permutation rotation matrix sending `(a, b, c)` to `(b, c, a)`. -/
def cyclicPermRotMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then (1 : ℝ) else 0

/-- Evaluation of `cyclicPermRotMatrix` on `(i, j)`. -/
@[simp]
lemma cyclicPermRotMatrix_apply (i j : Fin 3) :
    cyclicPermRotMatrix i j = if j = i + 1 then (1 : ℝ) else 0 := by
  rfl

/-- `cyclicPermRotMatrix` belongs to the special orthogonal group `SO(3)`. -/
theorem cyclicPermRotMatrix_mem_specialOrthogonalGroup :
    cyclicPermRotMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicPermRotMatrix_apply,
      Matrix.one_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [Matrix.det_fin_three]
    simp only [cyclicPermRotMatrix_apply]
    norm_num

/-- `cyclicPermRotMatrix` bundled as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
def cyclicPermRot : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨cyclicPermRotMatrix, cyclicPermRotMatrix_mem_specialOrthogonalGroup⟩

@[simp]
lemma coe_cyclicPermRot :
    (cyclicPermRot : Matrix (Fin 3) (Fin 3) ℝ) = cyclicPermRotMatrix := by
  rfl

/-- The Euclidean linear action of `cyclicPermRotMatrix` sends `(a, b, c)` to `(b, c, a)`. -/
theorem toEuclideanLin_cyclicPermRotMatrix (a b c : ℝ) :
    cyclicPermRotMatrix.toEuclideanLin (WithLp.toLp 2 ![a, b, c]) =
      WithLp.toLp 2 ![b, c, a] := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, cyclicPermRotMatrix_apply,
    Fin.sum_univ_three]
  fin_cases i <;> simp

/-! ### Benchmark Family 1: Sine Surfaces -/

/-- Type 1 sine benchmark surface `(r, t) ↦ (r, t, sin (k π r))` on `ℝ × ℝ`. -/
noncomputable def sineSurfaceType1 (k : ℕ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2, Real.sin (k * Real.pi * p.1)]

/-- Definitional expansion of `sineSurfaceType1`. -/
lemma sineSurfaceType1_def (k : ℕ) (p : ℝ × ℝ) :
    sineSurfaceType1 k p = WithLp.toLp 2 ![p.1, p.2, Real.sin (k * Real.pi * p.1)] := by
  rfl

/-- Type 2 sine benchmark surface `(r, t) ↦ (sin (k π r), r, t)` on `ℝ × ℝ`. -/
noncomputable def sineSurfaceType2 (k : ℕ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (k * Real.pi * p.1), p.1, p.2]

/-- Definitional expansion of `sineSurfaceType2`. -/
lemma sineSurfaceType2_def (k : ℕ) (p : ℝ × ℝ) :
    sineSurfaceType2 k p = WithLp.toLp 2 ![Real.sin (k * Real.pi * p.1), p.1, p.2] := by
  rfl

/-- The type 1 sine surface is `C^∞`-smooth on `ℝ × ℝ`. -/
theorem contDiff_sineSurfaceType1 (k : ℕ) : ContDiff ℝ ⊤ (sineSurfaceType1 k) := by
  refine contDiff_toLp_fin3 contDiff_fst contDiff_snd ?_
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)

/-- The type 2 sine surface is `C^∞`-smooth on `ℝ × ℝ`. -/
theorem contDiff_sineSurfaceType2 (k : ℕ) : ContDiff ℝ ⊤ (sineSurfaceType2 k) := by
  refine contDiff_toLp_fin3 ?_ contDiff_fst contDiff_snd
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)

/-- The type 1 sine surface parametrization is globally injective. -/
theorem injective_sineSurfaceType1 (k : ℕ) : Function.Injective (sineSurfaceType1 k) := by
  intro p q h
  have h0 : p.1 = q.1 := by simpa [sineSurfaceType1] using congr_arg (fun v ↦ v 0) h
  have h1 : p.2 = q.2 := by simpa [sineSurfaceType1] using congr_arg (fun v ↦ v 1) h
  exact Prod.ext h0 h1

/-- The type 2 sine surface parametrization is globally injective. -/
theorem injective_sineSurfaceType2 (k : ℕ) : Function.Injective (sineSurfaceType2 k) := by
  intro p q h
  have h1 : p.1 = q.1 := by simpa [sineSurfaceType2] using congr_arg (fun v ↦ v 1) h
  have h2 : p.2 = q.2 := by simpa [sineSurfaceType2] using congr_arg (fun v ↦ v 2) h
  exact Prod.ext h1 h2

/-- Applying `cyclicPermRotMatrix` to the type 2 sine surface yields the type 1 sine surface. -/
theorem cyclicPermRotMatrix_mul_sineSurfaceType2 (k : ℕ) (p : ℝ × ℝ) :
    cyclicPermRotMatrix.toEuclideanLin (sineSurfaceType2 k p) = sineSurfaceType1 k p :=
  toEuclideanLin_cyclicPermRotMatrix (Real.sin (k * Real.pi * p.1)) p.1 p.2

/-- Partial derivative of `sineSurfaceType1 k` with respect to the first parameter `r`. -/
theorem hasDerivAt_sineSurfaceType1_fst (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ sineSurfaceType1 k (r, p.2))
      (WithLp.toLp 2 ![1, 0, (k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.1)]) p.1 := by
  refine hasDerivAt_toLp_fin3 (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2) ?_
  have hlin : HasDerivAt (fun r : ℝ ↦ (k : ℝ) * Real.pi * r) ((k : ℝ) * Real.pi) p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul ((k : ℝ) * Real.pi)
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * r))
      (Real.cos ((k : ℝ) * Real.pi * p.1) * ((k : ℝ) * Real.pi)) p.1 :=
    (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * p.1)).comp p.1 hlin
  convert hsin using 1
  ring

/-- Partial derivative of `sineSurfaceType1 k` with respect to the second parameter `t`. -/
theorem hasDerivAt_sineSurfaceType1_snd (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ sineSurfaceType1 k (p.1, t))
      (WithLp.toLp 2 ![0, 1, 0]) p.2 :=
  hasDerivAt_toLp_fin3 (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
    (hasDerivAt_const p.2 (Real.sin (k * Real.pi * p.1)))

/-- Exact cross product of the coordinate partial derivatives of `sineSurfaceType1 k`. -/
theorem crossProduct_deriv_sineSurfaceType1 (k : ℕ) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ sineSurfaceType1 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ sineSurfaceType1 k (p.1, t)) p.2) =
      ![-((k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.1)), 0, 1] := by
  rw [(hasDerivAt_sineSurfaceType1_fst k p).deriv, (hasDerivAt_sineSurfaceType1_snd k p).deriv]
  ext i
  simp only [cross_apply]
  fin_cases i <;> simp

/-- `sineSurfaceType1 k` is regular everywhere: its partial derivatives have nonzero cross
product at every point `(r, t)`. -/
theorem crossProduct_deriv_sineSurfaceType1_ne_zero (k : ℕ) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ sineSurfaceType1 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ sineSurfaceType1 k (p.1, t)) p.2) ≠ 0 := by
  rw [crossProduct_deriv_sineSurfaceType1]
  intro h
  have h2 := congr_fun h 2
  norm_num at h2

/-- Partial derivative of `sineSurfaceType2 k` with respect to the first parameter `r`. -/
theorem hasDerivAt_sineSurfaceType2_fst (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ sineSurfaceType2 k (r, p.2))
      (WithLp.toLp 2 ![(k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.1), 1, 0]) p.1 := by
  refine hasDerivAt_toLp_fin3 ?_ (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  have hlin : HasDerivAt (fun r : ℝ ↦ (k : ℝ) * Real.pi * r) ((k : ℝ) * Real.pi) p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul ((k : ℝ) * Real.pi)
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * r))
      (Real.cos ((k : ℝ) * Real.pi * p.1) * ((k : ℝ) * Real.pi)) p.1 :=
    (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * p.1)).comp p.1 hlin
  convert hsin using 1
  ring

/-- Partial derivative of `sineSurfaceType2 k` with respect to the second parameter `t`. -/
theorem hasDerivAt_sineSurfaceType2_snd (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ sineSurfaceType2 k (p.1, t))
      (WithLp.toLp 2 ![0, 0, 1]) p.2 :=
  hasDerivAt_toLp_fin3 (hasDerivAt_const p.2 (Real.sin (k * Real.pi * p.1)))
    (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)

/-- Exact cross product of the coordinate partial derivatives of `sineSurfaceType2 k`. -/
theorem crossProduct_deriv_sineSurfaceType2 (k : ℕ) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ sineSurfaceType2 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ sineSurfaceType2 k (p.1, t)) p.2) =
      ![1, -((k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.1)), 0] := by
  rw [(hasDerivAt_sineSurfaceType2_fst k p).deriv, (hasDerivAt_sineSurfaceType2_snd k p).deriv]
  ext i
  simp only [cross_apply]
  fin_cases i <;> simp

/-- `sineSurfaceType2 k` is regular everywhere: its partial derivatives have nonzero cross
product at every point `(r, t)`. -/
theorem crossProduct_deriv_sineSurfaceType2_ne_zero (k : ℕ) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ sineSurfaceType2 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ sineSurfaceType2 k (p.1, t)) p.2) ≠ 0 := by
  rw [crossProduct_deriv_sineSurfaceType2]
  intro h
  have h0 := congr_fun h 0
  norm_num at h0

/-! ### Benchmark Family 2: Helicoid Surfaces -/

/-- Type 1 helicoid benchmark surface `(r, t) ↦ (r cos(k π t), r sin(k π t), k π t)` on
`ℝ × ℝ`. -/
noncomputable def helicoidSurfaceType1 (k : ℕ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![p.1 * Real.cos (k * Real.pi * p.2), p.1 * Real.sin (k * Real.pi * p.2), k * Real.pi * p.2]

/-- Definitional expansion of `helicoidSurfaceType1`. -/
lemma helicoidSurfaceType1_def (k : ℕ) (p : ℝ × ℝ) :
    helicoidSurfaceType1 k p = WithLp.toLp 2
      ![p.1 * Real.cos (k * Real.pi * p.2), p.1 * Real.sin (k * Real.pi * p.2),
        k * Real.pi * p.2] := by
  rfl

/-- Type 2 helicoid benchmark surface `(r, t) ↦ (k π t, r cos(k π t), r sin(k π t))` on
`ℝ × ℝ`. -/
noncomputable def helicoidSurfaceType2 (k : ℕ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![k * Real.pi * p.2, p.1 * Real.cos (k * Real.pi * p.2), p.1 * Real.sin (k * Real.pi * p.2)]

/-- Definitional expansion of `helicoidSurfaceType2`. -/
lemma helicoidSurfaceType2_def (k : ℕ) (p : ℝ × ℝ) :
    helicoidSurfaceType2 k p = WithLp.toLp 2
      ![k * Real.pi * p.2, p.1 * Real.cos (k * Real.pi * p.2),
        p.1 * Real.sin (k * Real.pi * p.2)] := by
  rfl

/-- The type 1 helicoid surface is `C^∞`-smooth on `ℝ × ℝ`. -/
theorem contDiff_helicoidSurfaceType1 (k : ℕ) : ContDiff ℝ ⊤ (helicoidSurfaceType1 k) := by
  have hθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (k : ℝ) * Real.pi * p.2) :=
    contDiff_const.mul contDiff_snd
  exact contDiff_toLp_fin3 (contDiff_fst.mul (Real.contDiff_cos.comp hθ))
    (contDiff_fst.mul (Real.contDiff_sin.comp hθ)) hθ

/-- The type 2 helicoid surface is `C^∞`-smooth on `ℝ × ℝ`. -/
theorem contDiff_helicoidSurfaceType2 (k : ℕ) : ContDiff ℝ ⊤ (helicoidSurfaceType2 k) := by
  have hθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (k : ℝ) * Real.pi * p.2) :=
    contDiff_const.mul contDiff_snd
  exact contDiff_toLp_fin3 hθ (contDiff_fst.mul (Real.contDiff_cos.comp hθ))
    (contDiff_fst.mul (Real.contDiff_sin.comp hθ))

/-- For `k ≠ 0`, the type 1 helicoid surface parametrization is globally injective. -/
theorem injective_helicoidSurfaceType1 {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (helicoidSurfaceType1 k) := by
  intro p q h
  have h0 : p.1 * Real.cos (k * Real.pi * p.2) = q.1 * Real.cos (k * Real.pi * q.2) := by
    simpa [helicoidSurfaceType1] using congr_arg (fun v ↦ v 0) h
  have h1 : p.1 * Real.sin (k * Real.pi * p.2) = q.1 * Real.sin (k * Real.pi * q.2) := by
    simpa [helicoidSurfaceType1] using congr_arg (fun v ↦ v 1) h
  have h2 : (k : ℝ) * Real.pi * p.2 = (k : ℝ) * Real.pi * q.2 := by
    simpa [helicoidSurfaceType1] using congr_arg (fun v ↦ v 2) h
  have hkpi : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) Real.pi_ne_zero
  have ht : p.2 = q.2 := mul_left_cancel₀ hkpi h2
  rw [ht] at h0 h1
  have hr : p.1 = q.1 := by
    have hcomb :
        (p.1 * Real.cos (k * Real.pi * q.2)) * Real.cos (k * Real.pi * q.2) +
          (p.1 * Real.sin (k * Real.pi * q.2)) * Real.sin (k * Real.pi * q.2) =
        (q.1 * Real.cos (k * Real.pi * q.2)) * Real.cos (k * Real.pi * q.2) +
          (q.1 * Real.sin (k * Real.pi * q.2)) * Real.sin (k * Real.pi * q.2) := by
      rw [h0, h1]
    have htrig := Real.cos_sq_add_sin_sq (k * Real.pi * q.2)
    have hL :
        (p.1 * Real.cos (k * Real.pi * q.2)) * Real.cos (k * Real.pi * q.2) +
          (p.1 * Real.sin (k * Real.pi * q.2)) * Real.sin (k * Real.pi * q.2) = p.1 := by
      calc _ = p.1 * (Real.cos (k * Real.pi * q.2) ^ 2 + Real.sin (k * Real.pi * q.2) ^ 2) := by
            ring
        _ = p.1 := by rw [htrig, mul_one]
    have hR :
        (q.1 * Real.cos (k * Real.pi * q.2)) * Real.cos (k * Real.pi * q.2) +
          (q.1 * Real.sin (k * Real.pi * q.2)) * Real.sin (k * Real.pi * q.2) = q.1 := by
      calc _ = q.1 * (Real.cos (k * Real.pi * q.2) ^ 2 + Real.sin (k * Real.pi * q.2) ^ 2) := by
            ring
        _ = q.1 := by rw [htrig, mul_one]
    rw [hL, hR] at hcomb
    exact hcomb
  exact Prod.ext hr ht

/-- Applying `cyclicPermRotMatrix` to the type 2 helicoid surface yields the type 1 helicoid
surface. -/
theorem cyclicPermRotMatrix_mul_helicoidSurfaceType2 (k : ℕ) (p : ℝ × ℝ) :
    cyclicPermRotMatrix.toEuclideanLin (helicoidSurfaceType2 k p) = helicoidSurfaceType1 k p :=
  toEuclideanLin_cyclicPermRotMatrix (k * Real.pi * p.2)
    (p.1 * Real.cos (k * Real.pi * p.2)) (p.1 * Real.sin (k * Real.pi * p.2))

/-- For `k ≠ 0`, the type 2 helicoid surface parametrization is globally injective. -/
theorem injective_helicoidSurfaceType2 {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (helicoidSurfaceType2 k) := by
  intro p q h
  apply injective_helicoidSurfaceType1 hk
  rw [← cyclicPermRotMatrix_mul_helicoidSurfaceType2,
    ← cyclicPermRotMatrix_mul_helicoidSurfaceType2, h]

/-- Partial derivative of `helicoidSurfaceType1 k` with respect to the first parameter `r`. -/
theorem hasDerivAt_helicoidSurfaceType1_fst (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ helicoidSurfaceType1 k (r, p.2))
      (WithLp.toLp 2 ![Real.cos (k * Real.pi * p.2), Real.sin (k * Real.pi * p.2), 0]) p.1 := by
  refine hasDerivAt_toLp_fin3 ?_ ?_ (hasDerivAt_const p.1 ((k : ℝ) * Real.pi * p.2))
  · simpa using (hasDerivAt_id p.1).mul_const (Real.cos (k * Real.pi * p.2))
  · simpa using (hasDerivAt_id p.1).mul_const (Real.sin (k * Real.pi * p.2))

/-- Partial derivative of `helicoidSurfaceType1 k` with respect to the second parameter `t`. -/
theorem hasDerivAt_helicoidSurfaceType1_snd (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ helicoidSurfaceType1 k (p.1, t))
      (WithLp.toLp 2
        ![-(p.1 * ((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * p.2)),
          p.1 * ((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * p.2),
          (k : ℝ) * Real.pi]) p.2 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul ((k : ℝ) * Real.pi)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t))
      (-Real.sin ((k : ℝ) * Real.pi * p.2) * ((k : ℝ) * Real.pi)) p.2 :=
    (Real.hasDerivAt_cos ((k : ℝ) * Real.pi * p.2)).comp p.2 hlin
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t))
      (Real.cos ((k : ℝ) * Real.pi * p.2) * ((k : ℝ) * Real.pi)) p.2 :=
    (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * p.2)).comp p.2 hlin
  refine hasDerivAt_toLp_fin3 ?_ ?_ hlin
  · convert hcos.const_mul p.1 using 1
    ring
  · convert hsin.const_mul p.1 using 1
    ring

/-- Exact cross product of the coordinate partial derivatives of `helicoidSurfaceType1 k`. -/
theorem crossProduct_deriv_helicoidSurfaceType1 (k : ℕ) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ helicoidSurfaceType1 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ helicoidSurfaceType1 k (p.1, t)) p.2) =
      ![(k : ℝ) * Real.pi * Real.sin (k * Real.pi * p.2),
        -((k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.2)),
        (k : ℝ) * Real.pi * p.1] := by
  rw [(hasDerivAt_helicoidSurfaceType1_fst k p).deriv,
    (hasDerivAt_helicoidSurfaceType1_snd k p).deriv]
  ext i
  simp only [cross_apply]
  fin_cases i
  · simp [mul_comm]
  · simp [mul_comm]
  · simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons]
    have htrig := Real.cos_sq_add_sin_sq (k * Real.pi * p.2)
    calc
      Real.cos (k * Real.pi * p.2) * (p.1 * ((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * p.2)) -
          Real.sin (k * Real.pi * p.2) *
            -(p.1 * ((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * p.2))
        = (k : ℝ) * Real.pi * p.1 *
            (Real.cos (k * Real.pi * p.2) ^ 2 + Real.sin (k * Real.pi * p.2) ^ 2) := by ring
      _ = (k : ℝ) * Real.pi * p.1 := by rw [htrig, mul_one]

/-- Exact squared Euclidean norm of the cross product of the partial derivatives of
`helicoidSurfaceType1 k`. -/
theorem norm_sq_crossProduct_deriv_helicoidSurfaceType1 (k : ℕ) (p : ℝ × ℝ) :
    ‖WithLp.toLp 2
      (WithLp.ofLp (deriv (fun r ↦ helicoidSurfaceType1 k (r, p.2)) p.1) ⨯₃
        WithLp.ofLp (deriv (fun t ↦ helicoidSurfaceType1 k (p.1, t)) p.2))‖ ^ 2 =
      ((k : ℝ) * Real.pi) ^ 2 * (1 + p.1 ^ 2) := by
  rw [crossProduct_deriv_helicoidSurfaceType1, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have htrig := Real.cos_sq_add_sin_sq (k * Real.pi * p.2)
  calc
    ((k : ℝ) * Real.pi * Real.sin (k * Real.pi * p.2)) ^ 2 +
        (-((k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.2))) ^ 2 +
        ((k : ℝ) * Real.pi * p.1) ^ 2
      = ((k : ℝ) * Real.pi) ^ 2 *
          (Real.cos (k * Real.pi * p.2) ^ 2 + Real.sin (k * Real.pi * p.2) ^ 2 + p.1 ^ 2) := by
        ring
    _ = ((k : ℝ) * Real.pi) ^ 2 * (1 + p.1 ^ 2) := by rw [htrig]

/-- For `k ≠ 0`, `helicoidSurfaceType1 k` is regular everywhere: its partial derivatives have
nonzero cross product at every point `(r, t)`. -/
theorem crossProduct_deriv_helicoidSurfaceType1_ne_zero {k : ℕ} (hk : k ≠ 0) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ helicoidSurfaceType1 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ helicoidSurfaceType1 k (p.1, t)) p.2) ≠ 0 := by
  intro h
  have hsq := norm_sq_crossProduct_deriv_helicoidSurfaceType1 k p
  rw [h] at hsq
  have hzero : ‖(WithLp.toLp 2 (0 : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 0 := by simp
  rw [hzero] at hsq
  have hpos : 0 < ((k : ℝ) * Real.pi) ^ 2 * (1 + p.1 ^ 2) := by
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    positivity
  linarith

/-- Partial derivative of `helicoidSurfaceType2 k` with respect to the first parameter `r`. -/
theorem hasDerivAt_helicoidSurfaceType2_fst (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ helicoidSurfaceType2 k (r, p.2))
      (WithLp.toLp 2 ![0, Real.cos (k * Real.pi * p.2), Real.sin (k * Real.pi * p.2)]) p.1 := by
  refine hasDerivAt_toLp_fin3 (hasDerivAt_const p.1 ((k : ℝ) * Real.pi * p.2)) ?_ ?_
  · simpa using (hasDerivAt_id p.1).mul_const (Real.cos (k * Real.pi * p.2))
  · simpa using (hasDerivAt_id p.1).mul_const (Real.sin (k * Real.pi * p.2))

/-- Partial derivative of `helicoidSurfaceType2 k` with respect to the second parameter `t`. -/
theorem hasDerivAt_helicoidSurfaceType2_snd (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ helicoidSurfaceType2 k (p.1, t))
      (WithLp.toLp 2
        ![(k : ℝ) * Real.pi,
          -(p.1 * ((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * p.2)),
          p.1 * ((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * p.2)]) p.2 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul ((k : ℝ) * Real.pi)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t))
      (-Real.sin ((k : ℝ) * Real.pi * p.2) * ((k : ℝ) * Real.pi)) p.2 :=
    (Real.hasDerivAt_cos ((k : ℝ) * Real.pi * p.2)).comp p.2 hlin
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t))
      (Real.cos ((k : ℝ) * Real.pi * p.2) * ((k : ℝ) * Real.pi)) p.2 :=
    (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * p.2)).comp p.2 hlin
  refine hasDerivAt_toLp_fin3 hlin ?_ ?_
  · convert hcos.const_mul p.1 using 1
    ring
  · convert hsin.const_mul p.1 using 1
    ring

/-- Exact cross product of the coordinate partial derivatives of `helicoidSurfaceType2 k`. -/
theorem crossProduct_deriv_helicoidSurfaceType2 (k : ℕ) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ helicoidSurfaceType2 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ helicoidSurfaceType2 k (p.1, t)) p.2) =
      ![(k : ℝ) * Real.pi * p.1,
        (k : ℝ) * Real.pi * Real.sin (k * Real.pi * p.2),
        -((k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.2))] := by
  rw [(hasDerivAt_helicoidSurfaceType2_fst k p).deriv,
    (hasDerivAt_helicoidSurfaceType2_snd k p).deriv]
  ext i
  simp only [cross_apply]
  fin_cases i
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have htrig := Real.cos_sq_add_sin_sq (k * Real.pi * p.2)
    calc
      Real.cos (k * Real.pi * p.2) * (p.1 * ((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * p.2)) -
          Real.sin (k * Real.pi * p.2) *
            -(p.1 * ((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * p.2))
        = (k : ℝ) * Real.pi * p.1 *
            (Real.cos (k * Real.pi * p.2) ^ 2 + Real.sin (k * Real.pi * p.2) ^ 2) := by ring
      _ = (k : ℝ) * Real.pi * p.1 := by rw [htrig, mul_one]
  · simp [mul_comm]
  · simp [mul_comm]

/-- For `k ≠ 0`, `helicoidSurfaceType2 k` is regular everywhere: its partial derivatives have
nonzero cross product at every point `(r, t)`. -/
theorem crossProduct_deriv_helicoidSurfaceType2_ne_zero {k : ℕ} (hk : k ≠ 0) (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ helicoidSurfaceType2 k (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ helicoidSurfaceType2 k (p.1, t)) p.2) ≠ 0 := by
  rw [crossProduct_deriv_helicoidSurfaceType2]
  intro h
  have h1 : (k : ℝ) * Real.pi * Real.sin (k * Real.pi * p.2) = 0 := by
    simpa using congr_fun h 1
  have h2 : -((k : ℝ) * Real.pi * Real.cos (k * Real.pi * p.2)) = 0 := by
    simpa using congr_fun h 2
  have hkpi : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) Real.pi_ne_zero
  have hsin : Real.sin (k * Real.pi * p.2) = 0 := (mul_eq_zero.mp h1).resolve_left hkpi
  have hcos : Real.cos (k * Real.pi * p.2) = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left hkpi
  have htrig := Real.cos_sq_add_sin_sq (k * Real.pi * p.2)
  rw [hcos, hsin] at htrig
  norm_num at htrig

/-! ### Benchmark Family 3: Cosine-Sine Surfaces -/

/-- Type 1 cosine-sine benchmark surface
`(r, t) ↦ (r, t, cos (π / 2 * r) * sin (π / 2 * t))` on `ℝ × ℝ`. -/
noncomputable def cosSinSurfaceType1 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2, Real.cos (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2)]

/-- Definitional expansion of `cosSinSurfaceType1`. -/
lemma cosSinSurfaceType1_def (p : ℝ × ℝ) :
    cosSinSurfaceType1 p =
      WithLp.toLp 2 ![p.1, p.2, Real.cos (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2)] := by
  rfl

/-- Type 2 cosine-sine benchmark surface
`(r, t) ↦ (cos (π / 2 * r) * sin (π / 2 * t), r, t)` on `ℝ × ℝ`. -/
noncomputable def cosSinSurfaceType2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2), p.1, p.2]

/-- Definitional expansion of `cosSinSurfaceType2`. -/
lemma cosSinSurfaceType2_def (p : ℝ × ℝ) :
    cosSinSurfaceType2 p =
      WithLp.toLp 2 ![Real.cos (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2), p.1, p.2] := by
  rfl

/-- The type 1 cosine-sine surface is `C^∞`-smooth on `ℝ × ℝ`. -/
theorem contDiff_cosSinSurfaceType1 : ContDiff ℝ ⊤ cosSinSurfaceType1 := by
  refine contDiff_toLp_fin3 contDiff_fst contDiff_snd ?_
  exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-- The type 2 cosine-sine surface is `C^∞`-smooth on `ℝ × ℝ`. -/
theorem contDiff_cosSinSurfaceType2 : ContDiff ℝ ⊤ cosSinSurfaceType2 := by
  refine contDiff_toLp_fin3 ?_ contDiff_fst contDiff_snd
  exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-- The type 1 cosine-sine surface parametrization is globally injective. -/
theorem injective_cosSinSurfaceType1 : Function.Injective cosSinSurfaceType1 := by
  intro p q h
  have h0 : p.1 = q.1 := by simpa [cosSinSurfaceType1] using congr_arg (fun v ↦ v 0) h
  have h1 : p.2 = q.2 := by simpa [cosSinSurfaceType1] using congr_arg (fun v ↦ v 1) h
  exact Prod.ext h0 h1

/-- The type 2 cosine-sine surface parametrization is globally injective. -/
theorem injective_cosSinSurfaceType2 : Function.Injective cosSinSurfaceType2 := by
  intro p q h
  have h1 : p.1 = q.1 := by simpa [cosSinSurfaceType2] using congr_arg (fun v ↦ v 1) h
  have h2 : p.2 = q.2 := by simpa [cosSinSurfaceType2] using congr_arg (fun v ↦ v 2) h
  exact Prod.ext h1 h2

/-- Applying `cyclicPermRotMatrix` to the type 2 cosine-sine surface yields the type 1
cosine-sine surface. -/
theorem cyclicPermRotMatrix_mul_cosSinSurfaceType2 (p : ℝ × ℝ) :
    cyclicPermRotMatrix.toEuclideanLin (cosSinSurfaceType2 p) = cosSinSurfaceType1 p :=
  toEuclideanLin_cyclicPermRotMatrix
    (Real.cos (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2)) p.1 p.2

/-- Partial derivative of `cosSinSurfaceType1` with respect to the first parameter `r`. -/
theorem hasDerivAt_cosSinSurfaceType1_fst (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ cosSinSurfaceType1 (r, p.2))
      (WithLp.toLp 2
        ![1, 0, -(Real.pi / 2 * Real.sin (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2))])
      p.1 := by
  refine hasDerivAt_toLp_fin3 (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2) ?_
  have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi / 2 * r) (Real.pi / 2) p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul (Real.pi / 2)
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (Real.pi / 2 * r))
      (-Real.sin (Real.pi / 2 * p.1) * (Real.pi / 2)) p.1 :=
    (Real.hasDerivAt_cos (Real.pi / 2 * p.1)).comp p.1 hlin
  convert hcos.mul_const (Real.sin (Real.pi / 2 * p.2)) using 1
  ring

/-- Partial derivative of `cosSinSurfaceType1` with respect to the second parameter `t`. -/
theorem hasDerivAt_cosSinSurfaceType1_snd (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ cosSinSurfaceType1 (p.1, t))
      (WithLp.toLp 2
        ![0, 1, Real.pi / 2 * Real.cos (Real.pi / 2 * p.1) * Real.cos (Real.pi / 2 * p.2)])
      p.2 := by
  refine hasDerivAt_toLp_fin3 (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2) ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t) (Real.pi / 2) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (Real.pi / 2)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t))
      (Real.cos (Real.pi / 2 * p.2) * (Real.pi / 2)) p.2 :=
    (Real.hasDerivAt_sin (Real.pi / 2 * p.2)).comp p.2 hlin
  convert hsin.const_mul (Real.cos (Real.pi / 2 * p.1)) using 1
  ring

/-- Exact cross product of the coordinate partial derivatives of `cosSinSurfaceType1`. -/
theorem crossProduct_deriv_cosSinSurfaceType1 (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ cosSinSurfaceType1 (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ cosSinSurfaceType1 (p.1, t)) p.2) =
      ![Real.pi / 2 * Real.sin (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2),
        -(Real.pi / 2 * Real.cos (Real.pi / 2 * p.1) * Real.cos (Real.pi / 2 * p.2)),
        1] := by
  rw [(hasDerivAt_cosSinSurfaceType1_fst p).deriv, (hasDerivAt_cosSinSurfaceType1_snd p).deriv]
  ext i
  simp only [cross_apply]
  fin_cases i <;> simp

/-- `cosSinSurfaceType1` is regular everywhere: the third coordinate of the cross product of its
partial derivatives is `1`, hence nonzero everywhere. -/
theorem crossProduct_deriv_cosSinSurfaceType1_ne_zero (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ cosSinSurfaceType1 (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ cosSinSurfaceType1 (p.1, t)) p.2) ≠ 0 := by
  rw [crossProduct_deriv_cosSinSurfaceType1]
  intro h
  have h2 := congr_fun h 2
  norm_num at h2

/-- Partial derivative of `cosSinSurfaceType2` with respect to the first parameter `r`. -/
theorem hasDerivAt_cosSinSurfaceType2_fst (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ cosSinSurfaceType2 (r, p.2))
      (WithLp.toLp 2
        ![-(Real.pi / 2 * Real.sin (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2)), 1, 0])
      p.1 := by
  refine hasDerivAt_toLp_fin3 ?_ (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi / 2 * r) (Real.pi / 2) p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul (Real.pi / 2)
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (Real.pi / 2 * r))
      (-Real.sin (Real.pi / 2 * p.1) * (Real.pi / 2)) p.1 :=
    (Real.hasDerivAt_cos (Real.pi / 2 * p.1)).comp p.1 hlin
  convert hcos.mul_const (Real.sin (Real.pi / 2 * p.2)) using 1
  ring

/-- Partial derivative of `cosSinSurfaceType2` with respect to the second parameter `t`. -/
theorem hasDerivAt_cosSinSurfaceType2_snd (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ cosSinSurfaceType2 (p.1, t))
      (WithLp.toLp 2
        ![Real.pi / 2 * Real.cos (Real.pi / 2 * p.1) * Real.cos (Real.pi / 2 * p.2), 0, 1])
      p.2 := by
  refine hasDerivAt_toLp_fin3 ?_ (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t) (Real.pi / 2) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (Real.pi / 2)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t))
      (Real.cos (Real.pi / 2 * p.2) * (Real.pi / 2)) p.2 :=
    (Real.hasDerivAt_sin (Real.pi / 2 * p.2)).comp p.2 hlin
  convert hsin.const_mul (Real.cos (Real.pi / 2 * p.1)) using 1
  ring

/-- Exact cross product of the coordinate partial derivatives of `cosSinSurfaceType2`. -/
theorem crossProduct_deriv_cosSinSurfaceType2 (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ cosSinSurfaceType2 (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ cosSinSurfaceType2 (p.1, t)) p.2) =
      ![1,
        Real.pi / 2 * Real.sin (Real.pi / 2 * p.1) * Real.sin (Real.pi / 2 * p.2),
        -(Real.pi / 2 * Real.cos (Real.pi / 2 * p.1) * Real.cos (Real.pi / 2 * p.2))] := by
  rw [(hasDerivAt_cosSinSurfaceType2_fst p).deriv, (hasDerivAt_cosSinSurfaceType2_snd p).deriv]
  ext i
  simp only [cross_apply]
  fin_cases i <;> simp

/-- `cosSinSurfaceType2` is regular everywhere: its partial derivatives have nonzero cross
product at every point `(r, t)`. -/
theorem crossProduct_deriv_cosSinSurfaceType2_ne_zero (p : ℝ × ℝ) :
    WithLp.ofLp (deriv (fun r ↦ cosSinSurfaceType2 (r, p.2)) p.1) ⨯₃
      WithLp.ofLp (deriv (fun t ↦ cosSinSurfaceType2 (p.1, t)) p.2) ≠ 0 := by
  rw [crossProduct_deriv_cosSinSurfaceType2]
  intro h
  have h0 := congr_fun h 0
  norm_num at h0

/-! ### Perturbation Maps on `[0, 1] × [0, 1]` -/

/-- The `r`-only power perturbation `γ₁(r, t) = (r^{5/4}, t)`. -/
noncomputable def rPowerPerturb (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ ((5 : ℝ) / 4), p.2)

/-- Definitional expansion of `rPowerPerturb`. -/
lemma rPowerPerturb_def (p : ℝ × ℝ) :
    rPowerPerturb p = (p.1 ^ ((5 : ℝ) / 4), p.2) := by
  rfl

/-- First coordinate of `rPowerPerturb`. -/
@[simp]
lemma rPowerPerturb_fst (p : ℝ × ℝ) : (rPowerPerturb p).1 = p.1 ^ ((5 : ℝ) / 4) := by
  rfl

/-- The `(r, t)` power perturbation `γ₂(r, t) = (r^{5/4}, t^{5/4})`. -/
noncomputable def rtPowerPerturb (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ ((5 : ℝ) / 4), p.2 ^ ((5 : ℝ) / 4))

/-- Definitional expansion of `rtPowerPerturb`. -/
lemma rtPowerPerturb_def (p : ℝ × ℝ) :
    rtPowerPerturb p = (p.1 ^ ((5 : ℝ) / 4), p.2 ^ ((5 : ℝ) / 4)) := by
  rfl

/-- First coordinate of `rtPowerPerturb`. -/
@[simp]
lemma rtPowerPerturb_fst (p : ℝ × ℝ) : (rtPowerPerturb p).1 = p.1 ^ ((5 : ℝ) / 4) := by
  rfl

/-- Second coordinate of `rtPowerPerturb`. -/
@[simp]
lemma rtPowerPerturb_snd (p : ℝ × ℝ) : (rtPowerPerturb p).2 = p.2 ^ ((5 : ℝ) / 4) := by
  rfl

private lemma bijOn_rpow_five_fourths_unitInterval :
    Set.BijOn (fun x : ℝ ↦ x ^ ((5 : ℝ) / 4)) (Set.Icc 0 1) (Set.Icc 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 (by norm_num)⟩
  · intro x hx y hy hxy
    have hinv : ((5 : ℝ) / 4) * ((4 : ℝ) / 5) = 1 := by norm_num
    have h := congr_arg (fun z : ℝ ↦ z ^ ((4 : ℝ) / 5)) hxy
    dsimp only at h
    rw [← Real.rpow_mul hx.1, ← Real.rpow_mul hy.1, hinv, Real.rpow_one, Real.rpow_one] at h
    exact h
  · intro y hy
    refine ⟨y ^ ((4 : ℝ) / 5),
      ⟨Real.rpow_nonneg hy.1 _, Real.rpow_le_one hy.1 hy.2 (by norm_num)⟩, ?_⟩
    dsimp only
    rw [← Real.rpow_mul hy.1]
    norm_num

/-- `rPowerPerturb` restricts to a bijection from `[0, 1] × [0, 1]` onto `[0, 1] × [0, 1]`. -/
theorem bijOn_rPowerPerturb_unitSquare :
    Set.BijOn rPowerPerturb (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  bijOn_rpow_five_fourths_unitInterval.prodMap (Set.bijOn_id (Set.Icc (0 : ℝ) 1))

/-- `rtPowerPerturb` restricts to a bijection from `[0, 1] × [0, 1]` onto `[0, 1] × [0, 1]`. -/
theorem bijOn_rtPowerPerturb_unitSquare :
    Set.BijOn rtPowerPerturb (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  bijOn_rpow_five_fourths_unitInterval.prodMap bijOn_rpow_five_fourths_unitInterval

/-- `rPowerPerturb` leaves the second coordinate `t` unchanged. -/
@[simp]
theorem rPowerPerturb_snd (p : ℝ × ℝ) : (rPowerPerturb p).2 = p.2 := by
  rfl

/-- `rPowerPerturb` fixes the boundary `r = 0`. -/
@[simp]
theorem rPowerPerturb_zero_left (t : ℝ) : rPowerPerturb (0, t) = (0, t) := by
  simp [rPowerPerturb, Real.zero_rpow (by norm_num : ((5 : ℝ) / 4) ≠ 0)]

/-- `rPowerPerturb` fixes the boundary `r = 1`. -/
@[simp]
theorem rPowerPerturb_one_left (t : ℝ) : rPowerPerturb (1, t) = (1, t) := by
  simp [rPowerPerturb]

/-- For every `r : ℝ`, `x ↦ x^{5/4}` is differentiable at `r` with derivative `(5/4) r^{1/4}`. -/
theorem deriv_rpow_five_fourths (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ ((5 : ℝ) / 4)) ((5 / 4 : ℝ) * r ^ ((1 : ℝ) / 4)) r := by
  have h := Real.hasDerivAt_rpow_const (x := r) (p := (5 : ℝ) / 4) (Or.inr (by norm_num))
  have hexp : (5 : ℝ) / 4 - 1 = (1 : ℝ) / 4 := by norm_num
  rwa [hexp] at h

/-- For `r > 0`, the derivative `(5/4) r^{1/4}` of `x ↦ x^{5/4}` is strictly positive. -/
theorem deriv_rpow_five_fourths_pos {r : ℝ} (hr : 0 < r) :
    0 < (5 / 4 : ℝ) * r ^ ((1 : ℝ) / 4) := by
  have hpow : 0 < r ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hr _
  positivity

/-! ### Triangle-Mesh Surface Area and Scaling Normalization -/

/-- Area `(1 / 2) ‖(b - a) × (c - a)‖` of the Euclidean triangle with vertices `a`, `b`, `c` in
`ℝ³`. -/
noncomputable def triangleArea (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (WithLp.ofLp (b - a) ⨯₃ WithLp.ofLp (c - a))‖

/-- Definitional expansion of `triangleArea`. -/
lemma triangleArea_def (a b c : EuclideanSpace ℝ (Fin 3)) :
    triangleArea a b c =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (WithLp.ofLp (b - a) ⨯₃ WithLp.ofLp (c - a))‖ := by
  rfl

/-- Approximate area of an `(M + 1) × (N + 1)` grid discretization of a 3D surface obtained by
splitting each grid cell into two triangles with vertices `(p_{i,j}, p_{i+1,j+1}, p_{i,j+1})` and
`(p_{i,j}, p_{i+1,j}, p_{i+1,j+1})`. -/
noncomputable def meshSurfaceArea {M N : ℕ}
    (pts : Fin (M + 1) → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N,
    (triangleArea (pts i.castSucc j.castSucc) (pts i.succ j.succ) (pts i.castSucc j.succ) +
      triangleArea (pts i.castSucc j.castSucc) (pts i.succ j.castSucc) (pts i.succ j.succ))

/-- Definitional expansion of `meshSurfaceArea`. -/
lemma meshSurfaceArea_def {M N : ℕ}
    (pts : Fin (M + 1) → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    meshSurfaceArea pts = ∑ i : Fin M, ∑ j : Fin N,
      (triangleArea (pts i.castSucc j.castSucc) (pts i.succ j.succ) (pts i.castSucc j.succ) +
        triangleArea (pts i.castSucc j.castSucc) (pts i.succ j.castSucc) (pts i.succ j.succ)) := by
  rfl

/-- Triangle area is always nonnegative. -/
theorem triangleArea_nonneg (a b c : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ triangleArea a b c := by
  unfold triangleArea
  positivity

/-- Triangle-mesh surface area is always nonnegative. -/
theorem meshSurfaceArea_nonneg {M N : ℕ}
    (pts : Fin (M + 1) → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ meshSurfaceArea pts := by
  unfold meshSurfaceArea
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact add_nonneg (triangleArea_nonneg _ _ _) (triangleArea_nonneg _ _ _)

/-- Scaling all three vertices of a triangle by `s : ℝ` scales its area by `s ^ 2`. -/
theorem triangleArea_smul (s : ℝ) (a b c : EuclideanSpace ℝ (Fin 3)) :
    triangleArea (s • a) (s • b) (s • c) = s ^ 2 * triangleArea a b c := by
  unfold triangleArea
  have hcross :
      WithLp.toLp 2 (WithLp.ofLp (s • b - s • a) ⨯₃ WithLp.ofLp (s • c - s • a)) =
        (s * s) • WithLp.toLp 2 (WithLp.ofLp (b - a) ⨯₃ WithLp.ofLp (c - a)) := by
    rw [← smul_sub, ← smul_sub]
    have hof : ∀ v : EuclideanSpace ℝ (Fin 3), WithLp.ofLp (s • v) = s • WithLp.ofLp v :=
      fun _ ↦ rfl
    rw [hof, hof, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    rfl
  rw [hcross, norm_smul, Real.norm_eq_abs, ← sq, abs_sq]
  ring

/-- Scaling every vertex of a triangulated surface mesh by `s : ℝ` scales its total surface area
by `s ^ 2`. -/
theorem meshSurfaceArea_smul {M N : ℕ} (s : ℝ)
    (pts : Fin (M + 1) → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    meshSurfaceArea (fun i j ↦ s • pts i j) = s ^ 2 * meshSurfaceArea pts := by
  unfold meshSurfaceArea
  simp_rw [triangleArea_smul, ← mul_add, ← Finset.mul_sum]

/-- Normalizing a triangulated surface mesh of positive area `A` by dividing every vertex by `√A`
yields a mesh of exact area `1`. -/
theorem meshSurfaceArea_normalize_correct {M N : ℕ}
    (pts : Fin (M + 1) → Fin (N + 1) → EuclideanSpace ℝ (Fin 3))
    (hpos : 0 < meshSurfaceArea pts) :
    meshSurfaceArea (fun i j ↦ (Real.sqrt (meshSurfaceArea pts))⁻¹ • pts i j) = 1 := by
  rw [meshSurfaceArea_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Dividing every vertex of a triangulated surface mesh of positive area `A` by `√(A / 2)`
yields a mesh of exact area `2` (rather than `1`). -/
theorem meshSurfaceArea_div_sqrt_half_eq_two {M N : ℕ}
    (pts : Fin (M + 1) → Fin (N + 1) → EuclideanSpace ℝ (Fin 3))
    (hpos : 0 < meshSurfaceArea pts) :
    meshSurfaceArea (fun i j ↦ (Real.sqrt (meshSurfaceArea pts / 2))⁻¹ • pts i j) = 2 := by
  rw [meshSurfaceArea_smul, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ meshSurfaceArea pts / 2)]
  field_simp [hpos.ne']

/-- Concrete `2 × 2` grid sampling the four corners of the planar unit square `[0, 1] × [0, 1]`
in `ℝ³`. -/
def unitSquareMesh : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1, 0 => WithLp.toLp 2 ![1, 0, 0]
  | 0, 1 => WithLp.toLp 2 ![0, 1, 0]
  | 1, 1 => WithLp.toLp 2 ![1, 1, 0]

/-- The unit-square mesh has exact triangle-mesh surface area `1`. -/
theorem meshSurfaceArea_unitSquareMesh : meshSurfaceArea unitSquareMesh = 1 := by
  have hnorm1 : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hnorm2 : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := hnorm1
  have htri1 :
      triangleArea (unitSquareMesh 0 0) (unitSquareMesh 1 1) (unitSquareMesh 0 1) = 1 / 2 := by
    unfold triangleArea
    have hvec :
        WithLp.toLp 2 (WithLp.ofLp (unitSquareMesh 1 1 - unitSquareMesh 0 0) ⨯₃
          WithLp.ofLp (unitSquareMesh 0 1 - unitSquareMesh 0 0)) =
          (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      ext i
      simp only [cross_apply, unitSquareMesh]
      fin_cases i <;> simp
    rw [hvec, hnorm1, mul_one]
  have htri2 :
      triangleArea (unitSquareMesh 0 0) (unitSquareMesh 1 0) (unitSquareMesh 1 1) = 1 / 2 := by
    unfold triangleArea
    have hvec :
        WithLp.toLp 2 (WithLp.ofLp (unitSquareMesh 1 0 - unitSquareMesh 0 0) ⨯₃
          WithLp.ofLp (unitSquareMesh 1 1 - unitSquareMesh 0 0)) =
          (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      ext i
      simp only [cross_apply, unitSquareMesh]
      fin_cases i <;> simp
    rw [hvec, hnorm2, mul_one]
  unfold meshSurfaceArea
  simp only [Fin.sum_univ_one]
  change triangleArea (unitSquareMesh 0 0) (unitSquareMesh 1 1) (unitSquareMesh 0 1) +
    triangleArea (unitSquareMesh 0 0) (unitSquareMesh 1 0) (unitSquareMesh 1 1) = 1
  rw [htri1, htri2]
  norm_num

/-- Concrete counterexample to the `√(A / 2)` scaling statement: dividing the unit-square mesh
vertices by `√(meshSurfaceArea unitSquareMesh / 2)` gives area `2 ≠ 1`. -/
theorem meshSurfaceArea_unitSquareMesh_div_sqrt_half :
    meshSurfaceArea
      (fun i j ↦ (Real.sqrt (meshSurfaceArea unitSquareMesh / 2))⁻¹ • unitSquareMesh i j) = 2 ∧
    meshSurfaceArea
      (fun i j ↦ (Real.sqrt (meshSurfaceArea unitSquareMesh / 2))⁻¹ • unitSquareMesh i j) ≠ 1 := by
  have hpos : 0 < meshSurfaceArea unitSquareMesh := by
    rw [meshSurfaceArea_unitSquareMesh]
    norm_num
  have h2 := meshSurfaceArea_div_sqrt_half_eq_two unitSquareMesh hpos
  exact ⟨h2, by rw [h2]; norm_num⟩

end Papers.arxiv_2409_16462
