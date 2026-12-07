module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2307_00078.SystemModel

/-!
# Derivatives of $SO(3)$ Orientation Matrices and Line-of-Sight Geometry

Formalizes the exact partial and Fréchet derivatives of the 3D $SO(3)$ orientation matrix
`orientationMatrix`, rotated local coordinates `localCoord`, centroid distance `centroidDist`,
and unit line-of-sight vector `unitLOS`, together with the passive-rotation null-vector existence
lemma along any nonzero axis (`arXiv:2307.00078v1`, Section III-A and Section IV).

## Main declarations

- `Papers.arxiv_2307_00078.orientationMatrixDeriv`,
  `Papers.arxiv_2307_00078.hasDerivAt_orientationMatrix`,
  `Papers.arxiv_2307_00078.hasDerivAt_localCoord`: derivatives of $\mathbf{Q}(\mathbf{\Phi})$
  and $\mathbf{s} = \mathbf{Q}(\mathbf{\Phi})\tilde{\mathbf{s}}$ with respect to Euler angles.
- `Papers.arxiv_2307_00078.hasFDerivAt_centroidDist_dest`,
  `Papers.arxiv_2307_00078.hasFDerivAt_centroidDist_source`: exact Fréchet gradients of
  $d_{BU} = \|\mathbf{p}_U - \mathbf{p}_B\|_2$.
- `Papers.arxiv_2307_00078.hasFDerivAt_unitLOS_dest`,
  `Papers.arxiv_2307_00078.hasFDerivAt_unitLOS_source`: exact Fréchet Jacobians of
  $\mathbf{\Delta}_{BU} = (\mathbf{p}_U - \mathbf{p}_B)/d_{BU}$, correcting the omissions and
  sign error in `main.tex` Eqs. `(7)`–`(8)` (lines 570 and 572).
- `Papers.arxiv_2307_00078.orientationMatrixDeriv_skew`,
  `Papers.arxiv_2307_00078.exists_ne_zero_sum_orientationMatrixDeriv_transpose_mulVec`:
  skew-symmetry of $\mathbf{Q}(\mathbf{\Phi})^T \frac{\partial \mathbf{Q}}{\partial \Phi_k}$ and
  existence of a nonzero Euler variation leaving any axis $\mathbf{u} \neq \mathbf{0}$ fixed.

## Source correspondence

- `main.tex` Section III-A (`lines 566–573`,
  Eqs. `(6)`–`(8)`, and `lines 591–592`): `hasFDerivAt_centroidDist_*`, `hasFDerivAt_unitLOS_*`,
  `hasDerivAt_orientationMatrix`, `hasDerivAt_localCoord`. In `main.tex` Eqs. `(7)`–`(8)`
  (lines 570 and 572), the numerators of $\nabla_{\mathbf{p}_B} \mathbf{\Delta}_{BU}$ and
  $\nabla_{\mathbf{p}_U} \mathbf{\Delta}_{BU}$ omit the $3 \times 3$ identity matrix
  $\mathbf{I}_3$ on $\mp d_{BU}$ (and the transpose on the gradient vector), and line 570 also
  writes $\nabla_{\mathbf{p}_U} d_{BU}$ instead of $\nabla_{\mathbf{p}_B} d_{BU} =
  -\nabla_{\mathbf{p}_U} d_{BU}$, flipping the sign of the outer-product term;
  `hasFDerivAt_unitLOS_dest` and `hasFDerivAt_unitLOS_source` prove the exact corrected matrix
  Jacobians. See `Papers/arxiv_2307_00078/README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Real Matrix

/-! ### 1. Orientation Matrix and Coordinate-Update Derivatives -/

/-- Directional derivative $\frac{\partial \mathbf{Q}(\mathbf{\Phi})}{\partial \Phi_k}$ of the
$Z$–$Y$–$X$ orientation matrix `orientationMatrix Φ` with respect to Euler angle index
`k : Fin 3`. -/
@[expose] def orientationMatrixDeriv (Φ : Fin 3 → ℝ) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  match k with
  | 0 => (Dynamics.rotMatZ (Φ 0) * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) *
      Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2)
  | 1 => Dynamics.rotMatZ (Φ 0) *
      (Dynamics.rotMatY (Φ 1) * TauCeti.crossProductMatrix ℝ ![0, 1, 0]) *
      Dynamics.rotMatX (Φ 2)
  | 2 => Dynamics.rotMatZ (Φ 0) * Dynamics.rotMatY (Φ 1) *
      (Dynamics.rotMatX (Φ 2) * TauCeti.crossProductMatrix ℝ ![1, 0, 0])

/-- Definitional unfolding lemma for `orientationMatrixDeriv`. -/
theorem orientationMatrixDeriv_def (Φ : Fin 3 → ℝ) (k : Fin 3) :
    orientationMatrixDeriv Φ k =
      match k with
      | 0 => (Dynamics.rotMatZ (Φ 0) * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) *
          Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2)
      | 1 => Dynamics.rotMatZ (Φ 0) *
          (Dynamics.rotMatY (Φ 1) * TauCeti.crossProductMatrix ℝ ![0, 1, 0]) *
          Dynamics.rotMatX (Φ 2)
      | 2 => Dynamics.rotMatZ (Φ 0) * Dynamics.rotMatY (Φ 1) *
          (Dynamics.rotMatX (Φ 2) * TauCeti.crossProductMatrix ℝ ![1, 0, 0]) := rfl

/-- Derivative of the single-coordinate update curve `s ↦ Function.update p k s` at `p k`. -/
theorem hasDerivAt_update_real (p : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun s ↦ Function.update p k s) (Pi.single k (1 : ℝ)) (p k) := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i = k
  · subst hi
    refine ((hasDerivAt_id (p i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv ?_
    simp
  · refine ((hasDerivAt_const (p k) (p i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [Function.update_of_ne hi])).congr_deriv ?_
    simp [Pi.single_eq_of_ne hi]

/-- Entrywise derivative of `orientationMatrix` along the $k$-th Euler coordinate
`Function.update Φ k s`. -/
theorem hasDerivAt_orientationMatrix (Φ : Fin 3 → ℝ) (k i j : Fin 3) :
    HasDerivAt (fun s ↦ orientationMatrix (Function.update Φ k s) i j)
      (orientationMatrixDeriv Φ k i j) (Φ k) := by
  fin_cases k
  · change HasDerivAt (fun s ↦ orientationMatrix (Function.update Φ 0 s) i j)
      (orientationMatrixDeriv Φ 0 i j) (Φ 0)
    have hfun : (fun s ↦ orientationMatrix (Function.update Φ 0 s) i j) =
        (fun s ↦ (Dynamics.rotMatZ s * Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2)) i j) := by
      ext s; rfl
    rw [hfun]
    have hZ : ∀ a b : Fin 3, HasDerivAt (fun s ↦ Dynamics.rotMatZ s a b)
        ((Dynamics.rotMatZ (Φ 0) * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) a b) (Φ 0) :=
      fun a b ↦ Dynamics.hasDerivAt_rotMatZ (Φ 0) a b
    have hZY : ∀ a b : Fin 3,
        HasDerivAt (fun s ↦ (Dynamics.rotMatZ s * Dynamics.rotMatY (Φ 1)) a b)
          (((Dynamics.rotMatZ (Φ 0) * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) *
            Dynamics.rotMatY (Φ 1)) a b) (Φ 0) := by
      intro a b
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun r _ ↦ (hZ a r).mul_const _
    simp only [orientationMatrixDeriv, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun r _ ↦ (hZY i r).mul_const _
  · change HasDerivAt (fun s ↦ orientationMatrix (Function.update Φ 1 s) i j)
      (orientationMatrixDeriv Φ 1 i j) (Φ 1)
    have hfun : (fun s ↦ orientationMatrix (Function.update Φ 1 s) i j) =
        (fun s ↦ (Dynamics.rotMatZ (Φ 0) * Dynamics.rotMatY s * Dynamics.rotMatX (Φ 2)) i j) := by
      ext s; rfl
    rw [hfun]
    have hY : ∀ a b : Fin 3, HasDerivAt (fun s ↦ Dynamics.rotMatY s a b)
        ((Dynamics.rotMatY (Φ 1) * TauCeti.crossProductMatrix ℝ ![0, 1, 0]) a b) (Φ 1) :=
      fun a b ↦ Dynamics.hasDerivAt_rotMatY (Φ 1) a b
    have hZY : ∀ a b : Fin 3,
        HasDerivAt (fun s ↦ (Dynamics.rotMatZ (Φ 0) * Dynamics.rotMatY s) a b)
          ((Dynamics.rotMatZ (Φ 0) *
            (Dynamics.rotMatY (Φ 1) * TauCeti.crossProductMatrix ℝ ![0, 1, 0])) a b) (Φ 1) := by
      intro a b
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun r _ ↦ (hY r b).const_mul _
    simp only [orientationMatrixDeriv, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun r _ ↦ (hZY i r).mul_const _
  · change HasDerivAt (fun s ↦ orientationMatrix (Function.update Φ 2 s) i j)
      (orientationMatrixDeriv Φ 2 i j) (Φ 2)
    have hfun : (fun s ↦ orientationMatrix (Function.update Φ 2 s) i j) =
        (fun s ↦ (Dynamics.rotMatZ (Φ 0) * Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX s) i j) := by
      ext s; rfl
    rw [hfun]
    have hX : ∀ a b : Fin 3, HasDerivAt (fun s ↦ Dynamics.rotMatX s a b)
        ((Dynamics.rotMatX (Φ 2) * TauCeti.crossProductMatrix ℝ ![1, 0, 0]) a b) (Φ 2) :=
      fun a b ↦ Dynamics.hasDerivAt_rotMatX (Φ 2) a b
    simp only [orientationMatrixDeriv, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun r _ ↦ (hX r j).const_mul _

/-- Entrywise derivative of the rotated local coordinate $\mathbf{s} = \mathbf{Q}(\mathbf{\Phi})
\tilde{\mathbf{s}}$ with respect to Euler angle $\Phi_k$. -/
theorem hasDerivAt_localCoord (Φ tildeS : Fin 3 → ℝ) (k i : Fin 3) :
    HasDerivAt (fun s ↦ localCoord (Function.update Φ k s) tildeS i)
      ((orientationMatrixDeriv Φ k *ᵥ tildeS) i) (Φ k) := by
  simp only [localCoord_def, Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_orientationMatrix Φ k i j).mul_const _

/-! ### 2. Centroid Distance and Unit Line-of-Sight Fréchet Jacobians -/

/-- Fréchet derivative of $d_{BU} = \|\mathbf{p}_U - \mathbf{p}_B\|_2$ with respect to
destination centroid $\mathbf{p}_U$, given by $\mathbf{v} \mapsto \mathbf{\Delta}_{BU} \cdot
\mathbf{v}$ when $\mathbf{p}_U \neq \mathbf{p}_B$. -/
theorem hasFDerivAt_centroidDist_dest {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    HasFDerivAt (fun p ↦ centroidDist pB p)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ unitLOS pB pU ⬝ᵥ v
          map_add' := fun u v ↦ dotProduct_add _ u v
          map_smul' := fun (r : ℝ) v ↦ dotProduct_smul r (unitLOS pB pU) v }) pU := by
  have hd_pos : 0 < centroidDist pB pU := centroidDist_pos_of_ne hne
  have hsq_pos : 0 < (pU - pB) ⬝ᵥ (pU - pB) := by
    rw [← centroidDist_sq]
    exact sq_pos_of_pos hd_pos
  have hnormSq : HasFDerivAt (fun p : Fin 3 → ℝ ↦ (p - pB) ⬝ᵥ (p - pB))
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ (2 : ℝ) * ((pU - pB) ⬝ᵥ v)
          map_add' := fun u v ↦ by rw [dotProduct_add, mul_add]
          map_smul' := fun (r : ℝ) v ↦ by
            simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]
            ring }) pU := by
    have hcomp : ∀ i : Fin 3, HasFDerivAt (fun p : Fin 3 → ℝ ↦ (p i - pB i) * (p i - pB i))
        ((2 * (pU i - pB i)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) pU := by
      intro i
      have hi : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p i - pB i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) pU :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.sub_const _
      refine (hi.mul hi).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hcomp i
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
    · simp [dotProduct, Pi.sub_apply]
    · ext v
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, dotProduct, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsqrt := (HasDerivAt.comp_hasFDerivAt (x := pU)
    (Real.hasDerivAt_sqrt hsq_pos.ne') hnormSq)
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, unitLOS_def, smul_dotProduct]
  rw [← centroidDist_def]
  have hd : centroidDist pB pU ≠ 0 := hd_pos.ne'
  field_simp [hd]

/-- Fréchet derivative of $d_{BU} = \|\mathbf{p}_U - \mathbf{p}_B\|_2$ with respect to source
centroid $\mathbf{p}_B$, given by $\mathbf{v} \mapsto -\mathbf{\Delta}_{BU} \cdot \mathbf{v}$
when $\mathbf{p}_U \neq \mathbf{p}_B$. -/
theorem hasFDerivAt_centroidDist_source {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    HasFDerivAt (fun p ↦ centroidDist p pU)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ -(unitLOS pB pU ⬝ᵥ v)
          map_add' := fun u v ↦ by rw [dotProduct_add, neg_add]
          map_smul' := fun (r : ℝ) v ↦ by
            simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]
            ring }) pB := by
  have heq : (fun p : Fin 3 → ℝ ↦ centroidDist p pU) =
      (fun p : Fin 3 → ℝ ↦ centroidDist pU p) := by
    ext p
    simp only [centroidDist_def, ← neg_sub p pU, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [heq]
  have hdest := hasFDerivAt_centroidDist_dest hne.symm
  refine hdest.congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    unitLOS_def, smul_dotProduct, smul_eq_mul]
  have hdist : centroidDist pU pB = centroidDist pB pU := by
    simp only [centroidDist_def, ← neg_sub pB pU, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hdist, ← neg_sub pU pB, neg_dotProduct]
  ring

/-- Fréchet derivative of the unit line-of-sight vector
$\mathbf{\Delta}_{BU} = (\mathbf{p}_U - \mathbf{p}_B)/d_{BU}$ with respect to destination
centroid $\mathbf{p}_U$, given by
$\mathbf{v} \mapsto \frac{d_{BU} \mathbf{v} - (\mathbf{p}_U - \mathbf{p}_B)
(\mathbf{\Delta}_{BU} \cdot \mathbf{v})}{d_{BU}^2}$
(correcting the omitted identity factor $\mathbf{I}_3$ on $d_{BU}$ and transpose in `main.tex`
Eq. `(8)`, line 572). -/
theorem hasFDerivAt_unitLOS_dest {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    HasFDerivAt (fun p ↦ unitLOS pB p)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            (centroidDist pB pU ^ 2)⁻¹ •
              (centroidDist pB pU • v - (unitLOS pB pU ⬝ᵥ v) • (pU - pB))
          map_add' := fun u v ↦ by
            rw [dotProduct_add, add_smul, smul_add]
            ext i
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            ring
          map_smul' := fun (r : ℝ) v ↦ by
            simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]
            ext i
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring }) pU := by
  have hd : centroidDist pB pU ≠ 0 := (centroidDist_pos_of_ne hne).ne'
  have hinv : HasFDerivAt (fun p ↦ (centroidDist pB p)⁻¹)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ -(unitLOS pB pU ⬝ᵥ v) / centroidDist pB pU ^ 2
          map_add' := fun u v ↦ by rw [dotProduct_add]; ring
          map_smul' := fun (r : ℝ) v ↦ by
            simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]
            ring }) pU := by
    have h := (hasDerivAt_inv hd).comp_hasFDerivAt (x := pU) (hasFDerivAt_centroidDist_dest hne)
    refine h.congr_fderiv ?_
    ext v
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, smul_eq_mul, neg_div]
    ring
  have hvec : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p - pB)
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) pU :=
    (hasFDerivAt_id pU).sub_const pB
  have hprod := hinv.smul hvec
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · ext i
    simp [unitLOS_def, Pi.smul_apply, smul_eq_mul]
  · ext v i
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hd]
    ring

/-- Fréchet derivative of the unit line-of-sight vector $\mathbf{\Delta}_{BU}$ with respect to
source centroid $\mathbf{p}_B$, given by
$\mathbf{v} \mapsto \frac{-d_{BU} \mathbf{v} - (\mathbf{p}_U - \mathbf{p}_B)
(-\mathbf{\Delta}_{BU} \cdot \mathbf{v})}{d_{BU}^2}$
(correcting the omitted identity factor $\mathbf{I}_3$ on $-d_{BU}$, omitted transpose, and
wrong subscript/sign $\nabla_{\mathbf{p}_U} d_{BU}$ for
$\nabla_{\mathbf{p}_B} d_{BU} = -\mathbf{\Delta}_{BU}$ in `main.tex` Eq. `(7)`, line 570). -/
theorem hasFDerivAt_unitLOS_source {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    HasFDerivAt (fun p ↦ unitLOS p pU)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            (centroidDist pB pU ^ 2)⁻¹ •
              (-(centroidDist pB pU • v) - (-(unitLOS pB pU ⬝ᵥ v)) • (pU - pB))
          map_add' := fun u v ↦ by
            rw [dotProduct_add]
            ext i
            simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            ring
          map_smul' := fun (r : ℝ) v ↦ by
            simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]
            ext i
            simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
            ring }) pB := by
  have hsub : HasFDerivAt (fun p : Fin 3 → ℝ ↦ pU - p)
      (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) pB := by
    refine ((hasFDerivAt_const pU pB).sub (hasFDerivAt_id pB)).congr_fderiv ?_
    ext v i
    simp
  have hcomp := (hasFDerivAt_unitLOS_dest (pB := 0) (pU := pU - pB) (sub_ne_zero.mpr hne)).comp
    pB hsub
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · simp [unitLOS_def, centroidDist_def]
  · ext v i
    have hdist : centroidDist 0 (pU - pB) = centroidDist pB pU := by
      simp [centroidDist_def]
    have hlos : unitLOS 0 (pU - pB) = unitLOS pB pU := by
      simp [unitLOS_def, hdist]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, hdist, hlos, sub_zero,
      dotProduct_neg]
    ring

/-! ### 3. $SO(3)$ Passive-Rotation Null-Vector Existence -/

/-- Skew-symmetry relation
$(\partial_k \mathbf{Q})^T \mathbf{Q} + \mathbf{Q}^T (\partial_k \mathbf{Q}) = \mathbf{0}$
for the Euler-angle derivative of `orientationMatrix`. -/
theorem orientationMatrixDeriv_skew (Φ : Fin 3 → ℝ) (k : Fin 3) :
    (orientationMatrixDeriv Φ k)ᵀ * orientationMatrix Φ +
      (orientationMatrix Φ)ᵀ * orientationMatrixDeriv Φ k = 0 := by
  have hZ : (Dynamics.rotMatZ (Φ 0))ᵀ * Dynamics.rotMatZ (Φ 0) = 1 :=
    Dynamics.transpose_mul_rotMatZ (Φ 0)
  have hY : (Dynamics.rotMatY (Φ 1))ᵀ * Dynamics.rotMatY (Φ 1) = 1 :=
    Dynamics.transpose_mul_rotMatY (Φ 1)
  have hX : (Dynamics.rotMatX (Φ 2))ᵀ * Dynamics.rotMatX (Φ 2) = 1 :=
    Dynamics.transpose_mul_rotMatX (Φ 2)
  fin_cases k
  · simp only [orientationMatrixDeriv_def, orientationMatrix_def, Matrix.transpose_mul,
      TauCeti.transpose_crossProductMatrix, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    calc
      -((Dynamics.rotMatX (Φ 2))ᵀ * ((Dynamics.rotMatY (Φ 1))ᵀ *
          (TauCeti.crossProductMatrix ℝ ![0, 0, 1] * ((Dynamics.rotMatZ (Φ 0))ᵀ *
            (Dynamics.rotMatZ (Φ 0) * (Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2))))))) +
        (Dynamics.rotMatX (Φ 2))ᵀ * ((Dynamics.rotMatY (Φ 1))ᵀ * ((Dynamics.rotMatZ (Φ 0))ᵀ *
          (Dynamics.rotMatZ (Φ 0) * (TauCeti.crossProductMatrix ℝ ![0, 0, 1] *
            (Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2))))))
          = -((Dynamics.rotMatX (Φ 2))ᵀ * ((Dynamics.rotMatY (Φ 1))ᵀ *
              (TauCeti.crossProductMatrix ℝ ![0, 0, 1] *
                (Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2))))) +
            (Dynamics.rotMatX (Φ 2))ᵀ * ((Dynamics.rotMatY (Φ 1))ᵀ *
              (TauCeti.crossProductMatrix ℝ ![0, 0, 1] *
                (Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2)))) := by
            rw [← Matrix.mul_assoc (Dynamics.rotMatZ (Φ 0))ᵀ, hZ, Matrix.one_mul,
              ← Matrix.mul_assoc (Dynamics.rotMatZ (Φ 0))ᵀ, hZ, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  · simp only [orientationMatrixDeriv_def, orientationMatrix_def, Matrix.transpose_mul,
      TauCeti.transpose_crossProductMatrix, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    calc
      -((Dynamics.rotMatX (Φ 2))ᵀ * (TauCeti.crossProductMatrix ℝ ![0, 1, 0] *
          ((Dynamics.rotMatY (Φ 1))ᵀ * ((Dynamics.rotMatZ (Φ 0))ᵀ *
            (Dynamics.rotMatZ (Φ 0) * (Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2))))))) +
        (Dynamics.rotMatX (Φ 2))ᵀ * ((Dynamics.rotMatY (Φ 1))ᵀ * ((Dynamics.rotMatZ (Φ 0))ᵀ *
          (Dynamics.rotMatZ (Φ 0) * (Dynamics.rotMatY (Φ 1) *
            (TauCeti.crossProductMatrix ℝ ![0, 1, 0] * Dynamics.rotMatX (Φ 2))))))
          = -((Dynamics.rotMatX (Φ 2))ᵀ * (TauCeti.crossProductMatrix ℝ ![0, 1, 0] *
              Dynamics.rotMatX (Φ 2))) +
            (Dynamics.rotMatX (Φ 2))ᵀ * (TauCeti.crossProductMatrix ℝ ![0, 1, 0] *
              Dynamics.rotMatX (Φ 2)) := by
            rw [← Matrix.mul_assoc (Dynamics.rotMatZ (Φ 0))ᵀ, hZ, Matrix.one_mul,
              ← Matrix.mul_assoc (Dynamics.rotMatY (Φ 1))ᵀ, hY, Matrix.one_mul,
              ← Matrix.mul_assoc (Dynamics.rotMatZ (Φ 0))ᵀ, hZ, Matrix.one_mul,
              ← Matrix.mul_assoc (Dynamics.rotMatY (Φ 1))ᵀ, hY, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  · simp only [orientationMatrixDeriv_def, orientationMatrix_def, Matrix.transpose_mul,
      TauCeti.transpose_crossProductMatrix, Matrix.mul_assoc, Matrix.neg_mul]
    have h2 : (Dynamics.rotMatX (Φ 2))ᵀ * (Dynamics.rotMatY (Φ 1))ᵀ *
        ((Dynamics.rotMatZ (Φ 0))ᵀ * (Dynamics.rotMatZ (Φ 0) * (Dynamics.rotMatY (Φ 1) *
          (Dynamics.rotMatX (Φ 2) * TauCeti.crossProductMatrix ℝ ![1, 0, 0])))) =
        TauCeti.crossProductMatrix ℝ ![1, 0, 0] := by
      rw [← Matrix.mul_assoc (Dynamics.rotMatZ (Φ 0))ᵀ, hZ, Matrix.one_mul]
      rw [Matrix.mul_assoc (Dynamics.rotMatX (Φ 2))ᵀ,
        ← Matrix.mul_assoc (Dynamics.rotMatY (Φ 1))ᵀ, hY, Matrix.one_mul]
      rw [← Matrix.mul_assoc (Dynamics.rotMatX (Φ 2))ᵀ, hX, Matrix.one_mul]
    calc
      -(TauCeti.crossProductMatrix ℝ ![1, 0, 0] * ((Dynamics.rotMatX (Φ 2))ᵀ *
          ((Dynamics.rotMatY (Φ 1))ᵀ * ((Dynamics.rotMatZ (Φ 0))ᵀ *
            (Dynamics.rotMatZ (Φ 0) * (Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2))))))) +
        (Dynamics.rotMatX (Φ 2))ᵀ * ((Dynamics.rotMatY (Φ 1))ᵀ * ((Dynamics.rotMatZ (Φ 0))ᵀ *
          (Dynamics.rotMatZ (Φ 0) * (Dynamics.rotMatY (Φ 1) *
            (Dynamics.rotMatX (Φ 2) * TauCeti.crossProductMatrix ℝ ![1, 0, 0])))))
          = -TauCeti.crossProductMatrix ℝ ![1, 0, 0] + TauCeti.crossProductMatrix ℝ ![1, 0, 0] := by
            rw [← Matrix.mul_assoc (Dynamics.rotMatZ (Φ 0))ᵀ, hZ, Matrix.one_mul,
              ← Matrix.mul_assoc (Dynamics.rotMatY (Φ 1))ᵀ, hY, Matrix.one_mul,
              ← Matrix.mul_assoc (Dynamics.rotMatX (Φ 2))ᵀ, hX, Matrix.mul_one, h2]
      _ = 0 := neg_add_cancel _

/-- For any nonzero vector $\mathbf{u} \in \mathbb{R}^3$ and Euler angles $\mathbf{\Phi}$, there
exists a nonzero infinitesimal Euler variation $\boldsymbol{\gamma} \neq \mathbf{0}$ such that
$\sum_{k=0}^2 \gamma_k (\partial_k \mathbf{Q}(\mathbf{\Phi}))^T \mathbf{u} = \mathbf{0}$
(representing passive rotation around the axis $\mathbf{u}$). -/
theorem exists_ne_zero_sum_orientationMatrixDeriv_transpose_mulVec
    (Φ u : Fin 3 → ℝ) (hu : u ≠ 0) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧
      ∑ k : Fin 3, c k • ((orientationMatrixDeriv Φ k)ᵀ *ᵥ u) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k i ↦ ((orientationMatrixDeriv Φ k)ᵀ *ᵥ u) i
  let v₀ : Fin 3 → ℝ := (orientationMatrix Φ)ᵀ *ᵥ u
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have hmul : orientationMatrix Φ *ᵥ v₀ = 0 := by simp [h0]
    rw [Matrix.mulVec_mulVec, orientationMatrix_mul_transpose, Matrix.one_mulVec] at hmul
    exact hu hmul
  have hMv₀ : M *ᵥ v₀ = 0 := by
    ext k
    simp only [M, v₀, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hskew := orientationMatrixDeriv_skew Φ k
    have hQv₀ : orientationMatrix Φ *ᵥ v₀ = u := by
      simp only [v₀, Matrix.mulVec_mulVec, orientationMatrix_mul_transpose, Matrix.one_mulVec]
    have hquad : v₀ ⬝ᵥ (((orientationMatrixDeriv Φ k)ᵀ * orientationMatrix Φ +
        (orientationMatrix Φ)ᵀ * orientationMatrixDeriv Φ k) *ᵥ v₀) = 0 := by
      rw [hskew, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hQv₀] at hquad
    have hsym : v₀ ⬝ᵥ ((orientationMatrix Φ)ᵀ *ᵥ (orientationMatrixDeriv Φ k *ᵥ v₀)) =
        ((orientationMatrixDeriv Φ k)ᵀ *ᵥ u) ⬝ᵥ v₀ := by
      calc
        v₀ ⬝ᵥ ((orientationMatrix Φ)ᵀ *ᵥ (orientationMatrixDeriv Φ k *ᵥ v₀))
            = (v₀ ᵥ* (orientationMatrix Φ)ᵀ) ⬝ᵥ (orientationMatrixDeriv Φ k *ᵥ v₀) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = (orientationMatrix Φ *ᵥ v₀) ⬝ᵥ (orientationMatrixDeriv Φ k *ᵥ v₀) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = u ⬝ᵥ (orientationMatrixDeriv Φ k *ᵥ v₀) := by rw [hQv₀]
        _ = (u ᵥ* orientationMatrixDeriv Φ k) ⬝ᵥ v₀ := Matrix.dotProduct_mulVec _ _ _
        _ = ((orientationMatrixDeriv Φ k)ᵀ *ᵥ u) ⬝ᵥ v₀ := by
              rw [← Matrix.mulVec_transpose]
    rw [hsym, dotProduct_comm v₀] at hquad
    have hhalf : ((orientationMatrixDeriv Φ k)ᵀ *ᵥ u) ⬝ᵥ v₀ = 0 := by linarith
    simpa [v₀, Matrix.mulVec, dotProduct] using hhalf
  have hdet : M.det = 0 := by
    by_contra hne
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)
    have hinj := Matrix.mulVec_injective_of_isUnit hunit
    exact hv₀ (hinj (hMv₀.trans (Matrix.mulVec_zero M).symm))
  have hdetT : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  refine ⟨c, hc0, ?_⟩
  ext i
  have hi := congr_fun hMc i
  simpa [M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm] using hi

end Papers.arxiv_2307_00078
