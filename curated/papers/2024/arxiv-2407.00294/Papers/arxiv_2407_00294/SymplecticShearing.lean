module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qing He and Wei Cai,
"Deep Neural Networks with Symplectic Preservation Properties", arXiv:2407.00294 (v1),
https://arxiv.org/abs/2407.00294v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00294.LinearExpressivity
public import Papers.arxiv_2407_00294.SymplecticPreliminaries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient

/-!
# Symplectic Shearing Transformations and Coordinate Hessian Symmetry

This module formalizes the nonlinear symplectic shearing building blocks of He and Cai
(`arXiv:2407.00294v1`, Sections 2.1.1, 3.1, and 3.2):

1. **Coordinate Hessian matrix (`hessianMatrix`)**: symmetry for $C^2$ potentials via
   Schwarz's theorem (`isSymm_hessianMatrix`).
2. **Symplectic $q$-shearing and $p$-shearing (`qShear`, `pShear`)**:
   $(q, p) \mapsto (q, p + \nabla F(q))$ and $(q, p) \mapsto (q + \nabla G(p), p)$, with
   unconditional algebraic inverses given by negating the scalar potential ($F \mapsto -F$,
   $G \mapsto -G$), bundled as `Equiv.Perm`, `Homeomorph` (for $C^1$ potentials), and
   `Diffeomorph` (for $C^\infty$ potentials).
3. **Block-unitriangular Jacobians and symplecticity**: `lowerShearMatrix (hessianMatrix F z.1)`
   and `upperShearMatrix (hessianMatrix G z.2)`, pointwise and global symplecticity for $C^2$
   potentials (`isSymplecticMap_qShear`, `isSymplecticMap_pShear`), and smooth
   pullback preservation $\varphi^* \omega = \omega$ for $C^\infty$ potentials.

## Main declarations

- `hessianMatrix`, `hessianMatrix_eq_sndFDeriv`, `isSymm_hessianMatrix`.
- `qShear`, `pShear`, `qShear_neg_qShear`, `pShear_neg_pShear`,
  `qShearEquiv`, `pShearEquiv`, `qShearHomeomorph`,
  `pShearHomeomorph`, `qShearDiffeomorph`, `pShearDiffeomorph`.
- `phaseJacobian_qShear`, `phaseJacobian_pShear`,
  `isSymplecticShearMatrix_phaseJacobian_qShear`,
  `isSymplecticShearMatrix_phaseJacobian_pShear`,
  `isSymplecticAt_qShear`, `isSymplecticAt_pShear`,
  `isSymplecticMap_qShear`, `isSymplecticMap_pShear`,
  `mpullback_stdSymplecticForm_qShear`, `mpullback_stdSymplecticForm_pShear`.

## Source correspondence

- `main.tex` (`arXiv:2407.00294v1`):
  - Section 2.1.1, Eqs. (8) and (9)
    (lines 96–121): `qShear`, `pShear`, `isSymplecticMap_qShear`,
    `isSymplecticMap_pShear`.
  - Section 3.1, Eqs. (21) and (22)
    (lines 247–291): compact gradient forms and block-shearing Jacobians
    `phaseJacobian_qShear` and `phaseJacobian_pShear`.
  - Section 3.2, Eq. (25) (lines 307–340): `qShear_neg_qShear`,
    `pShear_neg_pShear`, `qShearEquiv`, `pShearEquiv`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Gradient InnerProductSpace Manifold Matrix

namespace Papers.arxiv_2407_00294

/-! ### Coordinate Hessian Matrix and Symmetry -/

section Hessian

/-- Coordinate Hessian matrix of $F : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)
\to \mathbb{R}$ at $x$, whose $(i, j)$-entry is the $i$-th coordinate of
`fderiv ℝ (∇ F) x (EuclideanSpace.single j 1)`. -/
@[expose]
noncomputable def hessianMatrix {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ (∇ F) x (EuclideanSpace.single j 1)).ofLp i

/-- Definitional equation for `hessianMatrix`. -/
lemma hessianMatrix_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix F x =
      Matrix.of fun i j ↦ (fderiv ℝ (∇ F) x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
lemma hessianMatrix_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix F x i j = (fderiv ℝ (∇ F) x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Negation linearity of `hessianMatrix`: $H_{-F}(x) = -H_F(x)$. -/
@[simp, grind =]
lemma hessianMatrix_neg {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (-F) x = -hessianMatrix F x := by
  ext i j
  have hgrad : ∇ (-F) = -∇ F := funext fun _ ↦ TauCeti.gradient_neg
  simp [hgrad, fderiv_neg]

/-- Relation between `hessianMatrix` and the second Fréchet derivative of a $C^2$
function: `(hessianMatrix F x) i j = fderiv ℝ (fderiv ℝ F) x e_j e_i`. -/
theorem hessianMatrix_eq_sndFDeriv {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    hessianMatrix F x i j =
      fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have hgrad : DifferentiableAt ℝ (∇ F) x :=
    (hF.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hL := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace.single i 1)).hasFDerivAt.comp x hgrad.hasFDerivAt
  have hfun : (⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single i 1)) ∘ ∇ F) =
      fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1) := by
    funext y
    change ⟪EuclideanSpace.single i 1, ∇ F y⟫_ℝ = fderiv ℝ F y (EuclideanSpace.single i 1)
    rw [real_inner_comm, inner_gradient_left]
  rw [hfun] at hL
  have hDf : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hclm : HasFDerivAt (fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1))
      ((fderiv ℝ F x).comp (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
        (fderiv ℝ (fderiv ℝ F) x).flip (EuclideanSpace.single i 1)) x :=
    hDf.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i 1) x)
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    hL.fderiv
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial] at hval
  have hval2 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    hclm.fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at hval2
  rw [hessianMatrix_apply, ← hval, hval2]

/-- Symmetry of the coordinate Hessian matrix for any function $F$ that is $C^2$ at $x$. -/
theorem isSymm_hessianMatrix {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) :
    (hessianMatrix F x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_eq_sndFDeriv hF j i,
    hessianMatrix_eq_sndFDeriv hF i j]
  exact hF.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end Hessian

/-! ### Symplectic Shearing Transformations -/

section Shearing

/-- Symplectic $q$-shearing transformation $\mathrm{qSh}_F(q, p) = (q, p + \nabla F(q))$ associated
to a scalar potential $F : \mathbb{R}^n \to \mathbb{R}$. -/
@[expose]
noncomputable def qShear {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (z.1, z.2 + ∇ F z.1)

/-- Symplectic $p$-shearing transformation $\mathrm{pSh}_G(q, p) = (q + \nabla G(p), p)$ associated
to a scalar potential $G : \mathbb{R}^n \to \mathbb{R}$. -/
@[expose]
noncomputable def pShear {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (z.1 + ∇ G z.2, z.2)

/-- Definitional equation for `qShear`. -/
lemma qShear_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    qShear F z = (z.1, z.2 + ∇ F z.1) := rfl

/-- Definitional equation for `pShear`. -/
lemma pShear_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    pShear G z = (z.1 + ∇ G z.2, z.2) := rfl

/-- First component of `qShear`: $Q = q$. -/
@[simp, grind =]
lemma qShear_fst {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (qShear F z).1 = z.1 := rfl

/-- Second component of `qShear`: $P = p + \nabla F(q)$. -/
@[simp, grind =]
lemma qShear_snd {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (qShear F z).2 = z.2 + ∇ F z.1 := rfl

/-- First component of `pShear`: $Q = q + \nabla G(p)$. -/
@[simp, grind =]
lemma pShear_fst {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (pShear G z).1 = z.1 + ∇ G z.2 := rfl

/-- Second component of `pShear`: $P = p$. -/
@[simp, grind =]
lemma pShear_snd {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (pShear G z).2 = z.2 := rfl

/-- Zero-potential $q$-shearing is the identity map. -/
@[simp, grind =]
lemma qShear_zero {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    qShear (0 : EuclideanSpace ℝ (Fin n) → ℝ) z = z := by
  ext i <;> simp

/-- Zero-potential $p$-shearing is the identity map. -/
@[simp, grind =]
lemma pShear_zero {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    pShear (0 : EuclideanSpace ℝ (Fin n) → ℝ) z = z := by
  ext i <;> simp

/-- Unconditional left inverse law for $q$-shearing: $\mathrm{qSh}_{-F}(\mathrm{qSh}_F(z)) = z$. -/
@[simp, grind =]
theorem qShear_neg_qShear {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    qShear (-F) (qShear F z) = z := by
  ext i <;> simp [TauCeti.gradient_neg]

/-- Unconditional right inverse law for $q$-shearing: $\mathrm{qSh}_F(\mathrm{qSh}_{-F}(z)) = z$. -/
@[simp, grind =]
theorem qShear_qShear_neg {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    qShear F (qShear (-F) z) = z := by
  ext i <;> simp [TauCeti.gradient_neg]

/-- Unconditional left inverse law for $p$-shearing: $\mathrm{pSh}_{-G}(\mathrm{pSh}_G(z)) = z$. -/
@[simp, grind =]
theorem pShear_neg_pShear {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    pShear (-G) (pShear G z) = z := by
  ext i <;> simp [TauCeti.gradient_neg]

/-- Unconditional right inverse law for $p$-shearing: $\mathrm{pSh}_G(\mathrm{pSh}_{-G}(z)) = z$. -/
@[simp, grind =]
theorem pShear_pShear_neg {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    pShear G (pShear (-G) z) = z := by
  ext i <;> simp [TauCeti.gradient_neg]

/-- Algebraic permutation equivalence on phase space induced by `qShear F` with inverse
`qShear (-F)`. -/
@[expose]
noncomputable def qShearEquiv {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    Equiv.Perm (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun := qShear F
  invFun := qShear (-F)
  left_inv := qShear_neg_qShear F
  right_inv := qShear_qShear_neg F

/-- Definitional equation for `qShearEquiv`. -/
lemma qShearEquiv_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    (qShearEquiv F : _ → _) = qShear F := rfl

/-- Forward evaluation of `qShearEquiv`. -/
@[simp, grind =]
lemma qShearEquiv_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    qShearEquiv F z = qShear F z := rfl

/-- Inverse evaluation of `qShearEquiv`. -/
@[simp, grind =]
lemma qShearEquiv_symm_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (qShearEquiv F).symm z = qShear (-F) z := rfl

/-- Algebraic permutation equivalence on phase space induced by `pShear G` with inverse
`pShear (-G)`. -/
@[expose]
noncomputable def pShearEquiv {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) :
    Equiv.Perm (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun := pShear G
  invFun := pShear (-G)
  left_inv := pShear_neg_pShear G
  right_inv := pShear_pShear_neg G

/-- Definitional equation for `pShearEquiv`. -/
lemma pShearEquiv_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) :
    (pShearEquiv G : _ → _) = pShear G := rfl

/-- Forward evaluation of `pShearEquiv`. -/
@[simp, grind =]
lemma pShearEquiv_apply {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    pShearEquiv G z = pShear G z := rfl

/-- Inverse evaluation of `pShearEquiv`. -/
@[simp, grind =]
lemma pShearEquiv_symm_apply {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (pShearEquiv G).symm z = pShear (-G) z := rfl

/-- Regularity transfer for `qShear`: if $F$ is $C^k$ with $m + 1 \le k$, then `qShear F`
is $C^m$. -/
theorem contDiff_qShear {n : ℕ} {m k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ k F) (hmk : m + 1 ≤ k) :
    ContDiff ℝ m (qShear F) :=
  contDiff_fst.prodMk (contDiff_snd.add ((hF.gradient_right hmk).comp contDiff_fst))

/-- Continuity of `qShear F` when $F$ is $C^1$. -/
theorem continuous_qShear {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (qShear F) :=
  (contDiff_qShear hF (m := 0) (by norm_num)).continuous

/-- Regularity transfer for `pShear`: if $G$ is $C^k$ with $m + 1 \le k$, then `pShear G`
is $C^m$. -/
theorem contDiff_pShear {n : ℕ} {m k : WithTop ℕ∞}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : ContDiff ℝ k G) (hmk : m + 1 ≤ k) :
    ContDiff ℝ m (pShear G) :=
  (contDiff_fst.add ((hG.gradient_right hmk).comp contDiff_snd)).prodMk contDiff_snd

/-- Continuity of `pShear G` when $G$ is $C^1$. -/
theorem continuous_pShear {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : ContDiff ℝ 1 G) :
    Continuous (pShear G) :=
  (contDiff_pShear hG (m := 0) (by norm_num)).continuous

/-- Homeomorphism on phase space induced by `qShear F` for a $C^1$ potential $F$. -/
@[expose]
noncomputable def qShearHomeomorph {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ContDiff ℝ 1 F) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := qShearEquiv F
  continuous_toFun := continuous_qShear hF
  continuous_invFun := continuous_qShear hF.neg

/-- Definitional equation for `qShearHomeomorph`. -/
lemma qShearHomeomorph_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F) :
    (qShearHomeomorph F hF : _ → _) = qShear F := rfl

/-- Forward evaluation of `qShearHomeomorph`. -/
@[simp, grind =]
lemma qShearHomeomorph_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    qShearHomeomorph F hF z = qShear F z := rfl

/-- Inverse evaluation of `qShearHomeomorph`. -/
@[simp, grind =]
lemma qShearHomeomorph_symm_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ContDiff ℝ 1 F) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (qShearHomeomorph F hF).symm z = qShear (-F) z := rfl

/-- Homeomorphism on phase space induced by `pShear G` for a $C^1$ potential $G$. -/
@[expose]
noncomputable def pShearHomeomorph {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : ContDiff ℝ 1 G) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := pShearEquiv G
  continuous_toFun := continuous_pShear hG
  continuous_invFun := continuous_pShear hG.neg

/-- Definitional equation for `pShearHomeomorph`. -/
lemma pShearHomeomorph_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ 1 G) :
    (pShearHomeomorph G hG : _ → _) = pShear G := rfl

/-- Forward evaluation of `pShearHomeomorph`. -/
@[simp, grind =]
lemma pShearHomeomorph_apply {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ 1 G)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    pShearHomeomorph G hG z = pShear G z := rfl

/-- Inverse evaluation of `pShearHomeomorph`. -/
@[simp, grind =]
lemma pShearHomeomorph_symm_apply {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : ContDiff ℝ 1 G) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (pShearHomeomorph G hG).symm z = pShear (-G) z := rfl

/-- Smooth diffeomorphism on phase space induced by `qShear F` for a $C^\infty$ potential
$F$. -/
@[expose]
noncomputable def qShearDiffeomorph {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₘ⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := qShearEquiv F
  contMDiff_toFun := (contDiff_qShear hF le_rfl).contMDiff
  contMDiff_invFun := (contDiff_qShear hF.neg le_rfl).contMDiff

/-- Definitional equation for `qShearDiffeomorph`. -/
lemma qShearDiffeomorph_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ ∞ F) :
    (qShearDiffeomorph F hF : _ → _) = qShear F := rfl

/-- Forward evaluation of `qShearDiffeomorph`. -/
@[simp, grind =]
lemma qShearDiffeomorph_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ ∞ F)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    qShearDiffeomorph F hF z = qShear F z := rfl

/-- Inverse evaluation of `qShearDiffeomorph`. -/
@[simp, grind =]
lemma qShearDiffeomorph_symm_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ContDiff ℝ ∞ F) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (qShearDiffeomorph F hF).symm z = qShear (-F) z := rfl

/-- Smooth diffeomorphism on phase space induced by `pShear G` for a $C^\infty$ potential
$G$. -/
@[expose]
noncomputable def pShearDiffeomorph {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : ContDiff ℝ ∞ G) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₘ⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := pShearEquiv G
  contMDiff_toFun := (contDiff_pShear hG le_rfl).contMDiff
  contMDiff_invFun := (contDiff_pShear hG.neg le_rfl).contMDiff

/-- Definitional equation for `pShearDiffeomorph`. -/
lemma pShearDiffeomorph_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ ∞ G) :
    (pShearDiffeomorph G hG : _ → _) = pShear G := rfl

/-- Forward evaluation of `pShearDiffeomorph`. -/
@[simp, grind =]
lemma pShearDiffeomorph_apply {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ ∞ G)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    pShearDiffeomorph G hG z = pShear G z := rfl

/-- Inverse evaluation of `pShearDiffeomorph`. -/
@[simp, grind =]
lemma pShearDiffeomorph_symm_apply {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : ContDiff ℝ ∞ G) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (pShearDiffeomorph G hG).symm z = pShear (-G) z := rfl

/-- Differentiability of `qShear F` at $z$ when $F$ is $C^2$ at $z_q$. -/
theorem differentiableAt_qShear {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F z.1) :
    DifferentiableAt ℝ (qShear F) z := by
  have hgrad : DifferentiableAt ℝ (∇ F) z.1 :=
    (hF.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact differentiableAt_fst.prodMk (differentiableAt_snd.add (hgrad.comp z differentiableAt_fst))

/-- Differentiability of `pShear G` at $z$ when $G$ is $C^2$ at $z_p$. -/
theorem differentiableAt_pShear {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hG : ContDiffAt ℝ 2 G z.2) :
    DifferentiableAt ℝ (pShear G) z := by
  have hgrad : DifferentiableAt ℝ (∇ G) z.2 :=
    (hG.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (differentiableAt_fst.add (hgrad.comp z differentiableAt_snd)).prodMk differentiableAt_snd

/-- Block Jacobian of `qShear F` at $z$:
$J_{\mathrm{qSh}_F}(z) = \begin{pmatrix} I_n & 0 \\ H_F(q) & I_n \end{pmatrix}$. -/
theorem phaseJacobian_qShear {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F z.1) :
    phaseJacobian (qShear F) z = lowerShearMatrix (hessianMatrix F z.1) := by
  have hdiff := differentiableAt_qShear hF
  have hgrad : DifferentiableAt ℝ (∇ F) z.1 :=
    (hF.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  ext r c
  rcases r with i | i <;> rcases c with j | j
  · rw [phaseJacobian_inl_inl hdiff, lowerShearMatrix_def, Matrix.fromBlocks_apply₁₁]
    simp only [qShear_fst]
    have hf : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ q.ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) z.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [hf.fderiv]
    simp [PiLp.single_apply, Matrix.one_apply]
  · rw [phaseJacobian_inl_inr hdiff, lowerShearMatrix_def, Matrix.fromBlocks_apply₁₂]
    simp [qShear_fst]
  · rw [phaseJacobian_inr_inl hdiff, lowerShearMatrix_def, Matrix.fromBlocks_apply₂₁]
    simp only [qShear_snd, PiLp.add_apply]
    have hf : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ z.2.ofLp i + (∇ F q).ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (∇ F) z.1)) z.1 := by
      have h1 : HasFDerivAt (fun q ↦ (∇ F q).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (∇ F) z.1)) z.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.1 hgrad.hasFDerivAt
      exact ((hasFDerivAt_const (z.2.ofLp i) z.1).add h1).congr_fderiv (by simp)
    rw [hf.fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, hessianMatrix_apply]
  · rw [phaseJacobian_inr_inr hdiff, lowerShearMatrix_def, Matrix.fromBlocks_apply₂₂]
    simp only [qShear_snd, PiLp.add_apply]
    have hf : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ p.ofLp i + (∇ F z.1).ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) z.2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.add
        (hasFDerivAt_const ((∇ F z.1).ofLp i) z.2)).congr_fderiv (by simp)
    rw [hf.fderiv]
    simp [PiLp.single_apply, Matrix.one_apply]

/-- Block Jacobian of `pShear G` at $z$:
$J_{\mathrm{pSh}_G}(z) = \begin{pmatrix} I_n & H_G(p) \\ 0 & I_n \end{pmatrix}$. -/
theorem phaseJacobian_pShear {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hG : ContDiffAt ℝ 2 G z.2) :
    phaseJacobian (pShear G) z = upperShearMatrix (hessianMatrix G z.2) := by
  have hdiff := differentiableAt_pShear hG
  have hgrad : DifferentiableAt ℝ (∇ G) z.2 :=
    (hG.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  ext r c
  rcases r with i | i <;> rcases c with j | j
  · rw [phaseJacobian_inl_inl hdiff, upperShearMatrix_def, Matrix.fromBlocks_apply₁₁]
    simp only [pShear_fst, PiLp.add_apply]
    have hf : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ q.ofLp i + (∇ G z.2).ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) z.1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.add
        (hasFDerivAt_const ((∇ G z.2).ofLp i) z.1)).congr_fderiv (by simp)
    rw [hf.fderiv]
    simp [PiLp.single_apply, Matrix.one_apply]
  · rw [phaseJacobian_inl_inr hdiff, upperShearMatrix_def, Matrix.fromBlocks_apply₁₂]
    simp only [pShear_fst, PiLp.add_apply]
    have hf : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ z.1.ofLp i + (∇ G p).ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (∇ G) z.2)) z.2 := by
      have h1 : HasFDerivAt (fun p ↦ (∇ G p).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (∇ G) z.2)) z.2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.2 hgrad.hasFDerivAt
      exact ((hasFDerivAt_const (z.1.ofLp i) z.2).add h1).congr_fderiv (by simp)
    rw [hf.fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, hessianMatrix_apply]
  · rw [phaseJacobian_inr_inl hdiff, upperShearMatrix_def, Matrix.fromBlocks_apply₂₁]
    simp [pShear_snd]
  · rw [phaseJacobian_inr_inr hdiff, upperShearMatrix_def, Matrix.fromBlocks_apply₂₂]
    simp only [pShear_snd]
    have hf : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ p.ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) z.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [hf.fderiv]
    simp [PiLp.single_apply, Matrix.one_apply]

/-- The phase-space Jacobian of `qShear F` at $z$ is a symplectic shearing matrix
whenever $F$ is $C^2$ at $z_q$. -/
theorem isSymplecticShearMatrix_phaseJacobian_qShear {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F z.1) :
    IsSymplecticShearMatrix (phaseJacobian (qShear F) z) := by
  rw [phaseJacobian_qShear hF, isSymplecticShearMatrix_lowerShearMatrix_iff]
  exact isSymm_hessianMatrix hF

/-- The phase-space Jacobian of `pShear G` at $z$ is a symplectic shearing matrix
whenever $G$ is $C^2$ at $z_p$. -/
theorem isSymplecticShearMatrix_phaseJacobian_pShear {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hG : ContDiffAt ℝ 2 G z.2) :
    IsSymplecticShearMatrix (phaseJacobian (pShear G) z) := by
  rw [phaseJacobian_pShear hG, isSymplecticShearMatrix_upperShearMatrix_iff]
  exact isSymm_hessianMatrix hG

/-- Pointwise symplecticity of `qShear F` at $z$ when $F$ is $C^2$ at $z_q$. -/
theorem isSymplecticAt_qShear {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F z.1) :
    IsSymplecticAt (qShear F) z := by
  rw [isSymplecticAt_iff_mem_symplecticGroup (differentiableAt_qShear hF)]
  exact (isSymplecticShearMatrix_phaseJacobian_qShear hF).mem_symplecticGroup

/-- Pointwise symplecticity of `pShear G` at $z$ when $G$ is $C^2$ at $z_p$. -/
theorem isSymplecticAt_pShear {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hG : ContDiffAt ℝ 2 G z.2) :
    IsSymplecticAt (pShear G) z := by
  rw [isSymplecticAt_iff_mem_symplecticGroup (differentiableAt_pShear hG)]
  exact (isSymplecticShearMatrix_phaseJacobian_pShear hG).mem_symplecticGroup

/-- Global symplecticity of `qShear F` for any $C^2$ potential $F$. -/
theorem isSymplecticMap_qShear {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ 2 F) : IsSymplecticMap (qShear F) :=
  fun z ↦ isSymplecticAt_qShear (hF.contDiffAt (x := z.1))

/-- Global symplecticity of `pShear G` for any $C^2$ potential $G$. -/
theorem isSymplecticMap_pShear {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiff ℝ 2 G) : IsSymplecticMap (pShear G) :=
  fun z ↦ isSymplecticAt_pShear (hG.contDiffAt (x := z.2))

/-- Smooth pullback preservation $(\mathrm{qSh}_F)^* \omega = \omega$ for any $C^\infty$ potential
$F$. -/
theorem mpullback_stdSymplecticForm_qShear {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    TauCeti.SmoothForm.mpullback (qShear F) (contDiff_qShear hF le_rfl).contMDiff
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth :=
  (mpullback_stdSymplecticForm_eq_iff_isSymplecticMap
    (contDiff_qShear hF le_rfl).contMDiff).mpr (isSymplecticMap_qShear (hF.of_le (by simp)))

/-- Smooth pullback preservation $(\mathrm{pSh}_G)^* \omega = \omega$ for any $C^\infty$ potential
$G$. -/
theorem mpullback_stdSymplecticForm_pShear {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiff ℝ ∞ G) :
    TauCeti.SmoothForm.mpullback (pShear G) (contDiff_pShear hG le_rfl).contMDiff
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth :=
  (mpullback_stdSymplecticForm_eq_iff_isSymplecticMap
    (contDiff_pShear hG le_rfl).contMDiff).mpr (isSymplecticMap_pShear (hG.of_le (by simp)))

end Shearing

end Papers.arxiv_2407_00294
