module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qing He and Wei Cai,
"Deep Neural Networks with Symplectic Preservation Properties", arXiv:2407.00294 (v1),
https://arxiv.org/abs/2407.00294v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Symplectic Preliminaries, Hadamard Calculus, and Hamiltonian Flow Characterization

This module develops the coordinate, differential-form, matrix, and Hamiltonian ordinary
differential equation foundations on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) and phase space
$\mathbb{R}^{2n}$ (`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`) used throughout the
symplectic neural network architectures of He and Cai (arXiv:2407.00294, Section 2.1):

1. **Hadamard product and coordinatewise exponential**: entrywise multiplication $x \odot y$ and
   coordinatewise exponential $\mathrm{e}^x = (\mathrm{e}^{x_1}, \dots, \mathrm{e}^{x_n})$ on
   `EuclideanSpace ℝ (Fin n)`, algebraic identities including stretching invariance
   $(\mathrm{e}^s \odot q) \odot (\mathrm{e}^{-s} \odot p) = q \odot p$, continuous bilinear
   packaging `hadamardProdCLM`, $C^k$ smoothness ($k \in \mathbb{N} \cup \{\infty,
   \omega\}$), and Fréchet derivative rules.
2. **Standard symplectic matrix, coordinate differential forms, and four-way symplecticity**:
   canonical $2n \times 2n$ skew-symmetric matrix $\Omega = \begin{pmatrix} 0 & I_n \\ -I_n & 0
   \end{pmatrix}$ (`stdSymplecticMatrix`), Cartesian coordinate equivalence
   `phaseCoordEquiv`, $2n \times 2n$ Jacobian matrix `phaseJacobian` with its
   four partial-derivative block formulas, smooth coordinate $1$-forms $\mathrm{d}q_i$ and
   $\mathrm{d}p_i$ with the wedge-sum identity $\omega = \sum_{i=1}^n \mathrm{d}q_i \wedge
   \mathrm{d}p_i$ (`constSmooth_stdSymplecticForm_eq_sum_wedge`), equivalences between
   pointwise/global form preservation (`IsSymplecticAt`, `IsSymplecticMap`),
   $J_\varphi(z)^\top \Omega J_\varphi(z) = \Omega$, $J_\varphi(z) \in \mathrm{Sp}(2n,
   \mathbb{R})$, and smooth pullback $\varphi^* \omega = \omega$, together with volume preservation
   $\det J_\varphi(z) = 1$.
3. **Time-dependent Hamiltonian systems and converse theorems**: partial-gradient Hamiltonian
   vector field $X_H(z, t) = (\nabla_p H, -\nabla_q H)$ (`hamiltonianField`), agreement
   with `TauCeti.SymplecticForm.hamiltonianVectorField`, forward flow symplecticity both with and
   without global Lipschitz assumptions (`isSymplecticMap_timeDependentHamiltonianFlow`,
   `isSymplecticMap_of_isHamiltonianFlow`), the radial Poincaré converse lemma for
   infinitesimally symplectic $C^k$ ($k \ge 1$) vector fields
   (`exists_hamiltonian_of_infinitesimallySymplectic`), and the converse ODE theorem
   recovering a $C^2$ Hamiltonian from any $C^2$ family of symplectic evolution maps
   (`exists_hamiltonian_of_symplectic_flow`).

## Main declarations

- `hadamardProd`, `hadamardProdCLM`, `hadamardExp`,
  `hadamardProd_scale_inv_scale`, `contDiff_hadamardProd`,
  `hasFDerivAt_hadamardProd`, `contDiff_hadamardExp`,
  `hasFDerivAt_hadamardExp`: entrywise Hadamard calculus and coordinatewise exponential.
- `stdSymplecticMatrix`, `phaseCoordEquiv`, `phaseJacobian`,
  `phaseJacobian_inl_inl`, `phaseJacobian_inl_inr`,
  `phaseJacobian_inr_inl`, `phaseJacobian_inr_inr`: standard symplectic matrix,
  phase-space coordinate chart, and $2n \times 2n$ Jacobian blocks.
- `dqForm`, `dpForm`, `constSmooth_stdSymplecticForm_eq_sum_wedge`:
  coordinate $1$-forms and $\omega = \sum_{i=1}^n \mathrm{d}q_i \wedge \mathrm{d}p_i$.
- `IsSymplecticAt`, `IsSymplecticMap`, `isSymplecticAt_id`,
  `isSymplecticMap_id`,
  `isSymplecticAt_iff_transpose_mul_stdSymplecticMatrix`,
  `isSymplecticAt_iff_mem_symplecticGroup`,
  `mpullback_stdSymplecticForm_eq_iff_isSymplecticMap`,
  `IsSymplecticAt.det_phaseJacobian_eq_one`: symplecticity characterizations and volume
  preservation.
- `hamiltonianField`,
  `hamiltonianField_eq_stdSymplecticForm_hamiltonianVectorField`,
  `isSymplecticMap_timeDependentHamiltonianFlow`,
  `isSymplecticMap_of_isHamiltonianFlow`,
  `exists_hamiltonian_of_infinitesimallySymplectic`,
  `exists_hamiltonian_of_symplectic_flow`: Hamilton's equations and forward/converse
  symplectic flow theorems.

## Source correspondence

- `main.tex` (`arXiv:2407.00294v1`):
  - Section 2.2 (lines 183–185) & Section 3.2 (line 323): Hadamard product and coordinatewise
    exponential calculus (`hadamardProd`, `hadamardExp`,
    `hadamardProd_scale_inv_scale`, `contDiff_hadamardProd`,
    `contDiff_hadamardExp`).
  - Section 1 (line 38), Section 2.1 (lines 47–81, equations (1)–(7)), & Section 3.1 (line 224):
    `stdSymplecticMatrix`, `dqForm`, `dpForm`,
    `constSmooth_stdSymplecticForm_eq_sum_wedge`, `phaseJacobian`,
    `IsSymplecticAt`, `IsSymplecticMap`,
    `isSymplecticAt_iff_transpose_mul_stdSymplecticMatrix`,
    `isSymplecticAt_iff_mem_symplecticGroup`,
    `mpullback_stdSymplecticForm_eq_iff_isSymplecticMap`,
    `IsSymplecticAt.det_phaseJacobian_eq_one`.
  - Section 2.1, Eq. (7) (lines 83–95): `hamiltonianField`,
    `hamiltonianField_fst_apply`, `hamiltonianField_snd_apply`,
    `hamiltonianField_eq_stdSymplecticForm_hamiltonianVectorField`,
    `isSymplecticMap_timeDependentHamiltonianFlow`,
    `isSymplecticMap_of_isHamiltonianFlow`,
    `exists_hamiltonian_of_infinitesimallySymplectic`,
    `exists_hamiltonian_of_symplectic_flow`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Gradient InnerProductSpace Manifold Matrix NNReal

namespace Papers.arxiv_2407_00294

/-! ### Hadamard Product and Coordinatewise Exponential -/

/-- Entrywise (Hadamard) product $x \odot y = (x_1 y_1, \dots, x_n y_n)$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
@[expose]
def hadamardProd {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)

/-- Definitional equation for `hadamardProd`. -/
lemma hadamardProd_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x y = WithLp.toLp 2 (fun i ↦ x i * y i) := rfl

/-- Coordinatewise evaluation of the Hadamard product $x \odot y$. -/
@[simp, grind =]
lemma hadamardProd_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hadamardProd x y).ofLp i = x.ofLp i * y.ofLp i := rfl

/-- Commutativity of the Hadamard product $x \odot y = y \odot x$. -/
@[grind =]
lemma hadamardProd_comm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x y = hadamardProd y x := by
  ext i; exact mul_comm (x.ofLp i) (y.ofLp i)

/-- Associativity of the Hadamard product $(x \odot y) \odot z = x \odot (y \odot z)$. -/
@[simp, grind =]
lemma hadamardProd_assoc {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (hadamardProd x y) z = hadamardProd x (hadamardProd y z) := by
  ext i; exact mul_assoc (x.ofLp i) (y.ofLp i) (z.ofLp i)

/-- Left zero annihilation $0 \odot x = 0$ for the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_zero_left {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd 0 x = 0 := by
  ext i; exact zero_mul (x.ofLp i)

/-- Right zero annihilation $x \odot 0 = 0$ for the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x 0 = 0 := by
  ext i; exact mul_zero (x.ofLp i)

/-- Left distributivity $(x + y) \odot z = x \odot z + y \odot z$ of the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_add_left {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (x + y) z = hadamardProd x z + hadamardProd y z := by
  ext i; exact add_mul (x.ofLp i) (y.ofLp i) (z.ofLp i)

/-- Right distributivity $x \odot (y + z) = x \odot y + x \odot z$ of the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_add_right {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x (y + z) = hadamardProd x y + hadamardProd x z := by
  ext i; exact mul_add (x.ofLp i) (y.ofLp i) (z.ofLp i)

/-- Left subtraction distributivity $(x - y) \odot z = x \odot z - y \odot z$ of the Hadamard
product. -/
@[simp, grind =]
lemma hadamardProd_sub_left {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (x - y) z = hadamardProd x z - hadamardProd y z := by
  ext i; exact sub_mul (x.ofLp i) (y.ofLp i) (z.ofLp i)

/-- Right subtraction distributivity $x \odot (y - z) = x \odot y - x \odot z$ of the Hadamard
product. -/
@[simp, grind =]
lemma hadamardProd_sub_right {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x (y - z) = hadamardProd x y - hadamardProd x z := by
  ext i; exact mul_sub (x.ofLp i) (y.ofLp i) (z.ofLp i)

/-- Left negation $(-x) \odot y = -(x \odot y)$ for the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_neg_left {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (-x) y = -hadamardProd x y := by
  ext i; exact neg_mul (x.ofLp i) (y.ofLp i)

/-- Right negation $x \odot (-y) = -(x \odot y)$ for the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_neg_right {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x (-y) = -hadamardProd x y := by
  ext i; exact mul_neg (x.ofLp i) (y.ofLp i)

/-- Left scalar-multiplication compatibility $(c \cdot x) \odot y = c \cdot (x \odot y)$. -/
@[simp, grind =]
lemma hadamardProd_smul_left {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (c • x) y = c • hadamardProd x y := by
  ext i; exact mul_assoc c (x.ofLp i) (y.ofLp i)

/-- Right scalar-multiplication compatibility $x \odot (c \cdot y) = c \cdot (x \odot y)$. -/
@[simp, grind =]
lemma hadamardProd_smul_right {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x (c • y) = c • hadamardProd x y := by
  ext i; exact mul_left_comm (x.ofLp i) c (y.ofLp i)

/-- Coordinatewise exponential $\mathrm{e}^x = (\mathrm{e}^{x_1}, \dots, \mathrm{e}^{x_n})$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
@[expose]
noncomputable def hadamardExp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.exp (x i))

/-- Definitional equation for `hadamardExp`. -/
lemma hadamardExp_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamardExp x = WithLp.toLp 2 (fun i ↦ Real.exp (x i)) := rfl

/-- Coordinatewise evaluation of `hadamardExp`. -/
@[simp, grind =]
lemma hadamardExp_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hadamardExp x).ofLp i = Real.exp (x.ofLp i) := rfl

/-- Coordinatewise evaluation of $\mathrm{e}^0$, equal to $1$ in every coordinate. -/
@[grind =]
lemma hadamardExp_zero_apply {n : ℕ} (i : Fin n) :
    (hadamardExp (0 : EuclideanSpace ℝ (Fin n))).ofLp i = 1 := by simp

/-- Left multiplicative identity $\mathrm{e}^0 \odot x = x$ for the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_hadamardExp_zero_left {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (hadamardExp 0) x = x := by ext i; simp

/-- Right multiplicative identity $x \odot \mathrm{e}^0 = x$ for the Hadamard product. -/
@[simp, grind =]
lemma hadamardProd_hadamardExp_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamardProd x (hadamardExp 0) = x := by ext i; simp

/-- Exponential addition law $\mathrm{e}^{x + y} = \mathrm{e}^x \odot \mathrm{e}^y$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
@[simp, grind =]
lemma hadamardProd_hadamardExp_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardExp (x + y) = hadamardProd (hadamardExp x) (hadamardExp y) := by
  ext i; exact Real.exp_add (x.ofLp i) (y.ofLp i)

/-- Left inverse identity $\mathrm{e}^{-s} \odot \mathrm{e}^s = \mathrm{e}^0$. -/
@[simp, grind =]
lemma hadamardProd_hadamardExp_neg_self {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (hadamardExp (-s)) (hadamardExp s) = hadamardExp 0 := by
  rw [← hadamardProd_hadamardExp_add, neg_add_cancel]

/-- Right inverse identity $\mathrm{e}^s \odot \mathrm{e}^{-s} = \mathrm{e}^0$. -/
@[simp, grind =]
lemma hadamardProd_hadamardExp_self_neg {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (hadamardExp s) (hadamardExp (-s)) = hadamardExp 0 := by
  rw [← hadamardProd_hadamardExp_add, add_neg_cancel]

/-- Cancellation $\mathrm{e}^{-s} \odot (\mathrm{e}^s \odot z) = z$. -/
@[simp, grind =]
lemma hadamardProd_hadamardExp_neg_left {n : ℕ} (s z : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (hadamardExp (-s)) (hadamardProd (hadamardExp s) z) = z := by
  rw [← hadamardProd_assoc, hadamardProd_hadamardExp_neg_self, hadamardProd_hadamardExp_zero_left]

/-- Cancellation $\mathrm{e}^s \odot (\mathrm{e}^{-s} \odot z) = z$. -/
@[simp, grind =]
lemma hadamardProd_hadamardExp_neg_right {n : ℕ} (s z : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (hadamardExp s) (hadamardProd (hadamardExp (-s)) z) = z := by
  rw [← hadamardProd_assoc, hadamardProd_hadamardExp_self_neg, hadamardProd_hadamardExp_zero_left]

/-- Symplectic stretching product invariance
$(\mathrm{e}^s \odot q) \odot (\mathrm{e}^{-s} \odot p) = q \odot p$. -/
@[grind =]
lemma hadamardProd_scale_inv_scale {n : ℕ} (s q p : EuclideanSpace ℝ (Fin n)) :
    hadamardProd (hadamardProd (hadamardExp s) q) (hadamardProd (hadamardExp (-s)) p) =
      hadamardProd q p := by
  ext i
  simp only [hadamardProd_apply, hadamardExp_apply, PiLp.neg_apply]
  calc
    Real.exp (s.ofLp i) * q.ofLp i * (Real.exp (-s.ofLp i) * p.ofLp i) =
        (Real.exp (s.ofLp i) * Real.exp (-s.ofLp i)) * (q.ofLp i * p.ofLp i) := by ring
    _ = q.ofLp i * p.ofLp i := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Continuous bilinear map packaging of `hadamardProd`. -/
@[expose]
noncomputable def hadamardProdCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousBilinearMap
    (LinearMap.mk₂ ℝ hadamardProd hadamardProd_add_left hadamardProd_smul_left
      hadamardProd_add_right hadamardProd_smul_right)

/-- Definitional equation for `hadamardProdCLM`. -/
lemma hadamardProdCLM_def (n : ℕ) :
    hadamardProdCLM n =
      LinearMap.toContinuousBilinearMap
        (LinearMap.mk₂ ℝ hadamardProd hadamardProd_add_left hadamardProd_smul_left
          hadamardProd_add_right hadamardProd_smul_right) := rfl

/-- Evaluation of `hadamardProdCLM` on two vectors is `hadamardProd`. -/
@[simp, grind =]
lemma hadamardProdCLM_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardProdCLM n x y = hadamardProd x y := rfl

/-- Joint $C^k$ smoothness ($k \in \mathbb{N} \cup \{\infty, \omega\}$) of the Hadamard product of
two $C^k$ vector-valued maps. -/
theorem contDiff_hadamardProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ hadamardProd (f x) (g x)) :=
  (hadamardProdCLM n).isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

/-- Fréchet derivative product rule for the Hadamard product:
$D(f \odot g)(x)(v) = f(x) \odot Dg(x)(v) + Df(x)(v) \odot g(x)$. -/
theorem hasFDerivAt_hadamardProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → EuclideanSpace ℝ (Fin n)}
    {f' g' : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ hadamardProd (f y) (g y))
      ((hadamardProdCLM n (f x)).comp g' + ((hadamardProdCLM n).flip (g x)).comp f') x := by
  refine ((hadamardProdCLM n).hasFDerivAt_of_bilinear hf hg).congr_fderiv ?_
  ext v i; simp

/-- Differentiability of the Hadamard product of two differentiable vector-valued maps. -/
theorem differentiable_hadamardProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → EuclideanSpace ℝ (Fin n)}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x ↦ hadamardProd (f x) (g x)) := fun x ↦
  (hasFDerivAt_hadamardProd (hf x).hasFDerivAt (hg x).hasFDerivAt).differentiableAt

/-- $C^k$ smoothness ($k \in \mathbb{N} \cup \{\infty, \omega\}$) of the coordinatewise exponential
on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
theorem contDiff_hadamardExp {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (hadamardExp (n := n)) := by
  change ContDiff ℝ k ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘
    (fun v : Fin n → ℝ ↦ fun i ↦ Real.exp (v i)) ∘ EuclideanSpace.equiv (Fin n) ℝ)
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp ?_
  refine (contDiff_pi.mpr fun i ↦ ?_).comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff
  exact Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)

/-- Differentiability of the coordinatewise exponential on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
theorem differentiable_hadamardExp {n : ℕ} :
    Differentiable ℝ (hadamardExp (n := n)) :=
  (contDiff_hadamardExp (k := 1)).differentiable one_ne_zero

/-- Fréchet derivative of the coordinatewise exponential at $x$:
$D(\mathrm{e}^{\bullet})(x)(v) = \mathrm{e}^x \odot v$. -/
theorem hasFDerivAt_hadamardExp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt hadamardExp (hadamardProdCLM n (hadamardExp x)) x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hpi : HasFDerivAt (fun v : Fin n → ℝ ↦ fun i : Fin n ↦ Real.exp (v i))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (x.ofLp i))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) (e x) :=
    hasFDerivAt_pi.mpr fun i ↦ by
      exact (Real.hasDerivAt_exp (x.ofLp i)).hasFDerivAt.comp (e x)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  refine (e.symm.hasFDerivAt.comp x (hpi.comp x e.hasFDerivAt)).congr_fderiv ?_
  ext v i; simp [e, mul_comm]

/-! ### Standard Symplectic Matrix, Phase-Space Coordinates, and Jacobian Matrix -/

/-- Canonical $2n \times 2n$ standard symplectic matrix
$\Omega = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$ indexed by $\mathrm{Fin}\,n \oplus
\mathrm{Fin}\,n$. -/
@[expose]
def stdSymplecticMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Definitional equation for `stdSymplecticMatrix`. -/
lemma stdSymplecticMatrix_def (n : ℕ) :
    stdSymplecticMatrix n = Matrix.fromBlocks 0 1 (-1) 0 := rfl

/-- Relation between `stdSymplecticMatrix` and Mathlib's `Matrix.J`: $\Omega = -J$. -/
@[grind =]
lemma stdSymplecticMatrix_eq_neg_J (n : ℕ) :
    stdSymplecticMatrix n = -Matrix.J (Fin n) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [stdSymplecticMatrix_def, Matrix.J]

/-- Skew-symmetry of the standard symplectic matrix: $\Omega^\top = -\Omega$. -/
@[simp, grind =]
lemma stdSymplecticMatrix_transpose (n : ℕ) :
    (stdSymplecticMatrix n)ᵀ = -stdSymplecticMatrix n := by
  rw [stdSymplecticMatrix_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

/-- Canonical continuous linear equivalence identifying phase space
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ with Cartesian coordinates
$(q_1, \dots, q_n, p_1, \dots, p_n) \in (\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \to \mathbb{R})$. -/
@[expose]
noncomputable def phaseCoordEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin n) (Fin n) (fun _ ↦ ℝ)).symm

/-- Definitional evaluation formula for `phaseCoordEquiv`. -/
lemma phaseCoordEquiv_def (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseCoordEquiv n z = Sum.elim z.1.ofLp z.2.ofLp := rfl

/-- Evaluation of `phaseCoordEquiv` on the $i$-th position coordinate $\mathrm{inl}\,i$. -/
@[simp, grind =]
lemma phaseCoordEquiv_apply_inl {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phaseCoordEquiv n z (Sum.inl i) = z.1.ofLp i := rfl

/-- Evaluation of `phaseCoordEquiv` on the $i$-th momentum coordinate $\mathrm{inr}\,i$. -/
@[simp, grind =]
lemma phaseCoordEquiv_apply_inr {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phaseCoordEquiv n z (Sum.inr i) = z.2.ofLp i := rfl

/-- Evaluation of `(phaseCoordEquiv n).symm` reconstructing $(q, p)$ from a
$\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n$ coordinate vector. -/
@[simp, grind =]
lemma phaseCoordEquiv_symm_apply {n : ℕ} (w : Fin n ⊕ Fin n → ℝ) :
    (phaseCoordEquiv n).symm w =
      (WithLp.toLp 2 (fun i ↦ w (Sum.inl i)), WithLp.toLp 2 (fun i ↦ w (Sum.inr i))) := rfl

/-- Coordinate matrix representation of the standard symplectic form:
$\omega_0(u, v) = u_{q,p} \cdot (\Omega v_{q,p})$. -/
theorem stdSymplecticForm_eq_dotProduct_stdSymplecticMatrix {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    TauCeti.stdSymplecticForm u v =
      dotProduct (phaseCoordEquiv n u) (stdSymplecticMatrix n *ᵥ phaseCoordEquiv n v) := by
  rw [TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply,
    stdSymplecticMatrix_def]
  have hv : phaseCoordEquiv n v = Sum.elim v.1.ofLp v.2.ofLp := rfl
  have hu : phaseCoordEquiv n u = Sum.elim u.1.ofLp u.2.ofLp := rfl
  rw [hv, hu, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.inner_apply,
    Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_comm, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Canonical $2n \times 2n$ Jacobian matrix $J_\varphi(z)$ of a phase-space map $\varphi$ at $z$,
representing `fderiv ℝ φ z` in the standard $(q_1, \dots, q_n, p_1, \dots, p_n)$ coordinates. -/
@[expose]
noncomputable def phaseJacobian {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  LinearMap.toMatrix'
    (((phaseCoordEquiv n).toContinuousLinearMap.comp
      ((fderiv ℝ φ z).comp (phaseCoordEquiv n).symm.toContinuousLinearMap)).toLinearMap)

/-- Definitional equation for `phaseJacobian`. -/
lemma phaseJacobian_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseJacobian φ z =
      LinearMap.toMatrix'
        (((phaseCoordEquiv n).toContinuousLinearMap.comp
          ((fderiv ℝ φ z).comp (phaseCoordEquiv n).symm.toContinuousLinearMap)).toLinearMap) :=
  rfl

/-- Matrix-vector multiplication by `phaseJacobian` computes `fderiv ℝ φ z` in canonical
phase-space coordinates. -/
@[simp, grind =]
theorem phaseJacobian_mulVec {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseJacobian φ z *ᵥ phaseCoordEquiv n u = phaseCoordEquiv n (fderiv ℝ φ z u) := by
  rw [phaseJacobian_def, LinearMap.toMatrix'_mulVec]; simp

/-- The phase-space Jacobian matrix of the identity map is the $2n \times 2n$ identity matrix. -/
@[simp, grind =]
theorem phaseJacobian_id {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseJacobian (id : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  obtain ⟨u, hu⟩ := (phaseCoordEquiv n).surjective (Pi.single k 1)
  rw [← hu, phaseJacobian_mulVec, fderiv_id, ContinuousLinearMap.id_apply, Matrix.one_mulVec]

/-- Chain rule for `phaseJacobian`: $J_{\psi \circ \varphi}(z) = J_\psi(\varphi(z))
J_\varphi(z)$. -/
theorem phaseJacobian_comp {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hψ : DifferentiableAt ℝ ψ (φ z)) (hφ : DifferentiableAt ℝ φ z) :
    phaseJacobian (ψ ∘ φ) z = phaseJacobian ψ (φ z) * phaseJacobian φ z := by
  apply Matrix.ext_of_mulVec_single
  intro k
  obtain ⟨u, hu⟩ := (phaseCoordEquiv n).surjective (Pi.single k 1)
  rw [← hu, phaseJacobian_mulVec, ← Matrix.mulVec_mulVec, phaseJacobian_mulVec,
    phaseJacobian_mulVec, fderiv_comp z hψ hφ, ContinuousLinearMap.comp_apply]

private lemma phaseCoordEquiv_single_inl {n : ℕ} (j : Fin n) :
    phaseCoordEquiv n (EuclideanSpace.single j 1, 0) = Pi.single (Sum.inl j) 1 := by
  ext k; rcases k with k | k <;> simp [Pi.single_apply, PiLp.single_apply]

private lemma phaseCoordEquiv_single_inr {n : ℕ} (j : Fin n) :
    phaseCoordEquiv n (0, EuclideanSpace.single j 1) = Pi.single (Sum.inr j) 1 := by
  ext k; rcases k with k | k <;> simp [Pi.single_apply, PiLp.single_apply]

/-- Upper-left block entry $(J_\varphi(z))_{q_i, q_j} = \frac{\partial Q_i}{\partial q_j}(z)$ of
the phase-space Jacobian matrix. -/
theorem phaseJacobian_inl_inl {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ z) (i j : Fin n) :
    phaseJacobian φ z (Sum.inl i) (Sum.inl j) =
      fderiv ℝ (fun q ↦ (φ (q, z.2)).1.ofLp i) z.1 (EuclideanSpace.single j 1) := by
  have hm := congrFun (phaseJacobian_mulVec φ z (EuclideanSpace.single j 1, 0)) (Sum.inl i)
  rw [phaseCoordEquiv_single_inl, Matrix.mulVec_single_one, Matrix.col_apply] at hm
  have hslice : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ (φ (q, z.2)).1.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ φ z)).comp
          (ContinuousLinearMap.inl ℝ _ _))) z.1 := by
    have h1 := hφ.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
    have h2 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp z.1 h1
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.1 h2
  rw [hm, hslice.fderiv]; simp

/-- Upper-right block entry $(J_\varphi(z))_{q_i, p_j} = \frac{\partial Q_i}{\partial p_j}(z)$ of
the phase-space Jacobian matrix. -/
theorem phaseJacobian_inl_inr {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ z) (i j : Fin n) :
    phaseJacobian φ z (Sum.inl i) (Sum.inr j) =
      fderiv ℝ (fun p ↦ (φ (z.1, p)).1.ofLp i) z.2 (EuclideanSpace.single j 1) := by
  have hm := congrFun (phaseJacobian_mulVec φ z (0, EuclideanSpace.single j 1)) (Sum.inl i)
  rw [phaseCoordEquiv_single_inr, Matrix.mulVec_single_one, Matrix.col_apply] at hm
  have hslice : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ (φ (z.1, p)).1.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ φ z)).comp
          (ContinuousLinearMap.inr ℝ _ _))) z.2 := by
    have h1 := hφ.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    have h2 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp z.2 h1
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.2 h2
  rw [hm, hslice.fderiv]; simp

/-- Lower-left block entry $(J_\varphi(z))_{p_i, q_j} = \frac{\partial P_i}{\partial q_j}(z)$ of
the phase-space Jacobian matrix. -/
theorem phaseJacobian_inr_inl {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ z) (i j : Fin n) :
    phaseJacobian φ z (Sum.inr i) (Sum.inl j) =
      fderiv ℝ (fun q ↦ (φ (q, z.2)).2.ofLp i) z.1 (EuclideanSpace.single j 1) := by
  have hm := congrFun (phaseJacobian_mulVec φ z (EuclideanSpace.single j 1, 0)) (Sum.inr i)
  rw [phaseCoordEquiv_single_inl, Matrix.mulVec_single_one, Matrix.col_apply] at hm
  have hslice : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ (φ (q, z.2)).2.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ φ z)).comp
          (ContinuousLinearMap.inl ℝ _ _))) z.1 := by
    have h1 := hφ.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
    have h2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp z.1 h1
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.1 h2
  rw [hm, hslice.fderiv]; simp

/-- Lower-right block entry $(J_\varphi(z))_{p_i, p_j} = \frac{\partial P_i}{\partial p_j}(z)$ of
the phase-space Jacobian matrix. -/
theorem phaseJacobian_inr_inr {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ z) (i j : Fin n) :
    phaseJacobian φ z (Sum.inr i) (Sum.inr j) =
      fderiv ℝ (fun p ↦ (φ (z.1, p)).2.ofLp i) z.2 (EuclideanSpace.single j 1) := by
  have hm := congrFun (phaseJacobian_mulVec φ z (0, EuclideanSpace.single j 1)) (Sum.inr i)
  rw [phaseCoordEquiv_single_inr, Matrix.mulVec_single_one, Matrix.col_apply] at hm
  have hslice : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ (φ (z.1, p)).2.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ φ z)).comp
          (ContinuousLinearMap.inr ℝ _ _))) z.2 := by
    have h1 := hφ.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    have h2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp z.2 h1
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.2 h2
  rw [hm, hslice.fderiv]; simp

/-! ### Coordinate Differential 1-Forms and Smooth Symplectic 2-Form -/

/-- Canonical position coordinate smooth $1$-form $\mathrm{d}q_i$ on phase space
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
@[expose]
noncomputable def dqForm {n : ℕ} (i : Fin n) :
    TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  TauCeti.SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 0
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))))

/-- Definitional equation for `dqForm`. -/
lemma dqForm_def {n : ℕ} (i : Fin n) :
    dqForm i =
      TauCeti.SmoothForm.const
        (ContinuousAlternatingMap.ofSubsingleton ℝ
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 0
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))) :=
  rfl

/-- Evaluation of $\mathrm{d}q_i$ on a tangent vector extracts its $i$-th position component. -/
@[simp, grind =]
lemma dqForm_apply {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    (dqForm i).1 z v = (NormedSpace.fromTangentSpace z (v 0)).1.ofLp i := by
  rw [dqForm_def, TauCeti.SmoothForm.const_apply]; simp

/-- Canonical momentum coordinate smooth $1$-form $\mathrm{d}p_i$ on phase space
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
@[expose]
noncomputable def dpForm {n : ℕ} (i : Fin n) :
    TauCeti.SmoothForm
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  TauCeti.SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 0
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))))

/-- Definitional equation for `dpForm`. -/
lemma dpForm_def {n : ℕ} (i : Fin n) :
    dpForm i =
      TauCeti.SmoothForm.const
        (ContinuousAlternatingMap.ofSubsingleton ℝ
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 0
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))) :=
  rfl

/-- Evaluation of $\mathrm{d}p_i$ on a tangent vector extracts its $i$-th momentum component. -/
@[simp, grind =]
lemma dpForm_apply {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z) :
    (dpForm i).1 z v = (NormedSpace.fromTangentSpace z (v 0)).2.ofLp i := by
  rw [dpForm_def, TauCeti.SmoothForm.const_apply]; simp

/-- Coordinate wedge-sum decomposition of the standard smooth symplectic $2$-form on phase space:
$\omega = \sum_{i=1}^n \mathrm{d}q_i \wedge \mathrm{d}p_i$. -/
theorem constSmooth_stdSymplecticForm_eq_sum_wedge (n : ℕ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
      ∑ i : Fin n, TauCeti.SmoothForm.wedge (dqForm i) (dpForm i) := by
  rw [TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro z v w
  rw [TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply,
    TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply]
  have hsum : ∀ (s : Finset (Fin n))
      (f : Fin n → TauCeti.SmoothForm
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 2),
      TauCeti.SmoothBundleForm.eval₂ (∑ i ∈ s, f i) z v w =
        ∑ i ∈ s, TauCeti.SmoothBundleForm.eval₂ (f i) z v w := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [TauCeti.SmoothBundleForm.eval₂_apply]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, TauCeti.SmoothBundleForm.eval₂_add, ih]
  rw [hsum]
  simp only [TauCeti.SmoothForm.eval₂_wedge_one_one, dqForm_apply, dpForm_apply,
    Matrix.cons_val_zero, Finset.sum_sub_distrib, Real.inner_apply, mul_comm]

/-! ### Symplectic Transformations, Four-Way Characterization, and Volume Preservation -/

/-- Pointwise symplecticity of a phase-space map $\varphi$ at $z$: $\varphi$ is differentiable at
$z$ and its Fréchet derivative preserves the standard symplectic form $\omega_0$. -/
@[expose]
def IsSymplecticAt {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
  DifferentiableAt ℝ φ z ∧
    ∀ u v, TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
      TauCeti.stdSymplecticForm u v

/-- Definitional equation for `IsSymplecticAt`. -/
lemma isSymplecticAt_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsSymplecticAt φ z =
      (DifferentiableAt ℝ φ z ∧
        ∀ u v, TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
          TauCeti.stdSymplecticForm u v) := rfl

/-- Characterization of `IsSymplecticAt` by differentiability and $\omega_0$-preservation
of `fderiv ℝ φ z`. -/
@[simp, grind =]
lemma isSymplecticAt_iff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    IsSymplecticAt φ z ↔
      DifferentiableAt ℝ φ z ∧
        ∀ u v, TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
          TauCeti.stdSymplecticForm u v := Iff.rfl

/-- Global symplecticity of a phase-space map $\varphi : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$:
$\varphi$ is differentiable everywhere and preserves $\omega_0$ on all tangent pairs. -/
@[expose]
def IsSymplecticMap {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ z, IsSymplecticAt φ z

/-- Definitional equation for `IsSymplecticMap`. -/
lemma isSymplecticMap_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsSymplecticMap φ = ∀ z, IsSymplecticAt φ z := rfl

/-- Characterization of `IsSymplecticMap` by pointwise symplecticity at every $z$. -/
@[simp, grind =]
lemma isSymplecticMap_iff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    IsSymplecticMap φ ↔ ∀ z, IsSymplecticAt φ z := Iff.rfl

/-- A map symplectic at $z$ is differentiable at $z$. -/
lemma IsSymplecticAt.differentiableAt {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (h : IsSymplecticAt φ z) : DifferentiableAt ℝ φ z := h.1

/-- A globally symplectic map is differentiable everywhere. -/
lemma IsSymplecticMap.differentiable {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (h : IsSymplecticMap φ) : Differentiable ℝ φ :=
  fun z ↦ (h z).differentiableAt

/-- The identity map on phase space is symplectic at every point. -/
lemma isSymplecticAt_id {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsSymplecticAt (id : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) z :=
  ⟨differentiableAt_id, fun u v ↦ by simp⟩

/-- The identity map on phase space is globally symplectic. -/
lemma isSymplecticMap_id {n : ℕ} :
    IsSymplecticMap (id : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  fun z ↦ isSymplecticAt_id z

/-- Composition of maps symplectic at $\varphi(z)$ and $z$ is symplectic at $z$. -/
theorem IsSymplecticAt.comp {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hψ : IsSymplecticAt ψ (φ z)) (hφ : IsSymplecticAt φ z) :
    IsSymplecticAt (ψ ∘ φ) z := by
  refine ⟨hψ.1.comp z hφ.1, fun u v ↦ ?_⟩
  rw [fderiv_comp z hψ.1 hφ.1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hψ.2, hφ.2]

/-- Composition of globally symplectic maps is globally symplectic. -/
theorem IsSymplecticMap.comp {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hψ : IsSymplecticMap ψ) (hφ : IsSymplecticMap φ) :
    IsSymplecticMap (ψ ∘ φ) :=
  fun z ↦ (hψ (φ z)).comp (hφ z)

/-- Matrix equation characterization of pointwise symplecticity: a map $\varphi$ differentiable at
$z$ is symplectic at $z$ if and only if $J_\varphi(z)^\top \Omega J_\varphi(z) = \Omega$. -/
theorem isSymplecticAt_iff_transpose_mul_stdSymplecticMatrix {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ z) :
    IsSymplecticAt φ z ↔
      (phaseJacobian φ z)ᵀ * stdSymplecticMatrix n * phaseJacobian φ z =
        stdSymplecticMatrix n := by
  rw [isSymplecticAt_iff, and_iff_right hφ]
  have hbilin (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v) =
        dotProduct (phaseCoordEquiv n u)
          (((phaseJacobian φ z)ᵀ * stdSymplecticMatrix n * phaseJacobian φ z) *ᵥ
            phaseCoordEquiv n v) := by
    calc
      TauCeti.stdSymplecticForm (fderiv ℝ φ z u) (fderiv ℝ φ z v)
        = dotProduct (phaseJacobian φ z *ᵥ phaseCoordEquiv n u)
            (stdSymplecticMatrix n *ᵥ (phaseJacobian φ z *ᵥ phaseCoordEquiv n v)) := by
          rw [stdSymplecticForm_eq_dotProduct_stdSymplecticMatrix, ← phaseJacobian_mulVec,
            ← phaseJacobian_mulVec]
      _ = dotProduct (phaseCoordEquiv n u)
            ((phaseJacobian φ z)ᵀ *ᵥ
              (stdSymplecticMatrix n *ᵥ (phaseJacobian φ z *ᵥ phaseCoordEquiv n v))) := by
          rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]
      _ = dotProduct (phaseCoordEquiv n u)
            (((phaseJacobian φ z)ᵀ * stdSymplecticMatrix n * phaseJacobian φ z) *ᵥ
              phaseCoordEquiv n v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h
    ext i j
    obtain ⟨u, hu⟩ := (phaseCoordEquiv n).surjective (Pi.single i 1)
    obtain ⟨v, hv⟩ := (phaseCoordEquiv n).surjective (Pi.single j 1)
    have huv := h u v
    rw [hbilin, stdSymplecticForm_eq_dotProduct_stdSymplecticMatrix, hu, hv] at huv
    simpa [Matrix.mulVec_single_one] using huv
  · intro h u v
    rw [hbilin, h, ← stdSymplecticForm_eq_dotProduct_stdSymplecticMatrix]

/-- Symplectic-group characterization of pointwise symplecticity: a map $\varphi$ differentiable at
$z$ is symplectic at $z$ if and only if $J_\varphi(z) \in \mathrm{Sp}(2n, \mathbb{R})$
(`Matrix.symplecticGroup (Fin n) ℝ`). -/
theorem isSymplecticAt_iff_mem_symplecticGroup {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ z) :
    IsSymplecticAt φ z ↔ phaseJacobian φ z ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [isSymplecticAt_iff_transpose_mul_stdSymplecticMatrix hφ, SymplecticGroup.mem_iff',
    stdSymplecticMatrix_eq_neg_J]
  simp [neg_inj]

/-- Differential $2$-form pullback characterization of global symplecticity: a smooth map
$\varphi : \mathbb{R}^{2n} \to \mathbb{R}^{2n}$ pulls the standard symplectic $2$-form $\omega$
back to $\omega$ ($\varphi^* \omega = \omega$) if and only if $\varphi$ is a symplectic map. -/
theorem mpullback_stdSymplecticForm_eq_iff_isSymplecticMap {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hφ : ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞ φ) :
    TauCeti.SmoothForm.mpullback φ hφ
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth ↔
      IsSymplecticMap φ := by
  have hdiff : Differentiable ℝ φ :=
    (contMDiff_iff_contDiff.mp hφ).differentiable (by simp)
  rw [TauCeti.SmoothBundleForm.ext_eval₂_iff]
  constructor
  · intro h z
    refine ⟨hdiff z, fun u v ↦ ?_⟩
    have hz := h z ((NormedSpace.fromTangentSpace z).symm u)
      ((NormedSpace.fromTangentSpace z).symm v)
    rw [TauCeti.SmoothForm.eval₂_mpullback,
      TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq,
      TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply] at hz
    simpa [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv] using hz
  · intro h z v w
    rw [TauCeti.SmoothForm.eval₂_mpullback,
      TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq,
      TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply]
    simpa [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv] using
      (h z).2 (NormedSpace.fromTangentSpace z v) (NormedSpace.fromTangentSpace z w)

/-- Volume preservation of symplectic maps: if $\varphi$ is symplectic at $z$, then its phase-space
Jacobian matrix has determinant $\det J_\varphi(z) = 1$. -/
theorem IsSymplecticAt.det_phaseJacobian_eq_one {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (h : IsSymplecticAt φ z) :
    (phaseJacobian φ z).det = 1 :=
  SymplecticGroup.det_eq_one ((isSymplecticAt_iff_mem_symplecticGroup h.differentiableAt).mp h)

/-! ### Hamiltonian Systems, Flow Symplecticity, and Poincaré Converse Theorem -/

/-- Time-dependent Hamiltonian vector field
$X_H(z, t) = (\nabla_p H(q, p, t), -\nabla_q H(q, p, t))$ on phase space
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ for a Hamiltonian
$H : (\mathbb{R}^n \times \mathbb{R}^n) \times \mathbb{R} \to \mathbb{R}$. -/
@[expose]
noncomputable def hamiltonianField {n : ℕ}
    (H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (∇ (fun p ↦ H ((z.1, p), t)) z.2, -∇ (fun q ↦ H ((q, z.2), t)) z.1)

/-- Definitional equation for `hamiltonianField`. -/
lemma hamiltonianField_def {n : ℕ}
    (H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hamiltonianField H t z =
      (∇ (fun p ↦ H ((z.1, p), t)) z.2, -∇ (fun q ↦ H ((q, z.2), t)) z.1) := rfl

/-- Position component $\nabla_p H(q, p, t)$ of `hamiltonianField`. -/
@[simp, grind =]
lemma hamiltonianField_fst {n : ℕ}
    (H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (hamiltonianField H t z).1 = ∇ (fun p ↦ H ((z.1, p), t)) z.2 := rfl

/-- Momentum component $-\nabla_q H(q, p, t)$ of `hamiltonianField`. -/
@[simp, grind =]
lemma hamiltonianField_snd {n : ℕ}
    (H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (hamiltonianField H t z).2 = -∇ (fun q ↦ H ((q, z.2), t)) z.1 := rfl

/-- Position coordinate equation of `hamiltonianField`:
$(X_H(z, t))_{q_i} = \frac{\partial H}{\partial p_i}(q, p, t)$. -/
theorem hamiltonianField_fst_apply {n : ℕ}
    {H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ}
    {t : ℝ} {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : DifferentiableAt ℝ (fun p ↦ H ((z.1, p), t)) z.2) (i : Fin n) :
    (hamiltonianField H t z).1.ofLp i =
      fderiv ℝ (fun p ↦ H ((z.1, p), t)) z.2 (EuclideanSpace.single i 1) := by
  have h := hp.hasGradientAt.hasFDerivAt.fderiv
  have hi := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right] at hi
  simpa [hamiltonianField_fst] using hi.symm

/-- Momentum coordinate equation of `hamiltonianField`:
$(X_H(z, t))_{p_i} = -\frac{\partial H}{\partial q_i}(q, p, t)$. -/
theorem hamiltonianField_snd_apply {n : ℕ}
    {H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ}
    {t : ℝ} {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : DifferentiableAt ℝ (fun q ↦ H ((q, z.2), t)) z.1) (i : Fin n) :
    (hamiltonianField H t z).2.ofLp i =
      -fderiv ℝ (fun q ↦ H ((q, z.2), t)) z.1 (EuclideanSpace.single i 1) := by
  have h := hq.hasGradientAt.hasFDerivAt.fderiv
  have hi := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right] at hi
  simpa [hamiltonianField_snd] using congrArg Neg.neg hi.symm

/-- Agreement of the partial-gradient formula `hamiltonianField` with the symplectic
contraction-dual `TauCeti.SymplecticForm.hamiltonianVectorField` of `TauCeti.stdSymplecticForm`. -/
theorem hamiltonianField_eq_stdSymplecticForm_hamiltonianVectorField {n : ℕ}
    {H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ}
    {t : ℝ} {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hH : DifferentiableAt ℝ (fun w ↦ H (w, t)) z) :
    hamiltonianField H t z =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
        (fun w ↦ H (w, t)) z := by
  have hq : DifferentiableAt ℝ (fun q ↦ H ((q, z.2), t)) z.1 :=
    DifferentiableAt.comp (g := fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      H (w, t)) z.1 hH (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
  have hp : DifferentiableAt ℝ (fun p ↦ H ((z.1, p), t)) z.2 :=
    DifferentiableAt.comp (g := fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      H (w, t)) z.2 hH (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).differentiableAt
  symm
  refine TauCeti.stdSymplecticForm_hamiltonianVectorField ?_
  refine hH.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
    (f := fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ H (w, t))
    (by simpa only [Prod.mk.eta] using hH) v
  rw [Prod.mk.eta] at hv
  rw [hv, hq.hasGradientAt.hasFDerivAt.fderiv, hp.hasGradientAt.hasFDerivAt.fderiv]
  simp

/-- Symplecticity of the global two-time evolution
`TauCeti.SymplecticForm.timeDependentHamiltonianFlow` associated to a jointly $C^2$ Hamiltonian with
globally Lipschitz suspended vector field. -/
theorem isSymplecticMap_timeDependentHamiltonianFlow {n : ℕ}
    {H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ} {K : ℝ≥0}
    (hH : ContDiff ℝ 2 H)
    (hX : LipschitzWith K
      ((TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianSuspension
          (fun t z ↦ H (z, t))))
    (t₀ t₁ : ℝ) :
    IsSymplecticMap
      ((TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianFlow
          (fun t z ↦ H (z, t)) hX t₀ t₁) := by
  have hHu : ContDiff ℝ 2 (Function.uncurry (fun t z ↦ H (z, t))) :=
    hH.comp (contDiff_snd.prodMk contDiff_fst)
  intro z
  refine ⟨(TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin n))).differentiable_timeDependentHamiltonianFlow hX hHu t₀ t₁ z,
    fun u v ↦ (TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin n))).apply_fderiv_timeDependentHamiltonianFlow
        hX hHu t₀ t₁ z u v⟩

/-- Lipschitz-free forward Hamiltonian flow theorem: any $C^2$ two-time evolution $\Phi(t_0, t_1)$
solving Hamilton's equations $\frac{\mathrm{d}}{\mathrm{d}t}\Phi(t_0, t, z) =
X_H(\Phi(t_0, t, z), t)$ from $\Phi(t_0, t_0, z) = z$ for a $C^2$ Hamiltonian $H$ consists of
symplectic maps. -/
theorem isSymplecticMap_of_isHamiltonianFlow {n : ℕ}
    {H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ}
    {Φ : ℝ → ℝ →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {t₀ : ℝ}
    (hH : ContDiff ℝ 2 H)
    (hΦ : ContDiff ℝ 2
      (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ Φ t₀ p.1 p.2))
    (hinit : ∀ z, Φ t₀ t₀ z = z)
    (hode : ∀ t z, HasDerivAt (fun s ↦ Φ t₀ s z) (hamiltonianField H t (Φ t₀ t z)) t)
    (t₁ : ℝ) :
    IsSymplecticMap (Φ t₀ t₁) := by
  let omegaForm := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  intro z
  refine ⟨(hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) z,
    fun u v ↦ ?_⟩
  have hdiff (t : ℝ) :
      HasDerivAt (fun s ↦ omegaForm (fderiv ℝ (Φ t₀ s) z u) (fderiv ℝ (Φ t₀ s) z v)) 0 t := by
    let X : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      omegaForm.hamiltonianVectorField (fun w ↦ H (w, t))
    have hHt : ContDiff ℝ 2 (fun w ↦ H (w, t)) := hH.comp (contDiff_id.prodMk contDiff_const)
    have hvel (w) : HasDerivAt (fun s ↦ Φ t₀ s w) (X (Φ t₀ t w)) t := by
      rw [show X (Φ t₀ t w) = hamiltonianField H t (Φ t₀ t w) from
        (hamiltonianField_eq_stdSymplecticForm_hamiltonianVectorField
          (hHt.differentiable (by norm_num) (Φ t₀ t w))).symm]
      exact hode t w
    have hΦ_min : ContDiffAt ℝ (minSmoothness ℝ 2)
        (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ Φ t₀ p.1 p.2)
        (t, z) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact hΦ.contDiffAt
    have hJ : HasDerivAt (fun s ↦ fderiv ℝ (Φ t₀ s) z) (fderiv ℝ (X ∘ Φ t₀ t) z) t :=
      hΦ_min.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (Filter.Eventually.of_forall hvel)
    have hΦt : DifferentiableAt ℝ (Φ t₀ t) z :=
      (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) z
    have hHt11 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (fun w ↦ H (w, t)) := hHt
    have hXt : DifferentiableAt ℝ X (Φ t₀ t z) :=
      (omegaForm.contDiff_hamiltonianVectorField (n := 1) hHt11).differentiable
        one_ne_zero (Φ t₀ t z)
    rw [fderiv_comp z hXt hΦt] at hJ
    have hJu : HasDerivAt (fun s ↦ fderiv ℝ (Φ t₀ s) z u)
        (fderiv ℝ X (Φ t₀ t z) (fderiv ℝ (Φ t₀ t) z u)) t :=
      (hJ.clm_apply (hasDerivAt_const t u)).congr_deriv (by simp)
    have hJv : HasDerivAt (fun s ↦ fderiv ℝ (Φ t₀ s) z v)
        (fderiv ℝ X (Φ t₀ t z) (fderiv ℝ (Φ t₀ t) z v)) t :=
      (hJ.clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)
    refine ((omegaForm.toBilinForm.toContinuousBilinearMap.hasFDerivAt_of_bilinear
      hJu.hasFDerivAt hJv.hasFDerivAt).hasDerivAt).congr_deriv ?_
    have hadd := omegaForm.apply_fderiv_hamiltonianVectorField_add (hHt.contDiffAt (x := Φ t₀ t z))
      (fderiv ℝ (Φ t₀ t) z u) (fderiv ℝ (Φ t₀ t) z v)
    have hgoal : (omegaForm.toBilinForm.toContinuousBilinearMap.precompR ℝ (fderiv ℝ (Φ t₀ t) z u)
          (ContinuousLinearMap.toSpanSingleton ℝ
            (fderiv ℝ X (Φ t₀ t z) (fderiv ℝ (Φ t₀ t) z v))) +
        omegaForm.toBilinForm.toContinuousBilinearMap.precompL ℝ
          (ContinuousLinearMap.toSpanSingleton ℝ
            (fderiv ℝ X (Φ t₀ t z) (fderiv ℝ (Φ t₀ t) z u)))
          (fderiv ℝ (Φ t₀ t) z v)) 1 =
      omegaForm (fderiv ℝ (Φ t₀ t) z u) (fderiv ℝ X (Φ t₀ t z) (fderiv ℝ (Φ t₀ t) z v)) +
        omegaForm (fderiv ℝ X (Φ t₀ t z) (fderiv ℝ (Φ t₀ t) z u)) (fderiv ℝ (Φ t₀ t) z v) := by
      simp [omegaForm]
    rw [hgoal]; dsimp only [X]; linarith
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) t₁ t₀
  have hid : Φ t₀ t₀ = id := funext hinit
  simpa [omegaForm, hid] using hconst

private lemma contDiff_omega_parametric_intervalIntegral {m : ℕ}
    {G : (Fin m → ℝ) × ℝ → ℝ} (hG : ContDiff ℝ ω G) :
    ContDiff ℝ ω (fun x : Fin m → ℝ ↦ ∫ s in (0 : ℝ)..1, G (x, s)) := by
  let e1 : ((Fin m → ℝ) × (Unit → ℝ)) ≃L[ℝ] (Fin m ⊕ Unit → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin m) Unit (fun _ ↦ ℝ)).symm
  let eP : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin m ⊕ Unit → ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ (Fin m → ℝ)).prodCongr
      (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm).trans e1
  have hGe : ContDiff ℝ ω (G ∘ eP.symm) := hG.comp eP.symm.contDiff
  rw [contDiff_omega_iff_analyticOnNhd] at hGe ⊢
  obtain ⟨W, _, hW_real, -, F, hF_ana, hF_real, -⟩ :=
    hGe.exists_complexification isOpen_univ
  intro x₀ _
  let K := Set.Icc (0 : ℝ) 1
  let joinC : ((Fin m → ℂ) × ℂ) →L[ℂ] (Fin m ⊕ Unit → ℂ) :=
    ContinuousLinearMap.pi fun k ↦
      match k with
      | Sum.inl i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) i).comp
          (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ)
      | Sum.inr _ => ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ
  have hc (s : K) : AnalyticAt ℂ (fun p : (Fin m → ℂ) × ℂ ↦ F (joinC p))
      ((fun j ↦ (x₀ j : ℂ)), (s.1 : ℂ)) := by
    have hmem : joinC ((fun j ↦ (x₀ j : ℂ)), (s.1 : ℂ)) ∈ W := by
      have heq : joinC ((fun j ↦ (x₀ j : ℂ)), (s.1 : ℂ)) = fun k ↦ (eP (x₀, s.1) k : ℂ) := by
        ext k; rcases k with i | ⟨⟩ <;> rfl
      rw [heq]; exact (hW_real _).mpr (Set.mem_univ _)
    exact (hF_ana _ hmem).comp (joinC.analyticAt _)
  have hmkD : AnalyticAt ℂ
      (fun z : Fin m → ℂ ↦ ContinuousMap.mkD (fun s : K ↦ F (joinC (z, (s.1 : ℂ)))) 0)
      (fun j ↦ (x₀ j : ℂ)) :=
    TauCeti.analyticAt_mkD_of_analyticAt (Complex.continuous_ofReal.comp continuous_subtype_val) hc
  let t1 : K := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let intCLM : C(K, ℂ) →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun g ↦ ContinuousMap.unitIntervalIntegral g t1
          map_add' := fun f g ↦ by simp
          map_smul' := fun c f ↦ by
            rw [ContinuousMap.unitIntervalIntegral_apply,
              ContinuousMap.unitIntervalIntegral_apply]
            simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
            exact intervalIntegral.integral_const_mul c _ }
      cont := ((ContinuousMap.evalCLM ℝ t1).comp ContinuousMap.unitIntervalIntegral).continuous }
  have hIntC : AnalyticAt ℂ
      (fun z : Fin m → ℂ ↦ intCLM (ContinuousMap.mkD (fun s : K ↦ F (joinC (z, (s.1 : ℂ)))) 0))
      (fun j ↦ (x₀ j : ℂ)) := (intCLM.analyticAt _).comp hmkD
  let emb : (Fin m → ℝ) →L[ℝ] (Fin m → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  have hIntC' : AnalyticAt ℝ
      (fun z : Fin m → ℂ ↦ intCLM (ContinuousMap.mkD (fun s : K ↦ F (joinC (z, (s.1 : ℂ)))) 0))
      (emb x₀) := hIntC.restrictScalars
  have hIntR : AnalyticAt ℝ
      (fun x : Fin m → ℝ ↦
        (intCLM (ContinuousMap.mkD (fun s : K ↦ F (joinC (emb x, (s.1 : ℂ)))) 0)).re) x₀ :=
    (Complex.reCLM.analyticAt _).comp (hIntC'.comp (emb.analyticAt x₀))
  refine hIntR.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hreal_pt (s : ℝ) : F (joinC (emb x, (s : ℂ))) = (G (x, s) : ℂ) := by
    have hsx : joinC (emb x, (s : ℂ)) = fun k ↦ (eP (x, s) k : ℂ) := by
      ext k; rcases k with i | ⟨⟩ <;> rfl
    rw [hsx, hF_real _ (Set.mem_univ _)]; simp
  have hcontG : Continuous (fun s : ℝ ↦ G (x, s)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hcontx : Continuous (fun s : K ↦ F (joinC (emb x, (s.1 : ℂ)))) := by
    rw [show (fun s : K ↦ F (joinC (emb x, (s.1 : ℂ)))) = fun s : K ↦ (G (x, s.1) : ℂ) from
      funext fun s ↦ hreal_pt s.1]
    exact Complex.continuous_ofReal.comp (hcontG.comp continuous_subtype_val)
  have hint_def : intCLM (ContinuousMap.mkD (fun t : K ↦ F (joinC (emb x, (t.1 : ℂ)))) 0) =
      ∫ s in (0 : ℝ)..1,
        (ContinuousMap.mkD (fun t : K ↦ F (joinC (emb x, (t.1 : ℂ)))) 0)
          (Set.projIcc 0 1 zero_le_one s) := by
    change ContinuousMap.unitIntervalIntegral _ t1 = _
    rw [ContinuousMap.unitIntervalIntegral_apply]
  have hcongr : ∫ s in (0 : ℝ)..1, F (joinC (emb x, ((Set.projIcc 0 1 zero_le_one s).1 : ℂ))) =
      ∫ s in (0 : ℝ)..1, (G (x, s) : ℂ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [Set.projIcc_of_mem zero_le_one hs, hreal_pt]
  have hre := (Complex.reCLM.intervalIntegral_comp_comm
    ((Complex.continuous_ofReal.comp hcontG).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1)).symm
  change (intCLM (ContinuousMap.mkD (fun t : K ↦ F (joinC (emb x, (t.1 : ℂ)))) 0)).re =
    ∫ s in (0 : ℝ)..1, G (x, s)
  rw [hint_def, ContinuousMap.mkD_of_continuous hcontx]
  simp only [ContinuousMap.coe_mk]
  rw [hcongr]
  simpa using hre

/-- **Poincaré Converse Lemma for Infinitesimally Symplectic Vector Fields.**
Every $C^k$ ($1 \le k$) time-dependent phase-space vector field $X(z, t)$ whose spatial Fréchet
derivative is infinitesimally symplectic
($\omega_0(DX_t(z) u, v) + \omega_0(u, DX_t(z) v) = 0$) admits a $C^k$ Hamiltonian function
$H(z, t) = \int_0^1 \omega_0(X(s z, t), z)\,\mathrm{d}s$ such that $X(z, t) = X_H(z, t)$ for all
$(z, t)$. -/
theorem exists_hamiltonian_of_infinitesimallySymplectic {n : ℕ} {k : WithTop ℕ∞}
    (hk : (1 : WithTop ℕ∞) ≤ k)
    {X : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hX : ContDiff ℝ k X)
    (hSymp : ∀ z t u v,
      TauCeti.stdSymplecticForm (fderiv ℝ (fun w ↦ X (w, t)) z u) v +
        TauCeti.stdSymplecticForm u (fderiv ℝ (fun w ↦ X (w, t)) z v) = 0) :
    ∃ H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ,
      ContDiff ℝ k H ∧ ∀ z t, X (z, t) = hamiltonianField H t z := by
  let omegaForm := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let B := omegaForm.toBilinForm.toContinuousBilinearMap
  let F : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) × ℝ → ℝ :=
    fun q ↦ omegaForm (X (q.2 • q.1.1, q.1.2)) q.1.1
  have hF_smooth : ContDiff ℝ k F :=
    B.isBoundedBilinearMap.contDiff.comp
      (((hX.comp ((contDiff_snd.smul contDiff_fst.fst).prodMk contDiff_fst.snd)).prodMk
        contDiff_fst.fst))
  let H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ :=
    fun p ↦ ∫ s in (0 : ℝ)..1, F (p, s)
  have hH_smooth : ContDiff ℝ k H := by
    cases k with
    | coe m => exact hF_smooth.parametric_intervalIntegral
    | top =>
      let eZ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (Fin (n + n) → ℝ) :=
        (phaseCoordEquiv n).trans
          (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finSumFinEquiv)
      let e1 : ((Fin (n + n) → ℝ) × (Unit → ℝ)) ≃L[ℝ] (Fin (n + n) ⊕ Unit → ℝ) :=
        (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin (n + n)) Unit (fun _ ↦ ℝ)).symm
      let eP : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) ≃L[ℝ]
          (Fin ((n + n) + 1) → ℝ) :=
        (eZ.prodCongr (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm).trans
          (e1.trans (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
            ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)))
      have hFe : ContDiff ℝ ω (fun q : (Fin ((n + n) + 1) → ℝ) × ℝ ↦ F (eP.symm q.1, q.2)) :=
        hF_smooth.comp (eP.symm.contDiff.prodMap contDiff_id)
      have hHe := contDiff_omega_parametric_intervalIntegral hFe
      rw [show H = (fun x ↦ ∫ s in (0 : ℝ)..1, F (eP.symm x, s)) ∘ eP from
        funext fun p ↦ by simp [H]]
      exact hHe.comp eP.contDiff
  refine ⟨H, hH_smooth, fun z t ↦ ?_⟩
  have hX1 : ContDiff ℝ 1 X := hX.of_le hk
  have hH1 : ContDiff ℝ 1 H := hH_smooth.of_le hk
  have hslice_diff : DifferentiableAt ℝ (fun w ↦ H (w, t)) z :=
    DifferentiableAt.comp (g := H) z (hH1.differentiable one_ne_zero (z, t))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t).differentiableAt
  rw [hamiltonianField_eq_stdSymplecticForm_hamiltonianVectorField hslice_diff,
    omegaForm.eq_hamiltonianVectorField_iff]
  intro v
  have hF1_t : ContDiff ℝ 1
      (Function.uncurry fun (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (s : ℝ) ↦
        omegaForm (X (s • w, t)) w) :=
    B.isBoundedBilinearMap.contDiff.comp
      ((hX1.comp ((contDiff_snd.smul contDiff_fst).prodMk contDiff_const)).prodMk contDiff_fst)
  have hderiv_H : HasFDerivAt (fun w ↦ H (w, t))
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ omegaForm (X (s • w, t)) w) z) z :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem hF1_t.contDiffOn
  rw [hderiv_H.fderiv]
  have hXt_c1 : ContDiff ℝ 1 (fun w ↦ X (w, t)) := hX1.comp (contDiff_id.prodMk contDiff_const)
  have hint_fderiv (s : ℝ) :
      fderiv ℝ (fun w ↦ omegaForm (X (s • w, t)) w) z v =
        s * omegaForm (fderiv ℝ (fun w ↦ X (w, t)) (s • z) v) z + omegaForm (X (s • z, t)) v := by
    have hXs : HasFDerivAt (fun w ↦ X (s • w, t))
        ((fderiv ℝ (fun w ↦ X (w, t)) (s • z)).comp (s • ContinuousLinearMap.id ℝ _)) z :=
      (hXt_c1.differentiable one_ne_zero (s • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul s)
    have hbil := B.hasFDerivAt_of_bilinear hXs (hasFDerivAt_id z)
    simpa [B, add_comm, mul_comm] using congrArg (fun L : _ →L[ℝ] ℝ ↦ L v) hbil.fderiv
  have hcont_clm : Continuous (fun s : ℝ ↦ fderiv ℝ (fun w ↦ omegaForm (X (s • w, t)) w) z) := by
    have hc := (hF1_t.fderiv_right (m := 0) le_rfl).continuous
    refine ((hc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const).congr
      fun s ↦ (TauCeti.fderiv_slice_left (hF1_t.differentiable one_ne_zero (z, s))).symm
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont_clm.intervalIntegrable 0 1)]
  simp only [hint_fderiv]
  have hg_deriv (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ r * omegaForm (X (r • z, t)) v)
        (s * omegaForm (fderiv ℝ (fun w ↦ X (w, t)) (s • z) v) z +
          omegaForm (X (s • z, t)) v) s := by
    have hray : HasDerivAt (fun r : ℝ ↦ r • z) z s := by
      simpa using (hasDerivAt_id s).smul_const z
    have hXray : HasDerivAt (fun r : ℝ ↦ X (r • z, t))
        (fderiv ℝ (fun w ↦ X (w, t)) (s • z) z) s :=
      ((HasFDerivAt.comp (g := fun w ↦ X (w, t)) s
        (hXt_c1.differentiable one_ne_zero (s • z)).hasFDerivAt
        hray.hasFDerivAt).hasDerivAt).congr_deriv (by simp)
    have hωray : HasDerivAt (fun r : ℝ ↦ omegaForm (X (r • z, t)) v)
        (omegaForm (fderiv ℝ (fun w ↦ X (w, t)) (s • z) z) v) s := by
      simpa [B] using
        (B.hasFDerivAt_of_bilinear hXray.hasFDerivAt (hasFDerivAt_const v s)).hasDerivAt
    refine ((hasDerivAt_id s).mul hωray).congr_deriv ?_
    have hskew : omegaForm (fderiv ℝ (fun w ↦ X (w, t)) (s • z) z) v =
        omegaForm (fderiv ℝ (fun w ↦ X (w, t)) (s • z) v) z := by
      have hs := hSymp (s • z) t z v
      have halt : omegaForm z (fderiv ℝ (fun w ↦ X (w, t)) (s • z) v) =
          -omegaForm (fderiv ℝ (fun w ↦ X (w, t)) (s • z) v) z := (omegaForm.neg_eq _ _).symm
      linarith
    simp only [id_eq, one_mul, hskew]; ring
  have hcont_deriv : Continuous
      (fun s : ℝ ↦ s * omegaForm (fderiv ℝ (fun w ↦ X (w, t)) (s • z) v) z +
        omegaForm (X (s • z, t)) v) :=
    (hcont_clm.clm_apply (continuous_const (y := v))).congr hint_fderiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
    (hcont_deriv.intervalIntegrable 0 1)]
  simp

/-- **Converse Theorem for Symplectic ODE Flows.**
If a $C^2$ nonautonomous differential equation $\dot{z} = X(z, t)$ on $\mathbb{R}^{2n}$ admits a
two-time flow $\Phi(t_0, t_1)$ whose evolution maps are $C^2$ in $(t_1, z)$ and symplectic for all
$(t_0, t_1)$, then there exists a $C^2$ Hamiltonian function $H \in C^2(\mathbb{R}^{2n} \times
\mathbb{R})$ such that $X(z, t) = X_H(z, t)$ everywhere. -/
theorem exists_hamiltonian_of_symplectic_flow {n : ℕ}
    {X : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {Φ : ℝ → ℝ →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hX : ContDiff ℝ 2 X)
    (hΦ : ∀ t₀, ContDiff ℝ 2
      (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ Φ t₀ p.1 p.2))
    (hinit : ∀ t₀ z, Φ t₀ t₀ z = z)
    (hode : ∀ t₀ t z, HasDerivAt (fun s ↦ Φ t₀ s z) (X (Φ t₀ t z, t)) t)
    (hsymp : ∀ t₀ t₁, IsSymplecticMap (Φ t₀ t₁)) :
    ∃ H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ,
      ContDiff ℝ 2 H ∧ ∀ z t, X (z, t) = hamiltonianField H t z := by
  refine exists_hamiltonian_of_infinitesimallySymplectic (by norm_num) hX fun z t u v ↦ ?_
  let omegaForm := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let B := omegaForm.toBilinForm.toContinuousBilinearMap
  have hvel (w) : HasDerivAt (fun s ↦ Φ t s w) (X (w, t)) t := by
    simpa only [hinit t w] using hode t t w
  have hΦ_min : ContDiffAt ℝ (minSmoothness ℝ 2)
      (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ Φ t p.1 p.2)
      (t, z) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact (hΦ t).contDiffAt
  have hJ : HasDerivAt (fun s ↦ fderiv ℝ (Φ t s) z) (fderiv ℝ (fun w ↦ X (w, t)) z) t :=
    hΦ_min.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (Filter.Eventually.of_forall hvel)
  have hJu : HasDerivAt (fun s ↦ fderiv ℝ (Φ t s) z u) (fderiv ℝ (fun w ↦ X (w, t)) z u) t :=
    (hJ.clm_apply (hasDerivAt_const t u)).congr_deriv (by simp)
  have hJv : HasDerivAt (fun s ↦ fderiv ℝ (Φ t s) z v) (fderiv ℝ (fun w ↦ X (w, t)) z v) t :=
    (hJ.clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)
  have hB : HasDerivAt (fun s ↦ omegaForm (fderiv ℝ (Φ t s) z u) (fderiv ℝ (Φ t s) z v))
      (omegaForm (fderiv ℝ (fun w ↦ X (w, t)) z u) v +
        omegaForm u (fderiv ℝ (fun w ↦ X (w, t)) z v)) t := by
    have hb := (B.hasFDerivAt_of_bilinear hJu.hasFDerivAt hJv.hasFDerivAt).hasDerivAt
    have hid : Φ t t = id := funext (hinit t)
    exact hb.congr_deriv (by simp [B, omegaForm, hid, add_comm])
  have hconst : (fun s ↦ omegaForm (fderiv ℝ (Φ t s) z u) (fderiv ℝ (Φ t s) z v)) =
      fun _ ↦ omegaForm u v := funext fun s ↦ (hsymp t s z).2 u v
  rw [hconst] at hB
  exact (hasDerivAt_const t (omegaForm u v)).unique hB |>.symm

end Papers.arxiv_2407_00294
end
