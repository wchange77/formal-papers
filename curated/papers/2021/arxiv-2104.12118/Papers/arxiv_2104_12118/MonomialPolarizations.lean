module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Li, "A new symmetric linearly implicit
   exponential integrator preserving polynomial invariants or Lyapunov functions for
   conservative or dissipative systems", arXiv:2104.12118v1, https://arxiv.org/abs/2104.12118v1,
   DOI: https://doi.org/10.1016/j.jcp.2021.110800. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12118.Defs

/-!
# Scalar Monomial Quadratic Polarizations and Polarized Discrete Gradients

Diagonal consistency, permutation invariance (`IsPermutationFreePolarization`), reversal invariance,
and `IsScalarPolarizedDiscreteGradient` verifications for the scalar polynomial polarizations
$x^2, x^3, x^4, x^5, x^6$ (including both two-step and three-step polarizations of $x^4$) used in
Sections 2 and 3 of Lu Li (`arXiv:2104.12118v1`).

## Main declarations

- **Permutation-free monomial polarizations**:
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_quadPolarization`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_cubicPolarization`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_quarticPolarization`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_quinticPolarization`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_sexticPolarization`,
  `Papers.arxiv_2104_12118.quarticThreeStepPolarization`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_quarticThreeStepPolarization`.
- **Scalar polarized discrete gradients**:
  `Papers.arxiv_2104_12118.quadPolarizedGrad`,
  `Papers.arxiv_2104_12118.isScalarPolarizedDiscreteGradient_quadPolarizedGrad`,
  `Papers.arxiv_2104_12118.cubicPolarizedGrad`,
  `Papers.arxiv_2104_12118.isScalarPolarizedDiscreteGradient_cubicPolarizedGrad`,
  `Papers.arxiv_2104_12118.quarticPolarizedGrad`,
  `Papers.arxiv_2104_12118.isScalarPolarizedDiscreteGradient_quarticPolarizedGrad`,
  `Papers.arxiv_2104_12118.quinticPolarizedGrad`,
  `Papers.arxiv_2104_12118.isScalarPolarizedDiscreteGradient_quinticPolarizedGrad`,
  `Papers.arxiv_2104_12118.sexticPolarizedGrad`,
  `Papers.arxiv_2104_12118.isScalarPolarizedDiscreteGradient_sexticPolarizedGrad`,
  `Papers.arxiv_2104_12118.quarticThreeStepPolarizedGrad`,
  `Papers.arxiv_2104_12118.isScalarPolarizedDiscreteGradient_quarticThreeStepPolarizedGrad`.

## Source correspondence

- `LIEEP_Lu_arxiv.tex` (`arXiv:2104.12118v1`):
  - Section 2, monomial polarizations and permutation-free property, Eq. (4), Eq. (7), and
    Section 3, Eq. (24): `quadPolarization_self` through `quarticThreeStepPolarizedGrad_rev`.
-/

public section

open NumericalAnalysis

namespace Papers.arxiv_2104_12118

section MonomialPolarizationsAndGradients

private lemma isPermutationFreePolarization_two_unit {U : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hself : ∀ x : ℝ, f x x = U x) (hswap : ∀ x y : ℝ, f y x = f x y) :
    IsPermutationFreePolarization 2 (fun x : Unit → ℝ ↦ U (x ()))
      (fun ys ↦ f (ys 0 ()) (ys 1 ())) := by
  rw [← isMultiStepPolarization_two_iff_isPermutationFreePolarization, isMultiStepPolarization_iff]
  refine ⟨fun x ↦ hself (x ()), fun ys ↦ ?_⟩
  simp only [cyclicShiftTuple_apply, OfNat.ofNat_ne_zero, ↓reduceDIte, Fin.isValue, Fin.val_zero,
    zero_add, Nat.one_mod, Fin.mk_one, Fin.val_one, Nat.mod_self, Fin.zero_eta]
  exact hswap (ys 0 ()) (ys 1 ())

private lemma isScalarPolarizedDiscreteGradient_two {U' : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {dg : (Fin 3 → ℝ) → ℝ}
    (hstep : ∀ ys : Fin 3 → ℝ, f (ys 1) (ys 2) - f (ys 0) (ys 1) =
      (1 / 2 : ℝ) * ((ys 2 - ys 0) * dg ys))
    (hdiag : ∀ x : ℝ, dg (fun _ ↦ x) = U' x) :
    IsScalarPolarizedDiscreteGradient 2 U' (fun us ↦ f (us 0) (us 1)) dg := by
  rw [isScalarPolarizedDiscreteGradient_iff]
  refine ⟨fun ys ↦ ?_, hdiag⟩
  simpa only [Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero,
    Fin.castSucc_one, Nat.cast_ofNat, show ys (Fin.last 2) = ys 2 from rfl] using hstep ys

@[simp, grind =] theorem quadPolarization_self (θ x : ℝ) : quadPolarization θ x x = x ^ 2 := by
  rw [quadPolarization_def]; ring

/-- Swap symmetry of `quadPolarization θ`. -/
theorem quadPolarization_swap (θ x y : ℝ) : quadPolarization θ y x = quadPolarization θ x y := by
  rw [quadPolarization_def, quadPolarization_def]; ring

/-- `quadPolarization θ` defines a two-argument permutation-free polarization of $x \mapsto x^2$ on
`Unit → ℝ`. -/
theorem isPermutationFreePolarization_quadPolarization (θ : ℝ) :
    IsPermutationFreePolarization 2 (fun x : Unit → ℝ ↦ (x ()) ^ 2)
      (fun ys ↦ quadPolarization θ (ys 0 ()) (ys 1 ())) :=
  isPermutationFreePolarization_two_unit (quadPolarization_self θ) (quadPolarization_swap θ)

@[simp, grind =] theorem cubicPolarization_self (x : ℝ) : cubicPolarization x x = x ^ 3 := by
  rw [cubicPolarization_def]; ring

/-- Swap symmetry of `cubicPolarization`. -/
theorem cubicPolarization_swap (x y : ℝ) : cubicPolarization y x = cubicPolarization x y := by
  rw [cubicPolarization_def, cubicPolarization_def]; ring

/-- `cubicPolarization` defines a two-argument permutation-free polarization of $x \mapsto x^3$ on
`Unit → ℝ`. -/
theorem isPermutationFreePolarization_cubicPolarization :
    IsPermutationFreePolarization 2 (fun x : Unit → ℝ ↦ (x ()) ^ 3)
      (fun ys ↦ cubicPolarization (ys 0 ()) (ys 1 ())) :=
  isPermutationFreePolarization_two_unit cubicPolarization_self cubicPolarization_swap

@[simp, grind =] theorem quarticPolarization_self (x : ℝ) : quarticPolarization x x = x ^ 4 := by
  rw [quarticPolarization_def]; ring

/-- Swap symmetry of `quarticPolarization`. -/
theorem quarticPolarization_swap (x y : ℝ) : quarticPolarization y x = quarticPolarization x y := by
  rw [quarticPolarization_def, quarticPolarization_def]; ring

/-- `quarticPolarization` defines a two-argument permutation-free polarization of $x \mapsto x^4$
on `Unit → ℝ`. -/
theorem isPermutationFreePolarization_quarticPolarization :
    IsPermutationFreePolarization 2 (fun x : Unit → ℝ ↦ (x ()) ^ 4)
      (fun ys ↦ quarticPolarization (ys 0 ()) (ys 1 ())) :=
  isPermutationFreePolarization_two_unit quarticPolarization_self quarticPolarization_swap

@[simp] theorem quinticPolarization_self (x : ℝ) : quinticPolarization (fun _ ↦ x) = x ^ 5 := by
  rw [quinticPolarization_def]; ring

/-- Full $S_4$-permutation invariance of `quinticPolarization`. -/
theorem quinticPolarization_perm (σ : Equiv.Perm (Fin 4)) (ys : Fin 4 → ℝ) :
    quinticPolarization (ys ∘ σ) = quinticPolarization ys := by
  have heq : ∀ us : Fin 4 → ℝ,
      quinticPolarization us = (∏ i : Fin 4, us i) * ((∑ i : Fin 4, us i) / 4) := fun us ↦ by
    rw [quinticPolarization_def, Fin.prod_univ_four, Fin.sum_univ_four]
  rw [heq, heq]
  simp only [Function.comp_apply, Equiv.prod_comp σ ys, Equiv.sum_comp σ ys]

/-- `quinticPolarization` defines a four-argument permutation-free polarization of $x \mapsto x^5$
on `Unit → ℝ`. -/
theorem isPermutationFreePolarization_quinticPolarization :
    IsPermutationFreePolarization 4 (fun x : Unit → ℝ ↦ (x ()) ^ 5)
      (fun ys ↦ quinticPolarization (fun k ↦ ys k ())) :=
  isPermutationFreePolarization_iff.mpr
    ⟨fun x ↦ quinticPolarization_self (x ()), fun σ ys ↦ quinticPolarization_perm σ fun k ↦ ys k ()⟩

@[simp] theorem sexticPolarization_self (x : ℝ) : sexticPolarization (fun _ ↦ x) = x ^ 6 := by
  rw [sexticPolarization_def]; ring

/-- Full $S_3$-permutation invariance of `sexticPolarization`. -/
theorem sexticPolarization_perm (σ : Equiv.Perm (Fin 3)) (ys : Fin 3 → ℝ) :
    sexticPolarization (ys ∘ σ) = sexticPolarization ys := by
  have heq : ∀ us : Fin 3 → ℝ, sexticPolarization us = ∏ i : Fin 3, (us i) ^ 2 := fun us ↦ by
    rw [sexticPolarization_def, Fin.prod_univ_three]
  rw [heq, heq]
  exact Equiv.prod_comp σ fun i ↦ (ys i) ^ 2

/-- `sexticPolarization` defines a three-argument permutation-free polarization of $x \mapsto x^6$
on `Unit → ℝ`. -/
theorem isPermutationFreePolarization_sexticPolarization :
    IsPermutationFreePolarization 3 (fun x : Unit → ℝ ↦ (x ()) ^ 6)
      (fun ys ↦ sexticPolarization (fun k ↦ ys k ())) :=
  isPermutationFreePolarization_iff.mpr
    ⟨fun x ↦ sexticPolarization_self (x ()), fun σ ys ↦ sexticPolarization_perm σ fun k ↦ ys k ()⟩

/-- Three-argument quadratic polarization
$\overline{U}(x, y, z) = x y z \frac{x + y + z}{3}$ of $U(x) = x^4$. -/
noncomputable def quarticThreeStepPolarization (ys : Fin 3 → ℝ) : ℝ :=
  ys 0 * ys 1 * ys 2 * ((ys 0 + ys 1 + ys 2) / 3)

/-- Definitional formula for `quarticThreeStepPolarization`. -/
theorem quarticThreeStepPolarization_def (ys : Fin 3 → ℝ) :
    quarticThreeStepPolarization ys = ys 0 * ys 1 * ys 2 * ((ys 0 + ys 1 + ys 2) / 3) := by rfl

@[simp] theorem quarticThreeStepPolarization_self (x : ℝ) :
    quarticThreeStepPolarization (fun _ ↦ x) = x ^ 4 := by
  rw [quarticThreeStepPolarization_def]; ring

/-- Full $S_3$-permutation invariance of `quarticThreeStepPolarization`. -/
theorem quarticThreeStepPolarization_perm (σ : Equiv.Perm (Fin 3)) (ys : Fin 3 → ℝ) :
    quarticThreeStepPolarization (ys ∘ σ) = quarticThreeStepPolarization ys := by
  have heq : ∀ us : Fin 3 → ℝ,
      quarticThreeStepPolarization us = (∏ i : Fin 3, us i) * ((∑ i : Fin 3, us i) / 3) :=
    fun us ↦ by rw [quarticThreeStepPolarization_def, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [heq, heq]
  simp only [Function.comp_apply, Equiv.prod_comp σ ys, Equiv.sum_comp σ ys]

/-- `quarticThreeStepPolarization` defines a three-argument permutation-free polarization of
$x \mapsto x^4$ on `Unit → ℝ`. -/
theorem isPermutationFreePolarization_quarticThreeStepPolarization :
    IsPermutationFreePolarization 3 (fun x : Unit → ℝ ↦ (x ()) ^ 4)
      (fun ys ↦ quarticThreeStepPolarization (fun k ↦ ys k ())) :=
  isPermutationFreePolarization_iff.mpr ⟨fun x ↦ quarticThreeStepPolarization_self (x ()),
    fun σ ys ↦ quarticThreeStepPolarization_perm σ fun k ↦ ys k ()⟩

/-- Explicit symmetric 3-point scalar polarized discrete gradient
$\theta (y_0 + y_2) + 2 (1 - \theta) y_1$ for `quadPolarization θ`. -/
def quadPolarizedGrad (θ : ℝ) (ys : Fin 3 → ℝ) : ℝ :=
  θ * (ys 0 + ys 2) + 2 * (1 - θ) * ys 1

/-- Definitional formula for `quadPolarizedGrad`. -/
theorem quadPolarizedGrad_def (θ : ℝ) (ys : Fin 3 → ℝ) :
    quadPolarizedGrad θ ys = θ * (ys 0 + ys 2) + 2 * (1 - θ) * ys 1 := by rfl

@[simp] theorem quadPolarizedGrad_self (θ x : ℝ) : quadPolarizedGrad θ (fun _ ↦ x) = 2 * x := by
  rw [quadPolarizedGrad_def]; ring

/-- `quadPolarizedGrad θ` is a 2-step scalar polarized discrete gradient for $U'(x) = 2 x$ and
`quadPolarization θ`. -/
theorem isScalarPolarizedDiscreteGradient_quadPolarizedGrad (θ : ℝ) :
    IsScalarPolarizedDiscreteGradient 2 (fun x ↦ 2 * x)
      (fun us ↦ quadPolarization θ (us 0) (us 1)) (quadPolarizedGrad θ) :=
  isScalarPolarizedDiscreteGradient_two
    (fun ys ↦ by rw [quadPolarization_def, quadPolarization_def, quadPolarizedGrad_def]; ring)
    (quadPolarizedGrad_self θ)

/-- Reversal symmetry of `quadPolarizedGrad θ`. -/
theorem quadPolarizedGrad_rev (θ : ℝ) (ys : Fin 3 → ℝ) :
    quadPolarizedGrad θ (ys ∘ Fin.rev) = quadPolarizedGrad θ ys := by
  rw [quadPolarizedGrad_def, quadPolarizedGrad_def]
  change θ * (ys 2 + ys 0) + 2 * (1 - θ) * ys 1 = θ * (ys 0 + ys 2) + 2 * (1 - θ) * ys 1
  ring

/-- Explicit symmetric 3-point scalar polarized discrete gradient $y_1 (y_0 + y_1 + y_2)$ for
`cubicPolarization`. -/
def cubicPolarizedGrad (ys : Fin 3 → ℝ) : ℝ :=
  ys 1 * (ys 0 + ys 1 + ys 2)

/-- Definitional formula for `cubicPolarizedGrad`. -/
theorem cubicPolarizedGrad_def (ys : Fin 3 → ℝ) :
    cubicPolarizedGrad ys = ys 1 * (ys 0 + ys 1 + ys 2) := by rfl

@[simp] theorem cubicPolarizedGrad_self (x : ℝ) : cubicPolarizedGrad (fun _ ↦ x) = 3 * x ^ 2 := by
  rw [cubicPolarizedGrad_def]; ring

/-- `cubicPolarizedGrad` is a 2-step scalar polarized discrete gradient for $U'(x) = 3 x^2$ and
`cubicPolarization`. -/
theorem isScalarPolarizedDiscreteGradient_cubicPolarizedGrad :
    IsScalarPolarizedDiscreteGradient 2 (fun x ↦ 3 * x ^ 2)
      (fun us ↦ cubicPolarization (us 0) (us 1)) cubicPolarizedGrad :=
  isScalarPolarizedDiscreteGradient_two
    (fun ys ↦ by rw [cubicPolarization_def, cubicPolarization_def, cubicPolarizedGrad_def]; ring)
    cubicPolarizedGrad_self

/-- Reversal symmetry of `cubicPolarizedGrad`. -/
theorem cubicPolarizedGrad_rev (ys : Fin 3 → ℝ) :
    cubicPolarizedGrad (ys ∘ Fin.rev) = cubicPolarizedGrad ys := by
  rw [cubicPolarizedGrad_def, cubicPolarizedGrad_def]
  change ys 1 * (ys 2 + ys 1 + ys 0) = ys 1 * (ys 0 + ys 1 + ys 2)
  ring

/-- Explicit symmetric 3-point scalar polarized discrete gradient $2 y_1^2 (y_0 + y_2)$ for
`quarticPolarization`. -/
def quarticPolarizedGrad (ys : Fin 3 → ℝ) : ℝ :=
  2 * (ys 1) ^ 2 * (ys 0 + ys 2)

/-- Definitional formula for `quarticPolarizedGrad`. -/
theorem quarticPolarizedGrad_def (ys : Fin 3 → ℝ) :
    quarticPolarizedGrad ys = 2 * (ys 1) ^ 2 * (ys 0 + ys 2) := by rfl

@[simp] theorem quarticPolarizedGrad_self (x : ℝ) :
    quarticPolarizedGrad (fun _ ↦ x) = 4 * x ^ 3 := by
  rw [quarticPolarizedGrad_def]; ring

/-- `quarticPolarizedGrad` is a 2-step scalar polarized discrete gradient for $U'(x) = 4 x^3$ and
`quarticPolarization`. -/
theorem isScalarPolarizedDiscreteGradient_quarticPolarizedGrad :
    IsScalarPolarizedDiscreteGradient 2 (fun x ↦ 4 * x ^ 3)
      (fun us ↦ quarticPolarization (us 0) (us 1)) quarticPolarizedGrad :=
  isScalarPolarizedDiscreteGradient_two
    (fun ys ↦ by
      rw [quarticPolarization_def, quarticPolarization_def, quarticPolarizedGrad_def]; ring)
    quarticPolarizedGrad_self

/-- Reversal symmetry of `quarticPolarizedGrad`. -/
theorem quarticPolarizedGrad_rev (ys : Fin 3 → ℝ) :
    quarticPolarizedGrad (ys ∘ Fin.rev) = quarticPolarizedGrad ys := by
  rw [quarticPolarizedGrad_def, quarticPolarizedGrad_def]
  change 2 * (ys 1) ^ 2 * (ys 2 + ys 0) = 2 * (ys 1) ^ 2 * (ys 0 + ys 2)
  ring

/-- Explicit symmetric 5-point scalar polarized discrete gradient
$y_1 y_2 y_3 (y_0 + y_1 + y_2 + y_3 + y_4)$ for `quinticPolarization`. -/
def quinticPolarizedGrad (ys : Fin 5 → ℝ) : ℝ :=
  ys 1 * ys 2 * ys 3 * (ys 0 + ys 1 + ys 2 + ys 3 + ys 4)

/-- Definitional formula for `quinticPolarizedGrad`. -/
theorem quinticPolarizedGrad_def (ys : Fin 5 → ℝ) :
    quinticPolarizedGrad ys = ys 1 * ys 2 * ys 3 * (ys 0 + ys 1 + ys 2 + ys 3 + ys 4) := by rfl

@[simp] theorem quinticPolarizedGrad_self (x : ℝ) :
    quinticPolarizedGrad (fun _ ↦ x) = 5 * x ^ 4 := by
  rw [quinticPolarizedGrad_def]; ring

/-- `quinticPolarizedGrad` is a 4-step scalar polarized discrete gradient for $U'(x) = 5 x^4$ and
`quinticPolarization`. -/
theorem isScalarPolarizedDiscreteGradient_quinticPolarizedGrad :
    IsScalarPolarizedDiscreteGradient 4 (fun x ↦ 5 * x ^ 4)
      quinticPolarization quinticPolarizedGrad := by
  rw [isScalarPolarizedDiscreteGradient_iff]
  refine ⟨fun ys ↦ ?_, quinticPolarizedGrad_self⟩
  rw [quinticPolarization_def, quinticPolarization_def, quinticPolarizedGrad_def, Nat.cast_ofNat]
  change ys 1 * ys 2 * ys 3 * ys 4 * ((ys 1 + ys 2 + ys 3 + ys 4) / 4) -
      ys 0 * ys 1 * ys 2 * ys 3 * ((ys 0 + ys 1 + ys 2 + ys 3) / 4) =
    (1 / 4 : ℝ) * ((ys 4 - ys 0) * (ys 1 * ys 2 * ys 3 * (ys 0 + ys 1 + ys 2 + ys 3 + ys 4)))
  ring

/-- Reversal symmetry of `quinticPolarizedGrad`. -/
theorem quinticPolarizedGrad_rev (ys : Fin 5 → ℝ) :
    quinticPolarizedGrad (ys ∘ Fin.rev) = quinticPolarizedGrad ys := by
  rw [quinticPolarizedGrad_def, quinticPolarizedGrad_def]
  change ys 3 * ys 2 * ys 1 * (ys 4 + ys 3 + ys 2 + ys 1 + ys 0) =
    ys 1 * ys 2 * ys 3 * (ys 0 + ys 1 + ys 2 + ys 3 + ys 4)
  ring

/-- Explicit symmetric 4-point scalar polarized discrete gradient
$3 y_1^2 y_2^2 (y_0 + y_3)$ for `sexticPolarization`. -/
def sexticPolarizedGrad (ys : Fin 4 → ℝ) : ℝ :=
  3 * (ys 1) ^ 2 * (ys 2) ^ 2 * (ys 0 + ys 3)

/-- Definitional formula for `sexticPolarizedGrad`. -/
theorem sexticPolarizedGrad_def (ys : Fin 4 → ℝ) :
    sexticPolarizedGrad ys = 3 * (ys 1) ^ 2 * (ys 2) ^ 2 * (ys 0 + ys 3) := by rfl

@[simp] theorem sexticPolarizedGrad_self (x : ℝ) :
    sexticPolarizedGrad (fun _ ↦ x) = 6 * x ^ 5 := by
  rw [sexticPolarizedGrad_def]; ring

/-- `sexticPolarizedGrad` is a 3-step scalar polarized discrete gradient for $U'(x) = 6 x^5$ and
`sexticPolarization`. -/
theorem isScalarPolarizedDiscreteGradient_sexticPolarizedGrad :
    IsScalarPolarizedDiscreteGradient 3 (fun x ↦ 6 * x ^ 5)
      sexticPolarization sexticPolarizedGrad := by
  rw [isScalarPolarizedDiscreteGradient_iff]
  refine ⟨fun ys ↦ ?_, sexticPolarizedGrad_self⟩
  rw [sexticPolarization_def, sexticPolarization_def, sexticPolarizedGrad_def, Nat.cast_ofNat]
  change (ys 1) ^ 2 * (ys 2) ^ 2 * (ys 3) ^ 2 - (ys 0) ^ 2 * (ys 1) ^ 2 * (ys 2) ^ 2 =
    (1 / 3 : ℝ) * ((ys 3 - ys 0) * (3 * (ys 1) ^ 2 * (ys 2) ^ 2 * (ys 0 + ys 3)))
  ring

/-- Reversal symmetry of `sexticPolarizedGrad`. -/
theorem sexticPolarizedGrad_rev (ys : Fin 4 → ℝ) :
    sexticPolarizedGrad (ys ∘ Fin.rev) = sexticPolarizedGrad ys := by
  rw [sexticPolarizedGrad_def, sexticPolarizedGrad_def]
  change 3 * (ys 2) ^ 2 * (ys 1) ^ 2 * (ys 3 + ys 0) =
    3 * (ys 1) ^ 2 * (ys 2) ^ 2 * (ys 0 + ys 3)
  ring

/-- Explicit symmetric 4-point scalar polarized discrete gradient
$y_1 y_2 (y_0 + y_1 + y_2 + y_3)$ for `quarticThreeStepPolarization`. -/
def quarticThreeStepPolarizedGrad (ys : Fin 4 → ℝ) : ℝ :=
  ys 1 * ys 2 * (ys 0 + ys 1 + ys 2 + ys 3)

/-- Definitional formula for `quarticThreeStepPolarizedGrad`. -/
theorem quarticThreeStepPolarizedGrad_def (ys : Fin 4 → ℝ) :
    quarticThreeStepPolarizedGrad ys = ys 1 * ys 2 * (ys 0 + ys 1 + ys 2 + ys 3) := by rfl

@[simp] theorem quarticThreeStepPolarizedGrad_self (x : ℝ) :
    quarticThreeStepPolarizedGrad (fun _ ↦ x) = 4 * x ^ 3 := by
  rw [quarticThreeStepPolarizedGrad_def]; ring

/-- `quarticThreeStepPolarizedGrad` is a 3-step scalar polarized discrete gradient for
$U'(x) = 4 x^3$ and `quarticThreeStepPolarization`. -/
theorem isScalarPolarizedDiscreteGradient_quarticThreeStepPolarizedGrad :
    IsScalarPolarizedDiscreteGradient 3 (fun x ↦ 4 * x ^ 3)
      quarticThreeStepPolarization quarticThreeStepPolarizedGrad := by
  rw [isScalarPolarizedDiscreteGradient_iff]
  refine ⟨fun ys ↦ ?_, quarticThreeStepPolarizedGrad_self⟩
  rw [quarticThreeStepPolarization_def, quarticThreeStepPolarization_def,
    quarticThreeStepPolarizedGrad_def, Nat.cast_ofNat]
  change ys 1 * ys 2 * ys 3 * ((ys 1 + ys 2 + ys 3) / 3) -
      ys 0 * ys 1 * ys 2 * ((ys 0 + ys 1 + ys 2) / 3) =
    (1 / 3 : ℝ) * ((ys 3 - ys 0) * (ys 1 * ys 2 * (ys 0 + ys 1 + ys 2 + ys 3)))
  ring

/-- Reversal symmetry of `quarticThreeStepPolarizedGrad`. -/
theorem quarticThreeStepPolarizedGrad_rev (ys : Fin 4 → ℝ) :
    quarticThreeStepPolarizedGrad (ys ∘ Fin.rev) = quarticThreeStepPolarizedGrad ys := by
  rw [quarticThreeStepPolarizedGrad_def, quarticThreeStepPolarizedGrad_def]
  change ys 2 * ys 1 * (ys 3 + ys 2 + ys 1 + ys 0) =
    ys 1 * ys 2 * (ys 0 + ys 1 + ys 2 + ys 3)
  ring

end MonomialPolarizationsAndGradients

end Papers.arxiv_2104_12118
