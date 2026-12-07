module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chouchoulis, Jochen Schütz,
   "Jacobian-free implicit MDRK methods for stiff systems of ODEs", arXiv:2302.02882 (v1),
   https://arxiv.org/abs/2302.02882v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousJet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Autonomous Stiff ODE Jets, Faà di Bruno Expansions, and Stiff Scaling

This module formalizes the time-derivative calculus for autonomous stiff ordinary differential
equations from Section 1 and Section 2 (lines 26–42) of Chouchoulis and Schütz
(`arXiv:2302.02882v1`):

1. **Autonomous ODE solutions and stiff flux** (`IsAutonomousODESolution`, `stiffFlux`):
   solutions $y'(t) = \Phi(y(t))$ on real normed spaces, stiff decomposition
   $\Phi(y) = f(y) + \varepsilon^{-1} g(y)$, coordinate evaluation
   $\Phi_i(y) = f_i(y) + g_i(y) / \varepsilon$ on `Fin M → ℝ`, and $C^m$ smoothness preservation.
2. **Higher-order Jacobian tensors and bullet contraction** (`jacobianTensor`, `tensorBullet`):
   iterated Fréchet derivative tensors $\Phi^{(k)}(y)$, multilinear bullet contraction
   $\Phi^{(k)}(y) \bullet [v_1 | \dots | v_k]$, bilinear symmetry, and coordinate partial-derivative
   expansions at orders $2$ and $3$ on `Fin M → ℝ`.
3. **Faà di Bruno time-derivative identities up to fourth order**:
   normed-space identities for `ODE.autonomousJet Φ k` ($k = 2, 3, 4$) and trajectory derivatives
   $y^{(2)}, y^{(3)}, y^{(4)}$ with the exact factor $3$ on $\Phi''(y)[y^{(1)}, y^{(2)}]$.
4. **General-order equivalence of recursive and Faà di Bruno formulas**:
   equivalence for all orders $k$ between $J_{k+1}(\Phi)(y(t)) = D(J_k(\Phi))(y(t))(y'(t))$ and
   `((ftaylorSeries ℝ Φ (y t)).taylorComp (ftaylorSeries ℝ y t) k) (fun _ ↦ 1)` (and the partition
   sum over `OrderedFinpartition k`).
5. **Rescaled stiff jets and sharp $\mathcal{O}(\varepsilon^{-k})$ scaling** (`rescaledStiffJet`):
   joint $C^r$ smoothness of $(\varepsilon, y) \mapsto G_k(\varepsilon, y)$, rescaling identity
   $\varepsilon^k J_k(\Phi_\varepsilon)(y) = G_k(\varepsilon, y)$, limit $J_k(g)(y)$ as
   $\varepsilon \to 0$, $\mathcal{O}(\varepsilon^{-k})$ trajectory and jet bounds, and
   `¬ o(ε^{-k})` sharpness when $J_k(g)(y) \neq 0$, witnessed on a nonlinear 2D stiff system.

## Main declarations

* `IsAutonomousODESolution`, `stiffFlux`, `stiffFlux_coord_apply`, `contDiff_stiffFlux`.
* `jacobianTensor`, `tensorBullet`, `tensorBullet_jacobianTensor_two_coord`,
  `tensorBullet_jacobianTensor_three_coord`.
* `autonomousJet_two_eq_faaDiBruno`, `autonomousJet_three_eq_faaDiBruno`,
  `autonomousJet_four_eq_faaDiBruno`, `iteratedDeriv_two_eq_faaDiBruno`,
  `iteratedDeriv_three_eq_faaDiBruno`, `iteratedDeriv_four_eq_faaDiBruno`.
* `iteratedDeriv_comp_flux_eq_autonomousJet`, `iteratedDeriv_comp_flux_eq_recursive`,
  `autonomousJet_succ_eq_taylorComp`, `autonomousJet_succ_eq_sum_orderedFinpartition`.
* `rescaledStiffJet`, `smul_pow_autonomousJet_stiffFlux`, `contDiff_rescaledStiffJet_uncurry`,
  `tendsto_pow_smul_autonomousJet_stiffFlux`, `autonomousJet_stiffFlux_isBigO_inv_pow`,
  `iteratedDeriv_stiffFlux_isBigO_inv_pow`, `autonomousJet_stiffFlux_not_isLittleO_inv_pow`,
  `autonomousJet_stiffWitness2D_isBigO_and_not_isLittleO`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_intro.tex` (, ,
  lines 2–14): `IsAutonomousODESolution`, `stiffFlux`, `stiffFlux_coord_apply`,
  `contDiff_stiffFlux`.
* `arXiv:2302.02882v1`, `sec_intro.tex` (lines 24–27) and `sec_mdrk.tex` (lines 27–30):
  `jacobianTensor`, `tensorBullet`, `tensorBullet_jacobianTensor_two_coord`,
  `tensorBullet_jacobianTensor_three_coord`.
* `arXiv:2302.02882v1`, `sec_intro.tex` (,
  , lines 16–22): `autonomousJet_two_eq_faaDiBruno`,
  `autonomousJet_three_eq_faaDiBruno`, `autonomousJet_four_eq_faaDiBruno`,
  `iteratedDeriv_two_eq_faaDiBruno`, `iteratedDeriv_three_eq_faaDiBruno`,
  `iteratedDeriv_four_eq_faaDiBruno`.
* `arXiv:2302.02882v1`, `sec_mdrk.tex` (,
  , lines 35–42):
  `iteratedDeriv_comp_flux_eq_autonomousJet`, `iteratedDeriv_comp_flux_eq_recursive`,
  `autonomousJet_succ_eq_taylorComp`, `autonomousJet_succ_eq_sum_orderedFinpartition`.
* `arXiv:2302.02882v1`, `sec_intro.tex` (line 30): `rescaledStiffJet`,
  `smul_pow_autonomousJet_stiffFlux`, `tendsto_pow_smul_autonomousJet_stiffFlux`,
  `autonomousJet_stiffFlux_isBigO_inv_pow`, `iteratedDeriv_stiffFlux_isBigO_inv_pow`,
  `autonomousJet_stiffFlux_not_isLittleO_inv_pow`,
  `autonomousJet_stiffWitness2D_isBigO_and_not_isLittleO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset MultiIndex Set
open scoped ContDiff Topology

/-! ### 1. Autonomous ODE Solutions and Stiff Flux -/

section AutonomousStiffODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `y : ℝ → E` solves `y'(t) = Φ(y(t))` at every `t ∈ s`. -/
def IsAutonomousODESolution (Φ : E → E) (y : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (Φ (y t)) t

theorem isAutonomousODESolution_def (Φ : E → E) (y : ℝ → E) (s : Set ℝ) :
    IsAutonomousODESolution Φ y s = ∀ t ∈ s, HasDerivAt y (Φ (y t)) t := rfl

@[simp, grind =]
theorem isAutonomousODESolution_iff {Φ : E → E} {y : ℝ → E} {s : Set ℝ} :
    IsAutonomousODESolution Φ y s ↔ ∀ t ∈ s, HasDerivAt y (Φ (y t)) t := Iff.rfl

/-- Pointwise derivative witness along an autonomous ODE solution. -/
theorem IsAutonomousODESolution.hasDerivAt {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hy : IsAutonomousODESolution Φ y s) {t : ℝ} (ht : t ∈ s) : HasDerivAt y (Φ (y t)) t :=
  hy t ht

/-- Pointwise identity `deriv y t = Φ (y t)` along an autonomous ODE solution. -/
theorem IsAutonomousODESolution.deriv_eq {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hy : IsAutonomousODESolution Φ y s) {t : ℝ} (ht : t ∈ s) : deriv y t = Φ (y t) :=
  (hy t ht).deriv

/-- Restriction of an autonomous ODE solution to a subset of the time domain. -/
theorem IsAutonomousODESolution.mono {Φ : E → E} {y : ℝ → E} {s₁ s₂ : Set ℝ}
    (hy : IsAutonomousODESolution Φ y s₂) (hsub : s₁ ⊆ s₂) : IsAutonomousODESolution Φ y s₁ :=
  fun t ht ↦ hy t (hsub ht)

/-- Regularity bootstrap: a solution of `y' = Φ(y)` on open `s` for `C^k` flux `Φ` is `C^{k+1}`. -/
theorem IsAutonomousODESolution.contDiffOn {Φ : E → E} {y : ℝ → E} {s : Set ℝ} {k : ℕ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ (k : ℕ∞ω) Φ) :
    ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) y s :=
  ODE.contDiffOn_of_hasDerivAt_autonomous hs hy hΦ

/-- Along an autonomous ODE solution on open `s`, `iteratedDeriv k y t` equals
`ODE.autonomousJet Φ k (y t)`. -/
theorem IsAutonomousODESolution.iteratedDeriv_eq_autonomousJet {Φ : E → E} {y : ℝ → E}
    {s : Set ℝ} {m : ℕ∞ω} {k : ℕ} (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s)
    (hΦ : ContDiff ℝ m Φ) (hm : ((k - 1 : ℕ) : ℕ∞ω) ≤ m) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv k y t = ODE.autonomousJet Φ k (y t) :=
  ODE.iteratedDeriv_eq_autonomousJet_on hs hy hΦ hm ht

/-- Additive stiff flux `Φ(y) = f(y) + ε⁻¹ • g(y)` with non-stiff part `f` and stiff part `g`. -/
noncomputable def stiffFlux (f g : E → E) (ε : ℝ) (y : E) : E := f y + ε⁻¹ • g y

theorem stiffFlux_def (f g : E → E) (ε : ℝ) : stiffFlux f g ε = fun y ↦ f y + ε⁻¹ • g y := rfl

@[simp, grind =]
theorem stiffFlux_apply (f g : E → E) (ε : ℝ) (y : E) :
    stiffFlux f g ε y = f y + ε⁻¹ • g y := rfl

/-- Coordinatewise evaluation `(stiffFlux f g ε y) i = f y i + g y i / ε` on `Fin M → ℝ`. -/
theorem stiffFlux_coord_apply {M : ℕ} (f g : (Fin M → ℝ) → (Fin M → ℝ))
    (ε : ℝ) (y : Fin M → ℝ) (i : Fin M) :
    stiffFlux f g ε y i = f y i + g y i / ε := by simp [div_eq_inv_mul]

/-- Rescaling identity `ε • stiffFlux f g ε y = ε • f y + g y` for `ε ≠ 0`. -/
theorem smul_stiffFlux_apply (f g : E → E) {ε : ℝ} (hε : ε ≠ 0) (y : E) :
    ε • stiffFlux f g ε y = ε • f y + g y := by
  rw [stiffFlux_apply, smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul]

/-- Smoothness preservation: if `f` and `g` are `C^m`, then `stiffFlux f g ε` is `C^m`. -/
theorem contDiff_stiffFlux {f g : E → E} {m : ℕ∞ω}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (ε : ℝ) : ContDiff ℝ m (stiffFlux f g ε) :=
  hf.add (contDiff_const.smul hg)

/-- Pointwise `C^m` smoothness preservation for `stiffFlux`. -/
theorem contDiffAt_stiffFlux {f g : E → E} {m : ℕ∞ω} {y : E}
    (hf : ContDiffAt ℝ m f y) (hg : ContDiffAt ℝ m g y) (ε : ℝ) :
    ContDiffAt ℝ m (stiffFlux f g ε) y :=
  hf.add (contDiffAt_const.smul hg)

/-- Pointwise differentiability preservation for `stiffFlux`. -/
theorem differentiableAt_stiffFlux {f g : E → E} {y : E}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (ε : ℝ) :
    DifferentiableAt ℝ (stiffFlux f g ε) y :=
  hf.add (hg.const_smul ε⁻¹)

end AutonomousStiffODE

/-! ### 2. Higher-Order Jacobian Tensors and Multilinear Bullet Action -/

section TensorBullet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `k`-th order Jacobian Fréchet tensor `Φ^{(k)}(y) = ∂^k Φ / ∂y^k (y)`. -/
noncomputable def jacobianTensor (k : ℕ) (Φ : E → E) (y : E) : E [×k]→L[ℝ] E :=
  iteratedFDeriv ℝ k Φ y

theorem jacobianTensor_def (k : ℕ) (Φ : E → E) (y : E) :
    jacobianTensor k Φ y = iteratedFDeriv ℝ k Φ y := rfl

/-- Multilinear tensor bullet contraction `T • [v₁ | ⋯ | v_k] := T v`. -/
noncomputable def tensorBullet {k : ℕ} (T : E [×k]→L[ℝ] E) (v : Fin k → E) : E := T v

theorem tensorBullet_def {k : ℕ} (T : E [×k]→L[ℝ] E) : tensorBullet T = fun v ↦ T v := rfl

@[simp, grind =]
theorem tensorBullet_apply {k : ℕ} (T : E [×k]→L[ℝ] E) (v : Fin k → E) : tensorBullet T v = T v :=
  rfl

@[simp]
theorem jacobianTensor_zero_apply (Φ : E → E) (y : E) (v : Fin 0 → E) :
    jacobianTensor 0 Φ y v = Φ y := by simp [jacobianTensor_def]

@[simp]
theorem jacobianTensor_one_apply (Φ : E → E) (y : E) (v : Fin 1 → E) :
    jacobianTensor 1 Φ y v = fderiv ℝ Φ y (v 0) := by simp [jacobianTensor_def]

/-- Evaluation of the second-order Jacobian bullet contraction via nested Fréchet derivatives. -/
theorem tensorBullet_jacobianTensor_two_apply (Φ : E → E) (y u v : E) :
    tensorBullet (jacobianTensor 2 Φ y) ![u, v] = fderiv ℝ (fderiv ℝ Φ) y u v := by
  rw [tensorBullet_apply, jacobianTensor_def, iteratedFDeriv_two_apply]; rfl

/-- Evaluation of the third-order Jacobian bullet contraction via nested Fréchet derivatives. -/
theorem tensorBullet_jacobianTensor_three_apply (Φ : E → E) (y u v w : E) :
    tensorBullet (jacobianTensor 3 Φ y) ![u, v, w] =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) y u v w := by
  rw [tensorBullet_apply, jacobianTensor_def, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_two_apply]; rfl

/-- Symmetry `Φ''(y) • [u | v] = Φ''(y) • [v | u]` when `Φ` is `C^2` at `y`. -/
theorem tensorBullet_jacobianTensor_two_symm {Φ : E → E} {y : E}
    (hΦ : ContDiffAt ℝ 2 Φ y) (u v : E) :
    tensorBullet (jacobianTensor 2 Φ y) ![u, v] = tensorBullet (jacobianTensor 2 Φ y) ![v, u] := by
  rw [tensorBullet_apply, tensorBullet_apply, jacobianTensor_def]
  exact (hΦ.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons

private lemma pi_eq_sum_single {M : ℕ} (u : Fin M → ℝ) :
    u = ∑ j : Fin M, u j • Pi.single j (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate partial-derivative expansion
`(Φ''(y) • [u | v])_i = ∑_{j, k} (∂_j ∂_k Φ_i)(y) u_j v_k` on `Fin M → ℝ`. -/
theorem tensorBullet_jacobianTensor_two_coord {M : ℕ} {Φ : (Fin M → ℝ) → (Fin M → ℝ)}
    {y : Fin M → ℝ} (hΦ : ContDiffAt ℝ 2 Φ y) (u v : Fin M → ℝ) (i : Fin M) :
    tensorBullet (jacobianTensor 2 Φ y) ![u, v] i =
      ∑ j : Fin M, ∑ k : Fin M,
        coordDeriv ℝ j (coordDeriv ℝ k (fun z ↦ Φ z i)) y * u j * v k := by
  let p : (Fin M → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp := p.iteratedFDeriv_comp_left hΦ (i := 2) le_rfl
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ Φ z i)) y :=
    ((p.contDiff.contDiffAt.comp y hΦ).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have heval : ∀ j k : Fin M,
      fderiv ℝ (fderiv ℝ (fun z ↦ Φ z i)) y (Pi.single j 1) (Pi.single k 1) =
        coordDeriv ℝ j (coordDeriv ℝ k (fun z ↦ Φ z i)) y := fun j k ↦ by
    have hclm := (hdiff1.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k (1 : ℝ)) y)).fderiv
    rw [coordDeriv_apply, coordDeriv_def, hclm]; simp
  rw [show tensorBullet (jacobianTensor 2 Φ y) ![u, v] i =
      (p.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 Φ y)) ![u, v] from rfl, ← hcomp,
    show iteratedFDeriv ℝ 2 (p ∘ Φ) y ![u, v] =
      fderiv ℝ (fderiv ℝ (fun z ↦ Φ z i)) y u v from iteratedFDeriv_two_apply _ y ![u, v]]
  conv_lhs => rw [pi_eq_sum_single u]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [pi_eq_sum_single v]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, heval]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate partial-derivative expansion
`(Φ'''(y) • [u | v | w])_i = ∑_{j, k, l} (∂_j ∂_k ∂_l Φ_i)(y) u_j v_k w_l` on `Fin M → ℝ`. -/
theorem tensorBullet_jacobianTensor_three_coord {M : ℕ} {Φ : (Fin M → ℝ) → (Fin M → ℝ)}
    {y : Fin M → ℝ} (hΦ : ContDiffAt ℝ 3 Φ y) (u v w : Fin M → ℝ) (i : Fin M) :
    tensorBullet (jacobianTensor 3 Φ y) ![u, v, w] i =
      ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        coordDeriv ℝ j (coordDeriv ℝ k (coordDeriv ℝ l (fun z ↦ Φ z i))) y *
          u j * v k * w l := by
  let p : (Fin M → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  let φ : (Fin M → ℝ) → ℝ := fun z ↦ Φ z i
  have hcomp := p.iteratedFDeriv_comp_left hΦ (i := 3) le_rfl
  have hφ' : ContDiffAt ℝ 2 (fderiv ℝ φ) y :=
    (p.contDiff.contDiffAt.comp y hΦ).fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
  have hφ'' : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) y :=
    (hφ'.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hev_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fderiv ℝ φ) z := by
    filter_upwards [(hφ'.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with z hz
    exact hz.differentiableAt one_ne_zero
  have heval : ∀ j k l : Fin M,
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
        coordDeriv ℝ j (coordDeriv ℝ k (coordDeriv ℝ l φ)) y := fun j k l ↦ by
    have heq : (fun z ↦ coordDeriv ℝ k (coordDeriv ℝ l φ) z) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ (fderiv ℝ φ) z (Pi.single k 1) (Pi.single l 1) := by
      filter_upwards [hev_diff] with z hz
      rw [coordDeriv_apply, coordDeriv_def,
        (hz.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single l (1 : ℝ)) z)).fderiv]; simp
    rw [coordDeriv_apply, heq.fderiv_eq,
      (((hφ''.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k (1 : ℝ)) y)).clm_apply
        (hasFDerivAt_const (Pi.single l (1 : ℝ)) y)).fderiv)]; simp
  rw [show tensorBullet (jacobianTensor 3 Φ y) ![u, v, w] i =
      (p.compContinuousMultilinearMap (iteratedFDeriv ℝ 3 Φ y)) ![u, v, w] from rfl, ← hcomp,
    iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y u v w = _
  conv_lhs => rw [pi_eq_sum_single u]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [pi_eq_sum_single v]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [pi_eq_sum_single w]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, heval]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end TensorBullet

/-! ### 3. Faà di Bruno Time-Derivative Formulas up to Fourth Order -/

section FaaDiBrunoLowOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Faà di Bruno jet identity: `J₂(Φ)(y) = Φ'(y) J₁(Φ)(y)`. -/
theorem autonomousJet_two_eq_faaDiBruno (Φ : E → E) (y : E) :
    ODE.autonomousJet Φ 2 y = fderiv ℝ Φ y (ODE.autonomousJet Φ 1 y) := by
  rw [ODE.autonomousJet_two, ODE.autonomousJet_one]

/-- Third-order Faà di Bruno jet identity for a `C^2` flux `Φ`:
`J₃(Φ)(y) = Φ''(y) • [J₁(Φ)(y) | J₁(Φ)(y)] + Φ'(y) J₂(Φ)(y)`. -/
theorem autonomousJet_three_eq_faaDiBruno {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ) (y : E) :
    ODE.autonomousJet Φ 3 y =
      tensorBullet (jacobianTensor 2 Φ y) ![ODE.autonomousJet Φ 1 y, ODE.autonomousJet Φ 1 y] +
        fderiv ℝ Φ y (ODE.autonomousJet Φ 2 y) := by
  have hdΦ : DifferentiableAt ℝ Φ y := hΦ.differentiable two_ne_zero y
  have hdΦ' : DifferentiableAt ℝ (fderiv ℝ Φ) y :=
    (hΦ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero y
  conv_lhs => rw [ODE.autonomousJet_succ, funext (ODE.autonomousJet_two Φ)]
  rw [fderiv_clm_apply hdΦ' hdΦ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ODE.autonomousJet_one, ODE.autonomousJet_two, tensorBullet_jacobianTensor_two_apply, add_comm]

/-- Fourth-order Faà di Bruno jet identity for a `C^3` flux `Φ`:
`J₄(Φ)(y) = Φ'''(y) • [J₁ | J₁ | J₁] + 3 • Φ''(y) • [J₁ | J₂] + Φ'(y) J₃`. -/
theorem autonomousJet_four_eq_faaDiBruno {Φ : E → E} (hΦ : ContDiff ℝ 3 Φ) (y : E) :
    ODE.autonomousJet Φ 4 y =
      tensorBullet (jacobianTensor 3 Φ y)
          ![ODE.autonomousJet Φ 1 y, ODE.autonomousJet Φ 1 y, ODE.autonomousJet Φ 1 y] +
        (3 : ℝ) • tensorBullet (jacobianTensor 2 Φ y)
          ![ODE.autonomousJet Φ 1 y, ODE.autonomousJet Φ 2 y] +
        fderiv ℝ Φ y (ODE.autonomousJet Φ 3 y) := by
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.of_le (by norm_num)
  have hdΦ : DifferentiableAt ℝ Φ y := hΦ.differentiable (by decide) y
  have hΦ' : ContDiff ℝ 2 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
  have hdΦ' : DifferentiableAt ℝ (fderiv ℝ Φ) y := hΦ'.differentiable two_ne_zero y
  have hdΦ'' : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Φ)) y :=
    (hΦ'.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero y
  have hdj2 : DifferentiableAt ℝ (ODE.autonomousJet Φ 2) y := ODE.differentiable_autonomousJet hΦ2 y
  have hj3 : ODE.autonomousJet Φ 3 =
      fun z ↦ (fderiv ℝ (fderiv ℝ Φ) z (Φ z)) (Φ z) + fderiv ℝ Φ z (ODE.autonomousJet Φ 2 z) := by
    ext z; rw [autonomousJet_three_eq_faaDiBruno hΦ2 z, ODE.autonomousJet_one,
      tensorBullet_jacobianTensor_two_apply]
  have hc1_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fderiv ℝ Φ) z (Φ z)) y :=
    hdΦ''.clm_apply hdΦ
  have hsymm : fderiv ℝ (fderiv ℝ Φ) y (ODE.autonomousJet Φ 2 y) (Φ y) =
      fderiv ℝ (fderiv ℝ Φ) y (Φ y) (ODE.autonomousJet Φ 2 y) :=
    hΦ2.contDiffAt.isSymmSndFDerivAt (by simp) (ODE.autonomousJet Φ 2 y) (Φ y)
  conv_lhs => rw [ODE.autonomousJet_succ, hj3]
  rw [fderiv_fun_add (hc1_diff.clm_apply hdΦ) (hdΦ'.clm_apply hdj2), add_apply,
    fderiv_clm_apply hc1_diff hdΦ, fderiv_clm_apply hdΦ'' hdΦ, fderiv_clm_apply hdΦ' hdj2]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ODE.autonomousJet_one, tensorBullet_jacobianTensor_two_apply,
    tensorBullet_jacobianTensor_three_apply]
  rw [show fderiv ℝ Φ y (Φ y) = ODE.autonomousJet Φ 2 y from (ODE.autonomousJet_two Φ y).symm,
    show fderiv ℝ (ODE.autonomousJet Φ 2) y (Φ y) = ODE.autonomousJet Φ 3 y from rfl, hsymm,
    show (3 : ℝ) • fderiv ℝ (fderiv ℝ Φ) y (Φ y) (ODE.autonomousJet Φ 2 y) =
      fderiv ℝ (fderiv ℝ Φ) y (Φ y) (ODE.autonomousJet Φ 2 y) +
        fderiv ℝ (fderiv ℝ Φ) y (Φ y) (ODE.autonomousJet Φ 2 y) +
        fderiv ℝ (fderiv ℝ Φ) y (Φ y) (ODE.autonomousJet Φ 2 y) by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
  abel

/-- Trajectory form of the second-order Faà di Bruno formula `y^{(2)}(t) = Φ'(y(t)) y^{(1)}(t)`. -/
theorem iteratedDeriv_two_eq_faaDiBruno {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) {t : ℝ} (ht : t ∈ s)
    (hΦ : DifferentiableAt ℝ Φ (y t)) :
    iteratedDeriv 2 y t = fderiv ℝ Φ (y t) (iteratedDeriv 1 y t) := by
  have heq : deriv y =ᶠ[𝓝 t] (Φ ∘ y) := by
    filter_upwards [hs.mem_nhds ht] with u hu using hy.deriv_eq hu
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq,
    (hΦ.hasFDerivAt.comp_hasDerivAt t (hy t ht)).deriv, ← hy.deriv_eq ht]

/-- Jet-argument trajectory form of the second-order Faà di Bruno formula. -/
theorem iteratedDeriv_two_eq_faaDiBruno_jet {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) {t : ℝ} (ht : t ∈ s)
    (hΦ : DifferentiableAt ℝ Φ (y t)) :
    iteratedDeriv 2 y t = fderiv ℝ Φ (y t) (ODE.autonomousJet Φ 1 (y t)) := by
  rw [iteratedDeriv_two_eq_faaDiBruno hs hy ht hΦ, iteratedDeriv_one, hy.deriv_eq ht,
    ODE.autonomousJet_one]

/-- Trajectory form of the third-order Faà di Bruno formula
`y^{(3)}(t) = Φ''(y(t)) • [y^{(1)}(t) | y^{(1)}(t)] + Φ'(y(t)) y^{(2)}(t)`. -/
theorem iteratedDeriv_three_eq_faaDiBruno {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ 2 Φ)
    {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv 3 y t =
      tensorBullet (jacobianTensor 2 Φ (y t)) ![iteratedDeriv 1 y t, iteratedDeriv 1 y t] +
        fderiv ℝ Φ (y t) (iteratedDeriv 2 y t) := by
  rw [hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    autonomousJet_three_eq_faaDiBruno hΦ]

/-- Jet-argument trajectory form of the third-order Faà di Bruno formula. -/
theorem iteratedDeriv_three_eq_faaDiBruno_jet {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ 2 Φ)
    {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv 3 y t =
      tensorBullet (jacobianTensor 2 Φ (y t))
          ![ODE.autonomousJet Φ 1 (y t), ODE.autonomousJet Φ 1 (y t)] +
        fderiv ℝ Φ (y t) (ODE.autonomousJet Φ 2 (y t)) := by
  rw [hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    autonomousJet_three_eq_faaDiBruno hΦ]

/-- Trajectory form of the fourth-order Faà di Bruno formula
`y^{(4)}(t) = Φ'''(y(t)) • [y^{(1)} | y^{(1)} | y^{(1)}] + 3 • Φ''(y(t)) • [y^{(1)} | y^{(2)}]
+ Φ'(y(t)) y^{(3)}`. -/
theorem iteratedDeriv_four_eq_faaDiBruno {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ 3 Φ)
    {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv 4 y t =
      tensorBullet (jacobianTensor 3 Φ (y t))
          ![iteratedDeriv 1 y t, iteratedDeriv 1 y t, iteratedDeriv 1 y t] +
        (3 : ℝ) • tensorBullet (jacobianTensor 2 Φ (y t))
          ![iteratedDeriv 1 y t, iteratedDeriv 2 y t] +
        fderiv ℝ Φ (y t) (iteratedDeriv 3 y t) := by
  rw [hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    autonomousJet_four_eq_faaDiBruno hΦ]

/-- Jet-argument trajectory form of the fourth-order Faà di Bruno formula. -/
theorem iteratedDeriv_four_eq_faaDiBruno_jet {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ 3 Φ)
    {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv 4 y t =
      tensorBullet (jacobianTensor 3 Φ (y t))
          ![ODE.autonomousJet Φ 1 (y t), ODE.autonomousJet Φ 1 (y t),
            ODE.autonomousJet Φ 1 (y t)] +
        (3 : ℝ) • tensorBullet (jacobianTensor 2 Φ (y t))
          ![ODE.autonomousJet Φ 1 (y t), ODE.autonomousJet Φ 2 (y t)] +
        fderiv ℝ Φ (y t) (ODE.autonomousJet Φ 3 (y t)) := by
  rw [hy.iteratedDeriv_eq_autonomousJet hs hΦ (by norm_num) ht,
    autonomousJet_four_eq_faaDiBruno hΦ]

end FaaDiBrunoLowOrder

/-! ### 4. General-Order Equivalence of Faà di Bruno and Recursive Relation -/

section FaaDiBrunoEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along an autonomous ODE solution `y'(t) = Φ(y(t))` on open `s`, `iteratedDeriv k (Φ ∘ y) t`
equals `ODE.autonomousJet Φ (k + 1) (y t)`. -/
theorem iteratedDeriv_comp_flux_eq_autonomousJet {Φ : E → E} {y : ℝ → E} {s : Set ℝ} {k : ℕ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ (k : ℕ∞ω) Φ)
    {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv k (Φ ∘ y) t = ODE.autonomousJet Φ (k + 1) (y t) := by
  have heq : deriv y =ᶠ[𝓝 t] Φ ∘ y := by
    filter_upwards [hs.mem_nhds ht] with u hu using hy.deriv_eq hu
  have hiter : iteratedDeriv k (deriv y) t = iteratedDeriv k (Φ ∘ y) t := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      (heq.iteratedFDeriv ℝ k).eq_of_nhds]
  rw [← hiter, ← congrFun iteratedDeriv_succ' t]
  exact hy.iteratedDeriv_eq_autonomousJet hs hΦ (by simp) ht

/-- Recursive Jacobian relation along an autonomous ODE solution:
`ODE.autonomousJet Φ (k + 1) (y t) = fderiv ℝ (ODE.autonomousJet Φ k) (y t) (deriv y t)`. -/
theorem autonomousJet_succ_eq_recursive_on {Φ : E → E} {y : ℝ → E} {s : Set ℝ}
    (hy : IsAutonomousODESolution Φ y s) (k : ℕ) {t : ℝ} (ht : t ∈ s) :
    ODE.autonomousJet Φ (k + 1) (y t) = fderiv ℝ (ODE.autonomousJet Φ k) (y t) (deriv y t) := by
  rw [ODE.autonomousJet_succ, hy.deriv_eq ht]

/-- Recursive time-derivative formula `d^k(Φ ∘ y)/dt^k (t) = D(J_k(Φ))(y(t)) y'(t)`. -/
theorem iteratedDeriv_comp_flux_eq_recursive {Φ : E → E} {y : ℝ → E} {s : Set ℝ} {k : ℕ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ (k : ℕ∞ω) Φ)
    {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv k (Φ ∘ y) t = fderiv ℝ (ODE.autonomousJet Φ k) (y t) (deriv y t) := by
  rw [iteratedDeriv_comp_flux_eq_autonomousJet hs hy hΦ ht,
    autonomousJet_succ_eq_recursive_on hy k ht]

/-- **General-order equivalence of recursive jets and Faà di Bruno's formula**: for any `k : ℕ`,
open `s`, `t ∈ s`, solution `y` of `y' = Φ(y)` on `s`, and `C^k` flux `Φ`,
`ODE.autonomousJet Φ (k + 1) (y t)` equals
`((ftaylorSeries ℝ Φ (y t)).taylorComp (ftaylorSeries ℝ y t) k) (fun _ ↦ 1)`. -/
theorem autonomousJet_succ_eq_taylorComp {Φ : E → E} {y : ℝ → E} {s : Set ℝ} {k : ℕ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ (k : ℕ∞ω) Φ)
    {t : ℝ} (ht : t ∈ s) :
    ODE.autonomousJet Φ (k + 1) (y t) =
      ((ftaylorSeries ℝ Φ (y t)).taylorComp (ftaylorSeries ℝ y t) k) (fun _ ↦ (1 : ℝ)) := by
  have hyk : ContDiffAt ℝ (k : ℕ∞ω) y t :=
    ((hy.contDiffOn hs hΦ).contDiffAt (hs.mem_nhds ht)).of_le (by exact_mod_cast Nat.le_succ k)
  rw [← iteratedDeriv_comp_flux_eq_autonomousJet hs hy hΦ ht, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_comp hΦ.contDiffAt hyk le_rfl]

/-- **Explicit partition-sum form of the general-order Faà di Bruno equivalence**: for every `k`,
`ODE.autonomousJet Φ (k + 1) (y t)` equals the sum over `c : OrderedFinpartition k` of
exact-Jacobian contractions `Φ^{(c.length)}(y(t)) • [J_{i₁}(Φ)(y(t)) | ⋯ | J_{i_ℓ}(Φ)(y(t))]`. -/
theorem autonomousJet_succ_eq_sum_orderedFinpartition {Φ : E → E} {y : ℝ → E} {s : Set ℝ} {k : ℕ}
    (hs : IsOpen s) (hy : IsAutonomousODESolution Φ y s) (hΦ : ContDiff ℝ (k : ℕ∞ω) Φ)
    {t : ℝ} (ht : t ∈ s) :
    ODE.autonomousJet Φ (k + 1) (y t) =
      ∑ c : OrderedFinpartition k,
        tensorBullet (jacobianTensor c.length Φ (y t))
          (fun m ↦ ODE.autonomousJet Φ (c.partSize m) (y t)) := by
  rw [autonomousJet_succ_eq_taylorComp hs hy hΦ ht, FormalMultilinearSeries.taylorComp, sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, tensorBullet_apply,
    jacobianTensor_def]
  change iteratedFDeriv ℝ c.length Φ (y t) _ = iteratedFDeriv ℝ c.length Φ (y t) _
  congr 1; ext m
  have hpart : ((c.partSize m - 1 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) := by
    exact_mod_cast (Nat.sub_le _ 1).trans (c.partSize_le m)
  rw [← hy.iteratedDeriv_eq_autonomousJet hs hΦ hpart ht]; rfl

end FaaDiBrunoEquivalence

/-! ### 5. Rescaled Stiff Jets and Sharp `O(ε^{-k})` Scaling -/

section StiffScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaled stiff jet operator `G_k(ε, y)` defined by `G_0(ε, y) = y` and
`G_{k+1}(ε, y) = D_y(G_k(ε, ·))(y)(ε • f(y) + g(y))`. -/
noncomputable def rescaledStiffJet (f g : E → E) : ℕ → ℝ → E → E
  | 0 => fun _ y ↦ y
  | k + 1 => fun ε y ↦ fderiv ℝ (rescaledStiffJet f g k ε) y (ε • f y + g y)

@[simp, grind =]
theorem rescaledStiffJet_zero (f g : E → E) (ε : ℝ) (y : E) : rescaledStiffJet f g 0 ε y = y := rfl

/-- Recursive step defining `rescaledStiffJet f g (k + 1)`. -/
theorem rescaledStiffJet_succ (f g : E → E) (k : ℕ) (ε : ℝ) (y : E) :
    rescaledStiffJet f g (k + 1) ε y =
      fderiv ℝ (rescaledStiffJet f g k ε) y (ε • f y + g y) := rfl

@[simp, grind =]
theorem rescaledStiffJet_one (f g : E → E) (ε : ℝ) (y : E) :
    rescaledStiffJet f g 1 ε y = ε • f y + g y := by
  change fderiv ℝ (fun z : E ↦ z) y (ε • f y + g y) = ε • f y + g y; rw [fderiv_fun_id]; rfl

/-- Exact algebraic rescaling identity: for `ε ≠ 0`,
`ε ^ k • ODE.autonomousJet (stiffFlux f g ε) k y = rescaledStiffJet f g k ε y`. -/
theorem smul_pow_autonomousJet_stiffFlux (f g : E → E) (k : ℕ) {ε : ℝ} (hε : ε ≠ 0) (y : E) :
    ε ^ k • ODE.autonomousJet (stiffFlux f g ε) k y = rescaledStiffJet f g k ε y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hfun : ODE.autonomousJet (stiffFlux f g ε) k = (ε ^ k)⁻¹ • rescaledStiffJet f g k ε := by
      ext z; rw [Pi.smul_apply, ← ih z, inv_smul_smul₀ (pow_ne_zero k hε)]
    have hflux : stiffFlux f g ε y = ε⁻¹ • (ε • f y + g y) := by
      rw [← smul_stiffFlux_apply f g hε y, inv_smul_smul₀ hε]
    have hscal : ε ^ (k + 1) * (ε ^ k)⁻¹ * ε⁻¹ = 1 := by
      rw [pow_succ]; field_simp [hε, pow_ne_zero k hε]
    rw [ODE.autonomousJet_succ, hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
      hflux, map_smul, smul_smul, smul_smul, hscal, one_smul, rescaledStiffJet_succ]

/-- At `ε = 0`, `rescaledStiffJet f g k 0` reduces identically to `ODE.autonomousJet g k`. -/
@[simp]
theorem rescaledStiffJet_zero_eps (f g : E → E) (k : ℕ) (y : E) :
    rescaledStiffJet f g k 0 y = ODE.autonomousJet g k y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [rescaledStiffJet_succ, show rescaledStiffJet f g k 0 = ODE.autonomousJet g k from funext ih,
      zero_smul, zero_add, ODE.autonomousJet_succ]

private lemma le_of_add_one_le_add_one {r m : ℕ∞ω} (h : r + 1 ≤ m + 1) : r ≤ m := by
  cases r with
  | top => cases m with | top => exact le_rfl | coe _ => simp at h
  | coe r' => cases m with
    | top => exact le_top
    | coe m' =>
      have h' : r' + 1 ≤ m' + 1 := by exact_mod_cast h
      cases r' with
      | top => cases m' with | top => exact le_rfl | coe _ => simp at h'
      | coe r'' => cases m' with
        | top => exact WithTop.coe_le_coe.mpr le_top
        | coe m'' => exact_mod_cast Nat.le_of_add_le_add_right (by exact_mod_cast h')

/-- Joint `C^r` smoothness of `(ε, y) ↦ rescaledStiffJet f g k ε y` on `ℝ × E` whenever `f, g` are
`C^m` and `r + k ≤ m + 1`. -/
theorem contDiff_rescaledStiffJet_uncurry {f g : E → E} {m r : ℕ∞ω} {k : ℕ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hr : r + (k : ℕ∞ω) ≤ m + 1) :
    ContDiff ℝ r (fun p : ℝ × E ↦ rescaledStiffJet f g k p.1 p.2) := by
  induction k generalizing r with
  | zero => exact contDiff_snd
  | succ k ih =>
    cases k with
    | zero =>
      have hrm : r ≤ m := le_of_add_one_le_add_one (by simpa using hr)
      rw [show (fun p : ℝ × E ↦ rescaledStiffJet f g 1 p.1 p.2) =
        fun p : ℝ × E ↦ p.1 • f p.2 + g p.2 from funext fun p ↦ rescaledStiffJet_one f g p.1 p.2]
      exact (contDiff_fst.smul ((hf.of_le hrm).comp contDiff_snd)).add
        ((hg.of_le hrm).comp contDiff_snd)
    | succ n =>
      have hstep : (r + 1) + ((n + 1 : ℕ) : ℕ∞ω) ≤ m + 1 := by
        have hcast : ((n + 1 + 1 : ℕ) : ℕ∞ω) = ((n + 1 : ℕ) : ℕ∞ω) + 1 := by push_cast; rfl
        rw [hcast] at hr; simpa [add_assoc, add_left_comm, add_comm] using hr
      have hFn : ContDiff ℝ (r + 1) (fun p : ℝ × E ↦ rescaledStiffJet f g (n + 1) p.1 p.2) :=
        ih hstep
      have hdFn := hFn.differentiable (by simp)
      have hle : (1 : ℕ∞ω) ≤ ((n + 1 + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
      have hrm : r ≤ m := le_of_add_one_le_add_one (le_trans (add_le_add le_rfl hle) hr)
      have heq : (fun p : ℝ × E ↦ rescaledStiffJet f g (n + 1 + 1) p.1 p.2) =
          fun p : ℝ × E ↦ fderiv ℝ (fun q : ℝ × E ↦ rescaledStiffJet f g (n + 1) q.1 q.2) p
            (0, p.1 • f p.2 + g p.2) := by
        ext p; rw [rescaledStiffJet_succ]
        change fderiv ℝ ((fun q : ℝ × E ↦ rescaledStiffJet f g (n + 1) q.1 q.2) ∘
          fun z : E ↦ (p.1, z)) p.2 (p.1 • f p.2 + g p.2) = _
        rw [((hdFn (p.1, p.2)).hasFDerivAt.comp p.2
            ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv,
          ContinuousLinearMap.comp_apply]; rfl
      rw [heq]
      exact (hFn.fderiv_right le_rfl).clm_apply (contDiff_const.prodMk
        ((contDiff_fst.smul ((hf.of_le hrm).comp contDiff_snd)).add
          ((hg.of_le hrm).comp contDiff_snd)))

/-- Continuity of `ε ↦ rescaledStiffJet f g k ε y` whenever `f, g` are `C^m` with `k ≤ m + 1`. -/
theorem continuous_rescaledStiffJet_eps {f g : E → E} {m : ℕ∞ω} {k : ℕ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hk : (k : ℕ∞ω) ≤ m + 1) (y : E) :
    Continuous (fun ε : ℝ ↦ rescaledStiffJet f g k ε y) :=
  (contDiff_rescaledStiffJet_uncurry (r := 0) hf hg (by simpa using hk)).continuous.comp
    (continuous_id.prodMk continuous_const)

/-- **Exact stiff limit of rescaled autonomous jets**: as `ε → 0` (`ε ≠ 0`),
`ε ^ k • ODE.autonomousJet (stiffFlux f g ε) k y` converges to `ODE.autonomousJet g k y`. -/
theorem tendsto_pow_smul_autonomousJet_stiffFlux {f g : E → E} {m : ℕ∞ω} {k : ℕ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hk : (k : ℕ∞ω) ≤ m + 1) (y : E) :
    Tendsto (fun ε : ℝ ↦ ε ^ k • ODE.autonomousJet (stiffFlux f g ε) k y)
      (𝓝[≠] (0 : ℝ)) (𝓝 (ODE.autonomousJet g k y)) := by
  have hcont : Tendsto (fun ε : ℝ ↦ rescaledStiffJet f g k ε y) (𝓝[≠] (0 : ℝ))
      (𝓝 (ODE.autonomousJet g k y)) := by
    rw [← rescaledStiffJet_zero_eps f g k y]
    exact ((continuous_rescaledStiffJet_eps hf hg hk y).tendsto 0).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (smul_pow_autonomousJet_stiffFlux f g k hε y).symm

/-- **`O(ε^{-k})` scaling of stiff autonomous jets**: if `f, g` are `C^m` with `k ≤ m + 1`, then
`ODE.autonomousJet (stiffFlux f g ε) k y = O(ε^{-k})` as `ε → 0⁺`. -/
theorem autonomousJet_stiffFlux_isBigO_inv_pow {f g : E → E} {m : ℕ∞ω} {k : ℕ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hk : (k : ℕ∞ω) ≤ m + 1) (y : E) :
    (fun ε : ℝ ↦ ODE.autonomousJet (stiffFlux f g ε) k y) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (ε ^ k)⁻¹ := by
  have htend : Tendsto (fun ε : ℝ ↦ ε ^ k • ODE.autonomousJet (stiffFlux f g ε) k y)
      (𝓝[>] (0 : ℝ)) (𝓝 (ODE.autonomousJet g k y)) :=
    (tendsto_pow_smul_autonomousJet_stiffFlux hf hg hk y).mono_left
      (nhdsWithin_mono 0 fun _ (hε : 0 < _) ↦ hε.ne')
  obtain ⟨C, hC⟩ := isBigO_iff.mp (htend.isBigO_one ℝ)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with ε hεC (hε : 0 < ε)
  have hpow : 0 < ε ^ k := pow_pos hε k
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpow, norm_one, mul_one] at hεC
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpow)]
  calc ‖ODE.autonomousJet (stiffFlux f g ε) k y‖
      = (ε ^ k)⁻¹ * (ε ^ k * ‖ODE.autonomousJet (stiffFlux f g ε) k y‖) := by
          field_simp [hpow.ne']
    _ ≤ (ε ^ k)⁻¹ * C := mul_le_mul_of_nonneg_left hεC (inv_nonneg.mpr hpow.le)
    _ = C * (ε ^ k)⁻¹ := mul_comm _ _

/-- **Trajectory `O(ε^{-k})` scaling**: for a family of solutions `y ε` of `y' = stiffFlux f g ε y`
on open `s` passing through `y ε t = y₀` (`t ∈ s`), `iteratedDeriv k (y ε) t = O(ε^{-k})` as
`ε → 0⁺`. -/
theorem iteratedDeriv_stiffFlux_isBigO_inv_pow {f g : E → E} {y : ℝ → ℝ → E} {s : Set ℝ}
    {m : ℕ∞ω} {k : ℕ} {t : ℝ} {y₀ : E} (hs : IsOpen s) (ht : t ∈ s)
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hm : ((k - 1 : ℕ) : ℕ∞ω) ≤ m)
    (hy : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsAutonomousODESolution (stiffFlux f g ε) (y ε) s ∧ y ε t = y₀) :
    (fun ε : ℝ ↦ iteratedDeriv k (y ε) t) =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ (ε ^ k)⁻¹ := by
  have hk : (k : ℕ∞ω) ≤ m + 1 := by
    rcases k with _ | k
    · simp
    · simpa [Nat.cast_add, Nat.cast_one] using add_le_add_left hm 1
  refine (autonomousJet_stiffFlux_isBigO_inv_pow hf hg hk y₀).congr' ?_ EventuallyEq.rfl
  filter_upwards [hy] with ε ⟨hsol, hy0⟩
  rw [hsol.iteratedDeriv_eq_autonomousJet hs (contDiff_stiffFlux hf hg ε) hm ht, hy0]

/-- **Sharpness of `ε^{-k}` scaling**: when `ODE.autonomousJet g k y ≠ 0`, the `k`-th autonomous
jet of `stiffFlux f g ε` at `y` is *not* `o(ε^{-k})` as `ε → 0⁺`. -/
theorem autonomousJet_stiffFlux_not_isLittleO_inv_pow {f g : E → E} {m : ℕ∞ω} {k : ℕ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hk : (k : ℕ∞ω) ≤ m + 1) {y : E}
    (hg_ne : ODE.autonomousJet g k y ≠ 0) :
    ¬ ((fun ε : ℝ ↦ ODE.autonomousJet (stiffFlux f g ε) k y) =o[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (ε ^ k)⁻¹) := by
  intro ho
  have htend0 : Tendsto (fun ε : ℝ ↦ ε ^ k • ODE.autonomousJet (stiffFlux f g ε) k y)
      (𝓝[>] (0 : ℝ)) (𝓝 (ODE.autonomousJet g k y)) :=
    (tendsto_pow_smul_autonomousJet_stiffFlux hf hg hk y).mono_left
      (nhdsWithin_mono 0 fun _ (hε : 0 < _) ↦ hε.ne')
  have hpos : 0 < ‖ODE.autonomousJet g k y‖ / 2 := half_pos (norm_pos_iff.mpr hg_ne)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ‖ε ^ k • ODE.autonomousJet (stiffFlux f g ε) k y‖ ≤ ‖ODE.autonomousJet g k y‖ / 2 := by
    filter_upwards [ho.def hpos, self_mem_nhdsWithin] with ε hεo (hε : 0 < ε)
    have hpow : 0 < ε ^ k := pow_pos hε k
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpow)] at hεo
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpow]
    calc ε ^ k * ‖ODE.autonomousJet (stiffFlux f g ε) k y‖
        ≤ ε ^ k * ((‖ODE.autonomousJet g k y‖ / 2) * (ε ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left hεo hpow.le
      _ = ‖ODE.autonomousJet g k y‖ / 2 := by field_simp [hpow.ne']
  linarith [le_of_tendsto htend0.norm hev]

/-! ### 6. Concrete Nonlinear Two-Component Stiff Witness -/

/-- Nonlinear slow component `f(y) = (y₁², y₀)` on `Fin 2 → ℝ`. -/
def stiffSlowWitness2D (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![y 1 ^ 2, y 0]

/-- Fast linear relaxation component `g(y) = -y` on `Fin 2 → ℝ`. -/
def stiffFastWitness2D (y : Fin 2 → ℝ) : Fin 2 → ℝ := -y

/-- Non-vacuity and sharpness witness on `Fin 2 → ℝ`: for `y' = (y₁², y₀) + ε⁻¹ (-y)` at `(1, 1)`,
every jet order `k : ℕ` satisfies both `O(ε^{-k})` and `¬ o(ε^{-k})` as `ε → 0⁺`. -/
theorem autonomousJet_stiffWitness2D_isBigO_and_not_isLittleO (k : ℕ) :
    ((fun ε : ℝ ↦ ODE.autonomousJet (stiffFlux stiffSlowWitness2D stiffFastWitness2D ε) k ![1, 1])
        =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ (ε ^ k)⁻¹) ∧
      ¬ ((fun ε : ℝ ↦
          ODE.autonomousJet (stiffFlux stiffSlowWitness2D stiffFastWitness2D ε) k ![1, 1])
        =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ (ε ^ k)⁻¹) := by
  have hf : ContDiff ℝ ∞ stiffSlowWitness2D := by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    rw [contDiff_pi]; intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [show (fun y ↦ stiffSlowWitness2D y 0) = fun y ↦ (p1 y) ^ 2 by
        ext y; simp [stiffSlowWitness2D, p1]]
      exact p1.contDiff.pow 2
    · rw [show (fun y ↦ stiffSlowWitness2D y 1) = fun y ↦ p0 y by
        ext y; simp [stiffSlowWitness2D, p0]]
      exact p0.contDiff
  have hg : ContDiff ℝ ∞ stiffFastWitness2D := contDiff_id.neg
  have hk : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) + 1 := by simp
  refine ⟨autonomousJet_stiffFlux_isBigO_inv_pow hf hg hk ![1, 1],
    autonomousJet_stiffFlux_not_isLittleO_inv_pow hf hg hk ?_⟩
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := -ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
  have hpow : ∀ n : ℕ, ∀ z : Fin 2 → ℝ, (L ^ n) z = (-1 : ℝ) ^ n • z := fun n ↦ by
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z; change (L ^ n) (L z) = (-1 : ℝ) ^ (n + 1) • z
      rw [ih, show L z = -z from rfl, smul_neg, pow_succ, mul_neg, mul_one, neg_smul]
  have hjet : ODE.autonomousJet stiffFastWitness2D k ![1, 1] = (-1 : ℝ) ^ k • ![1, 1] := by
    rw [show stiffFastWitness2D = fun z ↦ L z from rfl, ODE.autonomousJet_clm, hpow]
  intro hzero
  have h0 : ((-1 : ℝ) ^ k • (![1, 1] : Fin 2 → ℝ)) 0 = 0 := by rw [← hjet, hzero]; rfl
  simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
  exact pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0) h0

end StiffScaling

end Papers.arxiv_2302_02882
