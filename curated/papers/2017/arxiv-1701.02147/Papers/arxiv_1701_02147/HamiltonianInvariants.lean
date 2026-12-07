module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Breiter and K. Langner,
"Kustaanheimo-Stiefel transformation with an arbitrary defining vector",
arXiv:1701.02147v1 (2017-01-09), https://arxiv.org/abs/1701.02147,
DOI 10.1007/s10569-017-9754-z. Original paper copyright (c) 2017 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_1701_02147.CanonicalExtension
public import TauCeti.Geometry.Symplectic.Hamiltonian.ExtendedPhaseSpace

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# KS Hamiltonian, Sundman Extended Phase Space, and Oscillator Invariants

Formalization of Sections 4.1, 4.2.1, and 4.3 of S. Breiter and K. Langner, *"Kustaanheimo-Stiefel
transformation with an arbitrary defining vector"* (`arXiv:1701.02147v1`,
`main.tex`, lines 669–824 and 922–948; Section 4.2.2 is formalized
in `Papers.arxiv_1701_02147.KeplerInvariants`):

1. **Transformed Keplerian Hamiltonian and `J · c` Poisson brackets (§4.1)**: `ksKeplerHam0`,
   `ksPerturbedHam0`, `inner_ksMomentum_self`, `ksTransformedKeplerH0`, symplectic gradient and
   Hamiltonian vector field of `ksBilinear c`, vanishing brackets with `ksForward`, `ksMomentum`,
   `ksRadius`, `(ksMomentumQuat ·).re`, and arbitrary transformed Cartesian observables, plus
   vanishing gradient of `(ksBilinear c) ^ 2` along `ksBilinear c v V = 0`.
2. **Sundman extended phase space Hamiltonian and equations of motion (§4.1)**: `ksExtHamBeta`,
   `ksExtHam = ksExtH0 + ksExtPert` at `β = α / 4`, zero-energy manifold bridge
   `ksExtHam_eq_zero_iff`, oscillator frequency `ksFreq0`, Hamilton's equations on
   `TauCeti.SymplecticForm.extended (TauCeti.stdSymplecticForm (V := ℍ))`, repaired equation
   `{V*, K} = -∂P/∂v*` with counterexample `vstarMom_sign_counterexample` to line 757, and
   general conservation laws `vstarMom_eq_of_indep` and `ksBilinear_eq_of_transformed_pert`.
3. **4D isotropic oscillator invariants (§4.2.1)**: `quatCoord`, `quatBasis`, `oscEnergy0`,
   `fradkinTensor`, `angMomTensor`, mutual involution, Hamiltonian vector fields generating
   phase-plane and coordinate/momentum rotations, conservation under `ksExtH0`, and cross-product
   expansions for `(quatWedge v V).vecPart` and `ksBilinearVec`.
4. **Dynamical role of `J · c` (§4.3)**: `fiberModHam`, on- and off-manifold Hamiltonian vector
   fields, fiber-flow solution `ksFiberFlow_solves_fiberModHam`, and involution
   `poissonBracket_comp_ksMap_fiberModHam`.

## Main declarations

* `Papers.arxiv_1701_02147.ksKeplerHam0`, `Papers.arxiv_1701_02147.ksPerturbedHam0`,
  `Papers.arxiv_1701_02147.inner_ksMomentum_self`, `Papers.arxiv_1701_02147.ksTransformedKeplerH0`,
  `Papers.arxiv_1701_02147.ksKeplerHam0_ksForward_ksMomentum`.
* `Papers.arxiv_1701_02147.hamiltonianVectorField_ksBilinear`,
  `Papers.arxiv_1701_02147.poissonBracket_ksBilinear_ksForward`,
  `Papers.arxiv_1701_02147.poissonBracket_ksBilinear_ksMomentum`,
  `Papers.arxiv_1701_02147.poissonBracket_ksBilinear_comp_ksMap`,
  `Papers.arxiv_1701_02147.hasFDerivAt_ksBilinear_sq_zero`.
* `Papers.arxiv_1701_02147.ksExtH0`, `Papers.arxiv_1701_02147.ksExtPert`,
  `Papers.arxiv_1701_02147.ksExtHam`, `Papers.arxiv_1701_02147.ksExtHamBeta`,
  `Papers.arxiv_1701_02147.ksExtHam_eq_zero_iff`, `Papers.arxiv_1701_02147.ksFreq0`,
  `Papers.arxiv_1701_02147.hamiltonianVectorField_ksExtH0_add`,
  `Papers.arxiv_1701_02147.hamiltonianVectorField_ksExtHam`,
  `Papers.arxiv_1701_02147.vstarMom_poissonBracket_ksExtHam`,
  `Papers.arxiv_1701_02147.vstarMom_sign_counterexample`,
  `Papers.arxiv_1701_02147.vstarMom_eq_of_indep`,
  `Papers.arxiv_1701_02147.ksBilinear_eq_of_transformed_pert`.
* `Papers.arxiv_1701_02147.quatCoord`, `Papers.arxiv_1701_02147.quatBasis`,
  `Papers.arxiv_1701_02147.oscEnergy0`, `Papers.arxiv_1701_02147.fradkinTensor`,
  `Papers.arxiv_1701_02147.angMomTensor`,
  `Papers.arxiv_1701_02147.hamiltonianVectorField_fradkinTensor`,
  `Papers.arxiv_1701_02147.hamiltonianVectorField_angMomTensor`,
  `Papers.arxiv_1701_02147.vecPart_quatWedge_eq_angMomTensor`.
* `Papers.arxiv_1701_02147.fiberModHam`,
  `Papers.arxiv_1701_02147.hamiltonianVectorField_fiberModHam_of_ksBilinear_eq_zero`,
  `Papers.arxiv_1701_02147.ksFiberFlow_solves_fiberModHam`,
  `Papers.arxiv_1701_02147.poissonBracket_comp_ksMap_fiberModHam`.

## Source correspondence

* `main.tex` (Sections 4.1, 4.2.1, 4.3, lines 669–824, 922–948):
  - Eq. (59) (680), Eq. (60) (684): `ksPerturbedHam0`, `ksKeplerHam0`.
  - Eq. (61) (695), Eq. (62) (699): `inner_ksMomentum_self`, `ksTransformedKeplerH0`,
    `ksKeplerHam0_ksForward_ksMomentum`.
  - Lines 702–714: `hamiltonianVectorField_ksBilinear`, `poissonBracket_ksBilinear_ksForward`,
    `poissonBracket_ksBilinear_ksMomentum`, `poissonBracket_ksBilinear_ksRadius`,
    `poissonBracket_ksBilinear_re_ksMomentumQuat`, `poissonBracket_ksBilinear_comp_ksMap`,
    `hasFDerivAt_ksBilinear_sq_zero`.
  - Eq. (63) (718), Eq. (64) (727–728), Eq. (65) (733), Eq. (66) (742–744):
    `ksExtHamBeta`, `ksExtHamBeta_quarter`, `ksExtHamBeta_eq_mul_zero_energy`,
    `ksExtHam_eq_zero_iff`, `ksExtH0`, `ksExtPert`, `ksExtHam`.
  - Lines 750–770: `ksFreq0`, `ksFreq0_sq`, `hamiltonianVectorField_ksExtH0_add`,
    `hamiltonianVectorField_ksExtHam`, `vstarMom_poissonBracket_ksExtHam`,
    `vstarMom_sign_counterexample`, `vstarMom_eq_of_indep`, `ksBilinear_eq_of_transformed_pert`.
  - Eq. (74) (780, 782), Eq. (75) (787, 790), Eq. (76) (794), Eq. (77) (802),
    Eq. (78) (809), Eq. (79) (817–820): `oscEnergy0`,
    `sum_oscEnergy0_sub_eq_ksExtH0`, `poissonBracket_oscEnergy0_oscEnergy0`, `fradkinTensor`,
    `fradkinTensor_diag`, `angMomTensor`, `hamiltonianVectorField_fradkinTensor`,
    `hamiltonianVectorField_angMomTensor`, `vecPart_quatWedge_eq_angMomTensor`,
    `vecPart_quatWedge_star_star_eq_angMomTensor`, `ksBilinearVec_eq_angMomTensor`.
  - Eq. (92) (930), Eq. (93) (935), line 943: `fiberModHam`,
    `hamiltonianVectorField_fiberModHam`,
    `hamiltonianVectorField_fiberModHam_of_ksBilinear_eq_zero`, `ksFiberFlow_solves_fiberModHam`,
    `poissonBracket_comp_ksMap_fiberModHam`.

## Implementation notes

* **Section 4.1, line 757 (`arXiv:1701.02147v1`)**: The printed equation of motion
  `(V*)' = {V*, K} = ∂P/∂v*` omits the minus sign required by Hamilton's equations on `(v*, V*)`
  (`dV*/dτ = -∂K/∂v* = -∂P/∂v*`). Repaired in `vstarMom_poissonBracket_ksExtHam` and
  `hamiltonianVectorField_ksExtH0_add`; refuted by `vstarMom_sign_counterexample`.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_1701_02147

/-! ### Internal Helpers -/

private lemma ham_vecPart_coe (r : ℝ) : ((r : ℍ)).vecPart = 0 := by
  rw [Quaternion.vecPart_def]; ext i; fin_cases i <;> simp

private lemma ham_inner_self_mul_star_ofVec (q : ℍ) (c : EuclideanSpace ℝ (Fin 3)) :
    ⟪q, q * star (Quaternion.ofVec c)⟫ = 0 := by
  rw [Quaternion.inner_def, star_mul, star_star, ← mul_assoc, ← Quaternion.ofVec_rotateVec,
    Quaternion.re_ofVec]

private lemma ham_inner_mul_star_ofVec_self (q : ℍ) (c : EuclideanSpace ℝ (Fin 3)) :
    ⟪q * star (Quaternion.ofVec c), q⟫ = 0 := by
  rw [real_inner_comm]; exact ham_inner_self_mul_star_ofVec q c

private lemma ham_ext_hamiltonianVectorField {H : (ℍ × ℍ) × (ℝ × ℝ) → ℝ}
    {x : (ℍ × ℍ) × (ℝ × ℝ)} {a b : ℍ} {c d : ℝ}
    (hH : HasFDerivAt H
      (((innerSL ℝ a).coprod (innerSL ℝ b)).coprod
        ((innerSL ℝ c).coprod (innerSL ℝ d))) x) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField H x =
      ((b, -a), (d, -c)) := by
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, hH.fderiv]
  intro w
  simp [TauCeti.SymplecticForm.extended_apply, TauCeti.stdSymplecticForm_apply, inner_neg_left]
  ring

private lemma ham_hasFDerivAt_inner_self_fst (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ ⟪p.1, p.1⟫)
      (((innerSL ℝ ((2 : ℝ) • v)).coprod (innerSL ℝ (0 : ℍ)))) (v, V) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))).inner ℝ
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  simp [real_inner_comm, two_smul]

private lemma ham_hasFDerivAt_inner_self_snd (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ ⟪p.2, p.2⟫)
      (((innerSL ℝ (0 : ℍ)).coprod (innerSL ℝ ((2 : ℝ) • V)))) (v, V) := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))).inner ℝ
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  simp [real_inner_comm, two_smul]

private lemma ham_hasFDerivAt_ksRadius_ext (α : ℝ) (v V : ℍ) (vstar Vstar : ℝ) :
    HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ 4 * ksRadius α y.1.1 / α)
      (((innerSL ℝ ((8 / α ^ 2) • v)).coprod (innerSL ℝ (0 : ℍ))).coprod
        ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (0 : ℝ)))) ((v, V), (vstar, Vstar)) := by
  have h1 := ((ham_hasFDerivAt_inner_self_fst v V).comp ((v, V), (vstar, Vstar))
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ)
      (p := ((v, V), (vstar, Vstar))))).const_mul (4 / α ^ 2)
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  · dsimp; rw [ksRadius_def, Quaternion.inner_self]; ring
  · simp; ring

private lemma ham_hasFDerivAt_ksMap (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {v : ℍ}
    (hv : v ≠ 0) (V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ (ksForward α c p.1, ksMomentum α c p.1 p.2))
      (((ksForwardDeriv α c v).comp (ContinuousLinearMap.fst ℝ ℍ ℍ)).prod
        (ksMomentumFDeriv α c v V)) (v, V) := by
  have h1 := (hasFDerivAt_ksForward α c v).comp (v, V)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V)))
  exact h1.prodMk (hasFDerivAt_ksMomentum α c hv V)

/-! ### 1. Transformed Keplerian Hamiltonian and `J · c` Poisson Brackets (§4.1) -/

section KeplerHamiltonian

/-- Cartesian unperturbed Keplerian Hamiltonian `⟪X, X⟫ / 2 - μ / ‖x‖`. -/
@[expose]
noncomputable def ksKeplerHam0 (μ : ℝ) (x X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪X, X⟫ / 2 - μ / ‖x‖

/-- Explicit definition of `Papers.arxiv_1701_02147.ksKeplerHam0`. -/
theorem ksKeplerHam0_def (μ : ℝ) (x X : EuclideanSpace ℝ (Fin 3)) :
    ksKeplerHam0 μ x X = ⟪X, X⟫ / 2 - μ / ‖x‖ := rfl

/-- Perturbed Cartesian two-body Hamiltonian `ksKeplerHam0 μ x X + R x X t`. -/
@[expose]
noncomputable def ksPerturbedHam0 (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x X : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ksKeplerHam0 μ x X + R x X t

/-- Explicit definition of `Papers.arxiv_1701_02147.ksPerturbedHam0`. -/
theorem ksPerturbedHam0_def (μ : ℝ)
    (R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x X : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ksPerturbedHam0 μ R x X t = ksKeplerHam0 μ x X + R x X t := rfl

/-- Squared Euclidean norm of `ksMomentum α c v V` (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem inner_ksMomentum_self {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    ⟪ksMomentum α c v V, ksMomentum α c v V⟫ =
      (α / (4 * ksRadius α v)) * ⟪V, V⟫ - (ksBilinear c v V) ^ 2 / (4 * ksRadius α v ^ 2) := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hc_ns : Quaternion.normSq (Quaternion.ofVec c) = 1 := by
    rw [Quaternion.normSq_ofVec, hc, one_pow]
  have hnorm_Xq : Quaternion.normSq (ksMomentumQuat α c v V) =
      (α / (4 * ksRadius α v)) * ⟪V, V⟫ := by
    rw [ksMomentumQuat_def, Quaternion.normSq_smul, map_mul, map_mul, Quaternion.normSq_star,
      hc_ns, mul_one, Quaternion.inner_self, ksRadius_def]
    field_simp [hα, hns]; ring
  have hsplit := inner_eq_re_mul_add_inner_vecPart
    (ksMomentumQuat α c v V) (ksMomentumQuat α c v V)
  rw [Quaternion.inner_self, hnorm_Xq, re_ksMomentumQuat, ← ksMomentum_def] at hsplit
  linarith [show (ksBilinear c v V / (2 * ksRadius α v)) ^ 2 =
    (ksBilinear c v V) ^ 2 / (4 * ksRadius α v ^ 2) by ring]

/-- Transformed Keplerian Hamiltonian in KS variables. -/
@[expose]
noncomputable def ksTransformedKeplerH0 (α μ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) : ℝ :=
  (α / (8 * ksRadius α v)) * ⟪V, V⟫ - μ / ksRadius α v -
    (ksBilinear c v V) ^ 2 / (8 * ksRadius α v ^ 2)

/-- Explicit definition of `Papers.arxiv_1701_02147.ksTransformedKeplerH0`. -/
theorem ksTransformedKeplerH0_def (α μ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksTransformedKeplerH0 α μ c v V =
      (α / (8 * ksRadius α v)) * ⟪V, V⟫ - μ / ksRadius α v -
        (ksBilinear c v V) ^ 2 / (8 * ksRadius α v ^ 2) := rfl

/-- On `ksBilinear c v V = 0`, the quadratic bilinear term in `ksTransformedKeplerH0` vanishes. -/
theorem ksTransformedKeplerH0_eq_of_ksBilinear_eq_zero (α μ : ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} {v V : ℍ} (hJ : ksBilinear c v V = 0) :
    ksTransformedKeplerH0 α μ c v V = (α / (8 * ksRadius α v)) * ⟪V, V⟫ - μ / ksRadius α v := by
  rw [ksTransformedKeplerH0_def, hJ, zero_pow two_ne_zero, zero_div, sub_zero]

/-- Pullback of `ksKeplerHam0` along `(ksForward, ksMomentum)` equals `ksTransformedKeplerH0`
(`0 < α`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem ksKeplerHam0_ksForward_ksMomentum {α : ℝ} (hα : 0 < α) (μ : ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    ksKeplerHam0 μ (ksForward α c v) (ksMomentum α c v V) = ksTransformedKeplerH0 α μ c v V := by
  rw [ksKeplerHam0_def, norm_ksForward hα hc v, inner_ksMomentum_self hα.ne' hc hv V,
    ksTransformedKeplerH0_def]
  ring

/-- Symplectic gradient form of the Fréchet derivative of `ksBilinear c`. -/
theorem hasFDerivAt_ksBilinear_inner (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2)
      ((innerSL ℝ (V * Quaternion.ofVec c)).coprod
        (innerSL ℝ (v * star (Quaternion.ofVec c)))) (v, V) := by
  refine (hasFDerivAt_ksBilinear c v V).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rcases p with ⟨dv, dV⟩
  have h1 : ksBilinear c dv V = ⟪V * Quaternion.ofVec c, dv⟫ := by
    rw [ksBilinear_eq_inner_mul, real_inner_comm]
  have h2 : ksBilinear c v dV = ⟪v * star (Quaternion.ofVec c), dV⟫ := by
    rw [ksBilinear_eq_inner_mul, Quaternion.inner_def, Quaternion.inner_def, star_mul, mul_assoc]
  simp only [ksBilinearFDeriv_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, h1, h2]

/-- Hamiltonian vector field of `ksBilinear c` on `ℍ × ℍ` under `TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_ksBilinear (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).hamiltonianVectorField
        (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2) (v, V) =
      (v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_ksBilinear_inner c v V)]
  ext <;> simp [Quaternion.star_ofVec]

/-- Directional derivative of `ksForward α c` along `v * star (ofVec c)` vanishes identically. -/
theorem ksForwardDeriv_mul_star_ofVec (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForwardDeriv α c v (v * star (Quaternion.ofVec c)) = 0 := by
  have hc_mul : star (Quaternion.ofVec c) * Quaternion.ofVec c =
      ((Quaternion.normSq (Quaternion.ofVec c) : ℝ) : ℍ) :=
    Quaternion.star_mul_self (Quaternion.ofVec c)
  have hscalar :
      v * star (Quaternion.ofVec c) * Quaternion.ofVec c * star v =
        ((Quaternion.normSq (Quaternion.ofVec c) * Quaternion.normSq v : ℝ) : ℍ) := by
    calc v * star (Quaternion.ofVec c) * Quaternion.ofVec c * star v
        = v * (star (Quaternion.ofVec c) * Quaternion.ofVec c) * star v := by
          simp only [mul_assoc]
      _ = Quaternion.normSq (Quaternion.ofVec c) • (v * star v) := by
          rw [hc_mul, Quaternion.mul_coe_eq_smul, Algebra.smul_mul_assoc]
      _ = ((Quaternion.normSq (Quaternion.ofVec c) * Quaternion.normSq v : ℝ) : ℍ) := by
          rw [Quaternion.self_mul_star, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
  rw [ksForwardDeriv_def, hscalar, ham_vecPart_coe, smul_zero]

/-- Directional derivative of `ksMomentum α c` along `(v * star (ofVec c), V * star (ofVec c))`
vanishes identically. -/
theorem ksMomentumDeriv_mul_star_ofVec (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentumDeriv α c v V (v * star (Quaternion.ofVec c)) (V * star (Quaternion.ofVec c)) =
      0 := by
  have hc_sum : star (Quaternion.ofVec c) * Quaternion.ofVec c +
      Quaternion.ofVec c * star (star (Quaternion.ofVec c)) = 0 := by
    rw [star_star, Quaternion.star_ofVec, neg_mul]
    exact neg_add_cancel _
  have hnum : V * star (Quaternion.ofVec c) * Quaternion.ofVec c * star v +
        V * Quaternion.ofVec c * star (v * star (Quaternion.ofVec c)) = 0 := by
    calc V * star (Quaternion.ofVec c) * Quaternion.ofVec c * star v +
          V * Quaternion.ofVec c * star (v * star (Quaternion.ofVec c))
        = V * (star (Quaternion.ofVec c) * Quaternion.ofVec c +
            Quaternion.ofVec c * star (star (Quaternion.ofVec c))) * star v := by
          rw [star_mul]; simp only [mul_assoc, mul_add, add_mul]
      _ = 0 := by rw [hc_sum, mul_zero, zero_mul]
  rw [ksMomentumDeriv_def, hnum, Quaternion.vecPart_zero, smul_zero,
    ham_inner_self_mul_star_ofVec, mul_zero, zero_div, zero_smul, sub_zero]

/-- Poisson bracket of `ksBilinear c` with `⟪ksForward α c ·, u⟫` vanishes identically. -/
theorem poissonBracket_ksBilinear_ksForward (α : ℝ) (c u : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).poissonBracket
        (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2)
        (fun p : ℍ × ℍ ↦ ⟪ksForward α c p.1, u⟫) (v, V) = 0 := by
  have hG : HasFDerivAt (fun p : ℍ × ℍ ↦ ⟪ksForward α c p.1, u⟫)
      (((innerSL ℝ u).comp (ksForwardDeriv α c v)).comp (ContinuousLinearMap.fst ℝ ℍ ℍ))
      (v, V) := by
    have h1 := ((hasFDerivAt_ksForward α c v).comp (v, V)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V)))).inner ℝ
      (hasFDerivAt_const u (v, V))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_); simp [real_inner_comm]
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hG.fderiv,
    hamiltonianVectorField_ksBilinear]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply,
    ksForwardDeriv_mul_star_ofVec, inner_zero_right, neg_zero]

/-- Poisson bracket of `ksBilinear c` with `⟪ksMomentum α c · ·, u⟫` vanishes away from `v = 0`. -/
theorem poissonBracket_ksBilinear_ksMomentum (α : ℝ) (c u : EuclideanSpace ℝ (Fin 3))
    {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).poissonBracket
        (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2)
        (fun p : ℍ × ℍ ↦ ⟪ksMomentum α c p.1 p.2, u⟫) (v, V) = 0 := by
  have hG : HasFDerivAt (fun p : ℍ × ℍ ↦ ⟪ksMomentum α c p.1 p.2, u⟫)
      ((innerSL ℝ u).comp (ksMomentumFDeriv α c v V)) (v, V) := by
    have h1 := (hasFDerivAt_ksMomentum α c hv V).inner ℝ (hasFDerivAt_const u (v, V))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_); simp [real_inner_comm]
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hG.fderiv,
    hamiltonianVectorField_ksBilinear]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ksMomentumFDeriv_apply,
    ksMomentumDeriv_mul_star_ofVec, inner_zero_right, neg_zero]

/-- Poisson bracket of `ksBilinear c` with `ksRadius α` vanishes identically. -/
theorem poissonBracket_ksBilinear_ksRadius (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).poissonBracket
        (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2) (fun p : ℍ × ℍ ↦ ksRadius α p.1) (v, V) = 0 := by
  have hR : HasFDerivAt (fun p : ℍ × ℍ ↦ ksRadius α p.1)
      ((α⁻¹ • (innerSL ℝ ((2 : ℝ) • v))).coprod (innerSL ℝ (0 : ℍ))) (v, V) := by
    refine ((ham_hasFDerivAt_inner_self_fst v V).const_smul α⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    · dsimp; rw [ksRadius_def, Quaternion.inner_self, div_eq_inv_mul]
    · simp
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hR.fderiv,
    hamiltonianVectorField_ksBilinear]
  simp only [ContinuousLinearMap.coprod_apply, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, ham_inner_self_mul_star_ofVec, mul_zero, smul_eq_mul,
    inner_zero_left, add_zero, neg_zero]

/-- Poisson bracket of `ksBilinear c` with `(ksMomentumQuat α c · ·).re` vanishes away from
`v = 0`. -/
theorem poissonBracket_ksBilinear_re_ksMomentumQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).poissonBracket
        (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2)
        (fun p : ℍ × ℍ ↦ (ksMomentumQuat α c p.1 p.2).re) (v, V) = 0 := by
  by_cases hα : α = 0
  · have hz : (fun p : ℍ × ℍ ↦ (ksMomentumQuat α c p.1 p.2).re) = fun _ ↦ 0 := by
      funext p; rw [re_ksMomentumQuat, hα, ksRadius_def, div_zero, mul_zero, div_zero]
    rw [hz, TauCeti.SymplecticForm.poissonBracket_const_right]
  · have hr_ne : 2 * ksRadius α v ≠ 0 := by
      rw [ksRadius_def]
      exact mul_ne_zero two_ne_zero (div_ne_zero (Quaternion.normSq_ne_zero.mpr hv) hα)
    have hR : HasFDerivAt (fun p : ℍ × ℍ ↦ 2 * ksRadius α p.1)
        ((2 : ℝ) • ((α⁻¹ • (innerSL ℝ ((2 : ℝ) • v))).coprod (innerSL ℝ (0 : ℍ)))) (v, V) := by
      refine (((ham_hasFDerivAt_inner_self_fst v V).const_smul α⁻¹).const_mul 2)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
        |>.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      · dsimp; rw [ksRadius_def, Quaternion.inner_self, div_eq_inv_mul]
      · simp
    have hinv := (hasStrictDerivAt_inv hr_ne).hasDerivAt.hasFDerivAt.comp (v, V) hR
    have hmul := (hasFDerivAt_ksBilinear c v V).mul hinv
    have hre_eq : (fun p : ℍ × ℍ ↦ (ksMomentumQuat α c p.1 p.2).re) =
        (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2) * (Inv.inv ∘ fun p : ℍ × ℍ ↦ 2 * ksRadius α p.1) :=
      funext fun p ↦ by simp [re_ksMomentumQuat, div_eq_mul_inv]
    have hJJ : ksBilinearFDeriv c v V
        (v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)) = 0 := by
      have hpb := TauCeti.SymplecticForm.poissonBracket_self
        (TauCeti.stdSymplecticForm (V := ℍ)) (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2) (v, V)
      rwa [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
        (hasFDerivAt_ksBilinear c v V).fderiv, hamiltonianVectorField_ksBilinear] at hpb
    rw [hre_eq, TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hmul.fderiv,
      hamiltonianVectorField_ksBilinear]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, innerSL_apply_apply, real_inner_smul_left,
      ham_inner_self_mul_star_ofVec, mul_zero, smul_eq_mul, add_zero, hJJ, map_zero,
      zero_apply, Function.comp_apply, neg_zero]

/-- Poisson bracket of `ksBilinear c` with any differentiable Cartesian observable
`f ∘ (ksForward α c, ksMomentum α c)` vanishes away from `v = 0`. -/
theorem poissonBracket_ksBilinear_comp_ksMap (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {v : ℍ} (hv : v ≠ 0)
    (V : ℍ) (hf : DifferentiableAt ℝ f (ksForward α c v, ksMomentum α c v V)) :
    (TauCeti.stdSymplecticForm (V := ℍ)).poissonBracket
        (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2)
        (fun p : ℍ × ℍ ↦ f (ksForward α c p.1, ksMomentum α c p.1 p.2)) (v, V) = 0 := by
  have hcomp : HasFDerivAt (fun p : ℍ × ℍ ↦ f (ksForward α c p.1, ksMomentum α c p.1 p.2))
      ((fderiv ℝ f (ksForward α c v, ksMomentum α c v V)).comp
        (((ksForwardDeriv α c v).comp (ContinuousLinearMap.fst ℝ ℍ ℍ)).prod
          (ksMomentumFDeriv α c v V))) (v, V) :=
    hf.hasFDerivAt.comp (v, V) (ham_hasFDerivAt_ksMap α c hv V)
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hcomp.fderiv,
    hamiltonianVectorField_ksBilinear]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ksForwardDeriv_mul_star_ofVec, ksMomentumFDeriv_apply,
    ksMomentumDeriv_mul_star_ofVec, Prod.mk_zero_zero, map_zero, neg_zero]

/-- On `ksBilinear c v V = 0`, the Fréchet derivative of `(ksBilinear c · ·) ^ 2` vanishes. -/
theorem hasFDerivAt_ksBilinear_sq_zero (c : EuclideanSpace ℝ (Fin 3)) {v V : ℍ}
    (hJ : ksBilinear c v V = 0) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ (ksBilinear c p.1 p.2) ^ 2) (0 : (ℍ × ℍ) →L[ℝ] ℝ) (v, V) := by
  have hpow := (hasFDerivAt_ksBilinear c v V).pow 2
  refine hpow.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_); simp [hJ]

end KeplerHamiltonian

/-! ### 2. Sundman Extended Phase Space Hamiltonian and Equations of Motion (§4.1) -/

section SundmanExtended

/-- Unperturbed Sundman extended-phase-space KS Hamiltonian. -/
@[expose]
noncomputable def ksExtH0 (α μ : ℝ) (y : (ℍ × ℍ) × (ℝ × ℝ)) : ℝ :=
  ⟪y.1.2, y.1.2⟫ / 2 + (4 * y.2.2 * ⟪y.1.1, y.1.1⟫) / α ^ 2 - 4 * μ / α

/-- Explicit definition of `Papers.arxiv_1701_02147.ksExtH0`. -/
theorem ksExtH0_def (α μ : ℝ) (v V : ℍ) (vstar Vstar : ℝ) :
    ksExtH0 α μ ((v, V), (vstar, Vstar)) =
      ⟪V, V⟫ / 2 + (4 * Vstar * ⟪v, v⟫) / α ^ 2 - 4 * μ / α := rfl

/-- Sundman-rescaled perturbation `(4 * ksRadius α v / α) * Rstar v V vstar`. -/
@[expose]
noncomputable def ksExtPert (α : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ) (y : (ℍ × ℍ) × (ℝ × ℝ)) : ℝ :=
  (4 * ksRadius α y.1.1 / α) * Rstar y.1.1 y.1.2 y.2.1

/-- Explicit definition of `Papers.arxiv_1701_02147.ksExtPert`. -/
theorem ksExtPert_def (α : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ) (v V : ℍ) (vstar Vstar : ℝ) :
    ksExtPert α Rstar ((v, V), (vstar, Vstar)) = (4 * ksRadius α v / α) * Rstar v V vstar := rfl

/-- Full Sundman extended-phase-space KS Hamiltonian `ksExtH0 α μ + ksExtPert α Rstar`. -/
@[expose]
noncomputable def ksExtHam (α μ : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ) : (ℍ × ℍ) × (ℝ × ℝ) → ℝ :=
  ksExtH0 α μ + ksExtPert α Rstar

/-- Explicit definition of `Papers.arxiv_1701_02147.ksExtHam`. -/
theorem ksExtHam_def (α μ : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ) (y : (ℍ × ℍ) × (ℝ × ℝ)) :
    ksExtHam α μ Rstar y = ksExtH0 α μ y + ksExtPert α Rstar y := rfl

/-- General `β`-divided Sundman extended-phase-space Hamiltonian. -/
@[expose]
noncomputable def ksExtHamBeta (α β μ : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ)
    (y : (ℍ × ℍ) × (ℝ × ℝ)) : ℝ :=
  (α / (8 * β)) * ⟪y.1.2, y.1.2⟫ - μ / β +
    (ksRadius α y.1.1 / β) * Rstar y.1.1 y.1.2 y.2.1 + (y.2.2 * ksRadius α y.1.1) / β

/-- Explicit definition of `Papers.arxiv_1701_02147.ksExtHamBeta`. -/
theorem ksExtHamBeta_def (α β μ : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ) (v V : ℍ) (vstar Vstar : ℝ) :
    ksExtHamBeta α β μ Rstar ((v, V), (vstar, Vstar)) =
      (α / (8 * β)) * ⟪V, V⟫ - μ / β + (ksRadius α v / β) * Rstar v V vstar +
        (Vstar * ksRadius α v) / β := rfl

/-- At `β = α / 4` (`α ≠ 0`), `ksExtHamBeta` coincides identically with `ksExtHam`. -/
theorem ksExtHamBeta_quarter {α : ℝ} (hα : α ≠ 0) (μ : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ) :
    ksExtHamBeta α (α / 4) μ Rstar = ksExtHam α μ Rstar := by
  funext ⟨⟨v, V⟩, ⟨vstar, Vstar⟩⟩
  rw [ksExtHamBeta_def, ksExtHam_def, ksExtH0_def, ksExtPert_def, ksRadius_def]
  simp only [Quaternion.inner_self]
  field_simp [hα]; ring

/-- On `ksBilinear c v V = 0` (`0 < α`, `β ≠ 0`, `‖c‖ = 1`, `v ≠ 0`), `ksExtHamBeta` equals
`(ksRadius α v / β) * (H₀ + R* + V*)`. -/
theorem ksExtHamBeta_eq_mul_zero_energy {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (μ : ℝ)
    (Rstar : ℍ → ℍ → ℝ → ℝ) {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ}
    (hv : v ≠ 0) {V : ℍ} (hJ : ksBilinear c v V = 0) (vstar Vstar : ℝ) :
    ksExtHamBeta α β μ Rstar ((v, V), (vstar, Vstar)) =
      (ksRadius α v / β) *
        (ksKeplerHam0 μ (ksForward α c v) (ksMomentum α c v V) + Rstar v V vstar + Vstar) := by
  have hr_ne : ksRadius α v ≠ 0 := (ksRadius_pos hα hv).ne'
  rw [ksKeplerHam0_ksForward_ksMomentum hα μ hc hv V,
    ksTransformedKeplerH0_eq_of_ksBilinear_eq_zero α μ hJ, ksExtHamBeta_def]
  field_simp [hβ, hr_ne]

/-- Zero-energy manifold bridge (`0 < α`, `‖c‖ = 1`, `v ≠ 0`, `ksBilinear c v V = 0`). -/
theorem ksExtHam_eq_zero_iff {α : ℝ} (hα : 0 < α) (μ : ℝ) (Rstar : ℍ → ℍ → ℝ → ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ}
    (hJ : ksBilinear c v V = 0) (vstar Vstar : ℝ) :
    ksExtHam α μ Rstar ((v, V), (vstar, Vstar)) = 0 ↔
      ksKeplerHam0 μ (ksForward α c v) (ksMomentum α c v V) + Rstar v V vstar + Vstar = 0 := by
  have hbeta : (α / 4) ≠ 0 := div_ne_zero hα.ne' (by norm_num)
  have hr_pos : 0 < ksRadius α v / (α / 4) := div_pos (ksRadius_pos hα hv) (by positivity)
  rw [← ksExtHamBeta_quarter hα.ne' μ Rstar,
    ksExtHamBeta_eq_mul_zero_energy hα hbeta μ Rstar hc hv hJ vstar Vstar, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hr_pos.ne', fun h ↦ Or.inr h⟩

/-- Unperturbed KS harmonic oscillator frequency `ω₀ = 2 * √(2 * V*) / α`. -/
@[expose]
noncomputable def ksFreq0 (α Vstar : ℝ) : ℝ := 2 * Real.sqrt (2 * Vstar) / α

/-- Explicit definition of `Papers.arxiv_1701_02147.ksFreq0`. -/
theorem ksFreq0_def (α Vstar : ℝ) : ksFreq0 α Vstar = 2 * Real.sqrt (2 * Vstar) / α := rfl

/-- Squared oscillator frequency `ksFreq0 α Vstar ^ 2 = 8 * Vstar / α ^ 2` for `0 ≤ Vstar`. -/
theorem ksFreq0_sq (α : ℝ) {Vstar : ℝ} (hV : 0 ≤ Vstar) :
    ksFreq0 α Vstar ^ 2 = 8 * Vstar / α ^ 2 := by
  rw [ksFreq0_def, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring

/-- Expression of `ksExtH0` in terms of `ksFreq0 α Vstar` when `0 ≤ Vstar`. -/
theorem ksExtH0_eq_ksFreq0 (α μ : ℝ) (v V : ℍ) (vstar : ℝ) {Vstar : ℝ} (hV : 0 ≤ Vstar) :
    ksExtH0 α μ ((v, V), (vstar, Vstar)) =
      ⟪V, V⟫ / 2 + ksFreq0 α Vstar ^ 2 * ⟪v, v⟫ / 2 - 4 * μ / α := by
  rw [ksExtH0_def, ksFreq0_sq α hV]; ring

/-- Exact Fréchet derivative of `ksExtH0 α μ` on `(ℍ × ℍ) × (ℝ × ℝ)`. -/
theorem hasFDerivAt_ksExtH0 (α μ : ℝ) (v V : ℍ) (vstar Vstar : ℝ) :
    HasFDerivAt (ksExtH0 α μ)
      (((innerSL ℝ ((8 * Vstar / α ^ 2) • v)).coprod (innerSL ℝ V)).coprod
        ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (4 * ksRadius α v / α))))
      ((v, V), (vstar, Vstar)) := by
  have hfst : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ ⟪y.1.2, y.1.2⟫ / 2)
      (((innerSL ℝ (0 : ℍ)).coprod (innerSL ℝ V)).coprod
        ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (0 : ℝ)))) ((v, V), (vstar, Vstar)) := by
    have h1 := ((ham_hasFDerivAt_inner_self_snd v V).comp ((v, V), (vstar, Vstar))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ)
        (p := ((v, V), (vstar, Vstar))))).mul_const (2 : ℝ)⁻¹
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    · simp [div_eq_mul_inv]
    · simp
  have hVstar : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℍ × ℍ) (ℝ × ℝ)))
      ((v, V), (vstar, Vstar)) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vstar, Vstar))).comp
      ((v, V), (vstar, Vstar))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar))))
  have hvv : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ ⟪y.1.1, y.1.1⟫)
      (((innerSL ℝ ((2 : ℝ) • v)).coprod (innerSL ℝ (0 : ℍ))).coprod
        ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (0 : ℝ)))) ((v, V), (vstar, Vstar)) := by
    have h1 := (ham_hasFDerivAt_inner_self_fst v V).comp ((v, V), (vstar, Vstar))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar))))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_); simp
  have hsnd :
      HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ (4 * y.2.2 * ⟪y.1.1, y.1.1⟫) / α ^ 2)
        (((innerSL ℝ ((8 * Vstar / α ^ 2) • v)).coprod (innerSL ℝ (0 : ℍ))).coprod
          ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (4 * ksRadius α v / α))))
        ((v, V), (vstar, Vstar)) := by
    have h1 := ((hVstar.const_mul 4).mul hvv).mul_const (α ^ 2)⁻¹
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    · simp [div_eq_mul_inv]
    · simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
        smul_eq_mul, inner_zero_left, add_zero, real_inner_smul_left, ksRadius_def,
        Quaternion.inner_self, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Quaternion.normSq_eq_norm_mul_self, ← sq, div_eq_mul_inv]
      ring
  have htot := (hfst.add hsnd).sub (hasFDerivAt_const (4 * μ / α) ((v, V), (vstar, Vstar)))
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp; ring

/-- Unperturbed Sundman Hamilton's equations on `(ℍ × ℍ) × (ℝ × ℝ)`. -/
theorem hamiltonianVectorField_ksExtH0 (α μ : ℝ) (v V : ℍ) (vstar Vstar : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (ksExtH0 α μ) ((v, V), (vstar, Vstar)) =
      ((V, -((8 * Vstar / α ^ 2) • v)), (4 * ksRadius α v / α, 0)) := by
  simpa using ham_ext_hamiltonianVectorField (hasFDerivAt_ksExtH0 α μ v V vstar Vstar)

/-- Hamilton's equations for `ksExtH0 α μ + P` on `(ℍ × ℍ) × (ℝ × ℝ)` where `P` is independent of
`V*`, yielding `(V*)' = -∂P/∂v*`. -/
theorem hamiltonianVectorField_ksExtH0_add (α μ : ℝ) {P : (ℍ × ℍ) × (ℝ × ℝ) → ℝ}
    {v V dvP dVP : ℍ} {vstar Vstar dvstarP : ℝ}
    (hP : HasFDerivAt P
      (((innerSL ℝ dvP).coprod (innerSL ℝ dVP)).coprod
        ((innerSL ℝ dvstarP).coprod (innerSL ℝ (0 : ℝ))))
      ((v, V), (vstar, Vstar))) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (ksExtH0 α μ + P) ((v, V), (vstar, Vstar)) =
      ((V + dVP, -(8 * Vstar / α ^ 2) • v - dvP), (4 * ksRadius α v / α, -dvstarP)) := by
  have hcomb :
      HasFDerivAt (ksExtH0 α μ + P)
        (((innerSL ℝ ((8 * Vstar / α ^ 2) • v + dvP)).coprod (innerSL ℝ (V + dVP))).coprod
          ((innerSL ℝ dvstarP).coprod (innerSL ℝ (4 * ksRadius α v / α))))
        ((v, V), (vstar, Vstar)) := by
    refine ((hasFDerivAt_ksExtH0 α μ v V vstar Vstar).add hP).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp; ring
  rw [ham_ext_hamiltonianVectorField hcomb]
  ext <;> simp [sub_eq_add_neg] <;> abel

/-- Hamilton's equations for `ksExtHam α μ Rstar = ksExtH0 α μ + ksExtPert α Rstar`. -/
theorem hamiltonianVectorField_ksExtHam (α μ : ℝ) {Rstar : ℍ → ℍ → ℝ → ℝ}
    {v V dvR dVR : ℍ} {vstar Vstar dvstarR : ℝ}
    (hR : HasFDerivAt (fun z : (ℍ × ℍ) × ℝ ↦ Rstar z.1.1 z.1.2 z.2)
      (((innerSL ℝ dvR).coprod (innerSL ℝ dVR)).coprod (innerSL ℝ dvstarR)) ((v, V), vstar)) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (ksExtHam α μ Rstar) ((v, V), (vstar, Vstar)) =
      ((V + (4 * ksRadius α v / α) • dVR,
          -(8 * Vstar / α ^ 2) • v -
            ((8 * Rstar v V vstar / α ^ 2) • v + (4 * ksRadius α v / α) • dvR)),
        (4 * ksRadius α v / α, -((4 * ksRadius α v / α) * dvstarR))) := by
  have hproj : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ (y.1, y.2.1))
      ((ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℍ × ℍ) (ℝ × ℝ))))
      ((v, V), (vstar, Vstar)) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar)))).prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vstar, Vstar))).comp
        ((v, V), (vstar, Vstar))
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar)))))
  have hP :
      HasFDerivAt (ksExtPert α Rstar)
        (((innerSL ℝ ((8 * Rstar v V vstar / α ^ 2) • v + (4 * ksRadius α v / α) • dvR)).coprod
            (innerSL ℝ ((4 * ksRadius α v / α) • dVR))).coprod
          ((innerSL ℝ ((4 * ksRadius α v / α) * dvstarR)).coprod (innerSL ℝ (0 : ℝ))))
        ((v, V), (vstar, Vstar)) := by
    have hmul := (ham_hasFDerivAt_ksRadius_ext α v V vstar Vstar).mul
      (hR.comp ((v, V), (vstar, Vstar)) hproj)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      smul_eq_mul, inner_zero_left, add_zero, inner_add_left, real_inner_smul_left,
      Function.comp_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  exact hamiltonianVectorField_ksExtH0_add α μ hP

/-- Repaired evolution rate of `V*` (correcting line 757 of `arXiv:1701.02147v1`):
`{V*, K} = -∂P/∂v*`. -/
theorem vstarMom_poissonBracket_ksExtHam (α μ : ℝ) {P : (ℍ × ℍ) × (ℝ × ℝ) → ℝ}
    {v V dvP dVP : ℍ} {vstar Vstar dvstarP : ℝ}
    (hP : HasFDerivAt P
      (((innerSL ℝ dvP).coprod (innerSL ℝ dVP)).coprod
        ((innerSL ℝ dvstarP).coprod (innerSL ℝ (0 : ℝ))))
      ((v, V), (vstar, Vstar))) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
        (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ y.2.2) (ksExtH0 α μ + P) ((v, V), (vstar, Vstar)) =
      -dvstarP := by
  have hVstar : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℍ × ℍ) (ℝ × ℝ)))
      ((v, V), (vstar, Vstar)) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vstar, Vstar))).comp
      ((v, V), (vstar, Vstar))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar))))
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hVstar.fderiv,
    hamiltonianVectorField_ksExtH0_add α μ hP]
  simp

/-- Counterexample to the printed sign `(V*)' = ∂P/∂v*` on line 757 of `arXiv:1701.02147v1`:
for `P((v, V), (v*, V*)) = v*`, `{V*, K} = -1 ≠ 1 = ∂P/∂v*`. -/
theorem vstarMom_sign_counterexample :
    let P : (ℍ × ℍ) × (ℝ × ℝ) → ℝ := fun y ↦ y.2.1
    HasFDerivAt P
      (((innerSL ℝ (0 : ℍ)).coprod (innerSL ℝ (0 : ℍ))).coprod
        ((innerSL ℝ (1 : ℝ)).coprod (innerSL ℝ (0 : ℝ))))
      (((1 : ℍ), (0 : ℍ)), ((0 : ℝ), (1 : ℝ))) ∧
      (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
          (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ y.2.2) (ksExtH0 1 1 + P)
          (((1 : ℍ), (0 : ℍ)), ((0 : ℝ), (1 : ℝ))) = -1 ∧
      (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
          (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ y.2.2) (ksExtH0 1 1 + P)
          (((1 : ℍ), (0 : ℍ)), ((0 : ℝ), (1 : ℝ))) ≠ 1 := by
  intro P
  have hP : HasFDerivAt P
      (((innerSL ℝ (0 : ℍ)).coprod (innerSL ℝ (0 : ℍ))).coprod
        ((innerSL ℝ (1 : ℝ)).coprod (innerSL ℝ (0 : ℝ))))
      (((1 : ℍ), (0 : ℍ)), ((0 : ℝ), (1 : ℝ))) := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (1 : ℝ)))).comp
      (((1 : ℍ), (0 : ℍ)), ((0 : ℝ), (1 : ℝ)))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ)
        (p := (((1 : ℍ), (0 : ℍ)), ((0 : ℝ), (1 : ℝ)))))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_); simp
  have hpb := vstarMom_poissonBracket_ksExtHam 1 1 hP
  refine ⟨hP, hpb, ?_⟩
  rw [hpb]; norm_num

/-- Conservation of `V*` when the perturbation `P₀` is independent of `v*`. -/
theorem vstarMom_eq_of_indep (α μ : ℝ) {P₀ : ℍ × ℍ → ℝ} {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (ksExtH0 α μ + fun y ↦ P₀ y.1) (γ t)) s t)
    (hP₀ : ∀ t ∈ s, DifferentiableAt ℝ P₀ (γ t).1)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    (γ τ).2.2 = (γ τ₀).2.2 := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun u ↦ (γ u).2.2) 0 s t := by
    intro t ht
    have hproj : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ y.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℍ × ℍ) (ℝ × ℝ)))
        (γ t) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (γ t).2)).comp (γ t)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := γ t))
    have hcomp := hproj.comp_hasDerivWithinAt t (hγ t ht)
    have hP₀_ext : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ P₀ y.1)
        ((fderiv ℝ P₀ (γ t).1).comp (ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ))) (γ t) :=
      ((hP₀ t ht).hasFDerivAt.comp (γ t)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := γ t))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hK_fderiv := (hasFDerivAt_ksExtH0 α μ (γ t).1.1 (γ t).1.2 (γ t).2.1 (γ t).2.2).add
      hP₀_ext
    have hX := (TauCeti.stdSymplecticForm (V := ℍ)).extended.apply_hamiltonianVectorField
      (ksExtH0 α μ + fun y ↦ P₀ y.1) (γ t) ((0, 0), (1, 0))
    rw [hK_fderiv.fderiv] at hX
    simp only [TauCeti.SymplecticForm.extended_apply, zero_add, mul_zero, mul_one, zero_sub,
      add_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', zero_apply, Prod.mk_zero_zero, map_zero] at hX
    have hneg : ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (ksExtH0 α μ + fun y ↦ P₀ y.1) (γ t)).2.2 = 0 := by linarith
    refine hcomp.congr_deriv ?_; simp [hneg]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ (γ u).2.2)
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs).convex hτ₀ hτ
  simpa [sub_eq_zero] using hmv

private lemma ham_hasFDerivAt_ksBilinear_ext (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ)
    (vstar Vstar : ℝ) :
    HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ ksBilinear c y.1.1 y.1.2)
      (((innerSL ℝ (V * Quaternion.ofVec c)).coprod
          (innerSL ℝ (v * star (Quaternion.ofVec c)))).coprod
        ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (0 : ℝ)))) ((v, V), (vstar, Vstar)) := by
  have h1 := (hasFDerivAt_ksBilinear_inner c v V).comp ((v, V), (vstar, Vstar))
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar))))
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)

/-- Poisson bracket of `ksBilinear c` with any transformed Cartesian Hamiltonian
`ksExtHam α μ (fun v V t ↦ R (ksForward α c v) (ksMomentum α c v V) t)` vanishes away from
`v = 0`. -/
theorem poissonBracket_ksBilinear_ksExtHam_of_transformed (α μ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3))
    {R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {v V : ℍ} (hv : v ≠ 0) (vstar Vstar : ℝ)
    (hR : DifferentiableAt ℝ (fun z : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
      R z.1.1 z.1.2 z.2) ((ksForward α c v, ksMomentum α c v V), vstar)) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
        (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ ksBilinear c y.1.1 y.1.2)
        (ksExtHam α μ (fun v' V' t ↦ R (ksForward α c v') (ksMomentum α c v' V') t))
        ((v, V), (vstar, Vstar)) = 0 := by
  have hXJ : (TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
      (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ ksBilinear c y.1.1 y.1.2) ((v, V), (vstar, Vstar)) =
      ((v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)), (0, 0)) := by
    rw [ham_ext_hamiltonianVectorField (ham_hasFDerivAt_ksBilinear_ext c v V vstar Vstar)]
    ext <;> simp [Quaternion.star_ofVec]
  have hK0_dir : fderiv ℝ (ksExtH0 α μ) ((v, V), (vstar, Vstar))
      ((v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)), (0, 0)) = 0 := by
    rw [(hasFDerivAt_ksExtH0 α μ v V vstar Vstar).fderiv]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, real_inner_smul_left,
      inner_zero_right, ham_inner_self_mul_star_ofVec, mul_zero, add_zero]
  have hmap : HasFDerivAt
      (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ ((ksForward α c y.1.1, ksMomentum α c y.1.1 y.1.2), y.2.1))
      ((((ksForwardDeriv α c v).comp (ContinuousLinearMap.fst ℝ ℍ ℍ)).prod
          (ksMomentumFDeriv α c v V)).comp (ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ)) |>.prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℍ × ℍ) (ℝ × ℝ))))
      ((v, V), (vstar, Vstar)) := by
    have h1 := (ham_hasFDerivAt_ksMap α c hv V).comp ((v, V), (vstar, Vstar))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar))))
    exact h1.prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vstar, Vstar))).comp
        ((v, V), (vstar, Vstar))
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar)))))
  have hRcomp := hR.hasFDerivAt.comp ((v, V), (vstar, Vstar)) hmap
  have hmul := (ham_hasFDerivAt_ksRadius_ext α v V vstar Vstar).mul hRcomp
  have hP_dir : fderiv ℝ
      (ksExtPert α (fun v' V' t ↦ R (ksForward α c v') (ksMomentum α c v' V') t))
      ((v, V), (vstar, Vstar))
      ((v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)), (0, 0)) = 0 := by
    have hmul' : HasFDerivAt
        (ksExtPert α (fun v' V' t ↦ R (ksForward α c v') (ksMomentum α c v' V') t)) _
        ((v, V), (vstar, Vstar)) := hmul
    rw [hmul'.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      ksForwardDeriv_mul_star_ofVec, ksMomentumFDeriv_apply, ksMomentumDeriv_mul_star_ofVec,
      Prod.mk_zero_zero, map_zero, smul_eq_mul, mul_zero, zero_apply,
      real_inner_smul_left, ham_inner_self_mul_star_ofVec, add_zero]
  have hK_diff0 : DifferentiableAt ℝ (ksExtH0 α μ) ((v, V), (vstar, Vstar)) :=
    (hasFDerivAt_ksExtH0 α μ v V vstar Vstar).differentiableAt
  have hK_diffP : DifferentiableAt ℝ
      (ksExtPert α (fun v' V' t ↦ R (ksForward α c v') (ksMomentum α c v' V') t))
      ((v, V), (vstar, Vstar)) := hmul.differentiableAt
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hXJ]
  change -(fderiv ℝ (ksExtH0 α μ +
      ksExtPert α (fun v' V' t ↦ R (ksForward α c v') (ksMomentum α c v' V') t))
      ((v, V), (vstar, Vstar))
      ((v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)), (0, 0))) = 0
  rw [fderiv_add hK_diff0 hK_diffP, add_apply, hK0_dir, hP_dir, add_zero, neg_zero]

/-- Invariance of `ksBilinear c` along any integral curve of `ksExtHam` for an arbitrary
transformed Cartesian perturbation. -/
theorem ksBilinear_eq_of_transformed_pert (α μ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {γ : ℝ → (ℍ × ℍ) × (ℝ × ℝ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := ℍ)).extended.hamiltonianVectorField
        (ksExtHam α μ (fun v' V' tau ↦ R (ksForward α c v') (ksMomentum α c v' V') tau))
        (γ t)) s t)
    (hv : ∀ t ∈ s, (γ t).1.1 ≠ 0)
    (hR : ∀ t ∈ s, DifferentiableAt ℝ
      (fun z : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦ R z.1.1 z.1.2 z.2)
      ((ksForward α c (γ t).1.1, ksMomentum α c (γ t).1.1 (γ t).1.2), (γ t).2.1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    ksBilinear c (γ τ).1.1 (γ τ).1.2 = ksBilinear c (γ τ₀).1.1 (γ τ₀).1.2 := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun u ↦ ksBilinear c (γ u).1.1 (γ u).1.2) 0 s t := by
    intro t ht
    have hJ := ham_hasFDerivAt_ksBilinear_ext c (γ t).1.1 (γ t).1.2 (γ t).2.1 (γ t).2.2
    have hcomp := hJ.comp_hasDerivWithinAt t (hγ t ht)
    have hpb := poissonBracket_ksBilinear_ksExtHam_of_transformed α μ c (hv t ht)
      (γ t).2.1 (γ t).2.2 (hR t ht)
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hJ.fderiv] at hpb
    exact hcomp.congr_deriv hpb
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ ksBilinear c (γ u).1.1 (γ u).1.2) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hτ₀ hτ
  simpa [sub_eq_zero] using hmv

end SundmanExtended

/-! ### 3. 4D Isotropic Oscillator Invariants (§4.2.1) -/

section OscillatorInvariants

/-- Coordinate accessor `quatCoord q : Fin 4 → ℝ` via `Quaternion.finFourLinearEquiv.symm`. -/
@[expose]
def quatCoord (q : ℍ) : Fin 4 → ℝ := Quaternion.finFourLinearEquiv.symm q

/-- Explicit definition of `Papers.arxiv_1701_02147.quatCoord`. -/
theorem quatCoord_def (q : ℍ) : quatCoord q = Quaternion.finFourLinearEquiv.symm q := rfl

@[simp, grind =] theorem quatCoord_apply_zero (q : ℍ) : quatCoord q 0 = q.re := by
  rw [quatCoord_def, Quaternion.finFourLinearEquiv_symm_apply]; rfl
@[simp, grind =] theorem quatCoord_apply_one (q : ℍ) : quatCoord q 1 = q.imI := by
  rw [quatCoord_def, Quaternion.finFourLinearEquiv_symm_apply]; rfl
@[simp, grind =] theorem quatCoord_apply_two (q : ℍ) : quatCoord q 2 = q.imJ := by
  rw [quatCoord_def, Quaternion.finFourLinearEquiv_symm_apply]; rfl
@[simp, grind =] theorem quatCoord_apply_three (q : ℍ) : quatCoord q 3 = q.imK := by
  rw [quatCoord_def, Quaternion.finFourLinearEquiv_symm_apply]; rfl
@[simp, grind =] theorem quatCoord_zero : quatCoord 0 = 0 := by rw [quatCoord_def, map_zero]
@[simp, grind =] theorem quatCoord_add (q₁ q₂ : ℍ) :
    quatCoord (q₁ + q₂) = quatCoord q₁ + quatCoord q₂ := by
  rw [quatCoord_def, map_add, quatCoord_def, quatCoord_def]
@[simp, grind =] theorem quatCoord_neg (q : ℍ) : quatCoord (-q) = -quatCoord q := by
  rw [quatCoord_def, map_neg, quatCoord_def]
@[simp, grind =] theorem quatCoord_smul (s : ℝ) (q : ℍ) :
    quatCoord (s • q) = s • quatCoord q := by
  rw [quatCoord_def, map_smul, quatCoord_def]

/-- Orthonormal quaternion basis element `eⱼ` (`0 ≤ j ≤ 3`) in `ℍ`. -/
@[expose]
def quatBasis (j : Fin 4) : ℍ := Quaternion.finFourLinearEquiv (Pi.single j 1)

/-- Explicit definition of `Papers.arxiv_1701_02147.quatBasis`. -/
theorem quatBasis_def (j : Fin 4) :
    quatBasis j = Quaternion.finFourLinearEquiv (Pi.single j 1) := rfl

@[simp, grind =] theorem inner_quatBasis_left (j : Fin 4) (q : ℍ) :
    ⟪quatBasis j, q⟫ = quatCoord q j := by
  fin_cases j <;>
    simp [quatBasis_def, Quaternion.finFourLinearEquiv_apply, Quaternion.inner_def]

@[simp, grind =] theorem inner_quatBasis_right (q : ℍ) (j : Fin 4) :
    ⟪q, quatBasis j⟫ = quatCoord q j := by rw [real_inner_comm, inner_quatBasis_left]

@[simp, grind =] theorem quatCoord_quatBasis (i j : Fin 4) :
    quatCoord (quatBasis i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [quatBasis_def, Quaternion.finFourLinearEquiv_apply]

@[grind =] theorem inner_quatBasis_self (i j : Fin 4) :
    ⟪quatBasis i, quatBasis j⟫ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [quatBasis_def, Quaternion.finFourLinearEquiv_apply]

/-- Coordinate expansion of a quaternion `∑ j : Fin 4, quatCoord q j • quatBasis j = q`. -/
theorem sum_quatCoord_smul_quatBasis (q : ℍ) :
    ∑ j : Fin 4, quatCoord q j • quatBasis j = q := by
  rw [Fin.sum_univ_four]; ext <;> simp [quatBasis_def, Quaternion.finFourLinearEquiv_apply]

/-- Coordinate expansion of the real quaternion inner product. -/
theorem inner_eq_sum_quatCoord (u v : ℍ) :
    ⟪u, v⟫ = ∑ j : Fin 4, quatCoord u j * quatCoord v j := by
  rw [Fin.sum_univ_four, Quaternion.inner_def, QuaternionAlgebra.re_mul]
  simp [quatCoord_apply_zero, quatCoord_apply_one, quatCoord_apply_two, quatCoord_apply_three]

private lemma ham_hasFDerivAt_quatCoord_fst (j : Fin 4) (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ quatCoord p.1 j)
      ((innerSL ℝ (quatBasis j)).comp (ContinuousLinearMap.fst ℝ ℍ ℍ)) (v, V) :=
  ((innerSL ℝ (quatBasis j)).comp (ContinuousLinearMap.fst ℝ ℍ ℍ)).hasFDerivAt
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by simp)

private lemma ham_hasFDerivAt_quatCoord_snd (j : Fin 4) (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ quatCoord p.2 j)
      ((innerSL ℝ (quatBasis j)).comp (ContinuousLinearMap.snd ℝ ℍ ℍ)) (v, V) :=
  ((innerSL ℝ (quatBasis j)).comp (ContinuousLinearMap.snd ℝ ℍ ℍ)).hasFDerivAt
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by simp)

private lemma ham_poissonBracket_fst_ksExtH0 {F : ℍ × ℍ → ℝ} {α μ : ℝ} {v V a b : ℍ}
    (vstar Vstar : ℝ)
    (hF : HasFDerivAt F ((innerSL ℝ a).coprod (innerSL ℝ b)) (v, V)) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
        (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ F y.1) (ksExtH0 α μ) ((v, V), (vstar, Vstar)) =
      ⟪a, V⟫ - (8 * Vstar / α ^ 2) * ⟪b, v⟫ := by
  have hF_ext : HasFDerivAt (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ F y.1)
      (((innerSL ℝ a).coprod (innerSL ℝ b)).comp (ContinuousLinearMap.fst ℝ (ℍ × ℍ) (ℝ × ℝ)))
      ((v, V), (vstar, Vstar)) :=
    hF.comp ((v, V), (vstar, Vstar))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ × ℍ) (F := ℝ × ℝ) (p := ((v, V), (vstar, Vstar))))
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hF_ext.fderiv,
    hamiltonianVectorField_ksExtH0]
  simp [inner_neg_right, real_inner_smul_right, sub_eq_add_neg]

/-- Individual 1D oscillator energy `V_j ^ 2 / 2 + ω₀ ^ 2 * v_j ^ 2 / 2` for `j : Fin 4`. -/
@[expose]
noncomputable def oscEnergy0 (ω₀ : ℝ) (j : Fin 4) (v V : ℍ) : ℝ :=
  quatCoord V j ^ 2 / 2 + ω₀ ^ 2 * quatCoord v j ^ 2 / 2

/-- Explicit definition of `Papers.arxiv_1701_02147.oscEnergy0`. -/
theorem oscEnergy0_def (ω₀ : ℝ) (j : Fin 4) (v V : ℍ) :
    oscEnergy0 ω₀ j v V = quatCoord V j ^ 2 / 2 + ω₀ ^ 2 * quatCoord v j ^ 2 / 2 := rfl

/-- Decomposition of `ksExtH0` into four 1D oscillator energies when `ω₀ ^ 2 = 8 * V* / α ^ 2`. -/
theorem sum_oscEnergy0_sub_eq_ksExtH0 {α ω₀ Vstar : ℝ} (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2)
    (μ : ℝ) (v V : ℍ) (vstar : ℝ) :
    ∑ j : Fin 4, oscEnergy0 ω₀ j v V - 4 * μ / α = ksExtH0 α μ ((v, V), (vstar, Vstar)) := by
  rw [ksExtH0_def, inner_eq_sum_quatCoord V V, inner_eq_sum_quatCoord v v, Fin.sum_univ_four,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [oscEnergy0_def, hfreq]; ring

/-- Fréchet derivative of `oscEnergy0 ω₀ j` on `ℍ × ℍ`. -/
theorem hasFDerivAt_oscEnergy0 (ω₀ : ℝ) (j : Fin 4) (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ oscEnergy0 ω₀ j p.1 p.2)
      ((innerSL ℝ ((ω₀ ^ 2 * quatCoord v j) • quatBasis j)).coprod
        (innerSL ℝ (quatCoord V j • quatBasis j))) (v, V) := by
  have h1 := ((ham_hasFDerivAt_quatCoord_snd j v V).pow 2).mul_const (2 : ℝ)⁻¹
  have h2 := (((ham_hasFDerivAt_quatCoord_fst j v V).pow 2).const_mul (ω₀ ^ 2)).mul_const (2 : ℝ)⁻¹
  refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  · simp [oscEnergy0_def, div_eq_mul_inv]
  · simp; ring

/-- Mutual involution of the four 1D oscillator energies: `{Nᵢ, Nⱼ} = 0`. -/
theorem poissonBracket_oscEnergy0_oscEnergy0 (ω₀ : ℝ) (i j : Fin 4) (v V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).poissonBracket
        (fun p : ℍ × ℍ ↦ oscEnergy0 ω₀ i p.1 p.2)
        (fun p : ℍ × ℍ ↦ oscEnergy0 ω₀ j p.1 p.2) (v, V) = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_oscEnergy0 ω₀ i v V)
    (hasFDerivAt_oscEnergy0 ω₀ j v V)]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_quatBasis_self]
  rcases eq_or_ne i j with rfl | hij
  · simp; ring
  · simp [hij]

/-- Conservation of each oscillator energy `oscEnergy0 ω₀ j` under `ksExtH0`. -/
theorem poissonBracket_oscEnergy0_ksExtH0 {α ω₀ Vstar : ℝ}
    (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ) (j : Fin 4) (v V : ℍ) (vstar : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
        (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ oscEnergy0 ω₀ j y.1.1 y.1.2)
        (ksExtH0 α μ) ((v, V), (vstar, Vstar)) = 0 := by
  rw [ham_poissonBracket_fst_ksExtH0 vstar Vstar (hasFDerivAt_oscEnergy0 ω₀ j v V), ← hfreq]
  simp only [real_inner_smul_left, inner_quatBasis_left]
  ring

/-- Four-dimensional Fradkin tensor `Fᵢⱼ = (Vᵢ * Vⱼ) / ω₀ + ω₀ * vᵢ * vⱼ`. -/
@[expose]
noncomputable def fradkinTensor (ω₀ : ℝ) (i j : Fin 4) (v V : ℍ) : ℝ :=
  (quatCoord V i * quatCoord V j) / ω₀ + ω₀ * quatCoord v i * quatCoord v j

/-- Explicit definition of `Papers.arxiv_1701_02147.fradkinTensor`. -/
theorem fradkinTensor_def (ω₀ : ℝ) (i j : Fin 4) (v V : ℍ) :
    fradkinTensor ω₀ i j v V =
      (quatCoord V i * quatCoord V j) / ω₀ + ω₀ * quatCoord v i * quatCoord v j := rfl

/-- Symmetry of the Fradkin tensor `Fᵢⱼ = Fⱼᵢ`. -/
theorem fradkinTensor_comm (ω₀ : ℝ) (i j : Fin 4) (v V : ℍ) :
    fradkinTensor ω₀ i j v V = fradkinTensor ω₀ j i v V := by
  rw [fradkinTensor_def, fradkinTensor_def]; ring

/-- Diagonal entries of the Fradkin tensor equal `2 * oscEnergy0 ω₀ i v V / ω₀`. -/
theorem fradkinTensor_diag (ω₀ : ℝ) (i : Fin 4) (v V : ℍ) :
    fradkinTensor ω₀ i i v V = 2 * oscEnergy0 ω₀ i v V / ω₀ := by
  rw [fradkinTensor_def, oscEnergy0_def]
  by_cases hω : ω₀ = 0
  · subst hω; simp
  · field_simp [hω]

/-- Fréchet derivative of `fradkinTensor ω₀ i j` on `ℍ × ℍ`. -/
theorem hasFDerivAt_fradkinTensor (ω₀ : ℝ) (i j : Fin 4) (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ fradkinTensor ω₀ i j p.1 p.2)
      ((innerSL ℝ ((ω₀ * quatCoord v j) • quatBasis i +
          (ω₀ * quatCoord v i) • quatBasis j)).coprod
        (innerSL ℝ ((quatCoord V j / ω₀) • quatBasis i +
          (quatCoord V i / ω₀) • quatBasis j))) (v, V) := by
  have h1 := ((ham_hasFDerivAt_quatCoord_snd i v V).mul
    (ham_hasFDerivAt_quatCoord_snd j v V)).mul_const ω₀⁻¹
  have h2 := ((ham_hasFDerivAt_quatCoord_fst i v V).mul
    (ham_hasFDerivAt_quatCoord_fst j v V)).const_mul ω₀
  refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  · simp [fradkinTensor_def, div_eq_mul_inv, mul_assoc]
  · simp [div_eq_mul_inv]; ring

/-- Hamiltonian vector field generated by `fradkinTensor ω₀ i j` on `ℍ × ℍ`. -/
theorem hamiltonianVectorField_fradkinTensor (ω₀ : ℝ) (i j : Fin 4) (v V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).hamiltonianVectorField
        (fun p : ℍ × ℍ ↦ fradkinTensor ω₀ i j p.1 p.2) (v, V) =
      ((quatCoord V j / ω₀) • quatBasis i + (quatCoord V i / ω₀) • quatBasis j,
        -(ω₀ • (quatCoord v j • quatBasis i + quatCoord v i • quatBasis j))) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_fradkinTensor ω₀ i j v V)]
  apply Prod.ext
  · ext <;> simp
  · ext <;> simp <;> ring

/-- Conservation of `fradkinTensor ω₀ i j` under `ksExtH0` when `ω₀ ^ 2 = 8 * V* / α ^ 2`. -/
theorem poissonBracket_fradkinTensor_ksExtH0 {α ω₀ Vstar : ℝ}
    (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ) (i j : Fin 4) (v V : ℍ) (vstar : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
        (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ fradkinTensor ω₀ i j y.1.1 y.1.2)
        (ksExtH0 α μ) ((v, V), (vstar, Vstar)) = 0 := by
  rw [ham_poissonBracket_fst_ksExtH0 vstar Vstar (hasFDerivAt_fradkinTensor ω₀ i j v V), ← hfreq]
  simp only [inner_add_left, real_inner_smul_left, inner_quatBasis_left]
  field_simp; ring

/-- Four-dimensional angular momentum tensor `Lᵢⱼ = vᵢ * Vⱼ - vⱼ * Vᵢ`. -/
@[expose]
def angMomTensor (i j : Fin 4) (v V : ℍ) : ℝ :=
  quatCoord v i * quatCoord V j - quatCoord v j * quatCoord V i

/-- Explicit definition of `Papers.arxiv_1701_02147.angMomTensor`. -/
theorem angMomTensor_def (i j : Fin 4) (v V : ℍ) :
    angMomTensor i j v V = quatCoord v i * quatCoord V j - quatCoord v j * quatCoord V i := rfl

@[simp, grind =] theorem angMomTensor_self (i : Fin 4) (v V : ℍ) :
    angMomTensor i i v V = 0 := by rw [angMomTensor_def, sub_self]

/-- Antisymmetry of the 4D angular momentum tensor `Lᵢⱼ = -Lⱼᵢ`. -/
theorem angMomTensor_anticomm (i j : Fin 4) (v V : ℍ) :
    angMomTensor i j v V = -angMomTensor j i v V := by
  rw [angMomTensor_def, angMomTensor_def]; ring

/-- Fréchet derivative of `angMomTensor i j` on `ℍ × ℍ`. -/
theorem hasFDerivAt_angMomTensor (i j : Fin 4) (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ angMomTensor i j p.1 p.2)
      ((innerSL ℝ (quatCoord V j • quatBasis i - quatCoord V i • quatBasis j)).coprod
        (innerSL ℝ (-quatCoord v j • quatBasis i + quatCoord v i • quatBasis j))) (v, V) := by
  have h1 := ((ham_hasFDerivAt_quatCoord_fst i v V).mul
    (ham_hasFDerivAt_quatCoord_snd j v V)).sub
    ((ham_hasFDerivAt_quatCoord_fst j v V).mul (ham_hasFDerivAt_quatCoord_snd i v V))
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_); simp; ring

/-- Hamiltonian vector field generated by `angMomTensor i j` on `ℍ × ℍ`. -/
theorem hamiltonianVectorField_angMomTensor (i j : Fin 4) (v V : ℍ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).hamiltonianVectorField
        (fun p : ℍ × ℍ ↦ angMomTensor i j p.1 p.2) (v, V) =
      (-quatCoord v j • quatBasis i + quatCoord v i • quatBasis j,
        -quatCoord V j • quatBasis i + quatCoord V i • quatBasis j) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_angMomTensor i j v V)]
  ext <;> simp <;> ring

/-- Conservation of `angMomTensor i j` under `ksExtH0`. -/
theorem poissonBracket_angMomTensor_ksExtH0 (α μ : ℝ) (i j : Fin 4) (v V : ℍ)
    (vstar Vstar : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℍ)).extended.poissonBracket
        (fun y : (ℍ × ℍ) × (ℝ × ℝ) ↦ angMomTensor i j y.1.1 y.1.2)
        (ksExtH0 α μ) ((v, V), (vstar, Vstar)) = 0 := by
  rw [ham_poissonBracket_fst_ksExtH0 vstar Vstar (hasFDerivAt_angMomTensor i j v V)]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_quatBasis_left]
  ring

/-- Component expansion of `(quatWedge v V).vecPart` in terms of `angMomTensor`. -/
theorem vecPart_quatWedge_eq_angMomTensor (v V : ℍ) :
    (quatWedge v V).vecPart =
      WithLp.toLp 2
        ![angMomTensor 0 1 v V + angMomTensor 2 3 v V,
          angMomTensor 0 2 v V + angMomTensor 3 1 v V,
          angMomTensor 0 3 v V + angMomTensor 1 2 v V] := by
  rw [vecPart_quatWedge]
  ext i; fin_cases i <;> simp [angMomTensor_def, Quaternion.vecPart_def, cross_apply] <;> ring

/-- Component expansion of `(quatWedge (star v) (star V)).vecPart` in terms of `angMomTensor`. -/
theorem vecPart_quatWedge_star_star_eq_angMomTensor (v V : ℍ) :
    (quatWedge (star v) (star V)).vecPart =
      WithLp.toLp 2
        ![angMomTensor 1 0 v V + angMomTensor 2 3 v V,
          angMomTensor 2 0 v V + angMomTensor 3 1 v V,
          angMomTensor 3 0 v V + angMomTensor 1 2 v V] := by
  rw [quatWedge_star_star, Quaternion.vecPart_ofVec]
  ext i; fin_cases i <;> simp [angMomTensor_def, Quaternion.vecPart_def, cross_apply] <;> ring

/-- Component expansion of `ksBilinearVec v V` in terms of `angMomTensor`. -/
theorem ksBilinearVec_eq_angMomTensor (v V : ℍ) :
    ksBilinearVec v V =
      WithLp.toLp 2
        ![angMomTensor 1 0 v V + angMomTensor 2 3 v V,
          angMomTensor 2 0 v V + angMomTensor 3 1 v V,
          angMomTensor 3 0 v V + angMomTensor 1 2 v V] := by
  rw [ksBilinearVec_def, ksBilinearQuat_def, vecPart_quatWedge_star_star_eq_angMomTensor]

end OscillatorInvariants

/-! ### 4. Dynamical Role of `J · c` (§4.3) -/

section FiberModulation

/-- Fiber-modulating Hamiltonian `ℳ = ψ (v, V) * ksBilinear c v V`. -/
@[expose]
noncomputable def fiberModHam (ψ : ℍ × ℍ → ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) : ℝ :=
  ψ (v, V) * ksBilinear c v V

/-- Explicit definition of `Papers.arxiv_1701_02147.fiberModHam`. -/
theorem fiberModHam_def (ψ : ℍ × ℍ → ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    fiberModHam ψ c v V = ψ (v, V) * ksBilinear c v V := rfl

/-- Exact Fréchet derivative of `fiberModHam ψ c` on `ℍ × ℍ`. -/
theorem hasFDerivAt_fiberModHam {ψ : ℍ × ℍ → ℝ} (c : EuclideanSpace ℝ (Fin 3))
    {v V dvψ dVψ : ℍ}
    (hψ : HasFDerivAt ψ ((innerSL ℝ dvψ).coprod (innerSL ℝ dVψ)) (v, V)) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ fiberModHam ψ c p.1 p.2)
      ((innerSL ℝ (ψ (v, V) • (V * Quaternion.ofVec c) + ksBilinear c v V • dvψ)).coprod
        (innerSL ℝ (ψ (v, V) • (v * star (Quaternion.ofVec c)) + ksBilinear c v V • dVψ)))
      (v, V) := by
  refine (hψ.mul (hasFDerivAt_ksBilinear_inner c v V)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  simp; ring

/-- Off-manifold Hamiltonian vector field of `fiberModHam ψ c`. -/
theorem hamiltonianVectorField_fiberModHam {ψ : ℍ × ℍ → ℝ} (c : EuclideanSpace ℝ (Fin 3))
    {v V dvψ dVψ : ℍ}
    (hψ : HasFDerivAt ψ ((innerSL ℝ dvψ).coprod (innerSL ℝ dVψ)) (v, V)) :
    (TauCeti.stdSymplecticForm (V := ℍ)).hamiltonianVectorField
        (fun p : ℍ × ℍ ↦ fiberModHam ψ c p.1 p.2) (v, V) =
      ψ (v, V) • (v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)) +
        ksBilinear c v V • (dVψ, -dvψ) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_fiberModHam c hψ)]
  ext <;> simp [Quaternion.star_ofVec] <;> abel

/-- On `ksBilinear c v V = 0`, the Hamiltonian vector field of `fiberModHam ψ c` is
`ψ (v, V) • (v * star (ofVec c), V * star (ofVec c))`, even for non-constant `ψ`. -/
theorem hamiltonianVectorField_fiberModHam_of_ksBilinear_eq_zero {ψ : ℍ × ℍ → ℝ}
    (c : EuclideanSpace ℝ (Fin 3)) {v V : ℍ} (hψ : DifferentiableAt ℝ ψ (v, V))
    (hJ : ksBilinear c v V = 0) :
    (TauCeti.stdSymplecticForm (V := ℍ)).hamiltonianVectorField
        (fun p : ℍ × ℍ ↦ fiberModHam ψ c p.1 p.2) (v, V) =
      ψ (v, V) • (v * star (Quaternion.ofVec c), V * star (Quaternion.ofVec c)) := by
  have hgrad :
      HasFDerivAt (fun p : ℍ × ℍ ↦ fiberModHam ψ c p.1 p.2)
        ((innerSL ℝ (ψ (v, V) • (V * Quaternion.ofVec c))).coprod
          (innerSL ℝ (ψ (v, V) • (v * star (Quaternion.ofVec c))))) (v, V) := by
    refine (hψ.hasFDerivAt.mul (hasFDerivAt_ksBilinear_inner c v V)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      smul_eq_mul, hJ, zero_mul, add_zero, real_inner_smul_left]
    ring
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField hgrad]
  ext <;> simp [Quaternion.star_ofVec]

/-- Explicit fiber-flow solution (`‖c‖ = 1`, `ksBilinear c u U = 0`, `φ'(τ) = -ψ (v τ, V τ)`):
`v τ = u * ksFiberQuat c (φ τ)`, `V τ = U * ksFiberQuat c (φ τ)` satisfies `ksBilinear c = 0`,
solves Hamilton's equations for `fiberModHam ψ c`, and leaves physical `(x, X)` constant. -/
theorem ksFiberFlow_solves_fiberModHam {ψ : ℍ × ℍ → ℝ}
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {u U : ℍ} (hJ : ksBilinear c u U = 0)
    {φ : ℝ → ℝ} {τ : ℝ}
    (hφ : HasDerivAt φ (-ψ (u * ksFiberQuat c (φ τ), U * ksFiberQuat c (φ τ))) τ)
    (hψ : DifferentiableAt ℝ ψ (u * ksFiberQuat c (φ τ), U * ksFiberQuat c (φ τ))) :
    let v : ℝ → ℍ := fun t ↦ u * ksFiberQuat c (φ t)
    let V : ℝ → ℍ := fun t ↦ U * ksFiberQuat c (φ t)
    ksBilinear c (v τ) (V τ) = 0 ∧
      HasDerivAt (fun t ↦ (v t, V t))
        ((TauCeti.stdSymplecticForm (V := ℍ)).hamiltonianVectorField
          (fun p : ℍ × ℍ ↦ fiberModHam ψ c p.1 p.2) (v τ, V τ)) τ ∧
      (∀ α t, ksForward α c (v t) = ksForward α c u) ∧
      (∀ α t, ksMomentum α c (v t) (V t) = ksMomentum α c u U) := by
  intro v V
  have hJ_τ : ksBilinear c (v τ) (V τ) = 0 := by
    dsimp [v, V]; rw [ksBilinear_mul_ksFiberQuat hc, hJ]
  let coeCLM : ℝ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
    { toFun := ((↑) : ℝ → ℍ)
      map_add' := Quaternion.coe_add
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul] }
  have hcos : HasDerivAt (fun t ↦ (Real.cos (φ t) : ℍ))
      (((-Real.sin (φ τ)) * (-ψ (v τ, V τ)) : ℝ) : ℍ) τ :=
    (coeCLM.hasFDerivAt.comp_hasDerivAt τ ((Real.hasDerivAt_cos (φ τ)).comp τ hφ)).congr_deriv
      (by simp [coeCLM, v, V])
  have hsin : HasDerivAt (fun t ↦ Real.sin (φ t) • Quaternion.ofVec c)
      ((Real.cos (φ τ) * (-ψ (v τ, V τ))) • Quaternion.ofVec c) τ :=
    (((Real.hasDerivAt_sin (φ τ)).comp τ hφ).smul_const (Quaternion.ofVec c)).congr_deriv
      (by simp [v, V])
  have hc_sq : Quaternion.ofVec c * Quaternion.ofVec c = -1 := by
    rw [Quaternion.ofVec_mul_ofVec, real_inner_self_eq_norm_sq, hc, one_pow, cross_self,
      WithLp.toLp_zero, Quaternion.mkVec_def]; ext <;> simp
  have hfib_eq : (fun t ↦ ksFiberQuat c (φ t)) =
      fun t ↦ (Real.cos (φ t) : ℍ) + Real.sin (φ t) • Quaternion.ofVec c := by
    funext t; rw [ksFiberQuat_eq_mkVec, Quaternion.ofVec_def, Quaternion.mkVec_def]; ext <;> simp
  have hfib_mul : ksFiberQuat c (φ τ) * star (Quaternion.ofVec c) =
      (Real.sin (φ τ) : ℍ) - Real.cos (φ τ) • Quaternion.ofVec c := by
    have hq : ksFiberQuat c (φ τ) =
        (Real.cos (φ τ) : ℍ) + Real.sin (φ τ) • Quaternion.ofVec c := congrFun hfib_eq τ
    rw [hq, Quaternion.star_ofVec, mul_neg, add_mul, Quaternion.coe_mul_eq_smul,
      Algebra.smul_mul_assoc, hc_sq]
    ext <;> simp
  have hfib_deriv_eq :
      ((((-Real.sin (φ τ)) * (-ψ (v τ, V τ)) : ℝ) : ℍ) +
          (Real.cos (φ τ) * (-ψ (v τ, V τ))) • Quaternion.ofVec c) =
        ψ (v τ, V τ) • (ksFiberQuat c (φ τ) * star (Quaternion.ofVec c)) := by
    rw [hfib_mul]; ext <;> simp <;> ring
  have hfib : HasDerivAt (fun t ↦ ksFiberQuat c (φ t))
      (ψ (v τ, V τ) • (ksFiberQuat c (φ τ) * star (Quaternion.ofVec c))) τ := by
    rw [hfib_eq]; exact (hcos.add hsin).congr_deriv hfib_deriv_eq
  have hv_deriv : HasDerivAt v (ψ (v τ, V τ) • (v τ * star (Quaternion.ofVec c))) τ :=
    ((hasDerivAt_const τ u).mul hfib).congr_deriv (by simp [v, mul_assoc])
  have hV_deriv : HasDerivAt V (ψ (v τ, V τ) • (V τ * star (Quaternion.ofVec c))) τ :=
    ((hasDerivAt_const τ U).mul hfib).congr_deriv (by simp [V, mul_assoc])
  refine ⟨hJ_τ, ?_, fun α t ↦ ksForward_mul_ksFiberQuat hc α u (φ t),
    fun α t ↦ ksMomentum_mul_ksFiberQuat hc α u U (φ t)⟩
  rw [hamiltonianVectorField_fiberModHam_of_ksBilinear_eq_zero c hψ hJ_τ]
  exact hv_deriv.prodMk hV_deriv

/-- On `ksBilinear c v V = 0`, any differentiable transformed Cartesian observable
`f ∘ (ksForward α c, ksMomentum α c)` Poisson-commutes with `fiberModHam ψ c`. -/
theorem poissonBracket_comp_ksMap_fiberModHam (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {ψ : ℍ × ℍ → ℝ} {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {v V : ℍ} (hv : v ≠ 0) (hJ : ksBilinear c v V = 0) (hψ : DifferentiableAt ℝ ψ (v, V))
    (hf : DifferentiableAt ℝ f (ksForward α c v, ksMomentum α c v V)) :
    (TauCeti.stdSymplecticForm (V := ℍ)).poissonBracket
        (fun p : ℍ × ℍ ↦ f (ksForward α c p.1, ksMomentum α c p.1 p.2))
        (fun p : ℍ × ℍ ↦ fiberModHam ψ c p.1 p.2) (v, V) = 0 := by
  have hcomp : HasFDerivAt (fun p : ℍ × ℍ ↦ f (ksForward α c p.1, ksMomentum α c p.1 p.2))
      ((fderiv ℝ f (ksForward α c v, ksMomentum α c v V)).comp
        (((ksForwardDeriv α c v).comp (ContinuousLinearMap.fst ℝ ℍ ℍ)).prod
          (ksMomentumFDeriv α c v V))) (v, V) :=
    hf.hasFDerivAt.comp (v, V) (ham_hasFDerivAt_ksMap α c hv V)
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hcomp.fderiv,
    hamiltonianVectorField_fiberModHam_of_ksBilinear_eq_zero c hψ hJ]
  simp only [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ksForwardDeriv_mul_star_ofVec, ksMomentumFDeriv_apply,
    ksMomentumDeriv_mul_star_ofVec, Prod.mk_zero_zero, map_zero, smul_zero]

end FiberModulation

end Papers.arxiv_1701_02147
