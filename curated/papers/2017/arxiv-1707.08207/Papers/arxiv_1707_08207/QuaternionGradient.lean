module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Lan, Wei Liu, "A Fully
   Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays", arXiv:1707.08207 (v1),
   https://arxiv.org/abs/1707.08207. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import PaperLib.LinearAlgebra.NoncommMatrix.Basic
public import Papers.arxiv_1707_08207.ArrayModel

/-!
# Quaternion Conjugate Gradient Operator and Capon Lagrangian Derivation

Formalizes the Appendix (Eqs. (23)–(41)) and Eqs. (14)–(16) of Section III.A from Xiang Lan and
Wei Liu, *A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays*
(`arXiv:1707.08207v1`).

## Main declarations

* `Papers.arxiv_1707_08207.quatConjGrad`: Generalized quaternion gradient operator
  `∇_{w*} g(w)` defined coordinatewise via the real Fréchet derivative (Appendix Eqs. (23)–(24)).
* `Papers.arxiv_1707_08207.quatConjGrad_leftStarInner`: Gradient identity
  `∇_{w*} (wᴴ C λᴴ) = Re(C λᴴ)` (Appendix Eq. (28)).
* `Papers.arxiv_1707_08207.quatConjGrad_rightInner`: Gradient identity
  `∇_{w*} (λ Cᴴ w) = -(1/2) (C λᴴ)*` (Appendix Eq. (32)).
* `Papers.arxiv_1707_08207.quatConjGrad_hermitianQuad`: Gradient identity
  `∇_{w*} (wᴴ R w) = (1/2) R w` for Hermitian `R` (Appendix Eq. (37)).
* `Papers.arxiv_1707_08207.caponLagrangian`,
  `Papers.arxiv_1707_08207.quatConjGrad_caponLagrangian`: Capon Lagrangian and its gradient
  `∇_{w*} l(w, λ) = (1/2) (R w + C λᴴ)` (Eqs. (14)–(15) and Appendix Eq. (38)).
* `Papers.arxiv_1707_08207.fullQCaponOptWeight`,
  `Papers.arxiv_1707_08207.capon_stationary_iff`: Optimal full Q-Capon weight vector
  `w_opt = R⁻¹ C (Cᴴ R⁻¹ C)⁻¹ fᴴ` and characterization of Lagrangian stationarity
  (Eq. (16) and Appendix Eqs. (38)–(41)).

## Source correspondence

* Appendix Eqs. (23)–(24) (lines 403–412): `quatConjGrad`, `quatConjGrad_apply`.
* Appendix Eqs. (26)–(28) (lines 420–447): `quatConjGrad_leftStarInner`.
* Appendix Eqs. (29)–(32) (lines 450–478): `quatConjGrad_rightInner`.
* Appendix Eqs. (33)–(37) (lines 480–524): `quatConjGrad_hermitianQuad`.
* Section III.A Eqs. (14)–(16) and Appendix Eqs. (38)–(41) (lines 221–245, 526–549):
  `caponLagrangian`, `quatConjGrad_caponLagrangian`, `fullQCaponOptWeight`, `capon_stationary_iff`.

## Formalization notes

* In the Appendix, Eqs. (39)–(40) (lines 536 and 541), cancelling `1/2` in
  `(1/2)(R w + C λᴴ) = 0` (Eq. (38), line 529) gives `w = -R⁻¹ C λᴴ` and
  `λ = -f (Cᴴ R⁻¹ C)⁻¹` (rather than `w = -2 R⁻¹ C λᴴ` and `λ = -(1/2) f (Cᴴ R⁻¹ C)⁻¹`); the two
  reciprocal scalar factors cancel so the final expression for `w_opt` in Eq. (41) (line 547,
  matching Eq. (16); `fullQCaponOptWeight`) is unchanged.
-/

@[expose] public section

namespace Papers.arxiv_1707_08207

open Quaternion Matrix

private lemma mul_rcInv_of_isRcNonsingular {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ} (hA : A.IsRcNonsingular) : A * A.rcInv = 1 :=
  (Matrix.rcMul_eq_mul A A.rcInv).symm.trans hA.rcMul_rcInv

private lemma rcInv_mul_of_isRcNonsingular {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ} (hA : A.IsRcNonsingular) : A.rcInv * A = 1 :=
  (Matrix.rcMul_eq_mul A.rcInv A).symm.trans hA.rcInv_rcMul

/-- Quaternion conjugation `q ↦ star q` as a continuous `ℝ`-linear map `ℍ →L[ℝ] ℍ`. -/
noncomputable def quatStarCLM : ℍ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q ↦ by simp }
    1 (fun q ↦ by simp)

@[simp] theorem quatStarCLM_apply (q : ℍ) : quatStarCLM q = star q := rfl

/-- Fundamental quaternion real-part projection identity used in Appendix Eq. (28):
`(1/4) (q - i q i - j q j - k q k) = Re(q)`. -/
theorem quat_re_proj_identity (q : ℍ) :
    (1 / 4 : ℝ) • (q + (-unitI * q * unitI) + (-unitJ * q * unitJ) + (-unitK * q * unitK)) =
      (q.re : ℍ) := by
  ext <;> simp; ring

/-- Fundamental quaternion conjugate-scaling identity used in Appendix Eq. (32):
`(1/4) (α + α i^2 + α j^2 + α k^2) = -(1/2) α`. -/
theorem quat_conj_proj_identity (α : ℍ) :
    (1 / 4 : ℝ) • (α + α * unitI * unitI + α * unitJ * unitJ + α * unitK * unitK) =
      -(1 / 2 : ℝ) • α := by
  ext <;> simp <;> ring

/-- Combination identity `Re(z) - (1/2) z* = (1/2) z` used in Appendix Eq. (37). -/
theorem quat_re_sub_half_star (z : ℍ) :
    (z.re : ℍ) + -(1 / 2 : ℝ) • star z = (1 / 2 : ℝ) • z := by
  ext <;> simp; ring

/-- Generalized quaternion conjugate gradient `∇_{w*} g(w)` of a real-differentiable scalar
quaternion function `g : (Fin N → ℍ) → ℍ`, defined coordinatewise by
`∇_{w_n*} g(w) = (1/4) (Dg(w)(e_n) + Dg(w)(i e_n) i + Dg(w)(j e_n) j + Dg(w)(k e_n) k)`
(Appendix Eqs. (23)–(24)). -/
noncomputable def quatConjGrad {N : ℕ} (g : (Fin N → ℍ) → ℍ) (w : Fin N → ℍ) : Fin N → ℍ :=
  fun n ↦ (1 / 4 : ℝ) •
    (fderiv ℝ g w (Pi.single n 1) +
     fderiv ℝ g w (Pi.single n unitI) * unitI +
     fderiv ℝ g w (Pi.single n unitJ) * unitJ +
     fderiv ℝ g w (Pi.single n unitK) * unitK)

theorem quatConjGrad_apply {N : ℕ} (g : (Fin N → ℍ) → ℍ) (w : Fin N → ℍ) (n : Fin N) :
    quatConjGrad g w n = (1 / 4 : ℝ) •
      (fderiv ℝ g w (Pi.single n 1) +
       fderiv ℝ g w (Pi.single n unitI) * unitI +
       fderiv ℝ g w (Pi.single n unitJ) * unitJ +
       fderiv ℝ g w (Pi.single n unitK) * unitK) := rfl

/-- Linearity of `quatConjGrad` under addition of real-differentiable functions. -/
theorem quatConjGrad_add {N : ℕ} {g₁ g₂ : (Fin N → ℍ) → ℍ} {w : Fin N → ℍ}
    (hg₁ : DifferentiableAt ℝ g₁ w) (hg₂ : DifferentiableAt ℝ g₂ w) :
    quatConjGrad (fun x ↦ g₁ x + g₂ x) w = quatConjGrad g₁ w + quatConjGrad g₂ w := by
  funext n
  have hf : fderiv ℝ (fun x ↦ g₁ x + g₂ x) w = fderiv ℝ g₁ w + fderiv ℝ g₂ w :=
    fderiv_add hg₁ hg₂
  simp only [quatConjGrad_apply, Pi.add_apply, hf, add_apply]
  rw [← smul_add]
  congr 1
  simp only [add_mul]
  abel

/-- Vanishing of `quatConjGrad` on constant functions. -/
@[simp] theorem quatConjGrad_const {N : ℕ} (c : ℍ) (w : Fin N → ℍ) :
    quatConjGrad (fun _ : Fin N → ℍ ↦ c) w = 0 := by
  funext n
  simp [quatConjGrad_apply]

/-- Continuous `ℝ`-linear functional `w ↦ ∑ n, star (w n) * a n = (wᴴ * a)_{0,0}`. -/
noncomputable def leftStarInnerCLM {N : ℕ} (a : Fin N → ℍ) : (Fin N → ℍ) →L[ℝ] ℍ :=
  ∑ n : Fin N,
    ((ContinuousLinearMap.mul ℝ ℍ).flip (a n)).comp
      (quatStarCLM.comp (ContinuousLinearMap.proj n))

@[simp] theorem leftStarInnerCLM_apply {N : ℕ} (a w : Fin N → ℍ) :
    leftStarInnerCLM a w = ∑ n : Fin N, star (w n) * a n := by
  simp [leftStarInnerCLM]

/-- Continuous `ℝ`-linear functional `w ↦ ∑ n, star (a n) * w n = (aᴴ * w)_{0,0}`. -/
noncomputable def rightInnerCLM {N : ℕ} (a : Fin N → ℍ) : (Fin N → ℍ) →L[ℝ] ℍ :=
  ∑ n : Fin N,
    (ContinuousLinearMap.mul ℝ ℍ (star (a n))).comp (ContinuousLinearMap.proj n)

@[simp] theorem rightInnerCLM_apply {N : ℕ} (a w : Fin N → ℍ) :
    rightInnerCLM a w = ∑ n : Fin N, star (a n) * w n := by
  simp [rightInnerCLM]

/-- Continuous `ℝ`-bilinear Hermitian/general quadratic form
`B_R(u, v) = ∑ m, ∑ l, star (u m) * R m l * v l`. -/
noncomputable def quadBilinearCLM {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ) :
    (Fin N → ℍ) →L[ℝ] (Fin N → ℍ) →L[ℝ] ℍ :=
  ∑ m : Fin N, ∑ l : Fin N,
    (((ContinuousLinearMap.mul ℝ ℍ).comp
      (((ContinuousLinearMap.mul ℝ ℍ).flip (R m l)).comp
        (quatStarCLM.comp (ContinuousLinearMap.proj m)))).flip.comp
      (ContinuousLinearMap.proj l)).flip

@[simp] theorem quadBilinearCLM_apply {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ)
    (u v : Fin N → ℍ) :
    quadBilinearCLM R u v = ∑ m : Fin N, ∑ l : Fin N, star (u m) * R m l * v l := by
  simp [quadBilinearCLM]

/-- **Appendix Eq. (28)**: `∇_{w*} (wᴴ C λᴴ) = Re(C λᴴ)`. -/
theorem quatConjGrad_leftStarInner {N : ℕ} (a w : Fin N → ℍ) :
    quatConjGrad (fun x ↦ leftStarInnerCLM a x) w = fun n ↦ ((a n).re : ℍ) := by
  funext n
  have hf : fderiv ℝ (fun x ↦ leftStarInnerCLM a x) w = leftStarInnerCLM a :=
    (leftStarInnerCLM a).fderiv
  have heval : ∀ q : ℍ, leftStarInnerCLM a (Pi.single n q) = star q * a n := by
    intro q
    simp [leftStarInnerCLM_apply, Pi.single_apply, apply_ite star]
  have hsi : star unitI = -unitI := by ext <;> simp
  have hsj : star unitJ = -unitJ := by ext <;> simp
  have hsk : star unitK = -unitK := by ext <;> simp
  simp only [quatConjGrad_apply, hf, heval, star_one, one_mul, hsi, hsj, hsk]
  exact quat_re_proj_identity (a n)

/-- **Appendix Eq. (32)**: `∇_{w*} (λ Cᴴ w) = -(1/2) (C λᴴ)*`. -/
theorem quatConjGrad_rightInner {N : ℕ} (a w : Fin N → ℍ) :
    quatConjGrad (fun x ↦ rightInnerCLM a x) w = fun n ↦ -(1 / 2 : ℝ) • star (a n) := by
  funext n
  have hf : fderiv ℝ (fun x ↦ rightInnerCLM a x) w = rightInnerCLM a :=
    (rightInnerCLM a).fderiv
  have heval : ∀ q : ℍ, rightInnerCLM a (Pi.single n q) = star (a n) * q := by
    intro q
    simp [rightInnerCLM_apply, Pi.single_apply]
  simp only [quatConjGrad_apply, hf, heval, mul_one]
  exact quat_conj_proj_identity (star (a n))

private lemma hasFDerivAt_quadBilinearCLM_diag {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ)
    (w : Fin N → ℍ) :
    HasFDerivAt (fun x ↦ quadBilinearCLM R x x)
      (((quadBilinearCLM R).isBoundedBilinearMap.deriv (w, w)).comp
        ((ContinuousLinearMap.id ℝ (Fin N → ℍ)).prod
          (ContinuousLinearMap.id ℝ (Fin N → ℍ)))) w := by
  let f : (Fin N → ℍ) × (Fin N → ℍ) → ℍ := fun p ↦ quadBilinearCLM R p.1 p.2
  have hb : HasFDerivAt f ((quadBilinearCLM R).isBoundedBilinearMap.deriv (w, w))
      ((fun x : Fin N → ℍ ↦ (x, x)) w) :=
    (quadBilinearCLM R).isBoundedBilinearMap.hasFDerivAt (w, w)
  have hg : HasFDerivAt (fun x : Fin N → ℍ ↦ (x, x))
      ((ContinuousLinearMap.id ℝ (Fin N → ℍ)).prod
        (ContinuousLinearMap.id ℝ (Fin N → ℍ))) w :=
    (hasFDerivAt_id w).prodMk (hasFDerivAt_id w)
  exact HasFDerivAt.comp (f := fun x : Fin N → ℍ ↦ (x, x)) w hb hg

/-- Fréchet derivative of the quadratic form `w ↦ wᴴ R w` for a Hermitian matrix `R = Rᴴ`. -/
theorem fderiv_quadForm_of_hermitian {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (w : Fin N → ℍ) :
    fderiv ℝ (fun x ↦ quadBilinearCLM R x x) w =
      leftStarInnerCLM (R *ᵥ w) + rightInnerCLM (R *ᵥ w) := by
  rw [(hasFDerivAt_quadBilinearCLM_diag R w).fderiv]
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, IsBoundedBilinearMap.deriv_apply,
    add_apply, quadBilinearCLM_apply, leftStarInnerCLM_apply, rightInnerCLM_apply,
    Matrix.mulVec, dotProduct]
  have h1 : ∑ m : Fin N, ∑ l : Fin N, star (h m) * R m l * w l =
      ∑ m : Fin N, star (h m) * ∑ l : Fin N, R m l * w l := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
  have h2 : ∑ m : Fin N, ∑ l : Fin N, star (w m) * R m l * h l =
      ∑ l : Fin N, star (∑ m : Fin N, R l m * w m) * h l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hRml : R m l = star (R l m) := by
      have h' := congr_fun (congr_fun hR m) l
      simpa [Matrix.conjTranspose_apply] using h'.symm
    rw [hRml, star_mul]
  rw [h1, h2, add_comm]

/-- **Appendix Eq. (37)**: for Hermitian `R = Rᴴ`,
`∇_{w*} (wᴴ R w) = (1/2) R w`. -/
theorem quatConjGrad_hermitianQuad {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (w : Fin N → ℍ) :
    quatConjGrad (fun x ↦ quadBilinearCLM R x x) w = fun n ↦ (1 / 2 : ℝ) • (R *ᵥ w) n := by
  funext n
  have hf := fderiv_quadForm_of_hermitian hR w
  have hf1 := (leftStarInnerCLM (R *ᵥ w)).fderiv (x := w)
  have hf2 := (rightInnerCLM (R *ᵥ w)).fderiv (x := w)
  have hg1 := congr_fun (quatConjGrad_leftStarInner (R *ᵥ w) w) n
  have hg2 := congr_fun (quatConjGrad_rightInner (R *ᵥ w) w) n
  simp only [quatConjGrad_apply, hf, hf1, hf2, add_apply] at hg1 hg2 ⊢
  calc
    (1 / 4 : ℝ) •
        (leftStarInnerCLM (R *ᵥ w) (Pi.single n 1) +
          rightInnerCLM (R *ᵥ w) (Pi.single n 1) +
        (leftStarInnerCLM (R *ᵥ w) (Pi.single n unitI) +
          rightInnerCLM (R *ᵥ w) (Pi.single n unitI)) * unitI +
        (leftStarInnerCLM (R *ᵥ w) (Pi.single n unitJ) +
          rightInnerCLM (R *ᵥ w) (Pi.single n unitJ)) * unitJ +
        (leftStarInnerCLM (R *ᵥ w) (Pi.single n unitK) +
          rightInnerCLM (R *ᵥ w) (Pi.single n unitK)) * unitK)
        = (1 / 4 : ℝ) •
            (leftStarInnerCLM (R *ᵥ w) (Pi.single n 1) +
             leftStarInnerCLM (R *ᵥ w) (Pi.single n unitI) * unitI +
             leftStarInnerCLM (R *ᵥ w) (Pi.single n unitJ) * unitJ +
             leftStarInnerCLM (R *ᵥ w) (Pi.single n unitK) * unitK) +
          (1 / 4 : ℝ) •
            (rightInnerCLM (R *ᵥ w) (Pi.single n 1) +
             rightInnerCLM (R *ᵥ w) (Pi.single n unitI) * unitI +
             rightInnerCLM (R *ᵥ w) (Pi.single n unitJ) * unitJ +
             rightInnerCLM (R *ᵥ w) (Pi.single n unitK) * unitK) := by
          rw [← smul_add]
          congr 1
          simp only [add_mul]
          abel
    _ = ((R *ᵥ w) n).re + -(1 / 2 : ℝ) • star ((R *ᵥ w) n) := by
          rw [hg1, hg2]
    _ = (1 / 2 : ℝ) • (R *ᵥ w) n :=
          quat_re_sub_half_star ((R *ᵥ w) n)

/-- Convert a vector `w : Fin N → ℍ` to an `N × 1` column matrix. -/
def vecToCol {N : ℕ} (w : Fin N → ℍ) : Matrix (Fin N) (Fin 1) ℍ :=
  Matrix.of fun n _ ↦ w n

@[simp] theorem vecToCol_apply {N : ℕ} (w : Fin N → ℍ) (n : Fin N) (j : Fin 1) :
    vecToCol w n j = w n := rfl

/-- Lagrangian function `l(w, λ) = wᴴ R w + (wᴴ C - f) λᴴ + λ (Cᴴ w - fᴴ)` (Eq. (14)). -/
noncomputable def caponLagrangian {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ)
    (C : Matrix (Fin N) (Fin 2) ℍ) (f : Matrix (Fin 1) (Fin 2) ℍ)
    (w : Fin N → ℍ) (lam : Matrix (Fin 1) (Fin 2) ℍ) : ℍ :=
  ((vecToCol w)ᴴ * R * vecToCol w +
    ((vecToCol w)ᴴ * C - f) * lamᴴ +
    lam * (Cᴴ * vecToCol w - fᴴ)) 0 0

theorem caponLagrangian_eq_clm {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ)
    (C : Matrix (Fin N) (Fin 2) ℍ) (f : Matrix (Fin 1) (Fin 2) ℍ)
    (w : Fin N → ℍ) (lam : Matrix (Fin 1) (Fin 2) ℍ) :
    caponLagrangian R C f w lam =
      quadBilinearCLM R w w +
        (leftStarInnerCLM (fun n ↦ (C * lamᴴ) n 0) w - (f * lamᴴ) 0 0) +
        (rightInnerCLM (fun n ↦ (C * lamᴴ) n 0) w - (lam * fᴴ) 0 0) := by
  simp only [caponLagrangian, Matrix.add_apply, Matrix.sub_apply,
    Matrix.sub_mul, Matrix.mul_sub, quadBilinearCLM_apply, leftStarInnerCLM_apply,
    rightInnerCLM_apply, Matrix.mul_apply, vecToCol_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul,
    Finset.sum_add_distrib, mul_assoc, star_add, star_mul, star_star]
  rw [Finset.sum_comm (f := fun j x ↦ star (w x) * (R x j * w j))]

/-- **Eq. (15) and Appendix Eq. (38)**: for Hermitian `R = Rᴴ`,
`∇_{w*} l(w, λ) = (1/2) (R w + C λᴴ)`. -/
theorem quatConjGrad_caponLagrangian {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (C : Matrix (Fin N) (Fin 2) ℍ) (f : Matrix (Fin 1) (Fin 2) ℍ)
    (w : Fin N → ℍ) (lam : Matrix (Fin 1) (Fin 2) ℍ) :
    quatConjGrad (fun x ↦ caponLagrangian R C f x lam) w =
      fun n ↦ (1 / 2 : ℝ) • ((R *ᵥ w) n + (C * lamᴴ) n 0) := by
  let g₁ : (Fin N → ℍ) → ℍ := fun x ↦ quadBilinearCLM R x x
  let g₂ : (Fin N → ℍ) → ℍ := fun x ↦ leftStarInnerCLM (fun n ↦ (C * lamᴴ) n 0) x
  let g₃ : (Fin N → ℍ) → ℍ := fun x ↦ rightInnerCLM (fun n ↦ (C * lamᴴ) n 0) x
  let g₄ : (Fin N → ℍ) → ℍ := fun _ ↦ -((f * lamᴴ) 0 0 + (lam * fᴴ) 0 0)
  have heq : (fun x ↦ caponLagrangian R C f x lam) =
      fun x ↦ (g₁ + g₂) x + (g₃ + g₄) x := by
    funext x
    simp only [g₁, g₂, g₃, g₄, Pi.add_apply, caponLagrangian_eq_clm]
    abel
  have hd_quad : DifferentiableAt ℝ g₁ w :=
    (hasFDerivAt_quadBilinearCLM_diag R w).differentiableAt
  have hd_left : DifferentiableAt ℝ g₂ w :=
    (leftStarInnerCLM _).differentiableAt
  have hd_right : DifferentiableAt ℝ g₃ w :=
    (rightInnerCLM _).differentiableAt
  have hd_const : DifferentiableAt ℝ g₄ w :=
    differentiableAt_const _
  rw [heq, quatConjGrad_add (hd_quad.add hd_left) (hd_right.add hd_const)]
  change quatConjGrad (fun x ↦ g₁ x + g₂ x) w + quatConjGrad (fun x ↦ g₃ x + g₄ x) w = _
  rw [quatConjGrad_add hd_quad hd_left, quatConjGrad_add hd_right hd_const]
  simp only [g₁, g₂, g₃, g₄, quatConjGrad_const, add_zero,
    quatConjGrad_hermitianQuad hR w,
    quatConjGrad_leftStarInner _ w,
    quatConjGrad_rightInner _ w]
  funext n
  simp only [Pi.add_apply]
  rw [add_assoc]
  have hcomb := quat_re_sub_half_star ((C * lamᴴ) n 0)
  calc
    (1 / 2 : ℝ) • (R *ᵥ w) n +
        ((((C * lamᴴ) n 0).re : ℍ) + -(1 / 2 : ℝ) • star ((C * lamᴴ) n 0))
        = (1 / 2 : ℝ) • (R *ᵥ w) n + (1 / 2 : ℝ) • (C * lamᴴ) n 0 := by
          rw [hcomb]
    _ = (1 / 2 : ℝ) • ((R *ᵥ w) n + (C * lamᴴ) n 0) :=
          (smul_add _ _ _).symm

/-- **Optimal Full Q-Capon Weight Vector** (Eq. (16) and Appendix Eq. (41)):
`w_opt = R⁻¹ C (Cᴴ R⁻¹ C)⁻¹ fᴴ`, defined using the two-sided non-commutative matrix inverse
`Matrix.rcInv` over `ℍ`. -/
noncomputable def fullQCaponOptWeight {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ)
    (C : Matrix (Fin N) (Fin 2) ℍ) (f : Matrix (Fin 1) (Fin 2) ℍ) :
    Matrix (Fin N) (Fin 1) ℍ :=
  R.rcInv * C * (Cᴴ * R.rcInv * C).rcInv * fᴴ

theorem fullQCaponOptWeight_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ)
    (C : Matrix (Fin N) (Fin 2) ℍ) (f : Matrix (Fin 1) (Fin 2) ℍ) :
    fullQCaponOptWeight R C f = R.rcInv * C * (Cᴴ * R.rcInv * C).rcInv * fᴴ := rfl

/-- If `R` is Hermitian (`Rᴴ = R`) and row-by-column nonsingular, then `R.rcInv` is also
Hermitian (`(R.rcInv)ᴴ = R.rcInv`). -/
theorem conjTranspose_rcInv_of_hermitian {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (hR_ns : R.IsRcNonsingular) :
    R.rcInvᴴ = R.rcInv := by
  refine Matrix.eq_rcInv_of_rcMul_eq_one ?_ ?_
  · have h1 : (R.rcInv * R)ᴴ = 1 := by
      rw [rcInv_mul_of_isRcNonsingular hR_ns, Matrix.conjTranspose_one]
    rwa [Matrix.conjTranspose_mul, hR, ← Matrix.rcMul_eq_mul] at h1
  · have h2 : (R * R.rcInv)ᴴ = 1 := by
      rw [mul_rcInv_of_isRcNonsingular hR_ns, Matrix.conjTranspose_one]
    rwa [Matrix.conjTranspose_mul, hR, ← Matrix.rcMul_eq_mul] at h2

/-- **Lagrangian Stationarity Equivalence** (Eqs. (14)–(16) and Appendix Eqs. (38)–(41)):
when `R` is Hermitian and nonsingular and `Cᴴ R⁻¹ C` is nonsingular, `(w, λ)` satisfies the
quaternion gradient stationarity condition `∇_{w*} l(w, λ) = 0` and linear constraint `wᴴ C = f`
if and only if `λ = -f (Cᴴ R⁻¹ C)⁻¹` and `w = fullQCaponOptWeight R C f`. -/
theorem capon_stationary_iff {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (hR_ns : R.IsRcNonsingular)
    {C : Matrix (Fin N) (Fin 2) ℍ} {f : Matrix (Fin 1) (Fin 2) ℍ}
    (hG_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular)
    (w : Fin N → ℍ) (lam : Matrix (Fin 1) (Fin 2) ℍ) :
    (quatConjGrad (fun x ↦ caponLagrangian R C f x lam) w = 0 ∧
      (vecToCol w)ᴴ * C = f) ↔
    (lam = -(f * (Cᴴ * R.rcInv * C).rcInv) ∧
      vecToCol w = fullQCaponOptWeight R C f) := by
  have hRinv_herm := conjTranspose_rcInv_of_hermitian hR hR_ns
  have hG_herm : (Cᴴ * R.rcInv * C)ᴴ = Cᴴ * R.rcInv * C := by
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRinv_herm,
      Matrix.mul_assoc]
  have hGinv_herm := conjTranspose_rcInv_of_hermitian hG_herm hG_ns
  have hhalf : ∀ q : ℍ, (1 / 2 : ℝ) • q = 0 ↔ q = 0 := by
    intro q
    constructor
    · intro h
      have h2 := congrArg ((2 : ℝ) • ·) h
      simpa [smul_smul] using h2
    · rintro rfl; simp
  have hgrad_iff : quatConjGrad (fun x ↦ caponLagrangian R C f x lam) w = 0 ↔
      R * vecToCol w + C * lamᴴ = 0 := by
    rw [quatConjGrad_caponLagrangian hR C f w lam, funext_iff]
    simp only [Pi.zero_apply, hhalf]
    constructor
    · intro h
      refine Matrix.ext fun n j ↦ ?_
      fin_cases j
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h n
    · intro h n
      have hn := congr_fun (congr_fun h n) 0
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hn
  constructor
  · rintro ⟨hgrad, hcon⟩
    have hlin := hgrad_iff.mp hgrad
    have hw_lam : vecToCol w = -(R.rcInv * C * lamᴴ) := by
      have h1 : R.rcInv * (R * vecToCol w + C * lamᴴ) = 0 := by rw [hlin, Matrix.mul_zero]
      rw [Matrix.mul_add, ← Matrix.mul_assoc R.rcInv R,
        rcInv_mul_of_isRcNonsingular hR_ns, Matrix.one_mul, add_eq_zero_iff_eq_neg] at h1
      simpa [Matrix.mul_assoc] using h1
    have hwH : (vecToCol w)ᴴ = -(lam * Cᴴ * R.rcInv) := by
      rw [hw_lam, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRinv_herm,
        Matrix.mul_assoc]
    have hlam_eq : -(lam * (Cᴴ * R.rcInv * C)) = f := by
      calc
        -(lam * (Cᴴ * R.rcInv * C)) = -(lam * Cᴴ * R.rcInv) * C := by
          simp [Matrix.mul_assoc]
        _ = (vecToCol w)ᴴ * C := by rw [← hwH]
        _ = f := hcon
    have hlam : lam = -(f * (Cᴴ * R.rcInv * C).rcInv) := by
      have h2 : -(lam * (Cᴴ * R.rcInv * C)) * (Cᴴ * R.rcInv * C).rcInv =
          f * (Cᴴ * R.rcInv * C).rcInv := congrArg (· * (Cᴴ * R.rcInv * C).rcInv) hlam_eq
      rw [Matrix.neg_mul, Matrix.mul_assoc,
        mul_rcInv_of_isRcNonsingular hG_ns, Matrix.mul_one, neg_eq_iff_eq_neg] at h2
      exact h2
    refine ⟨hlam, ?_⟩
    rw [hw_lam, hlam, fullQCaponOptWeight_def, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul, hGinv_herm, Matrix.mul_neg, neg_neg]
    simp only [Matrix.mul_assoc]
  · rintro ⟨hlam, hw⟩
    refine ⟨hgrad_iff.mpr ?_, ?_⟩
    · rw [hw, hlam, fullQCaponOptWeight_def, Matrix.conjTranspose_neg,
        Matrix.conjTranspose_mul, hGinv_herm, Matrix.mul_neg,
        ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R,
        mul_rcInv_of_isRcNonsingular hR_ns, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, add_neg_cancel]
    · rw [hw, fullQCaponOptWeight_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRinv_herm, hGinv_herm]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, rcInv_mul_of_isRcNonsingular hG_ns, Matrix.mul_one]

end Papers.arxiv_1707_08207
