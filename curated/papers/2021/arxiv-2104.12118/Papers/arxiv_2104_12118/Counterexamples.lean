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

public import Papers.arxiv_2104_12118.Symmetry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Planar Hamiltonian Non-Symmetry Counterexamples for LIEEP

Closed-form matrix exponential of the canonical planar symplectic matrix `canonicalSkewMatrix Unit`
and explicit two-step ($p = 2$, cubic potential) and three-step ($p = 3$, quartic potential)
canonical Hamiltonian counterexamples demonstrating that the scalar polarized discrete-gradient
condition together with permutation invariance of $\overline{U}$ does not force time-reversal
symmetry in dimension $d \ge 2$ (`arXiv:2104.12118v1`, Section 2, Theorem 3, Eq. (15), and
Corollary 3; see `README.md` (`## Formalization Notes`)).

## Main declarations

- `Papers.arxiv_2104_12118.exp_smul_canonicalSkewMatrix_unit`:
  exact trigonometric identity $\exp(t J) = (\cos t) I + (\sin t) J$ on `Unit ⊕ Unit`.
- `Papers.arxiv_2104_12118.exists_canonical_cubic_hamiltonian_lieep_not_symmetric`:
  canonical planar cubic Hamiltonian counterexample ($p = 2$, $h = \pi / 4 > 0$, nonsingular step
  matrix, affine polynomial polarized discrete gradient).
- `Papers.arxiv_2104_12118.exists_canonical_quartic_hamiltonian_higherLIEEP_three_not_symmetric`:
  canonical planar quartic Hamiltonian counterexample ($p = 3$, $h = \pi / 6 > 0$, nonsingular
  step matrix, affine polynomial polarized discrete gradient).

## Source correspondence

- `LIEEP_Lu_arxiv.tex` (`arXiv:2104.12118v1`):
  - Section 2, Theorem 3 (Eq. (15)) and Corollary 3:
    `exists_canonical_cubic_hamiltonian_lieep_not_symmetric`,
    `exists_canonical_quartic_hamiltonian_higherLIEEP_three_not_symmetric`.
-/

public section

open NumericalAnalysis
open scoped BigOperators Matrix

namespace Papers.arxiv_2104_12118

section CanonicalCounterexamples

private lemma canonicalSkewMatrix_mul_self (m : Type*) [Fintype m] [DecidableEq m] :
    canonicalSkewMatrix m * canonicalSkewMatrix m = -1 := by
  rw [canonicalSkewMatrix_def, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

private lemma isUnit_det_canonicalSkewMatrix (m : Type*) [Fintype m] [DecidableEq m] :
    IsUnit (canonicalSkewMatrix m).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_exists.mpr ⟨-canonicalSkewMatrix m, ?_, ?_⟩ <;>
    simp [canonicalSkewMatrix_mul_self]

/-- Exact trigonometric matrix exponential of the canonical planar symplectic matrix
`canonicalSkewMatrix Unit` on `Unit ⊕ Unit`:
$\exp(t J) = (\cos t) I + (\sin t) J$ for all $t \in \mathbb{R}$. -/
theorem exp_smul_canonicalSkewMatrix_unit (t : ℝ) :
    NormedSpace.exp (t • canonicalSkewMatrix Unit) =
      Real.cos t • 1 + Real.sin t • canonicalSkewMatrix Unit := by
  let J := canonicalSkewMatrix Unit
  have hJJ : J * J = -1 := canonicalSkewMatrix_mul_self Unit
  have hmulVec : ∀ e : Unit ⊕ Unit → ℝ,
      NormedSpace.exp (t • J) *ᵥ e = (Real.cos t • 1 + Real.sin t • J) *ᵥ e := fun e ↦ by
    let u : ℝ → Unit ⊕ Unit → ℝ := fun s ↦ (Real.cos s • 1 + Real.sin s • J) *ᵥ e
    have hu_sol : IsSemilinearMatrixODESolution J (fun _ _ ↦ 0) u := by
      intro s
      rw [hasDerivAt_pi]
      intro i
      have hu_eq : (fun r ↦ u r i) = fun r ↦ Real.cos r * e i + Real.sin r * (J *ᵥ e) i := by
        ext r
        simp [u, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hu_eq]
      have hderiv := ((Real.hasDerivAt_cos s).mul_const (e i)).add
        ((Real.hasDerivAt_sin s).mul_const ((J *ᵥ e) i))
      refine hderiv.congr_deriv ?_
      have hJu : J *ᵥ u s = Real.cos s • (J *ᵥ e) - Real.sin s • e := by
        dsimp only [u]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJJ,
          Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg, sub_eq_add_neg]
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, hJu, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hduh :=
      ((isSemilinearMatrixODESolution_iff_duhamel (L := J) (N := fun _ _ ↦ 0)
        continuous_const).mp hu_sol).2 0 t
    have hu0 : u 0 = e := by simp [u]
    simp only [zero_add, hu0, Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero] at hduh
    exact hduh.symm
  ext i j
  have hj := congrFun (hmulVec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hj

private lemma smul_phiSeries_one_mulVec_one_eq_exp_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (s : ℝ) (v : n → ℝ) :
    s • (phiSeries 1 (s • (J * 1)) *ᵥ (J *ᵥ v)) = (NormedSpace.exp (s • J) - 1) *ᵥ v := by
  have hrec := matrix_phiSeries_succ_mul 0 (s • J)
  rw [Nat.zero_add, matrix_phiSeries_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul] at hrec
  calc s • (phiSeries 1 (s • (J * 1)) *ᵥ (J *ᵥ v))
      = (phiSeries 1 (s • J) * (s • J)) *ᵥ v := by
        rw [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    _ = (NormedSpace.exp (s • J) - 1) *ᵥ v := by rw [hrec]

private lemma sum_unit_sum (f : Unit ⊕ Unit → ℝ) :
    (∑ i : Unit ⊕ Unit, f i) = f (Sum.inl ()) + f (Sum.inr ()) := by
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]

private lemma canonicalSkewMatrix_unit_mulVec_inl (v : Unit ⊕ Unit → ℝ) (u : Unit) :
    (canonicalSkewMatrix Unit *ᵥ v) (Sum.inl u) = v (Sum.inr ()) := by
  rw [Subsingleton.elim u (), canonicalSkewMatrix_def, Matrix.mulVec, dotProduct, sum_unit_sum]
  simp

private lemma canonicalSkewMatrix_unit_mulVec_inr (v : Unit ⊕ Unit → ℝ) (u : Unit) :
    (canonicalSkewMatrix Unit *ᵥ v) (Sum.inr u) = -v (Sum.inl ()) := by
  rw [Subsingleton.elim u (), canonicalSkewMatrix_def, Matrix.mulVec, dotProduct, sum_unit_sum]
  simp

private lemma neg_canonicalSkewMatrix_unit_sub_one_mulVec_eq_zero_iff (v : Unit ⊕ Unit → ℝ) :
    (-canonicalSkewMatrix Unit - 1) *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, Matrix.mulVec_zero]⟩
  have h1 := congrFun hv (Sum.inl ())
  have h2 := congrFun hv (Sum.inr ())
  simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.neg_apply,
    Pi.zero_apply, canonicalSkewMatrix_unit_mulVec_inl,
    canonicalSkewMatrix_unit_mulVec_inr] at h1 h2
  ext (u | u)
  · rw [Subsingleton.elim u ()]; simp only [Pi.zero_apply]; linarith
  · rw [Subsingleton.elim u ()]; simp only [Pi.zero_apply]; linarith

private lemma exp_pi_div_two_canonicalSkewMatrix_unit :
    NormedSpace.exp ((Real.pi / 2) • canonicalSkewMatrix Unit) = canonicalSkewMatrix Unit := by
  rw [exp_smul_canonicalSkewMatrix_unit, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
    one_smul, zero_add]

private lemma exp_neg_pi_div_two_canonicalSkewMatrix_unit :
    NormedSpace.exp ((-(Real.pi / 2)) • canonicalSkewMatrix Unit) = -canonicalSkewMatrix Unit := by
  rw [exp_smul_canonicalSkewMatrix_unit, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_smul, neg_one_smul, zero_add]

private lemma hasFDerivAt_monomial_sum_unit (d : ℕ) (x : Unit ⊕ Unit → ℝ) :
    HasFDerivAt
      (fun z : Unit ⊕ Unit → ℝ ↦
        (1 / ((d : ℝ) + 1)) * ∑ i : Unit ⊕ Unit, (z i) ^ (d + 1))
      (Dynamics.dotProductCLM (fun i ↦ (x i) ^ d)) x := by
  have hsum : HasFDerivAt (fun z : Unit ⊕ Unit → ℝ ↦ ∑ i : Unit ⊕ Unit, (z i) ^ (d + 1))
      (∑ i : Unit ⊕ Unit,
        (((d : ℝ) + 1) * (x i) ^ d) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ⊕ Unit ↦ ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hp :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ⊕ Unit ↦ ℝ) i).hasFDerivAt
        (x := x)).pow (d + 1)
    simpa only [Nat.add_sub_cancel, ContinuousLinearMap.proj_apply, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] using hp
  refine (hsum.const_mul (1 / ((d : ℝ) + 1))).congr_fderiv ?_
  have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, Dynamics.dotProductCLM_apply, dotProduct,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- Canonical planar cubic Hamiltonian counterexample ($p = 2$) on `Unit ⊕ Unit`: for the canonical
symplectic matrix `J = canonicalSkewMatrix Unit`, positive definite linear matrix `M = 1`, and cubic
polynomial potential $U(x) = \frac{1}{3} \sum_i x_i^3$ with its standard permutation-free quadratic
polarization $\overline{U}(y_0, y_1) = \frac{1}{3} \sum_i \mathrm{cubicPolarization}(y_{0,i},
y_{1,i})$, there exist a homogeneous quadratic polynomial polarized discrete gradient `dg` affine in
its last argument, step size $h = \pi / 4 > 0$ with nonsingular step matrix, and states
`y₀, y₁, y₂ : Unit ⊕ Unit → ℝ` satisfying the forward step `IsLIEEPStep J 1 dg h y₀ y₁ y₂` while
violating both `dg ![y₂, y₁, y₀] = dg ![y₀, y₁, y₂]` and the reversed step
`IsLIEEPStep J 1 dg (-h) y₂ y₁ y₀`. -/
theorem exists_canonical_cubic_hamiltonian_lieep_not_symmetric :
    ∃ (U : (Unit ⊕ Unit → ℝ) → ℝ) (gradU : (Unit ⊕ Unit → ℝ) → (Unit ⊕ Unit → ℝ))
      (Ubar : (Fin 2 → (Unit ⊕ Unit → ℝ)) → ℝ)
      (dg : (Fin 3 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ))
      (A : (Fin 2 → (Unit ⊕ Unit → ℝ)) → Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
      (b : (Fin 2 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ))
      (h : ℝ) (y₀ y₁ y₂ : Unit ⊕ Unit → ℝ),
      (∀ x : Unit ⊕ Unit → ℝ, U x = (1 / 3 : ℝ) * ∑ i : Unit ⊕ Unit, (x i) ^ 3) ∧
      (∀ x : Unit ⊕ Unit → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x) ∧
      (∀ us : Fin 2 → (Unit ⊕ Unit → ℝ),
        Ubar us = (1 / 3 : ℝ) * ∑ i : Unit ⊕ Unit, cubicPolarization (us 0 i) (us 1 i)) ∧
      IsPermutationFreePolarization 2 U Ubar ∧
      Continuous dg ∧
      IsPolarizedDiscreteGradient 2 gradU Ubar dg ∧
      IsAffineInLastStep 2 dg A b ∧
      h = Real.pi / 4 ∧ 0 < h ∧
      (canonicalSkewMatrix Unit)ᵀ = -canonicalSkewMatrix Unit ∧
      IsUnit (canonicalSkewMatrix Unit).det ∧
      (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ).IsSymm ∧
      (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ).PosDef ∧
      IsUnit (lieepStepMatrix 2 (canonicalSkewMatrix Unit) 1 (A ![y₀, y₁]) h).det ∧
      IsLIEEPStep (canonicalSkewMatrix Unit) 1 dg h y₀ y₁ y₂ ∧
      dg ![y₂, y₁, y₀] ≠ dg ![y₀, y₁, y₂] ∧
      ¬ IsLIEEPStep (canonicalSkewMatrix Unit) 1 dg (-h) y₂ y₁ y₀ := by
  let J := canonicalSkewMatrix Unit
  let U : (Unit ⊕ Unit → ℝ) → ℝ := fun x ↦ (1 / 3 : ℝ) * ∑ i : Unit ⊕ Unit, (x i) ^ 3
  let gradU : (Unit ⊕ Unit → ℝ) → (Unit ⊕ Unit → ℝ) := fun x i ↦ (x i) ^ 2
  let Ubar : (Fin 2 → (Unit ⊕ Unit → ℝ)) → ℝ := fun us ↦
    (1 / 3 : ℝ) * ∑ i : Unit ⊕ Unit, cubicPolarization (us 0 i) (us 1 i)
  let dg : (Fin 3 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ) := fun ys ↦
    (fun i ↦ (1 / 3 : ℝ) * ys 1 i * (ys 0 i + ys 1 i + ys 2 i)) +
      ((1 / 3 : ℝ) * ys 1 (Sum.inl ())) • (J *ᵥ (ys 2 - ys 0))
  let A : (Fin 2 → (Unit ⊕ Unit → ℝ)) → Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := fun init ↦
    Matrix.diagonal (fun i ↦ (1 / 3 : ℝ) * init 1 i) +
      ((1 / 3 : ℝ) * init 1 (Sum.inl ())) • J
  let b : (Fin 2 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ) := fun init ↦
    (fun i ↦ (1 / 3 : ℝ) * init 1 i * (init 0 i + init 1 i)) -
      ((1 / 3 : ℝ) * init 1 (Sum.inl ())) • (J *ᵥ init 0)
  let h : ℝ := Real.pi / 4
  let y₀ : Unit ⊕ Unit → ℝ := 0
  let y₁ : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 3) (fun _ ↦ 0)
  let y₂ : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ -1 / 2) (fun _ ↦ -3 / 2)
  have hJ_skew : Jᵀ = -J := canonicalSkewMatrix_transpose Unit
  have hU_deriv : ∀ x : Unit ⊕ Unit → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x :=
    fun x ↦ by
      convert hasFDerivAt_monomial_sum_unit 2 x using 1
      ext z; dsimp [U]; norm_num
  have hpol : IsPermutationFreePolarization 2 U Ubar := by
    rw [← isMultiStepPolarization_two_iff_isPermutationFreePolarization,
      isMultiStepPolarization_iff]
    refine ⟨fun x ↦ ?_, fun us ↦ ?_⟩
    · simp only [Ubar, U, cubicPolarization_def]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · simp only [Ubar, cubicPolarization_def, cyclicShiftTuple_apply, OfNat.ofNat_ne_zero,
        ↓reduceDIte, Fin.isValue, Fin.val_zero, zero_add, Nat.one_mod, Fin.mk_one, Fin.val_one,
        Nat.mod_self, Fin.zero_eta]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hcont_dg : Continuous dg := by
    rw [continuous_pi_iff]
    intro i
    dsimp only [dg, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  have hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg := by
    rw [isPolarizedDiscreteGradient_iff]
    refine ⟨fun ys ↦ ?_, fun x ↦ ?_⟩
    · have hlast : ys (Fin.last 2) = ys 2 := rfl
      have hskew0 : dotProduct (ys 2 - ys 0) (J *ᵥ (ys 2 - ys 0)) = 0 :=
        Matrix.dotProduct_mulVec_self_eq_zero_of_skewSymm hJ_skew (ys 2 - ys 0)
      rw [hlast]
      dsimp only [dg, Ubar]
      rw [dotProduct_add, dotProduct_smul, hskew0, smul_zero, add_zero]
      simp only [cubicPolarization_def, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one, Nat.cast_ofNat, dotProduct,
        Pi.sub_apply, sum_unit_sum]
      ring
    · ext i
      simp only [dg, gradU, sub_self, Matrix.mulVec_zero, smul_zero, add_zero]
      ring
  have haff : IsAffineInLastStep 2 dg A b := by
    rw [isAffineInLastStep_iff]
    intro init z
    have h0 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 0 = init 0 := by
      change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 0) = init 0
      rw [Fin.snoc_castSucc]
    have h1 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 1 = init 1 := by
      change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 1) = init 1
      rw [Fin.snoc_castSucc]
    have h2 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 2 = z := by
      change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.last 2) = z
      rw [Fin.snoc_last]
    dsimp only [dg, A, b]
    rw [h0, h1, h2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, smul_sub]
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2h : 2 * h = Real.pi / 2 := by dsimp [h]; ring
  have hdet_step : IsUnit (lieepStepMatrix 2 J 1 (A ![y₀, y₁]) h).det := by
    have hmat : lieepStepMatrix 2 J 1 (A ![y₀, y₁]) h =
        1 - (J - 1) * A ![y₀, y₁] := by
      rw [lieepStepMatrix_def, Matrix.mul_one, Nat.cast_ofNat, h2h]
      have hrec := matrix_phiSeries_succ_mul 0 ((Real.pi / 2) • J)
      rw [Nat.zero_add, matrix_phiSeries_zero, exp_pi_div_two_canonicalSkewMatrix_unit,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hrec]
    rw [hmat, ← Matrix.isUnit_iff_isUnit_det]
    let Winv : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
      Matrix.fromBlocks ((1 / 3 : ℝ) • 1) ((-1 / 6 : ℝ) • 1) 0 ((1 / 2 : ℝ) • 1)
    refine isUnit_iff_exists.mpr ⟨Winv, ?_, ?_⟩ <;>
      ((ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
        simp [Winv, A, J, canonicalSkewMatrix_def, y₀, y₁, Matrix.mul_apply]) <;> norm_num)
  have hdg_fwd : dg ![y₀, y₁, y₂] = Sum.elim (fun _ ↦ 1) (fun _ ↦ 1 / 2) := by
    ext (u | u)
    · simp [dg, J, y₀, y₁, y₂, canonicalSkewMatrix_unit_mulVec_inl]; norm_num
    · simp [dg, J, y₀, y₁, y₂, canonicalSkewMatrix_unit_mulVec_inr]; norm_num
  have hdg_rev : dg ![y₂, y₁, y₀] = Sum.elim (fun _ ↦ 4) (fun _ ↦ -1 / 2) := by
    ext (u | u)
    · simp [dg, J, y₀, y₁, y₂, canonicalSkewMatrix_unit_mulVec_inl]; norm_num
    · simp [dg, J, y₀, y₁, y₂, canonicalSkewMatrix_unit_mulVec_inr]
  have hstep : IsLIEEPStep J 1 dg h y₀ y₁ y₂ := by
    rw [isLIEEPStep_iff, h2h, smul_phiSeries_one_mulVec_one_eq_exp_sub_one J (Real.pi / 2),
      Matrix.mul_one, exp_pi_div_two_canonicalSkewMatrix_unit, hdg_fwd, Matrix.sub_mulVec,
      Matrix.one_mulVec]
    ext (u | u)
    · simp [y₀, y₂, canonicalSkewMatrix_unit_mulVec_inl]; norm_num
    · simp [y₀, y₂, canonicalSkewMatrix_unit_mulVec_inr]; norm_num
  have hdg_ne : dg ![y₂, y₁, y₀] ≠ dg ![y₀, y₁, y₂] := by
    rw [hdg_rev, hdg_fwd]
    intro heq
    have hinl := congrFun heq (Sum.inl ())
    simp only [Sum.elim_inl] at hinl
    norm_num at hinl
  have hnrev : ¬ IsLIEEPStep J 1 dg (-h) y₂ y₁ y₀ := by
    rw [isLIEEPStep_rev_iff_of_step hstep, h2h]
    intro hzero
    have hneg_zero := congrArg Neg.neg hzero
    rw [neg_zero, ← neg_smul,
      smul_phiSeries_one_mulVec_one_eq_exp_sub_one J (-(Real.pi / 2)),
      exp_neg_pi_div_two_canonicalSkewMatrix_unit,
      neg_canonicalSkewMatrix_unit_sub_one_mulVec_eq_zero_iff, sub_eq_zero] at hneg_zero
    exact hdg_ne hneg_zero
  exact ⟨U, gradU, Ubar, dg, A, b, h, y₀, y₁, y₂, fun _ ↦ rfl, hU_deriv, fun _ ↦ rfl, hpol,
    hcont_dg, hdg, haff, rfl, by positivity, hJ_skew, isUnit_det_canonicalSkewMatrix Unit,
    Matrix.isSymm_one, Matrix.PosDef.one, hdet_step, hstep, hdg_ne, hnrev⟩

/-- Canonical planar quartic Hamiltonian counterexample ($p = 3$) on `Unit ⊕ Unit`: for the
canonical symplectic matrix `J = canonicalSkewMatrix Unit`, positive definite linear matrix `M = 1`,
and quartic polynomial potential $U(x) = \frac{1}{4} \sum_i x_i^4$ with its permutation-free
3-step quadratic polarization $\overline{U}(y_0, y_1, y_2) =
\frac{1}{12} \sum_i y_{0,i} y_{1,i} y_{2,i} (y_{0,i} + y_{1,i} + y_{2,i})$, there exist a
homogeneous cubic polynomial 3-step polarized discrete gradient `dg` affine in its last argument,
step size $h = \pi / 6 > 0$ with nonsingular step matrix, and `ys : Fin 4 → Unit ⊕ Unit → ℝ`
satisfying `IsHigherLIEEPStep 3 J 1 dg h ys` while violating both `dg (ys ∘ Fin.rev) = dg ys` and
`IsHigherLIEEPStep 3 J 1 dg (-h) (ys ∘ Fin.rev)`. -/
theorem exists_canonical_quartic_hamiltonian_higherLIEEP_three_not_symmetric :
    ∃ (U : (Unit ⊕ Unit → ℝ) → ℝ) (gradU : (Unit ⊕ Unit → ℝ) → (Unit ⊕ Unit → ℝ))
      (Ubar : (Fin 3 → (Unit ⊕ Unit → ℝ)) → ℝ)
      (dg : (Fin 4 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ))
      (A : (Fin 3 → (Unit ⊕ Unit → ℝ)) → Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)
      (b : (Fin 3 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ))
      (h : ℝ) (ys : Fin 4 → Unit ⊕ Unit → ℝ),
      (∀ x : Unit ⊕ Unit → ℝ, U x = (1 / 4 : ℝ) * ∑ i : Unit ⊕ Unit, (x i) ^ 4) ∧
      (∀ x : Unit ⊕ Unit → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x) ∧
      (∀ us : Fin 3 → (Unit ⊕ Unit → ℝ),
        Ubar us =
          (1 / 12 : ℝ) * ∑ i : Unit ⊕ Unit, (∏ k : Fin 3, us k i) * (∑ k : Fin 3, us k i)) ∧
      IsPermutationFreePolarization 3 U Ubar ∧
      Continuous dg ∧
      IsPolarizedDiscreteGradient 3 gradU Ubar dg ∧
      IsAffineInLastStep 3 dg A b ∧
      h = Real.pi / 6 ∧ 0 < h ∧
      (canonicalSkewMatrix Unit)ᵀ = -canonicalSkewMatrix Unit ∧
      IsUnit (canonicalSkewMatrix Unit).det ∧
      (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ).IsSymm ∧
      (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ).PosDef ∧
      IsUnit (lieepStepMatrix 3 (canonicalSkewMatrix Unit) 1 (A (ys ∘ Fin.castSucc)) h).det ∧
      IsHigherLIEEPStep 3 (canonicalSkewMatrix Unit) 1 dg h ys ∧
      dg (ys ∘ Fin.rev) ≠ dg ys ∧
      ¬ IsHigherLIEEPStep 3 (canonicalSkewMatrix Unit) 1 dg (-h) (ys ∘ Fin.rev) := by
  let J := canonicalSkewMatrix Unit
  let U : (Unit ⊕ Unit → ℝ) → ℝ := fun x ↦ (1 / 4 : ℝ) * ∑ i : Unit ⊕ Unit, (x i) ^ 4
  let gradU : (Unit ⊕ Unit → ℝ) → (Unit ⊕ Unit → ℝ) := fun x i ↦ (x i) ^ 3
  let Ubar : (Fin 3 → (Unit ⊕ Unit → ℝ)) → ℝ := fun us ↦
    (1 / 12 : ℝ) * ∑ i : Unit ⊕ Unit, (∏ k : Fin 3, us k i) * (∑ k : Fin 3, us k i)
  let dg : (Fin 4 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ) := fun zs ↦
    (fun i ↦ (1 / 4 : ℝ) * zs 1 i * zs 2 i * (zs 0 i + zs 1 i + zs 2 i + zs 3 i)) +
      ((1 / 4 : ℝ) * zs 1 (Sum.inl ()) * zs 2 (Sum.inl ())) • (J *ᵥ (zs 3 - zs 0))
  let A : (Fin 3 → (Unit ⊕ Unit → ℝ)) → Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := fun init ↦
    Matrix.diagonal (fun i ↦ (1 / 4 : ℝ) * init 1 i * init 2 i) +
      ((1 / 4 : ℝ) * init 1 (Sum.inl ()) * init 2 (Sum.inl ())) • J
  let b : (Fin 3 → (Unit ⊕ Unit → ℝ)) → (Unit ⊕ Unit → ℝ) := fun init ↦
    (fun i ↦ (1 / 4 : ℝ) * init 1 i * init 2 i * (init 0 i + init 1 i + init 2 i)) -
      ((1 / 4 : ℝ) * init 1 (Sum.inl ()) * init 2 (Sum.inl ())) • (J *ᵥ init 0)
  let h : ℝ := Real.pi / 6
  let y₀ : Unit ⊕ Unit → ℝ := 0
  let y₁ : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 0)
  let y₂ : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 0)
  let y₃ : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ -2 / 3) (fun _ ↦ -2)
  let ys : Fin 4 → Unit ⊕ Unit → ℝ := ![y₀, y₁, y₂, y₃]
  have hJ_skew : Jᵀ = -J := canonicalSkewMatrix_transpose Unit
  have hU_deriv : ∀ x : Unit ⊕ Unit → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x :=
    fun x ↦ by
      convert hasFDerivAt_monomial_sum_unit 3 x using 1
      ext z; dsimp [U]; norm_num
  have hpol : IsPermutationFreePolarization 3 U Ubar := by
    rw [isPermutationFreePolarization_iff]
    refine ⟨fun x ↦ ?_, fun σ us ↦ ?_⟩
    · simp only [Ubar, U, Fin.prod_univ_three, Fin.sum_univ_three, sum_unit_sum]
      ring
    · dsimp only [Ubar, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Equiv.Perm.prod_comp σ Finset.univ (fun k ↦ us k i) (by simp),
        Equiv.Perm.sum_comp σ Finset.univ (fun k ↦ us k i) (by simp)]
  have hcont_dg : Continuous dg := by
    rw [continuous_pi_iff]
    intro i
    dsimp only [dg, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  have hdg : IsPolarizedDiscreteGradient 3 gradU Ubar dg := by
    rw [isPolarizedDiscreteGradient_iff]
    refine ⟨fun zs ↦ ?_, fun x ↦ ?_⟩
    · have hlast : zs (Fin.last 3) = zs 3 := rfl
      have hskew0 : dotProduct (zs 3 - zs 0) (J *ᵥ (zs 3 - zs 0)) = 0 :=
        Matrix.dotProduct_mulVec_self_eq_zero_of_skewSymm hJ_skew (zs 3 - zs 0)
      rw [hlast]
      dsimp only [dg, Ubar]
      rw [dotProduct_add, dotProduct_smul, hskew0, smul_zero, add_zero]
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
        Nat.cast_ofNat, dotProduct, Pi.sub_apply, sum_unit_sum]
      ring
    · ext i
      simp only [dg, gradU, sub_self, Matrix.mulVec_zero, smul_zero, add_zero]
      ring
  have haff : IsAffineInLastStep 3 dg A b := by
    rw [isAffineInLastStep_iff]
    intro init z
    have h0 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 0 = init 0 := by
      change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 0) = init 0
      rw [Fin.snoc_castSucc]
    have h1 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 1 = init 1 := by
      change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 1) = init 1
      rw [Fin.snoc_castSucc]
    have h2 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 2 = init 2 := by
      change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 2) = init 2
      rw [Fin.snoc_castSucc]
    have h3 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 3 = z := by
      change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.last 3) = z
      rw [Fin.snoc_last]
    dsimp only [dg, A, b]
    rw [h0, h1, h2, h3, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, smul_sub]
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3h : (3 : ℝ) * h = Real.pi / 2 := by dsimp [h]; ring
  have hdet_step : IsUnit (lieepStepMatrix 3 J 1 (A (ys ∘ Fin.castSucc)) h).det := by
    have hmat : lieepStepMatrix 3 J 1 (A (ys ∘ Fin.castSucc)) h =
        1 - (J - 1) * A (ys ∘ Fin.castSucc) := by
      rw [lieepStepMatrix_def, Matrix.mul_one, Nat.cast_ofNat, h3h]
      have hrec := matrix_phiSeries_succ_mul 0 ((Real.pi / 2) • J)
      rw [Nat.zero_add, matrix_phiSeries_zero, exp_pi_div_two_canonicalSkewMatrix_unit,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hrec]
    rw [hmat, ← Matrix.isUnit_iff_isUnit_det]
    let Winv : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
      Matrix.fromBlocks ((1 / 3 : ℝ) • 1) ((-1 / 6 : ℝ) • 1) 0 ((1 / 2 : ℝ) • 1)
    refine isUnit_iff_exists.mpr ⟨Winv, ?_, ?_⟩ <;>
      ((ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
        simp [Winv, A, J, canonicalSkewMatrix_def, ys, y₀, y₁, y₂, Matrix.mul_apply]) <;>
        norm_num)
  have hdg_fwd : dg ys = Sum.elim (fun _ ↦ 4 / 3) (fun _ ↦ 2 / 3) := by
    ext (u | u)
    · simp [dg, J, ys, y₀, y₁, y₂, y₃, canonicalSkewMatrix_unit_mulVec_inl]; norm_num
    · simp [dg, J, ys, y₀, y₁, y₂, y₃, canonicalSkewMatrix_unit_mulVec_inr]; norm_num
  have hrev_ys : ys ∘ Fin.rev = ![y₃, y₂, y₁, y₀] := by ext k; fin_cases k <;> rfl
  have hdg_rev : dg (ys ∘ Fin.rev) = Sum.elim (fun _ ↦ 16 / 3) (fun _ ↦ -2 / 3) := by
    rw [hrev_ys]
    ext (u | u)
    · simp [dg, J, y₀, y₁, y₂, y₃, canonicalSkewMatrix_unit_mulVec_inl]; norm_num
    · simp [dg, J, y₀, y₁, y₂, y₃, canonicalSkewMatrix_unit_mulVec_inr]; norm_num
  have hstep : IsHigherLIEEPStep 3 J 1 dg h ys := by
    rw [isHigherLIEEPStep_iff, Nat.cast_ofNat, h3h,
      smul_phiSeries_one_mulVec_one_eq_exp_sub_one J (Real.pi / 2), Matrix.mul_one,
      exp_pi_div_two_canonicalSkewMatrix_unit, hdg_fwd, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hlast : ys (Fin.last 3) = y₃ := rfl
    have hzero : ys 0 = y₀ := rfl
    rw [hlast, hzero]
    ext (u | u)
    · simp [y₀, y₃, canonicalSkewMatrix_unit_mulVec_inl]; norm_num
    · simp [y₀, y₃, canonicalSkewMatrix_unit_mulVec_inr]; norm_num
  have hdg_ne : dg (ys ∘ Fin.rev) ≠ dg ys := by
    rw [hdg_rev, hdg_fwd]
    intro heq
    have hinl := congrFun heq (Sum.inl ())
    simp only [Sum.elim_inl] at hinl
    norm_num at hinl
  have hnrev : ¬ IsHigherLIEEPStep 3 J 1 dg (-h) (ys ∘ Fin.rev) := by
    rw [isHigherLIEEPStep_rev_iff_of_step hstep, Nat.cast_ofNat, h3h]
    intro hzero
    have hneg_zero := congrArg Neg.neg hzero
    rw [neg_zero, ← neg_smul,
      smul_phiSeries_one_mulVec_one_eq_exp_sub_one J (-(Real.pi / 2)),
      exp_neg_pi_div_two_canonicalSkewMatrix_unit,
      neg_canonicalSkewMatrix_unit_sub_one_mulVec_eq_zero_iff, sub_eq_zero] at hneg_zero
    exact hdg_ne hneg_zero
  exact ⟨U, gradU, Ubar, dg, A, b, h, ys, fun _ ↦ rfl, hU_deriv, fun _ ↦ rfl, hpol, hcont_dg,
    hdg, haff, rfl, by positivity, hJ_skew, isUnit_det_canonicalSkewMatrix Unit, Matrix.isSymm_one,
    Matrix.PosDef.one, hdet_step, hstep, hdg_ne, hnrev⟩

end CanonicalCounterexamples

end Papers.arxiv_2104_12118
