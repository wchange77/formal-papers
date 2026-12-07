module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin K Tapley, "On the preservation of
   second integrals by Runge-Kutta methods", arXiv:2105.10929, https://arxiv.org/abs/2105.10929.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.PadeCayleySymplectic
public import Papers.arxiv_2105_10929.ConstantCofactor

import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Affine Higher Integrals and Diagonal Padé Runge–Kutta Methods

This module formalizes Section 4 (before Subsection 4.1) of Tapley (`arXiv:2105.10929v1`):
evolution of constant-coefficient affine higher-integral subsystems `d/dt p(x) = L p(x)` under
Runge–Kutta maps (`p(φ_h(x)) = R(h L) p(x)`), diagonal Padé Runge–Kutta methods and their
functional symmetry `R(-z) R(z) = 1`, the one-parameter second-order diagonal Padé family
realized as a 3-stage Butcher tableau (`θ = 0` midpoint, `θ = 1/2` trapezoidal, `θ = -1/2` Kahan
on quadratic fields), exact preservation of quadratic first integrals `H(x) = p(x)ᵀ S p(x)` when
`L = A S` (`Aᵀ = -A`, `Sᵀ = S`), and full preservation of arbitrary quadratic first integrals
(including singular `S` and inhomogeneous linear/constant terms) for linear ODEs.

## Main declarations

- `stageOut_affineVec_eq_matrixStabilityFunction`,
  `explicitStep_affineVec_eq_matrixStabilityFunction` (``): `p(φ_h(x)) = R(h L) p(x)`
  for affine higher-integral subsystems.
- `diagPadeCoeff`, `diagPadeNum`, `diagPadeDenom`, `diagPadeNum_eq_sum`, `diagPadeDenom_eq_sum`,
  `natDegree_diagPadeNum`, `natDegree_diagPadeDenom`, `aeval_diagPadeDenom_eq_aeval_neg`,
  `diagPade_symmetry`, `IsDiagonalPadeTableau`, `implicitMidpointTableau_isDiagonalPade`
  (`Definition 1`, ``): diagonal Padé polynomials via `Matrix.diagPadePoly`,
  degree equalities, symmetry `R(-z) R(z) = 1`, and generalized diagonal Padé tableaus.
- `thetaPadeTableau`, `thetaPadeTableau_isNodeConsistent`, `thetaPadeTableau_isOrderTwo`,
  `thetaPadeTableau_stabilityNum`, `thetaPadeTableau_stabilityDenom`,
  `thetaPadeTableau_isDiagonalPade`, `IsThetaPadeStep`, `isThetaPadeStep_iff_exists_stageSolution`,
  `thetaPadeStep_linear_eq`, `thetaPadeStep_neg_half_quadratic` (`\eqref{RKa}`,
  ``): 3-stage Butcher tableau realization of the one-parameter family.
- `isFirstIntegral_skewSymm_quadForm`, `stageOut_skewSymm_quadForm_preserved`,
  `stageOut_skewSymm_quadForm_preserved_nonvacuous`, `thetaPadeStep_skewSymm_quadForm_preserved`,
  `isFirstIntegral_linear_quad_iff`, `linear_eq_skew_mul_of_isUnit_det`,
  `linear_quadForm_preserved_of_isFirstIntegral`, `linear_skewSymm_quadForm_preserved`
  (Corollary 5 `` & Corollary 6, `AffineDPs.tex` lines 627–658).

## Source correspondence

- `AffineDPs.tex` (Section 4, `arXiv:2105.10929v1`):
  `` (lines 506–523), `` (lines 525–536), `\eqref{RKa}` &
  `` (lines 537–545), `` (lines 627–647), and Corollary 6
  (lines 649–658); all declarations live in `Papers.arxiv_2105_10929`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10929

open scoped Matrix
open ButcherTableau

/-! ### Evolution of Constant-Coefficient Affine Higher-Integral Subsystems -/

section AffineHigherIntegrals
variable {s m n : ℕ}

private lemma stabilityNum_eq_stabilityDenom_add_adjugate (T : ButcherTableau s) :
    stabilityNum T =
      stabilityDenom T +
        Polynomial.X * ∑ k : Fin s, ∑ i : Fin s,
          Polynomial.C (T.weights k) *
            ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) -
              (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C).adjugate k i := by
  let M : Matrix (Fin s) (Fin s) (Polynomial ℝ) :=
    1 - (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C
  let N : Matrix (Fin s) (Fin s) (Polynomial ℝ) :=
    M + (Polynomial.X : Polynomial ℝ) • (Matrix.vecMulVec 1 T.weights).map Polynomial.C
  have hden_ne : M.det ≠ 0 := by
    rw [← stabilityDenom_def]
    exact stabilityDenom_ne_zero T
  let K := FractionRing (Polynomial ℝ)
  let ι : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℝ) K
  have hdet_unit : IsUnit (ι M.det) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors ι hι_inj
      (mem_nonZeroDivisors_iff_ne_zero.mpr hden_ne))
  let MK : Matrix (Fin s) (Fin s) K := M.map ι
  have hMK_det : MK.det = ι M.det := (RingHom.map_det ι M).symm
  have hMK_unit : IsUnit MK.det := hMK_det ▸ hdet_unit
  let u : Fin s → K := fun _ ↦ ι Polynomial.X
  let v : Fin s → K := fun j ↦ ι (Polynomial.C (T.weights j))
  have hN_map : N.map ι = MK + Matrix.vecMulVec u v := by
    ext i j
    simp only [N, MK, u, v, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.one_apply, map_add, map_mul, map_one, smul_eq_mul]
    ring
  have hdet_rk1 : (MK + Matrix.vecMulVec u v).det =
      MK.det * (1 + dotProduct v (MK⁻¹ *ᵥ u)) := by
    have h1 : MK + Matrix.vecMulVec u v = MK * (1 + Matrix.vecMulVec (MK⁻¹ *ᵥ u) v) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv MK hMK_unit, Matrix.one_mulVec]
    rw [h1, Matrix.det_mul, Matrix.det_one_add_vecMulVec]
  have hadj_map : ι.mapMatrix M.adjugate = (ι.mapMatrix M).adjugate := RingHom.map_adjugate ι M
  have hinv_eq : MK⁻¹ = (ι M.det)⁻¹ • MK.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hMK_det]
  apply hι_inj
  rw [stabilityNum_def, stabilityDenom_def, RingHom.map_det]
  change (N.map ι).det = ι (M.det + Polynomial.X * ∑ k : Fin s, ∑ i : Fin s,
    Polynomial.C (T.weights k) * M.adjugate k i)
  rw [hN_map, hdet_rk1, hMK_det, hinv_eq]
  simp only [map_add, map_mul, map_sum, dotProduct, Matrix.mulVec, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc, u, v]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin s)) = Finset.univ) fun k _ ↦ ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin s)) = Finset.univ) fun i _ ↦ ?_
  have hadj_ki : MK.adjugate k i = ι (M.adjugate k i) := by
    change (ι.mapMatrix M).adjugate k i = (ι.mapMatrix M.adjugate) k i
    rw [← hadj_map]
  rw [hadj_ki]
  have h1 : ι M.det * (ι (Polynomial.C (T.weights k)) *
      ((ι M.det)⁻¹ * (ι (M.adjugate k i) * ι Polynomial.X))) =
      (ι M.det * (ι M.det)⁻¹) *
        (ι Polynomial.X * (ι (Polynomial.C (T.weights k)) * ι (M.adjugate k i))) := by ring
  rw [h1, hdet_unit.mul_inv_cancel, one_mul]

/-- **Affine Higher-Integral Subsystem Evolution (``)**: if
`pVec x : Fin m → ℝ := fun a ↦ affineForm (P a) (r a) x` satisfies
`(fun a ↦ dotProduct (P a) (f x)) = L *ᵥ pVec x` for a constant matrix
`L : Matrix (Fin m) (Fin m) ℝ`, then any Runge–Kutta stage solution `hY` (with nonsingular
`Polynomial.aeval (h • L) (stabilityDenom T)`) satisfies
`pVec (T.stageOut f h x g) = matrixStabilityFunction T (h • L) *ᵥ pVec x`. -/
theorem stageOut_affineVec_eq_matrixStabilityFunction (T : ButcherTableau s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (P : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ)
    (hL : ∀ x : Fin n → ℝ,
      (fun a : Fin m ↦ dotProduct (P a) (f x)) =
        L *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x))
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu : IsUnit (Polynomial.aeval (h • L) (stabilityDenom T)).det) :
    (fun a : Fin m ↦ affineForm (P a) (r a) (T.stageOut f h x g)) =
      matrixStabilityFunction T (h • L) *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x) := by
  let Z : Matrix (Fin m) (Fin m) ℝ := h • L
  let pVec : (Fin n → ℝ) → (Fin m → ℝ) := fun y a ↦ affineForm (P a) (r a) y
  let G : Fin s → (Fin m → ℝ) := fun i ↦ pVec (g i)
  let MPoly : Matrix (Fin s) (Fin s) (Polynomial ℝ) :=
    1 - (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C
  let MZ : Matrix (Fin s) (Fin s) (Matrix (Fin m) (Fin m) ℝ) :=
    MPoly.map (Polynomial.aeval Z)
  have hstage : ∀ i : Fin s, ∑ j : Fin s, MZ i j *ᵥ G j = pVec x := by
    intro i
    ext a
    have hi := congrArg (dotProduct (P a)) (isStageSolution_iff_forall.mp hY i).symm
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul] at hi
    have hLa : ∀ j : Fin s, dotProduct (P a) (f (g j)) = (L *ᵥ G j) a := fun j ↦
      congrFun (hL (g j)) a
    simp_rw [hLa] at hi
    have hsplit : (∑ j : Fin s, (MZ i j *ᵥ G j) a) =
        G i a - h * ∑ j : Fin s, T.matrix i j * (L *ᵥ G j) a := by
      simp only [MZ, MPoly, Matrix.map_apply, map_sub, Matrix.sub_apply, Matrix.one_apply,
        apply_ite (Polynomial.aeval Z), map_one, map_zero, Matrix.smul_apply, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec,
        Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mul_smul, Matrix.mul_one,
        smul_eq_mul, Z, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [Finset.sum_apply, hsplit]
    change (dotProduct (P a) (g i) + r a) - h * ∑ j : Fin s, T.matrix i j * (L *ᵥ G j) a =
      dotProduct (P a) x + r a
    linarith
  let QZ : Matrix (Fin m) (Fin m) ℝ := Polynomial.aeval Z (stabilityDenom T)
  let adjZ : Matrix (Fin s) (Fin s) (Matrix (Fin m) (Fin m) ℝ) :=
    MPoly.adjugate.map (Polynomial.aeval Z)
  have hG_solve : ∀ k : Fin s, QZ *ᵥ G k = (∑ i : Fin s, adjZ k i) *ᵥ pVec x := by
    intro k
    have hmul := congrArg (fun u : Fin s → Fin m → ℝ ↦ ∑ i : Fin s, adjZ k i *ᵥ u i)
      (funext hstage)
    simp_rw [Matrix.mulVec_sum, Matrix.mulVec_mulVec] at hmul
    rw [Finset.sum_comm] at hmul
    have hadj : ∀ j : Fin s, (∑ i : Fin s, adjZ k i * MZ i j) =
        if k = j then QZ else 0 := fun j ↦ by
      have hpoly : (∑ i : Fin s, MPoly.adjugate k i * MPoly i j) =
          if k = j then stabilityDenom T else 0 := by
        rw [stabilityDenom_def]
        have h := congrFun (congrFun (Matrix.adjugate_mul MPoly) k) j
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
      have heval := congrArg (Polynomial.aeval Z) hpoly
      simp only [map_sum, map_mul] at heval
      simp only [adjZ, MZ, QZ, Matrix.map_apply]
      by_cases hkj : k = j
      · subst hkj; simpa using heval
      · simp only [hkj, reduceIte, map_zero] at heval; simp [hkj, heval]
    conv_lhs at hmul => arg 2; ext j; rw [← Matrix.sum_mulVec, hadj j]
    rw [Finset.sum_eq_single k] at hmul
    · simpa [Matrix.sum_mulVec] using hmul
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hQZ_comm_Z : QZ * Z = Z * QZ := by
    have hX : Polynomial.aeval Z (Polynomial.X : Polynomial ℝ) = Z := Polynomial.aeval_X Z
    conv_lhs => rw [← hX]
    conv_rhs => rw [← hX]
    dsimp only [QZ]
    rw [← map_mul, mul_comm, map_mul]
  have hy_eq : QZ *ᵥ pVec (T.stageOut f h x g) =
      Polynomial.aeval Z (stabilityNum T) *ᵥ pVec x := by
    have h1 : pVec (T.stageOut f h x g) = pVec x + ∑ k : Fin s, T.weights k • (Z *ᵥ G k) := by
      ext a
      have ha := congrArg (dotProduct (P a)) (stageOut_apply T f h x g)
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul] at ha
      have hLa : ∀ k : Fin s, dotProduct (P a) (f (g k)) = (L *ᵥ G k) a := fun k ↦
        congrFun (hL (g k)) a
      simp_rw [hLa] at ha
      simp only [pVec, affineForm_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, Z, Matrix.smul_mulVec]
      have hmul : (∑ k : Fin s, T.weights k * (h * (L *ᵥ G k) a)) =
          h * ∑ k : Fin s, T.weights k * (L *ᵥ G k) a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul]; linarith
    have hQZ_G : ∀ k : Fin s,
        QZ *ᵥ (Z *ᵥ G k) = (Z * ∑ i : Fin s, adjZ k i) *ᵥ pVec x := fun k ↦ by
      rw [Matrix.mulVec_mulVec, hQZ_comm_Z, ← Matrix.mulVec_mulVec, hG_solve,
        Matrix.mulVec_mulVec]
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hQZ_G]
    rw [stabilityNum_eq_stabilityDenom_add_adjugate T]
    simp only [map_add, map_mul, map_sum, Polynomial.aeval_X, Polynomial.aeval_C,
      Matrix.add_mulVec]
    ext a
    simp only [Pi.add_apply]
    congr 1
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, adjZ, Matrix.map_apply, Algebra.algebraMap_eq_smul_one, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun m_idx _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single m_idx]
    · simp only [Matrix.smul_apply, Matrix.one_apply, reduceIte]
      ring
    · intro x_1 _ hx1
      simp only [Matrix.smul_apply, Matrix.one_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hx1)), smul_eq_mul, mul_zero, zero_mul]
    · intro hm
      exact False.elim (hm (Finset.mem_univ m_idx))
  have hinv := congrArg (QZ⁻¹ *ᵥ ·) hy_eq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul QZ hu, Matrix.one_mulVec,
    Matrix.mulVec_mulVec] at hinv
  rw [matrixStabilityFunction_def]
  exact hinv

/-- Explicit Runge–Kutta specialization of `stageOut_affineVec_eq_matrixStabilityFunction`. -/
theorem explicitStep_affineVec_eq_matrixStabilityFunction {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (P : Fin m → Fin n → ℝ) (r : Fin m → ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (hL : ∀ x : Fin n → ℝ,
      (fun a : Fin m ↦ dotProduct (P a) (f x)) =
        L *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x))
    (h : ℝ) (x : Fin n → ℝ) :
    (fun a : Fin m ↦ affineForm (P a) (r a) (T.explicitStep f h x)) =
      matrixStabilityFunction T (h • L) *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x) := by
  rw [explicitStep_apply]
  have hu : IsUnit (Polynomial.aeval (h • L) (stabilityDenom T)).det := by
    rw [stabilityDenom_of_isExplicit hT, map_one, Matrix.det_one]
    exact isUnit_one
  exact stageOut_affineVec_eq_matrixStabilityFunction T P r L hL
    (T.isStageSolution_explicitStages hT f h x) hu

end AffineHigherIntegrals

/-! ### Diagonal Padé Runge–Kutta Methods and Second-Order Padé Family -/

section DiagonalPadeMethods
variable {s m n : ℕ}

/-- The `i`-th diagonal Padé coefficient `(2s - i)! s! / ((2s)! (s - i)! i!)`, recalling
canonical `Matrix.diagPadeCoeff`. -/
noncomputable abbrev diagPadeCoeff (s i : ℕ) : ℝ := Matrix.diagPadeCoeff s i

/-- Diagonal Padé numerator polynomial `P_s(z) = ∑_{i=0}^s a_i z^i` (``),
recalling canonical `Matrix.diagPadePoly`. -/
noncomputable abbrev diagPadeNum (s : ℕ) : Polynomial ℝ :=
  Matrix.diagPadePoly s (Polynomial.X : Polynomial ℝ)

/-- Diagonal Padé denominator polynomial `Q_s(z) = P_s(-z) = ∑_{i=0}^s (-1)^i a_i z^i`
(``), recalling canonical `Matrix.diagPadePoly`. -/
noncomputable abbrev diagPadeDenom (s : ℕ) : Polynomial ℝ :=
  Matrix.diagPadePoly s (-(Polynomial.X : Polynomial ℝ))

/-- Explicit monomial expansion `P_s(X) = ∑_{i=0}^s C(a_i) X^i` of `diagPadeNum s`. -/
theorem diagPadeNum_eq_sum (s : ℕ) :
    diagPadeNum s =
      ∑ i ∈ Finset.range (s + 1), Polynomial.C (diagPadeCoeff s i) * Polynomial.X ^ i := by
  rw [diagPadeNum, Matrix.diagPadePoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, diagPadeCoeff, Matrix.diagPadeCoeff_def]

/-- Explicit monomial expansion `Q_s(X) = ∑_{i=0}^s C((-1)^i a_i) X^i` of `diagPadeDenom s`. -/
theorem diagPadeDenom_eq_sum (s : ℕ) :
    diagPadeDenom s =
      ∑ i ∈ Finset.range (s + 1),
        Polynomial.C ((-1 : ℝ) ^ i * diagPadeCoeff s i) * Polynomial.X ^ i := by
  rw [diagPadeDenom, Matrix.diagPadePoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, diagPadeCoeff, Matrix.diagPadeCoeff_def, neg_pow,
    map_mul, map_pow, map_neg, map_one]
  ring

/-- Every diagonal Padé coefficient `diagPadeCoeff s i` is strictly positive. -/
private lemma diagPadeCoeff_pos (s i : ℕ) : 0 < diagPadeCoeff s i := by
  rw [diagPadeCoeff, Matrix.diagPadeCoeff_def]
  positivity

private lemma natDegree_sum_C_mul_X_pow {s : ℕ} (c : ℕ → ℝ) (hs : c s ≠ 0) :
    (∑ i ∈ Finset.range (s + 1), Polynomial.C (c i) * Polynomial.X ^ i).natDegree = s := by
  have hcoeff : ∀ k : ℕ,
      (∑ i ∈ Finset.range (s + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff k =
        if k ≤ s then c k else 0 := fun k ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ s
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≠ k := fun h ↦ hk (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simp [hik.symm]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff k, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)]
  · rw [hcoeff s, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact hs

/-- The degree of the diagonal Padé numerator `diagPadeNum s` equals `s` (``). -/
theorem natDegree_diagPadeNum (s : ℕ) : (diagPadeNum s).natDegree = s := by
  rw [diagPadeNum_eq_sum]
  exact natDegree_sum_C_mul_X_pow (diagPadeCoeff s) (diagPadeCoeff_pos s s).ne'

/-- The degree of the diagonal Padé denominator `diagPadeDenom s` equals `s`
(``). -/
theorem natDegree_diagPadeDenom (s : ℕ) : (diagPadeDenom s).natDegree = s := by
  rw [diagPadeDenom_eq_sum]
  exact natDegree_sum_C_mul_X_pow (fun i ↦ (-1 : ℝ) ^ i * diagPadeCoeff s i)
    (mul_ne_zero (pow_ne_zero s (by norm_num)) (diagPadeCoeff_pos s s).ne')

/-- Evaluation of `diagPadeDenom s` at `z` equals evaluation of `diagPadeNum s` at `-z`. -/
theorem aeval_diagPadeDenom_eq_aeval_neg {A : Type*} [Ring A] [Algebra ℝ A] (s : ℕ) (z : A) :
    Polynomial.aeval z (diagPadeDenom s) = Polynomial.aeval (-z) (diagPadeNum s) := by
  simp only [diagPadeDenom, diagPadeNum, Matrix.diagPadePoly_def, map_sum, map_smul, map_pow,
    map_neg, Polynomial.aeval_X]

/-- Functional symmetry `R(-z) R(z) = 1` of the diagonal Padé rational function
`P_s(z) / Q_s(z)` (``). -/
theorem diagPade_symmetry (s : ℕ) {z : ℝ}
    (hq_pos : Polynomial.eval z (diagPadeDenom s) ≠ 0)
    (hq_neg : Polynomial.eval (-z) (diagPadeDenom s) ≠ 0) :
    (Polynomial.eval (-z) (diagPadeNum s) / Polynomial.eval (-z) (diagPadeDenom s)) *
      (Polynomial.eval z (diagPadeNum s) / Polynomial.eval z (diagPadeDenom s)) = 1 := by
  have h1 : Polynomial.eval z (diagPadeDenom s) = Polynomial.eval (-z) (diagPadeNum s) := by
    simpa [Polynomial.coe_aeval_eq_eval] using aeval_diagPadeDenom_eq_aeval_neg s z
  have h2 : Polynomial.eval (-z) (diagPadeDenom s) = Polynomial.eval z (diagPadeNum s) := by
    simpa [Polynomial.coe_aeval_eq_eval, neg_neg] using aeval_diagPadeDenom_eq_aeval_neg s (-z)
  rw [← h1, ← h2]
  field_simp [hq_pos, hq_neg]

private lemma diagPadeNum_one :
    diagPadeNum 1 = 1 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
  rw [diagPadeNum, Matrix.diagPadePoly_one, Polynomial.smul_eq_C_mul]

private lemma diagPadeDenom_one :
    diagPadeDenom 1 = 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
  rw [diagPadeDenom, Matrix.diagPadePoly_one, Polynomial.smul_eq_C_mul]
  ring

private lemma aeval_mul_comm_of_mul_comm {p : Polynomial ℝ}
    {X Y S : Matrix (Fin m) (Fin m) ℝ} (hcomm : X * S = S * Y) :
    Polynomial.aeval X p * S = S * Polynomial.aeval Y p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_mul, mul_add, ihp, ihq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      calc X ^ (k + 1) * S = X * (X ^ k * S) := by rw [pow_succ', Matrix.mul_assoc]
        _ = X * (S * Y ^ k) := by rw [ih]
        _ = (X * S) * Y ^ k := by rw [Matrix.mul_assoc]
        _ = (S * Y) * Y ^ k := by rw [hcomm]
        _ = S * Y ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ']

/-- A Runge–Kutta Butcher tableau `T : ButcherTableau s` is a **diagonal Padé method**
(`Definition 1`, ``) if its stability numerator and denominator equal a common
polynomial factor `g` times the `d`-th diagonal Padé numerator and denominator polynomials
`diagPadeNum d` and `diagPadeDenom d` for some Padé degree `d : ℕ`. -/
def IsDiagonalPadeTableau (T : ButcherTableau s) : Prop :=
  ∃ (d : ℕ) (g : Polynomial ℝ),
    stabilityNum T = g * diagPadeNum d ∧ stabilityDenom T = g * diagPadeDenom d

private lemma matrixStabilityFunction_eq_diagPade {T : ButcherTableau s} {d : ℕ}
    {g : Polynomial ℝ} (hnum : stabilityNum T = g * diagPadeNum d)
    (hden : stabilityDenom T = g * diagPadeDenom d)
    (Z : Matrix (Fin m) (Fin m) ℝ)
    (hu : IsUnit (Polynomial.aeval Z (stabilityDenom T)).det) :
    IsUnit (Polynomial.aeval Z (diagPadeDenom d)).det ∧
    matrixStabilityFunction T Z =
      Polynomial.aeval Z (diagPadeNum d) * (Polynomial.aeval Z (diagPadeDenom d))⁻¹ := by
  let G := Polynomial.aeval Z g
  let P := Polynomial.aeval Z (diagPadeNum d)
  let Q := Polynomial.aeval Z (diagPadeDenom d)
  have hu_mul : IsUnit (G.det * Q.det) := by
    rw [← Matrix.det_mul, ← map_mul, ← hden]
    exact hu
  have huG : IsUnit G.det := (IsUnit.mul_iff.mp hu_mul).1
  have huQ : IsUnit Q.det := (IsUnit.mul_iff.mp hu_mul).2
  have hPQ : P * Q = Q * P := by
    dsimp only [P, Q]
    rw [← map_mul, mul_comm, map_mul]
  have hinv_mul : (G * Q)⁻¹ = Q⁻¹ * G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (G * Q) * (Q⁻¹ * G⁻¹) = G * (Q * Q⁻¹) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G * G⁻¹ := by rw [Matrix.mul_nonsing_inv Q huQ, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv G huG
  have hQP_inv : Q⁻¹ * P = P * Q⁻¹ := by
    calc Q⁻¹ * P = Q⁻¹ * P * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q huQ, Matrix.mul_one]
      _ = Q⁻¹ * (P * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Q⁻¹ * Q) * P * Q⁻¹ := by rw [hPQ]; simp only [Matrix.mul_assoc]
      _ = P * Q⁻¹ := by rw [Matrix.nonsing_inv_mul Q huQ, Matrix.one_mul]
  refine ⟨huQ, ?_⟩
  rw [matrixStabilityFunction_def, hnum, hden, map_mul, map_mul]
  change (G * Q)⁻¹ * (G * P) = P * Q⁻¹
  rw [hinv_mul]
  calc Q⁻¹ * G⁻¹ * (G * P) = Q⁻¹ * (G⁻¹ * G) * P := by simp only [Matrix.mul_assoc]
    _ = Q⁻¹ * P := by rw [Matrix.nonsing_inv_mul G huG, Matrix.mul_one]
    _ = P * Q⁻¹ := hQP_inv

/-- For any diagonal Padé tableau `T`, `matrixStabilityFunction T Z` satisfies
`R_T(-Z) * R_T(Z) = 1` whenever `Q_T(Z)` and `Q_T(-Z)` are nonsingular. -/
theorem IsDiagonalPadeTableau.matrixStabilityFunction_neg_mul {T : ButcherTableau s}
    (hT : IsDiagonalPadeTableau T) (Z : Matrix (Fin m) (Fin m) ℝ)
    (hu_pos : IsUnit (Polynomial.aeval Z (stabilityDenom T)).det)
    (hu_neg : IsUnit (Polynomial.aeval (-Z) (stabilityDenom T)).det) :
    matrixStabilityFunction T (-Z) * matrixStabilityFunction T Z = 1 := by
  rcases hT with ⟨d, g, hnum, hden⟩
  obtain ⟨huQ_pos, hR_pos⟩ := matrixStabilityFunction_eq_diagPade hnum hden Z hu_pos
  obtain ⟨huQ_neg, hR_neg⟩ := matrixStabilityFunction_eq_diagPade hnum hden (-Z) hu_neg
  let Ppos := Polynomial.aeval Z (diagPadeNum d)
  let Pneg := Polynomial.aeval (-Z) (diagPadeNum d)
  have hQpos : Polynomial.aeval Z (diagPadeDenom d) = Pneg := aeval_diagPadeDenom_eq_aeval_neg d Z
  have hQneg : Polynomial.aeval (-Z) (diagPadeDenom d) = Ppos := by
    rw [aeval_diagPadeDenom_eq_aeval_neg d (-Z), neg_neg]
  have hu_Pneg : IsUnit Pneg.det := hQpos ▸ huQ_pos
  have hu_Ppos : IsUnit Ppos.det := hQneg ▸ huQ_neg
  rw [hR_neg, hR_pos, hQneg, hQpos]
  change Pneg * Ppos⁻¹ * (Ppos * Pneg⁻¹) = 1
  calc Pneg * Ppos⁻¹ * (Ppos * Pneg⁻¹)
      = Pneg * (Ppos⁻¹ * Ppos) * Pneg⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Pneg * Pneg⁻¹ := by rw [Matrix.nonsing_inv_mul Ppos hu_Ppos, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv Pneg hu_Pneg

/-- The canonical 1-stage implicit midpoint method is a diagonal Padé Runge–Kutta method
(`d = 1`, `g = 1`). -/
theorem implicitMidpointTableau_isDiagonalPade :
    IsDiagonalPadeTableau implicitMidpointTableau := by
  refine ⟨1, 1, ?_, ?_⟩
  · rw [one_mul, stabilityNum_def, diagPadeNum_one, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.map_apply, Matrix.vecMulVec_apply, Pi.one_apply, smul_eq_mul,
      implicitMidpointTableau_matrix_apply, implicitMidpointTableau_weights_apply, one_mul,
      map_one]
    have hhalf : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_add]; norm_num
    linear_combination -Polynomial.X * hhalf
  · rw [one_mul, stabilityDenom_def, diagPadeDenom_one, Matrix.det_fin_one]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, implicitMidpointTableau_matrix_apply]
    ring

/-- The 3-stage Runge–Kutta Butcher tableau realizing the one-parameter second-order diagonal
Padé family (`\eqref{RKa}`), recovering the midpoint rule (`θ = 0`), trapezoidal rule
(`θ = 1/2`), and Kahan's method (`θ = -1/2` on quadratic vector fields). -/
noncomputable def thetaPadeTableau (θ : ℝ) : ButcherTableau 3 where
  matrix := !![0, 0, 0; θ / 2, (1 - 2 * θ) / 2, θ / 2; θ, 1 - 2 * θ, θ]
  weights := ![θ, 1 - 2 * θ, θ]
  nodes := ![0, 1 / 2, 1]

/-- The 3-stage tableau `thetaPadeTableau θ` is node-consistent for every `θ : ℝ`. -/
theorem thetaPadeTableau_isNodeConsistent (θ : ℝ) : (thetaPadeTableau θ).IsNodeConsistent := by
  rw [isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [thetaPadeTableau, Fin.sum_univ_three] <;> ring

/-- The 3-stage tableau `thetaPadeTableau θ` satisfies the order-two Butcher conditions for
every `θ : ℝ`. -/
theorem thetaPadeTableau_isOrderTwo (θ : ℝ) : (thetaPadeTableau θ).IsOrderTwo := by
  rw [isOrderTwo_iff, isOrderOne_iff]
  constructor <;> simp [thetaPadeTableau, Fin.sum_univ_three] <;> ring

private lemma thetaPadeTableau_entries (θ : ℝ) :
    ((thetaPadeTableau θ).matrix 0 0 = 0 ∧ (thetaPadeTableau θ).matrix 0 1 = 0 ∧
      (thetaPadeTableau θ).matrix 0 2 = 0) ∧
    ((thetaPadeTableau θ).matrix 1 0 = θ / 2 ∧
      (thetaPadeTableau θ).matrix 1 1 = (1 - 2 * θ) / 2 ∧
      (thetaPadeTableau θ).matrix 1 2 = θ / 2) ∧
    ((thetaPadeTableau θ).matrix 2 0 = θ ∧
      (thetaPadeTableau θ).matrix 2 1 = 1 - 2 * θ ∧
      (thetaPadeTableau θ).matrix 2 2 = θ) ∧
    ((thetaPadeTableau θ).weights 0 = θ ∧
      (thetaPadeTableau θ).weights 1 = 1 - 2 * θ ∧
      (thetaPadeTableau θ).weights 2 = θ) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

private lemma thetaPadeTableau_polyC_half (θ : ℝ) :
    Polynomial.C (θ / 2) = Polynomial.C (1 / 2 : ℝ) * Polynomial.C θ ∧
    Polynomial.C ((1 - 2 * θ) / 2) = Polynomial.C (1 / 2 : ℝ) - Polynomial.C θ ∧
    Polynomial.C (1 - 2 * θ) = 1 - 2 * Polynomial.C θ ∧
    Polynomial.C (1 / 2 : ℝ) * 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_mul]; congr 1; ring
  · rw [← map_sub]; congr 1; ring
  · rw [map_sub, map_one, map_mul, map_ofNat]
  · rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num

/-- The stability numerator of `thetaPadeTableau θ` equals `diagPadeNum 1 = 1 + (1/2) X`
independently of `θ` (``). -/
theorem thetaPadeTableau_stabilityNum (θ : ℝ) :
    stabilityNum (thetaPadeTableau θ) = diagPadeNum 1 := by
  obtain ⟨⟨hm00, hm01, hm02⟩, ⟨hm10, hm11, hm12⟩, ⟨hm20, hm21, hm22⟩, ⟨hw0, hw1, hw2⟩⟩ :=
    thetaPadeTableau_entries θ
  obtain ⟨hc1, hc2, hc3, h2⟩ := thetaPadeTableau_polyC_half θ
  rw [stabilityNum_def, diagPadeNum_one, Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, smul_eq_mul, one_mul, Matrix.one_apply,
    Fin.reduceEq, ↓reduceIte, hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22,
    hw0, hw1, hw2, map_zero, hc1, hc2, hc3]
  linear_combination -(Polynomial.X + Polynomial.X ^ 2 * Polynomial.C θ ^ 2) * h2

/-- The stability denominator of `thetaPadeTableau θ` equals `diagPadeDenom 1 = 1 - (1/2) X`
independently of `θ` (``). -/
theorem thetaPadeTableau_stabilityDenom (θ : ℝ) :
    stabilityDenom (thetaPadeTableau θ) = diagPadeDenom 1 := by
  obtain ⟨⟨hm00, hm01, hm02⟩, ⟨hm10, hm11, hm12⟩, ⟨hm20, hm21, hm22⟩, _⟩ :=
    thetaPadeTableau_entries θ
  obtain ⟨hc1, hc2, hc3, h2⟩ := thetaPadeTableau_polyC_half θ
  rw [stabilityDenom_def, diagPadeDenom_one, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.one_apply, Fin.reduceEq, ↓reduceIte, hm00, hm01, hm02, hm10, hm11, hm12,
    hm20, hm21, hm22, map_zero, hc1, hc2, hc3]
  linear_combination (Polynomial.X ^ 2 * Polynomial.C θ ^ 2) * h2

/-- For every `θ : ℝ`, `thetaPadeTableau θ` is a diagonal Padé Runge–Kutta tableau (`d = 1`,
`g = 1`). -/
theorem thetaPadeTableau_isDiagonalPade (θ : ℝ) :
    IsDiagonalPadeTableau (thetaPadeTableau θ) :=
  ⟨1, 1, by rw [one_mul, thetaPadeTableau_stabilityNum],
    by rw [one_mul, thetaPadeTableau_stabilityDenom]⟩

/-- The one-parameter second-order diagonal Padé step relation (`\eqref{RKa}`):
`(x' - x) / h = (1 - 2θ) f((x + x')/2) + θ f(x') + θ f(x)`. -/
def IsThetaPadeStep (f : (Fin n → ℝ) → (Fin n → ℝ)) (θ h : ℝ)
    (x x' : Fin n → ℝ) : Prop :=
  x' - x = h • ((1 - 2 * θ) • f ((1 / 2 : ℝ) • (x + x')) + θ • f x' + θ • f x)

/-- Equivalence between `IsThetaPadeStep f θ h x x'` and the 3-stage Runge–Kutta stage equations
of `thetaPadeTableau θ` (`\eqref{RKa}`). -/
theorem isThetaPadeStep_iff_exists_stageSolution (f : (Fin n → ℝ) → (Fin n → ℝ))
    (θ h : ℝ) (x x' : Fin n → ℝ) :
    IsThetaPadeStep f θ h x x' ↔
      ∃ g : Fin 3 → Fin n → ℝ,
        (thetaPadeTableau θ).IsStageSolution f h x g ∧
        (thetaPadeTableau θ).stageOut f h x g = x' := by
  obtain ⟨⟨hm00, hm01, hm02⟩, ⟨hm10, hm11, hm12⟩, ⟨hm20, hm21, hm22⟩, ⟨hw0, hw1, hw2⟩⟩ :=
    thetaPadeTableau_entries θ
  constructor
  · intro hstep
    let g : Fin 3 → Fin n → ℝ := ![x, (1 / 2 : ℝ) • (x + x'), x']
    have hg : g 0 = x ∧ g 1 = (1 / 2 : ℝ) • (x + x') ∧ g 2 = x' := ⟨rfl, rfl, rfl⟩
    have hstepk : ∀ k : Fin n,
        x' k - x k = h * ((1 - 2 * θ) * f ((1 / 2 : ℝ) • (x + x')) k +
          θ * f x' k + θ * f x k) := fun k ↦ by
      simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hstep k
    refine ⟨g, ?_, ?_⟩
    · rw [isStageSolution_iff_forall]
      intro i; fin_cases i
      · change x + h • ∑ j : Fin 3, (thetaPadeTableau θ).matrix 0 j • f (g j) = g 0
        simp only [Fin.sum_univ_three, hm00, hm01, hm02, hg.1, zero_smul, add_zero, smul_zero]
      · change x + h • ∑ j : Fin 3, (thetaPadeTableau θ).matrix 1 j • f (g j) = g 1
        ext k; have hk := hstepk k
        simp only [Fin.sum_univ_three, hm10, hm11, hm12, hg.1, hg.2.1, hg.2.2,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · change x + h • ∑ j : Fin 3, (thetaPadeTableau θ).matrix 2 j • f (g j) = g 2
        ext k; have hk := hstepk k
        simp only [Fin.sum_univ_three, hm20, hm21, hm22, hg.1, hg.2.1, hg.2.2,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · rw [stageOut_apply]; ext k; have hk := hstepk k
      simp only [Fin.sum_univ_three, hw0, hw1, hw2, hg.1, hg.2.1, hg.2.2,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · rintro ⟨g, hg, hout⟩
    have hst := isStageSolution_iff_forall.mp hg
    have hg0 : g 0 = x := by
      simpa only [Fin.sum_univ_three, hm00, hm01, hm02, zero_smul, add_zero, smul_zero] using
        (hst 0).symm
    have hg2 : g 2 = x' := by
      rw [stageOut_apply] at hout; rw [← hout]
      simpa only [Fin.sum_univ_three, hm20, hm21, hm22, hw0, hw1, hw2] using (hst 2).symm
    have hg1 : g 1 = (1 / 2 : ℝ) • (x + x') := by
      ext k; have h1k := congrFun (hst 1) k; have h2k := congrFun (hst 2) k
      rw [hg2] at h2k
      simp only [Fin.sum_univ_three, hm10, hm11, hm12, hm20, hm21, hm22,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1k h2k ⊢; linarith
    rw [stageOut_apply] at hout; ext k; have hk := congrFun hout k
    simp only [Fin.sum_univ_three, hw0, hw1, hw2, hg0, hg1, hg2,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- On any linear ODE `f(y) = L *ᵥ y`, every solution `x'` of `IsThetaPadeStep` satisfies the
second-order diagonal Padé recurrence `(I - (h/2) L) x' = (I + (h/2) L) x` (``),
independently of `θ`. -/
theorem thetaPadeStep_linear_eq (L : Matrix (Fin n) (Fin n) ℝ) (θ h : ℝ)
    {x x' : Fin n → ℝ} (hstep : IsThetaPadeStep (fun y ↦ L *ᵥ y) θ h x x') :
    (1 - ((1 / 2 : ℝ) * h) • L) *ᵥ x' = (1 + ((1 / 2 : ℝ) * h) • L) *ᵥ x := by
  ext i
  have hi := congrFun hstep i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add,
    Matrix.mulVec_smul, smul_eq_mul] at hi
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- For a quadratic vector field `f(y) = Q(y, y) + B y + c₀` where `Q` is symmetric bilinear,
`IsThetaPadeStep f (-1/2) h x x'` coincides with Kahan's bilinearly polarized discretization
`x' - x = h • (Q(x, x') + (1/2) B (x + x') + c₀)`. -/
theorem thetaPadeStep_neg_half_quadratic
    (Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hQ_add_left : ∀ u v w : Fin n → ℝ, Q (u + v) w = Q u w + Q v w)
    (hQ_add_right : ∀ u v w : Fin n → ℝ, Q u (v + w) = Q u v + Q u w)
    (hQ_smul_left : ∀ (a : ℝ) (u v : Fin n → ℝ), Q (a • u) v = a • Q u v)
    (hQ_smul_right : ∀ (a : ℝ) (u v : Fin n → ℝ), Q u (a • v) = a • Q u v)
    (hQ_symm : ∀ u v : Fin n → ℝ, Q u v = Q v u)
    (B : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ) (h : ℝ) (x x' : Fin n → ℝ) :
    IsThetaPadeStep (fun y ↦ Q y y + B *ᵥ y + c₀) (-1 / 2 : ℝ) h x x' ↔
      x' - x = h • (Q x x' + (1 / 2 : ℝ) • (B *ᵥ (x + x')) + c₀) := by
  have hrhs : (1 - 2 * (-1 / 2 : ℝ)) • (Q ((1 / 2 : ℝ) • (x + x')) ((1 / 2 : ℝ) • (x + x')) +
        B *ᵥ ((1 / 2 : ℝ) • (x + x')) + c₀) +
      (-1 / 2 : ℝ) • (Q x' x' + B *ᵥ x' + c₀) + (-1 / 2 : ℝ) • (Q x x + B *ᵥ x + c₀) =
      Q x x' + (1 / 2 : ℝ) • (B *ᵥ (x + x')) + c₀ := by
    ext i
    simp only [hQ_add_left, hQ_add_right, hQ_smul_left, hQ_smul_right, hQ_symm x' x,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [IsThetaPadeStep, hrhs]

private lemma aeval_thetaPadeTableau_stabilityDenom (θ h : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Polynomial.aeval (h • M) (stabilityDenom (thetaPadeTableau θ)) =
      1 - ((1 / 2 : ℝ) * h) • M ∧
    Polynomial.aeval (-(h • M)) (stabilityDenom (thetaPadeTableau θ)) =
      1 + ((1 / 2 : ℝ) * h) • M := by
  rw [thetaPadeTableau_stabilityDenom, diagPadeDenom_one]
  refine ⟨?_, ?_⟩
  · rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  · rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_neg,
      sub_neg_eq_add, smul_smul]

end DiagonalPadeMethods

/-! ### Exact Quadratic Preservation for Skew-Symmetric × Symmetric Subsystems and Linear ODEs -/

section SkewSymmetricQuadraticPreservation
variable {s m n : ℕ}

private lemma hasFDerivAt_quadForm_affine (P : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (hS : Sᵀ = S) (x : Fin n → ℝ) :
    let pVec : (Fin n → ℝ) → (Fin m → ℝ) := fun y a ↦ affineForm (P a) (r a) y
    ∃ H' : (Fin n → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ dotProduct (pVec y) (S *ᵥ pVec y)) H' x ∧
        ∀ v : Fin n → ℝ,
          H' v = 2 * dotProduct (S *ᵥ pVec x) (fun a ↦ dotProduct (P a) v) := by
  intro pVec
  have hSym : ∀ a b : Fin m, S b a = S a b := fun a b ↦ congrFun (congrFun hS a) b
  have hsum : (fun y : Fin n → ℝ ↦ dotProduct (pVec y) (S *ᵥ pVec y)) =
      fun y ↦ ∑ a : Fin m, ∑ b : Fin m, S a b * (pVec y a * pVec y b) := by
    ext y
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hterm : ∀ a b : Fin m, ∃ D : (Fin n → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin n → ℝ ↦ S a b * (pVec y a * pVec y b)) D x ∧
        ∀ v : Fin n → ℝ, D v =
          S a b * pVec x b * dotProduct (P a) v + S a b * pVec x a * dotProduct (P b) v := by
    intro a b
    have hmul := (differentiable_affineForm (P a) (r a) x).hasFDerivAt.fun_mul
      (differentiable_affineForm (P b) (r b) x).hasFDerivAt
    refine ⟨S a b • _, hmul.const_smul (S a b), fun v ↦ ?_⟩
    simp only [smul_apply, add_apply, fderiv_affineForm_apply, smul_eq_mul]
    ring
  choose D hD_has hD_eval using hterm
  refine ⟨∑ a : Fin m, ∑ b : Fin m, D a b, ?_, fun v ↦ ?_⟩
  · rw [hsum]
    exact HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ hD_has a b
  · simp only [sum_apply, hD_eval, Finset.sum_add_distrib]
    have h1 : (∑ a : Fin m, ∑ b : Fin m, S a b * pVec x b * dotProduct (P a) v) =
        dotProduct (S *ᵥ pVec x) (fun a ↦ dotProduct (P a) v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
    have h2 : (∑ a : Fin m, ∑ b : Fin m, S a b * pVec x a * dotProduct (P b) v) =
        dotProduct (S *ᵥ pVec x) (fun a ↦ dotProduct (P a) v) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hSym a b]
    rw [h1, h2]
    ring

/-- **Continuous Quadratic First Integral (``)**: if
`pVec x : Fin m → ℝ := fun a ↦ affineForm (P a) (r a) x` satisfies
`(fun a ↦ dotProduct (P a) (f x)) = (A * S) *ᵥ pVec x` with `Aᵀ = -A` and `Sᵀ = S`, then
`H(x) = dotProduct (pVec x) (S *ᵥ pVec x)` is a continuous first integral of `f`. -/
theorem isFirstIntegral_skewSymm_quadForm
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (P : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (A S : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A) (hS : Sᵀ = S)
    (hL : ∀ x : Fin n → ℝ,
      (fun a : Fin m ↦ dotProduct (P a) (f x)) =
        (A * S) *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x)) :
    IsFirstIntegral f (fun x ↦
      dotProduct (fun a : Fin m ↦ affineForm (P a) (r a) x)
        (S *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x))) := by
  let pVec : (Fin n → ℝ) → (Fin m → ℝ) := fun y a ↦ affineForm (P a) (r a) y
  have hH_fderiv := hasFDerivAt_quadForm_affine P r S hS
  refine ⟨fun x ↦ (hH_fderiv x).choose_spec.1.differentiableAt, fun x ↦ ?_⟩
  rw [(hH_fderiv x).choose_spec.1.fderiv, (hH_fderiv x).choose_spec.2, hL x, ← Matrix.mulVec_mulVec]
  let w : Fin m → ℝ := S *ᵥ pVec x
  have hskew : dotProduct w (A *ᵥ w) = 0 := by
    have h1 : dotProduct w (A *ᵥ w) = -dotProduct w (A *ᵥ w) := by
      calc dotProduct w (A *ᵥ w)
          = dotProduct (w ᵥ* A) w := Matrix.dotProduct_mulVec w A w
        _ = dotProduct (Aᵀ *ᵥ w) w := by rw [Matrix.mulVec_transpose]
        _ = dotProduct ((-A) *ᵥ w) w := by rw [hA]
        _ = -dotProduct (A *ᵥ w) w := by rw [Matrix.neg_mulVec, neg_dotProduct]
        _ = -dotProduct w (A *ᵥ w) := by rw [dotProduct_comm]
    linarith
  change 2 * dotProduct w (A *ᵥ w) = 0
  rw [hskew, mul_zero]

private lemma aeval_transpose_eq {p : Polynomial ℝ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (Polynomial.aeval M p)ᵀ = Polynomial.aeval Mᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a =>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_pow]

private lemma dotProduct_mulVec_left (M : Matrix (Fin m) (Fin m) ℝ) (v w : Fin m → ℝ) :
    dotProduct (M *ᵥ v) w = dotProduct v (Mᵀ *ᵥ w) := by
  calc dotProduct (M *ᵥ v) w
      = dotProduct w (M *ᵥ v) := dotProduct_comm _ _
    _ = dotProduct (w ᵥ* M) v := Matrix.dotProduct_mulVec w M v
    _ = dotProduct v (w ᵥ* M) := dotProduct_comm _ _
    _ = dotProduct v (Mᵀ *ᵥ w) := by rw [Matrix.mulVec_transpose]

private lemma matrixStabilityFunction_transpose_mul_symm_mul_eq {T : ButcherTableau s}
    (hT : IsDiagonalPadeTableau T) {Z S : Matrix (Fin m) (Fin m) ℝ}
    (hZS : Zᵀ * S + S * Z = 0)
    (hu_pos : IsUnit (Polynomial.aeval Z (stabilityDenom T)).det) :
    (matrixStabilityFunction T Z)ᵀ * S * matrixStabilityFunction T Z = S := by
  rcases hT with ⟨d, g, hnum, hden⟩
  obtain ⟨huQ_pos, hR_eq⟩ := matrixStabilityFunction_eq_diagPade hnum hden Z hu_pos
  let Ppos := Polynomial.aeval Z (diagPadeNum d)
  let Pneg := Polynomial.aeval (-Z) (diagPadeNum d)
  have hQpos : Polynomial.aeval Z (diagPadeDenom d) = Pneg := aeval_diagPadeDenom_eq_aeval_neg d Z
  have hu_Pneg : IsUnit Pneg.det := hQpos ▸ huQ_pos
  have hu_PnegT : IsUnit Pnegᵀ.det := by
    rw [Matrix.det_transpose]
    exact hu_Pneg
  have hZT_S : Zᵀ * S = S * (-Z) := by
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left hZS
  have hnegZT_S : (-Z)ᵀ * S = S * Z := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, hZT_S, Matrix.mul_neg, neg_neg]
  have hcomm_pos : Pposᵀ * S = S * Pneg := by
    dsimp only [Ppos, Pneg]
    rw [aeval_transpose_eq]
    exact aeval_mul_comm_of_mul_comm hZT_S
  have hcomm_neg : Pnegᵀ * S = S * Ppos := by
    dsimp only [Ppos, Pneg]
    rw [aeval_transpose_eq]
    exact aeval_mul_comm_of_mul_comm hnegZT_S
  have hPcomm : Pneg * Ppos = Ppos * Pneg := by
    have hZcomm : Pneg * Z = Z * Pneg :=
      aeval_mul_comm_of_mul_comm (by noncomm_ring : (-Z) * Z = Z * (-Z))
    exact (aeval_mul_comm_of_mul_comm hZcomm.symm).symm
  rw [hR_eq, hQpos]
  change (Ppos * Pneg⁻¹)ᵀ * S * (Ppos * Pneg⁻¹) = S
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc (Pnegᵀ)⁻¹ * Pposᵀ * S * (Ppos * Pneg⁻¹)
      = (Pnegᵀ)⁻¹ * (Pposᵀ * S) * (Ppos * Pneg⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (Pnegᵀ)⁻¹ * (S * Pneg) * (Ppos * Pneg⁻¹) := by rw [hcomm_pos]
    _ = (Pnegᵀ)⁻¹ * S * (Pneg * Ppos * Pneg⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (Pnegᵀ)⁻¹ * S * (Ppos * (Pneg * Pneg⁻¹)) := by rw [hPcomm]; simp only [Matrix.mul_assoc]
    _ = (Pnegᵀ)⁻¹ * (S * Ppos) := by
        rw [Matrix.mul_nonsing_inv Pneg hu_Pneg, Matrix.mul_one, Matrix.mul_assoc]
    _ = (Pnegᵀ)⁻¹ * (Pnegᵀ * S) := by rw [hcomm_neg]
    _ = ((Pnegᵀ)⁻¹ * Pnegᵀ) * S := by rw [Matrix.mul_assoc]
    _ = S := by rw [Matrix.nonsing_inv_mul Pnegᵀ hu_PnegT, Matrix.one_mul]

/-- **Exact Quadratic Preservation by Diagonal Padé Runge–Kutta Methods (``)**:
if `pVec x : Fin m → ℝ := fun a ↦ affineForm (P a) (r a) x` satisfies
`(fun a ↦ dotProduct (P a) (f x)) = (A * S) *ᵥ pVec x` with `Aᵀ = -A` and `Sᵀ = S`, then any
diagonal Padé Runge–Kutta method preserves `H(x) = dotProduct (pVec x) (S *ᵥ pVec x)` exactly. -/
theorem stageOut_skewSymm_quadForm_preserved {T : ButcherTableau s}
    (hT : IsDiagonalPadeTableau T) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (P : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (A S : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A) (hS : Sᵀ = S)
    (hL : ∀ x : Fin n → ℝ,
      (fun a : Fin m ↦ dotProduct (P a) (f x)) =
        (A * S) *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x))
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu_pos : IsUnit (Polynomial.aeval (h • (A * S)) (stabilityDenom T)).det) :
    let pVec : (Fin n → ℝ) → (Fin m → ℝ) := fun y a ↦ affineForm (P a) (r a) y
    dotProduct (pVec (T.stageOut f h x g)) (S *ᵥ pVec (T.stageOut f h x g)) =
      dotProduct (pVec x) (S *ᵥ pVec x) := by
  intro pVec
  let Z : Matrix (Fin m) (Fin m) ℝ := h • (A * S)
  have hp_evol : pVec (T.stageOut f h x g) = matrixStabilityFunction T Z *ᵥ pVec x :=
    stageOut_affineVec_eq_matrixStabilityFunction T P r (A * S) hL hY hu_pos
  have hZS : Zᵀ * S + S * Z = 0 := by
    simp [Z, Matrix.transpose_smul, Matrix.transpose_mul, hA, hS, Matrix.mul_assoc]
  have horth : (matrixStabilityFunction T Z)ᵀ * S * matrixStabilityFunction T Z = S :=
    matrixStabilityFunction_transpose_mul_symm_mul_eq hT hZS hu_pos
  rw [hp_evol]
  calc dotProduct (matrixStabilityFunction T Z *ᵥ pVec x)
          (S *ᵥ (matrixStabilityFunction T Z *ᵥ pVec x))
      = dotProduct (pVec x)
          ((matrixStabilityFunction T Z)ᵀ *ᵥ (S *ᵥ (matrixStabilityFunction T Z *ᵥ pVec x))) :=
        dotProduct_mulVec_left _ _ _
    _ = dotProduct (pVec x)
          (((matrixStabilityFunction T Z)ᵀ * S * matrixStabilityFunction T Z) *ᵥ pVec x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = dotProduct (pVec x) (S *ᵥ pVec x) := by rw [horth]

/-- **Exact Quadratic Preservation by the Second-Order Padé Family (`\eqref{RKa}`)**: if
`pVec x : Fin m → ℝ := fun a ↦ affineForm (P a) (r a) x` satisfies
`(fun a ↦ dotProduct (P a) (f x)) = (A * S) *ᵥ pVec x` with `Aᵀ = -A` and `Sᵀ = S`, then any
solution `x'` of `IsThetaPadeStep f θ h x x'` preserves `dotProduct (pVec x) (S *ᵥ pVec x)`
whenever `I - (h/2) A S` is nonsingular. -/
theorem thetaPadeStep_skewSymm_quadForm_preserved
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (P : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (A S : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A) (hS : Sᵀ = S)
    (hL : ∀ x : Fin n → ℝ,
      (fun a : Fin m ↦ dotProduct (P a) (f x)) =
        (A * S) *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x))
    (θ h : ℝ) {x x' : Fin n → ℝ} (hstep : IsThetaPadeStep f θ h x x')
    (hu_minus : IsUnit (1 - ((1 / 2 : ℝ) * h) • (A * S)).det) :
    let pVec : (Fin n → ℝ) → (Fin m → ℝ) := fun y a ↦ affineForm (P a) (r a) y
    dotProduct (pVec x') (S *ᵥ pVec x') = dotProduct (pVec x) (S *ᵥ pVec x) := by
  intro pVec
  obtain ⟨g, hg, hout⟩ := (isThetaPadeStep_iff_exists_stageSolution f θ h x x').mp hstep
  obtain ⟨hpos, _⟩ := aeval_thetaPadeTableau_stabilityDenom θ h (A * S)
  have hpres := stageOut_skewSymm_quadForm_preserved (thetaPadeTableau_isDiagonalPade θ)
    P r A S hA hS hL hg (hpos.symm ▸ hu_minus)
  dsimp only at hpres
  rwa [hout] at hpres

/-- Unconditional non-vacuity witness for `stageOut_skewSymm_quadForm_preserved` using the
implicit midpoint method on the planar harmonic oscillator `A = !![0, 1; -1, 0]`, `S = 1`,
`h = 1`, and `x = ![1, 0]`. -/
theorem stageOut_skewSymm_quadForm_preserved_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; -1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Fin 2 → Fin 2 → ℝ := fun a ↦ Pi.single a 1
    let r : Fin 2 → ℝ := 0
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ (A * S) *ᵥ y
    let x : Fin 2 → ℝ := ![1, 0]
    let g : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![4 / 5, -2 / 5]
    IsDiagonalPadeTableau implicitMidpointTableau ∧
      Aᵀ = -A ∧ Sᵀ = S ∧
      (∀ y : Fin 2 → ℝ,
        (fun a : Fin 2 ↦ dotProduct (P a) (f y)) =
          (A * S) *ᵥ (fun a : Fin 2 ↦ affineForm (P a) (r a) y)) ∧
      implicitMidpointTableau.IsStageSolution f 1 x g ∧
      IsUnit (Polynomial.aeval ((1 : ℝ) • (A * S))
        (stabilityDenom implicitMidpointTableau)).det ∧
      let pVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y a ↦ affineForm (P a) (r a) y
      dotProduct (pVec (implicitMidpointTableau.stageOut f 1 x g))
        (S *ᵥ pVec (implicitMidpointTableau.stageOut f 1 x g)) =
        dotProduct (pVec x) (S *ᵥ pVec x) := by
  intro A S P r f x g
  have hT := implicitMidpointTableau_isDiagonalPade
  have hA : Aᵀ = -A := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hS : Sᵀ = S := Matrix.transpose_one
  have hL : ∀ y : Fin 2 → ℝ,
      (fun a : Fin 2 ↦ dotProduct (P a) (f y)) =
        (A * S) *ᵥ (fun a : Fin 2 ↦ affineForm (P a) (r a) y) := fun y ↦ by
    have hp : (fun a : Fin 2 ↦ affineForm (P a) (r a) y) = y := by
      ext a; simp [P, r, affineForm_apply]
    rw [hp]; ext a; simp [P, f]
  have hY : implicitMidpointTableau.IsStageSolution f 1 x g := by
    rw [isStageSolution_iff_forall]
    intro i; fin_cases i; ext k
    fin_cases k <;>
      norm_num [f, A, S, x, g, implicitMidpointTableau_matrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hden : stabilityDenom implicitMidpointTableau = diagPadeDenom 1 := by
    rw [stabilityDenom_def, diagPadeDenom_one, Matrix.det_fin_one]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, implicitMidpointTableau_matrix_apply]; ring
  have hu_pos : IsUnit (Polynomial.aeval ((1 : ℝ) • (A * S))
      (stabilityDenom implicitMidpointTableau)).det := by
    rw [hden, diagPadeDenom_one, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num [A])
  exact ⟨hT, hA, hS, hL, hY, hu_pos,
    stageOut_skewSymm_quadForm_preserved hT P r A S hA hS hL hY hu_pos⟩

/-- Algebraic characterization of arbitrary (possibly singular or inhomogeneous) quadratic first
integrals `H(x) = xᵀ S x + qᵀ x + r` for a linear ODE `dx/dt = M x`: `H` is a first integral
of `M` if and only if `Mᵀ * S + S * M = 0` and `Mᵀ *ᵥ q = 0`. -/
theorem isFirstIntegral_linear_quad_iff (M S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S)
    (q : Fin n → ℝ) (r : ℝ) :
    IsFirstIntegral (fun x : Fin n → ℝ ↦ M *ᵥ x)
      (fun x ↦ dotProduct x (S *ᵥ x) + dotProduct q x + r) ↔
      (Mᵀ * S + S * M = 0 ∧ Mᵀ *ᵥ q = 0) := by
  let P : Fin n → Fin n → ℝ := fun a ↦ Pi.single a 1
  have hp_id : ∀ y : Fin n → ℝ, (fun a : Fin n ↦ affineForm (P a) (0 : ℝ) y) = y := fun y ↦ by
    ext a; simp [P, affineForm_apply]
  have hP_dot : ∀ v : Fin n → ℝ, (fun a : Fin n ↦ dotProduct (P a) v) = v := fun v ↦ by
    ext a; simp [P]
  have hH_fderiv : ∀ x : Fin n → ℝ, ∃ H' : (Fin n → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin n → ℝ ↦ dotProduct y (S *ᵥ y) + dotProduct q y + r) H' x ∧
        ∀ v : Fin n → ℝ, H' v = 2 * dotProduct x (S *ᵥ v) + dotProduct q v := fun x ↦ by
    obtain ⟨Dq, hDq_has, hDq_eval⟩ := hasFDerivAt_quadForm_affine P 0 S hS x
    have hq_fn : (fun y : Fin n → ℝ ↦
        dotProduct (fun a ↦ affineForm (P a) ((0 : Fin n → ℝ) a) y)
          (S *ᵥ fun a ↦ affineForm (P a) ((0 : Fin n → ℝ) a) y)) =
        fun y ↦ dotProduct y (S *ᵥ y) := by
      ext y; simpa [Pi.zero_apply] using congrArg (fun u ↦ dotProduct u (S *ᵥ u)) (hp_id y)
    rw [hq_fn] at hDq_has
    refine ⟨Dq + ∑ i : Fin n, q i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ), ?_,
      fun v ↦ ?_⟩
    · have hfn : (fun y : Fin n → ℝ ↦ dotProduct y (S *ᵥ y) + dotProduct q y + r) =
          fun y ↦ dotProduct y (S *ᵥ y) + affineForm q r y := by
            ext y; simp [affineForm_apply]; ring
      rw [hfn]; exact hDq_has.add (hasFDerivAt_affineForm q r x)
    · rw [add_apply, hDq_eval v, hP_dot v]
      dsimp only
      have hx : (fun a ↦ affineForm (P a) ((0 : Fin n → ℝ) a) x) = x := hp_id x
      rw [hx, dotProduct_mulVec_left, hS]; simp [dotProduct]
  have hquad_id : ∀ x : Fin n → ℝ,
      2 * dotProduct x (S *ᵥ (M *ᵥ x)) = dotProduct x ((Mᵀ * S + S * M) *ᵥ x) := fun x ↦ by
    have h1 : dotProduct x ((Mᵀ * S) *ᵥ x) = dotProduct x (S *ᵥ (M *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left M, dotProduct_comm,
        dotProduct_mulVec_left S, hS]
    rw [Matrix.add_mulVec, dotProduct_add, h1, Matrix.mulVec_mulVec]; ring
  rw [isFirstIntegral_iff]
  constructor
  · rintro ⟨_, hf⟩
    have heq : ∀ x : Fin n → ℝ,
        2 * dotProduct x (S *ᵥ (M *ᵥ x)) + dotProduct q (M *ᵥ x) = 0 := fun x ↦ by
      have hfx := hf x
      rwa [(hH_fderiv x).choose_spec.1.fderiv, (hH_fderiv x).choose_spec.2] at hfx
    have hq_zero : ∀ x : Fin n → ℝ, dotProduct q (M *ᵥ x) = 0 := fun x ↦ by
      have hp := heq x; have hm := heq (-x)
      simp only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at hm; linarith
    have hK_zero : ∀ x : Fin n → ℝ, dotProduct x ((Mᵀ * S + S * M) *ᵥ x) = 0 := fun x ↦ by
      have hp := heq x; have hqx := hq_zero x; rw [← hquad_id x]; linarith
    constructor
    · let K : Matrix (Fin n) (Fin n) ℝ := Mᵀ * S + S * M
      have hK_sym : Kᵀ = K := by
        simp [K, Matrix.transpose_add, Matrix.transpose_mul, hS, add_comm]
      have hsingle : ∀ a b : Fin n,
          dotProduct (Pi.single a (1 : ℝ)) (K *ᵥ Pi.single b (1 : ℝ)) = K a b := fun a b ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hK_diag : ∀ i : Fin n, K i i = 0 := fun i ↦ by
        rw [← hsingle i i]; exact hK_zero (Pi.single i 1)
      ext i j
      have hij := hK_zero (Pi.single i 1 + Pi.single j 1)
      have hKji : K j i = K i j := congrFun (congrFun hK_sym i) j
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at hij
      change K i j = 0
      rw [hsingle i i, hsingle i j, hsingle j i, hsingle j j, hK_diag i, hK_diag j, hKji] at hij
      linarith
    · ext i; have h := hq_zero (Pi.single i 1)
      rw [dotProduct_comm, dotProduct_mulVec_left] at h
      simpa [dotProduct, Pi.single_apply] using h
  · rintro ⟨hMS, hMq⟩
    refine ⟨fun x ↦ (hH_fderiv x).choose_spec.1.differentiableAt, fun x ↦ ?_⟩
    rw [(hH_fderiv x).choose_spec.1.fderiv, (hH_fderiv x).choose_spec.2, hquad_id x, hMS,
      Matrix.zero_mulVec, dotProduct_zero, zero_add, dotProduct_comm, dotProduct_mulVec_left, hMq,
      dotProduct_zero]

/-- When `S` is symmetric and nonsingular (`IsUnit S.det`), any linear ODE matrix `M` satisfying
`Mᵀ * S + S * M = 0` factors as `M = A * S` with skew-symmetric `A = M * S⁻¹`
(`AffineDPs.tex`, line 655). -/
theorem linear_eq_skew_mul_of_isUnit_det (M S : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = S) (huS : IsUnit S.det) (hMS : Mᵀ * S + S * M = 0) :
    (M * S⁻¹)ᵀ = -(M * S⁻¹) ∧ M = (M * S⁻¹) * S := by
  have hSinvT : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS]
  have hMtS : Mᵀ * S = -(S * M) := eq_neg_of_add_eq_zero_left hMS
  refine ⟨?_, by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S huS, Matrix.mul_one]⟩
  calc (M * S⁻¹)ᵀ = (S⁻¹)ᵀ * Mᵀ := Matrix.transpose_mul M S⁻¹
    _ = S⁻¹ * (Mᵀ * (S * S⁻¹)) := by rw [hSinvT, Matrix.mul_nonsing_inv S huS, Matrix.mul_one]
    _ = S⁻¹ * (-(S * M)) * S⁻¹ := by rw [← Matrix.mul_assoc Mᵀ S S⁻¹, hMtS, Matrix.mul_assoc]
    _ = -((S⁻¹ * S) * (M * S⁻¹)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(M * S⁻¹) := by rw [Matrix.nonsing_inv_mul S huS, Matrix.one_mul]

private lemma aeval_transpose_mulVec_of_mulVec_eq_zero {p : Polynomial ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} (hZq : Zᵀ *ᵥ q = 0) :
    (Polynomial.aeval Z p)ᵀ *ᵥ q = (p.eval 0) • q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [Matrix.transpose_add, Matrix.add_mulVec, ih₁, ih₂, add_smul]
  | monomial k a =>
    cases k with
    | zero => simp [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.smul_mulVec]
    | succ k =>
      have hpow : Zᵀ ^ (k + 1) *ᵥ q = 0 := by
        rw [pow_succ, ← Matrix.mulVec_mulVec, hZq, Matrix.mulVec_zero]
      simp [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.smul_mulVec, hpow]

/-- **Full Corollary 6 (`AffineDPs.tex`, lines 649–658)**: for ANY linear ODE `dx/dt = M x`
admitting ANY quadratic first integral `H(x) = xᵀ S x + qᵀ x + r` (with symmetric `S`, possibly
singular, and arbitrary linear/constant terms `q`, `r`):
1. Every diagonal Padé Runge–Kutta method preserves `H` exactly.
2. Every method in the one-parameter second-order diagonal Padé family (`IsThetaPadeStep`)
   preserves `H` exactly. -/
theorem linear_quadForm_preserved_of_isFirstIntegral (M S : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = S) (q : Fin n → ℝ) (r : ℝ)
    (hH : IsFirstIntegral (fun x : Fin n → ℝ ↦ M *ᵥ x)
      (fun x ↦ dotProduct x (S *ᵥ x) + dotProduct q x + r)) :
    let H : (Fin n → ℝ) → ℝ := fun x ↦ dotProduct x (S *ᵥ x) + dotProduct q x + r
    (∀ {s : ℕ} {T : ButcherTableau s}, IsDiagonalPadeTableau T →
      ∀ {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ},
      T.IsStageSolution (fun y ↦ M *ᵥ y) h x g →
      IsUnit (Polynomial.aeval (h • M) (stabilityDenom T)).det →
      H (T.stageOut (fun y ↦ M *ᵥ y) h x g) = H x) ∧
    (∀ {θ h : ℝ} {x x' : Fin n → ℝ},
      IsThetaPadeStep (fun y ↦ M *ᵥ y) θ h x x' →
      IsUnit (1 - ((1 / 2 : ℝ) * h) • M).det →
      H x' = H x) := by
  intro H
  obtain ⟨hMS, hMq⟩ := (isFirstIntegral_linear_quad_iff M S hS q r).mp hH
  have hpart1 : ∀ {s : ℕ} {T : ButcherTableau s}, IsDiagonalPadeTableau T →
      ∀ {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ},
      T.IsStageSolution (fun y ↦ M *ᵥ y) h x g →
      IsUnit (Polynomial.aeval (h • M) (stabilityDenom T)).det →
      H (T.stageOut (fun y ↦ M *ᵥ y) h x g) = H x := by
    intro s T hT h x g hY hu_pos
    let P : Fin n → Fin n → ℝ := fun a ↦ Pi.single a 1
    let r0 : Fin n → ℝ := 0
    have hp_id : ∀ y : Fin n → ℝ, (fun a : Fin n ↦ affineForm (P a) (r0 a) y) = y := fun y ↦ by
      ext a; simp [P, r0, affineForm_apply]
    have hL : ∀ y : Fin n → ℝ, (fun a : Fin n ↦ dotProduct (P a) (M *ᵥ y)) =
        M *ᵥ (fun a : Fin n ↦ affineForm (P a) (r0 a) y) := fun y ↦ by
      rw [hp_id]; ext a; simp [P]
    have hevol : T.stageOut (fun y ↦ M *ᵥ y) h x g = matrixStabilityFunction T (h • M) *ᵥ x := by
      have h1 := stageOut_affineVec_eq_matrixStabilityFunction T P r0 M hL hY hu_pos
      rwa [hp_id, hp_id] at h1
    let Z : Matrix (Fin n) (Fin n) ℝ := h • M
    let R : Matrix (Fin n) (Fin n) ℝ := matrixStabilityFunction T Z
    have hZS : Zᵀ * S + S * Z = 0 := by
      calc Zᵀ * S + S * Z = h • (Mᵀ * S + S * M) := by simp [Z, Matrix.transpose_smul, smul_add]
        _ = 0 := by rw [hMS, smul_zero]
    have horth : Rᵀ * S * R = S :=
      matrixStabilityFunction_transpose_mul_symm_mul_eq hT hZS hu_pos
    have hZq : Zᵀ *ᵥ q = 0 := by simp [Z, Matrix.transpose_smul, Matrix.smul_mulVec, hMq]
    have hPq : (Polynomial.aeval Z (stabilityNum T))ᵀ *ᵥ q = q := by
      rw [aeval_transpose_mulVec_of_mulVec_eq_zero hZq, eval_zero_stabilityNum, one_smul]
    have hQq : (Polynomial.aeval Z (stabilityDenom T))ᵀ *ᵥ q = q := by
      rw [aeval_transpose_mulVec_of_mulVec_eq_zero hZq, eval_zero_stabilityDenom, one_smul]
    have hu_QT : IsUnit (Polynomial.aeval Z (stabilityDenom T))ᵀ.det := by
      rw [Matrix.det_transpose]; exact hu_pos
    have hQinv_q : ((Polynomial.aeval Z (stabilityDenom T))ᵀ)⁻¹ *ᵥ q = q := by
      have h1 := congrArg (((Polynomial.aeval Z (stabilityDenom T))ᵀ)⁻¹ *ᵥ ·) hQq
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu_QT, Matrix.one_mulVec] at h1
      exact h1.symm
    have hRq : Rᵀ *ᵥ q = q := by
      dsimp only [R]
      rw [matrixStabilityFunction_eq_mul_inv T hu_pos, Matrix.transpose_mul,
        Matrix.transpose_nonsing_inv, ← Matrix.mulVec_mulVec, hPq, hQinv_q]
    have hquad_pres : dotProduct (R *ᵥ x) (S *ᵥ (R *ᵥ x)) = dotProduct x (S *ᵥ x) := by
      rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, horth]
    have hlin_pres : dotProduct q (R *ᵥ x) = dotProduct q x := by
      rw [dotProduct_comm, dotProduct_mulVec_left, hRq, dotProduct_comm]
    change dotProduct (T.stageOut (fun y ↦ M *ᵥ y) h x g)
        (S *ᵥ T.stageOut (fun y ↦ M *ᵥ y) h x g) +
        dotProduct q (T.stageOut (fun y ↦ M *ᵥ y) h x g) + r =
        dotProduct x (S *ᵥ x) + dotProduct q x + r
    rw [hevol]
    change dotProduct (R *ᵥ x) (S *ᵥ (R *ᵥ x)) + dotProduct q (R *ᵥ x) + r =
      dotProduct x (S *ᵥ x) + dotProduct q x + r
    rw [hquad_pres, hlin_pres]
  refine ⟨hpart1, fun {θ h x x'} hstep hu_minus ↦ ?_⟩
  obtain ⟨g, hg, hout⟩ :=
    (isThetaPadeStep_iff_exists_stageSolution (fun y ↦ M *ᵥ y) θ h x x').mp hstep
  obtain ⟨hpos, _⟩ := aeval_thetaPadeTableau_stabilityDenom θ h M
  have hpres := hpart1 (thetaPadeTableau_isDiagonalPade θ) hg (hpos.symm ▸ hu_minus)
  rwa [hout] at hpres

/-- **Corollary 6 (Skew-Symmetric Specialization)**: for any linear ODE `f(x) = (A * S) *ᵥ x`
with `Aᵀ = -A` and `Sᵀ = S`, `H(x) = (1 / 2) * dotProduct x (S *ᵥ x)` is a first integral of `f`
and is preserved exactly by every diagonal Padé Runge–Kutta method (as well as every
`IsThetaPadeStep`). -/
theorem linear_skewSymm_quadForm_preserved {T : ButcherTableau s}
    (hT : IsDiagonalPadeTableau T) (A S : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) (hS : Sᵀ = S) :
    IsFirstIntegral (fun x : Fin n → ℝ ↦ (A * S) *ᵥ x)
      (fun x ↦ (1 / 2 : ℝ) * dotProduct x (S *ᵥ x)) ∧
    (∀ {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ},
      T.IsStageSolution (fun y ↦ (A * S) *ᵥ y) h x g →
      IsUnit (Polynomial.aeval (h • (A * S)) (stabilityDenom T)).det →
      (1 / 2 : ℝ) * dotProduct (T.stageOut (fun y ↦ (A * S) *ᵥ y) h x g)
        (S *ᵥ T.stageOut (fun y ↦ (A * S) *ᵥ y) h x g) =
        (1 / 2 : ℝ) * dotProduct x (S *ᵥ x)) ∧
    (∀ {θ h : ℝ} {x x' : Fin n → ℝ},
      IsThetaPadeStep (fun y ↦ (A * S) *ᵥ y) θ h x x' →
      IsUnit (1 - ((1 / 2 : ℝ) * h) • (A * S)).det →
      (1 / 2 : ℝ) * dotProduct x' (S *ᵥ x') = (1 / 2 : ℝ) * dotProduct x (S *ᵥ x)) := by
  have hAS : (A * S)ᵀ * S + S * (A * S) = 0 := by
    simp [Matrix.transpose_mul, hA, hS, Matrix.mul_assoc]
  have hH0 : IsFirstIntegral (fun x : Fin n → ℝ ↦ (A * S) *ᵥ x)
      (fun x ↦ dotProduct x (S *ᵥ x) + dotProduct 0 x + 0) :=
    (isFirstIntegral_linear_quad_iff (A * S) S hS 0 0).mpr ⟨hAS, by simp⟩
  obtain ⟨hpres_rk, hpres_theta⟩ :=
    linear_quadForm_preserved_of_isFirstIntegral (A * S) S hS 0 0 hH0
  have hH : IsFirstIntegral (fun x : Fin n → ℝ ↦ (A * S) *ᵥ x)
      (fun x ↦ dotProduct x (S *ᵥ x)) := by
    simpa only [zero_dotProduct, add_zero] using hH0
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hH.1.const_smul (1 / 2 : ℝ), fun x ↦ ?_⟩
    change (fderiv ℝ ((1 / 2 : ℝ) • fun y : Fin n → ℝ ↦ dotProduct y (S *ᵥ y)) x)
      ((A * S) *ᵥ x) = 0
    rw [fderiv_const_smul (hH.1 x)]
    simp [hH.2 x]
  · intro h x g hY hu_pos
    have h1 := hpres_rk hT hY hu_pos
    simp only [zero_dotProduct, add_zero] at h1
    rw [h1]
  · intro θ h x x' hstep hu_minus
    have h1 := hpres_theta hstep hu_minus
    simp only [zero_dotProduct, add_zero] at h1
    rw [h1]

end SkewSymmetricQuadraticPreservation

end Papers.arxiv_2105_10929
