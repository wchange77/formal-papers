module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Schleimer, Henry Segerman, "Squares
   that Look Round: Transforming Spherical Images", arXiv:1605.01396 (v1),
   https://arxiv.org/abs/1605.01396. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Weierstrass Functions, Schwarz–Christoffel Maps, and Lattès Rational Maps

This module formalizes the elliptic, hypergeometric, and rational transformations on `ℂ` and the
Riemann sphere `OnePoint ℂ` from Saul Schleimer and Henry Segerman, *Squares that Look Round:
Transforming Spherical Images* (`arXiv:1605.01396v1`), under standard Lean axioms.

## Main declarations

- `squareWeierstrassP`, `hasSum_squareWeierstrassP`, `squareTorusWeierstrassMap`,
  `squareTorusWeierstrassMap_preimage_pair`: Gaussian-integer Weierstrass `℘`-function and its
  two-fold branched cover onto `OnePoint ℂ`.
- `sixthRootOmega`, `hexagonalPeriodPair`, `hexagonalWeierstrassP`, `hexagonalPeriodPair_g₂`,
  `hexagonalPeriodPair_g₃_ne_zero`: hexagonal-lattice Weierstrass `℘`-function, sixth-root
  rotational homogeneity, and invariants.
- `normalizedSquarePeriodPair`, `weierstrassP_normalizedSquare_one_add_I_mul`,
  `weierstrassP_normalizedSquare_two_mul`, `weierstrassP_normalizedSquare_two_add_I_mul`,
  `normalizedHexPeriodPair`, `weierstrassP_normalizedHex_one_add_omega_mul`: normalized square and
  hexagonal Weierstrass functions and all four Lattès rational endomorphisms.
- `schwarzChristoffelPoly`, `hasDerivAt_schwarzChristoffelPoly`,
  `integral_schwarzChristoffelPoly`: regular `n`-gon Schwarz–Christoffel hypergeometric map and
  its differential and integral equations on the disk.
- `rationalInterpMatrix`, `eq_smul_of_mem_ker_rationalInterpMatrix`,
  `finrank_ker_rationalInterpMatrix_eq_one`: rational interpolation linear system and
  one-dimensionality of its kernel.

## Source correspondence

- `spherical_image_effects.tex`, Section *"Weierstrass and Schwarz-Christoffel"*, Figures 7 and 8
  (`arXiv:1605.01396v1`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_1605_01396

open scoped OnePoint PeriodPair
open Complex Filter Polynomial Topology

/-! ### Square-lattice Weierstrass `℘`-function and torus double cover -/

/-- The Weierstrass `℘`-function associated with the Gaussian-integer square lattice `ℤ + ℤ i`. -/
def squareWeierstrassP : ℂ → ℂ := ℘[PeriodPair.lemniscatic]
theorem squareWeierstrassP_def : squareWeierstrassP = ℘[PeriodPair.lemniscatic] := by rfl
@[simp] theorem squareWeierstrassP_apply (z : ℂ) :
    squareWeierstrassP z = ℘[PeriodPair.lemniscatic] z := by rfl

/-- Lattice-sum representation of `squareWeierstrassP` over `ℤ + ℤ i`. -/
theorem hasSum_squareWeierstrassP (z : ℂ) :
    HasSum (fun l : PeriodPair.lemniscatic.lattice ↦ 1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
      (squareWeierstrassP z) := by
  rw [squareWeierstrassP_apply]; exact PeriodPair.lemniscatic.hasSum_weierstrassP z

/-- Principal part `1 / z ^ 2` plus punctured Gaussian-integer sum for `squareWeierstrassP`. -/
theorem squareWeierstrassP_eq_one_div_sq_add (z : ℂ) :
    squareWeierstrassP z = 1 / z ^ 2 + ℘[PeriodPair.lemniscatic - (0 : ℂ)] z := by
  rw [squareWeierstrassP_apply, ← PeriodPair.lemniscatic.weierstrassPExcept_add ⟨0, zero_mem _⟩ z]
  simp [add_comm]

theorem squareWeierstrassP_add_one (z : ℂ) :
    squareWeierstrassP (z + 1) = squareWeierstrassP z := by
  simpa only [squareWeierstrassP_apply] using PeriodPair.lemniscatic.weierstrassP_add_coe z
    ⟨1, PeriodPair.lemniscatic_ω₁ ▸ PeriodPair.lemniscatic.ω₁_mem_lattice⟩
theorem squareWeierstrassP_add_I (z : ℂ) :
    squareWeierstrassP (z + Complex.I) = squareWeierstrassP z := by
  simpa only [squareWeierstrassP_apply] using PeriodPair.lemniscatic.weierstrassP_add_coe z
    ⟨Complex.I, PeriodPair.lemniscatic_ω₂ ▸ PeriodPair.lemniscatic.ω₂_mem_lattice⟩
theorem squareWeierstrassP_neg (z : ℂ) :
    squareWeierstrassP (-z) = squareWeierstrassP z := by
  simpa only [squareWeierstrassP_apply] using PeriodPair.lemniscatic.weierstrassP_neg z
theorem squareWeierstrassP_I_mul (z : ℂ) :
    squareWeierstrassP (Complex.I * z) = -squareWeierstrassP z := by
  simpa only [squareWeierstrassP_apply] using PeriodPair.weierstrassP_lemniscatic_I_mul z
theorem meromorphicOrderAt_squareWeierstrassP_zero :
    meromorphicOrderAt squareWeierstrassP 0 = -2 := by
  rw [squareWeierstrassP_def]; exact PeriodPair.lemniscatic.order_weierstrassP 0 (zero_mem _)

/-- Vanishing of `℘'` at the half-periods `1 / 2`, `i / 2`, and `(1 + i) / 2` of `ℤ + ℤ i`. -/
theorem derivSquareWeierstrassP_half_periods :
    ℘'[PeriodPair.lemniscatic] (1 / 2) = 0 ∧ ℘'[PeriodPair.lemniscatic] (Complex.I / 2) = 0 ∧
      ℘'[PeriodPair.lemniscatic] ((1 + Complex.I) / 2) = 0 :=
  ⟨PeriodPair.lemniscatic.derivWeierstrassP_halfPeriod₁,
    PeriodPair.lemniscatic.derivWeierstrassP_halfPeriod₂,
    PeriodPair.lemniscatic.derivWeierstrassP_halfPeriod₃⟩

/-- Branch values `e₁`, `-e₁`, and `0` of `squareWeierstrassP` at the three half-periods. -/
theorem squareWeierstrassP_half_periods :
    squareWeierstrassP (1 / 2) = PeriodPair.lemniscatic.e₁ ∧
      squareWeierstrassP (Complex.I / 2) = -PeriodPair.lemniscatic.e₁ ∧
      squareWeierstrassP ((1 + Complex.I) / 2) = 0 :=
  ⟨by rw [squareWeierstrassP_apply]; rfl,
    by rw [squareWeierstrassP_apply]; exact PeriodPair.lemniscatic_e₂,
    by rw [squareWeierstrassP_apply]; exact PeriodPair.lemniscatic_e₃⟩

private def squareTorusPreMap (z : ℂ) : OnePoint ℂ := by
  classical
  exact if z ∈ PeriodPair.lemniscatic.lattice then ∞ else (squareWeierstrassP z : OnePoint ℂ)

/-- Descent of `squareWeierstrassP` from the square torus
`ℂ ⧸ PeriodPair.lemniscatic.lattice.toAddSubgroup` to `OnePoint ℂ`. -/
def squareTorusWeierstrassMap :
    ℂ ⧸ PeriodPair.lemniscatic.lattice.toAddSubgroup → OnePoint ℂ :=
  Quotient.lift squareTorusPreMap fun a b hab ↦ by
    classical
    have hdiff : -a + b ∈ PeriodPair.lemniscatic.lattice := QuotientAddGroup.leftRel_apply.mp hab
    have hb : b = a + (-a + b) := by ring
    have hmem : a ∈ PeriodPair.lemniscatic.lattice ↔ b ∈ PeriodPair.lemniscatic.lattice :=
      ⟨fun ha ↦ hb ▸ add_mem ha hdiff, fun hb_m ↦ by simpa using sub_mem hb_m hdiff⟩
    dsimp [squareTorusPreMap]
    by_cases ha : a ∈ PeriodPair.lemniscatic.lattice
    · simp [ha, hmem.mp ha]
    · have hp := (PeriodPair.lemniscatic.weierstrassP_add_coe a ⟨-a + b, hdiff⟩).symm
      rw [← hb] at hp; simp [ha, mt hmem.mpr ha, hp]
theorem squareTorusWeierstrassMap_mk_of_mem {z : ℂ} (hz : z ∈ PeriodPair.lemniscatic.lattice) :
    squareTorusWeierstrassMap (QuotientAddGroup.mk z) = ∞ := by
  change squareTorusPreMap z = ∞; dsimp [squareTorusPreMap]; simp [hz]
theorem squareTorusWeierstrassMap_mk_of_notMem {z : ℂ} (hz : z ∉ PeriodPair.lemniscatic.lattice) :
    squareTorusWeierstrassMap (QuotientAddGroup.mk z) = (squareWeierstrassP z : OnePoint ℂ) := by
  change squareTorusPreMap z = _; dsimp [squareTorusPreMap]; simp [hz]
@[simp] theorem squareTorusWeierstrassMap_zero : squareTorusWeierstrassMap 0 = ∞ :=
  squareTorusWeierstrassMap_mk_of_mem (zero_mem _)
@[simp] theorem squareTorusWeierstrassMap_neg
    (q : ℂ ⧸ PeriodPair.lemniscatic.lattice.toAddSubgroup) :
    squareTorusWeierstrassMap (-q) = squareTorusWeierstrassMap q := by
  induction q using QuotientAddGroup.induction_on with | H z =>
  rw [← QuotientAddGroup.mk_neg]
  by_cases hz : z ∈ PeriodPair.lemniscatic.lattice
  · rw [squareTorusWeierstrassMap_mk_of_mem (neg_mem hz), squareTorusWeierstrassMap_mk_of_mem hz]
  · rw [squareTorusWeierstrassMap_mk_of_notMem fun h ↦ hz (neg_neg z ▸ neg_mem h),
      squareTorusWeierstrassMap_mk_of_notMem hz, squareWeierstrassP_neg]
theorem squareTorusWeierstrassMap_surjective : Function.Surjective squareTorusWeierstrassMap :=
  fun w ↦ OnePoint.rec ⟨0, squareTorusWeierstrassMap_zero⟩ (fun x ↦ by
    obtain ⟨z, hz, rfl⟩ := PeriodPair.lemniscatic.exists_weierstrassP_eq x
    exact ⟨QuotientAddGroup.mk z, by
      rw [squareTorusWeierstrassMap_mk_of_notMem hz, squareWeierstrassP_apply]⟩) w

private lemma sub_mem_lattice_of_weierstrassP_and_deriv_eq (L : PeriodPair) {z u : ℂ}
    (hz : z ∉ L.lattice) (hu : u ∉ L.lattice)
    (hp : ℘[L] z = ℘[L] u) (hd : ℘'[L] z = ℘'[L] u) : z - u ∈ L.lattice := by
  have hpt : L.weierstrassPoint z = L.weierstrassPoint u := by
    rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hu]; simp [hp, hd]
  have hq : (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = QuotientAddGroup.mk u :=
    L.weierstrassPointEquiv.injective (by simpa [PeriodPair.weierstrassPointEquiv_mk] using hpt)
  simpa [sub_eq_add_neg, add_comm] using neg_mem (QuotientAddGroup.eq.mp hq)

private lemma weierstrassP_eq_iff_sub_or_add_mem (L : PeriodPair) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] z = ℘[L] w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun hsub ↦ by simpa using L.weierstrassP_add_coe w ⟨_, hsub⟩)
    fun hadd ↦ by simpa [show -w + (z + w) = z by ring, L.weierstrassP_neg] using
      L.weierstrassP_add_coe (-w) ⟨z + w, hadd⟩⟩
  have hsq : ℘'[L] z ^ 2 = ℘'[L] w ^ 2 := by
    rw [L.derivWeierstrassP_sq z hz, L.derivWeierstrassP_sq w hw, hp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hd | hd
  · exact Or.inl (sub_mem_lattice_of_weierstrassP_and_deriv_eq L hz hw hp hd)
  · right; simpa [sub_neg_eq_add] using sub_mem_lattice_of_weierstrassP_and_deriv_eq L hz
      (fun h ↦ hw (neg_neg w ▸ neg_mem h)) (hp.trans (L.weierstrassP_neg w).symm)
      (hd.trans (L.derivWeierstrassP_neg w).symm)

/-- Fiber equivalence `squareTorusWeierstrassMap q₁ = squareTorusWeierstrassMap q₂ ↔ q₁ = ±q₂`. -/
theorem squareTorusWeierstrassMap_eq_iff
    (q₁ q₂ : ℂ ⧸ PeriodPair.lemniscatic.lattice.toAddSubgroup) :
    squareTorusWeierstrassMap q₁ = squareTorusWeierstrassMap q₂ ↔ q₁ = q₂ ∨ q₁ = -q₂ := by
  refine ⟨?_, fun h ↦ h.elim (· ▸ rfl) (· ▸ squareTorusWeierstrassMap_neg q₂)⟩
  induction q₁ using QuotientAddGroup.induction_on with | H z₁ =>
  induction q₂ using QuotientAddGroup.induction_on with | H z₂ =>
  intro heq
  by_cases hz₁ : z₁ ∈ PeriodPair.lemniscatic.lattice <;>
    by_cases hz₂ : z₂ ∈ PeriodPair.lemniscatic.lattice
  · exact Or.inl (QuotientAddGroup.eq.mpr (add_mem (neg_mem hz₁) hz₂))
  · rw [squareTorusWeierstrassMap_mk_of_mem hz₁, squareTorusWeierstrassMap_mk_of_notMem hz₂] at heq
    exact absurd heq.symm (OnePoint.coe_ne_infty _)
  · rw [squareTorusWeierstrassMap_mk_of_notMem hz₁, squareTorusWeierstrassMap_mk_of_mem hz₂] at heq
    exact absurd heq (OnePoint.coe_ne_infty _)
  · rw [squareTorusWeierstrassMap_mk_of_notMem hz₁, squareTorusWeierstrassMap_mk_of_notMem hz₂,
      OnePoint.coe_eq_coe, squareWeierstrassP_apply, squareWeierstrassP_apply,
      weierstrassP_eq_iff_sub_or_add_mem _ hz₁ hz₂] at heq
    rcases heq with hsub | hadd
    · exact Or.inl (QuotientAddGroup.eq.mpr (by
        simpa [sub_eq_add_neg, add_comm] using neg_mem hsub))
    · right; rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
      simpa [add_comm] using neg_mem hadd

/-- Every non-branch value `v ∉ {∞, e₁, -e₁, 0}` on `OnePoint ℂ` has two distinct preimages `±u`
on the square torus under `squareTorusWeierstrassMap`. -/
theorem squareTorusWeierstrassMap_preimage_pair {v : OnePoint ℂ}
    (hv_inf : v ≠ ∞) (hv₁ : v ≠ (PeriodPair.lemniscatic.e₁ : OnePoint ℂ))
    (hv₂ : v ≠ ((-PeriodPair.lemniscatic.e₁ : ℂ) : OnePoint ℂ))
    (hv₃ : v ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ∃ u : ℂ ⧸ PeriodPair.lemniscatic.lattice.toAddSubgroup,
      u ≠ -u ∧ {q | squareTorusWeierstrassMap q = v} = {u, -u} := by
  obtain ⟨u, rfl⟩ := squareTorusWeierstrassMap_surjective v
  refine ⟨u, ?_, by ext q; simp [squareTorusWeierstrassMap_eq_iff]⟩
  induction u using QuotientAddGroup.induction_on with | H z =>
  intro h2
  by_cases hz : z ∈ PeriodPair.lemniscatic.lattice
  · exact hv_inf (squareTorusWeierstrassMap_mk_of_mem hz)
  · rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq] at h2
    have hdz := (PeriodPair.lemniscatic.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mpr
      (by simpa [two_mul] using neg_mem h2)
    have hval := (PeriodPair.lemniscatic.derivWeierstrassP_eq_zero_iff_weierstrassP_eq hz).mp hdz
    rw [PeriodPair.lemniscatic_e₂, PeriodPair.lemniscatic_e₃] at hval
    have hmk := (squareTorusWeierstrassMap_mk_of_notMem hz).trans (by rw [squareWeierstrassP_apply])
    rcases hval with h | h | h
    · exact hv₁ (hmk.trans (congrArg OnePoint.some h))
    · exact hv₂ (hmk.trans (congrArg OnePoint.some h))
    · exact hv₃ (hmk.trans (congrArg OnePoint.some h))

/-! ### Hexagonal-lattice Weierstrass `℘`-function -/

/-- The sixth root of unity `ω = (1 + i √3) / 2` generating the hexagonal lattice `ℤ[ω]`. -/
def sixthRootOmega : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
theorem sixthRootOmega_def : sixthRootOmega = (1 + Complex.I * Real.sqrt 3) / 2 := by rfl
private lemma sixthRootOmega_re_im :
    sixthRootOmega.re = 1 / 2 ∧ sixthRootOmega.im = Real.sqrt 3 / 2 := by
  rw [sixthRootOmega_def]; constructor <;> simp
theorem sixthRootOmega_sq : sixthRootOmega ^ 2 = sixthRootOmega - 1 := by
  rw [sixthRootOmega_def]
  have h3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  calc ((1 + Complex.I * Real.sqrt 3) / 2) ^ 2
      = (1 + 2 * Complex.I * Real.sqrt 3 + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (1 + Complex.I * Real.sqrt 3) / 2 - 1 := by rw [Complex.I_sq, h3]; ring
theorem sixthRootOmega_pow_three : sixthRootOmega ^ 3 = -1 := by
  linear_combination (sixthRootOmega + 1) * sixthRootOmega_sq
theorem sixthRootOmega_pow_six : sixthRootOmega ^ 6 = 1 := by
  rw [show sixthRootOmega ^ 6 = (sixthRootOmega ^ 3) ^ 2 by ring, sixthRootOmega_pow_three]
  norm_num
theorem sixthRootOmega_ne_zero : sixthRootOmega ≠ 0 := fun h ↦ by
  have h6 := sixthRootOmega_pow_six; rw [h, zero_pow (by norm_num)] at h6; exact zero_ne_one h6

/-- The hexagonal period pair with periods `ω₁ = 1` and `ω₂ = sixthRootOmega`. -/
def hexagonalPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := sixthRootOmega
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦ by
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im, sixthRootOmega_re_im.1, sixthRootOmega_re_im.2] at hre him
    have ht : t = 0 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    subst ht; exact ⟨by linarith, rfl⟩
@[simp] theorem hexagonalPeriodPair_ω₁ : hexagonalPeriodPair.ω₁ = 1 := by rfl
@[simp] theorem hexagonalPeriodPair_ω₂ : hexagonalPeriodPair.ω₂ = sixthRootOmega := by rfl

private lemma hexagonalPeriodPair_omega_smul_lattice :
    (Units.mk0 sixthRootOmega sixthRootOmega_ne_zero • hexagonalPeriodPair).lattice =
      hexagonalPeriodPair.lattice := by
  simp only [PeriodPair.lattice, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, hexagonalPeriodPair_ω₁,
    hexagonalPeriodPair_ω₂, Units.val_mk0, mul_one, ← sq, sixthRootOmega_sq]
  refine Submodule.span_eq_span ?_ ?_ <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Submodule.mem_span_pair, zsmul_eq_mul]
  · exact ⟨⟨0, 1, by simp⟩, ⟨-1, 1, by push_cast; ring⟩⟩
  · exact ⟨⟨1, -1, by push_cast; ring⟩, ⟨1, 0, by simp⟩⟩
theorem hexagonalPeriodPair_omega_mul_mem_lattice (z : ℂ) :
    z ∈ hexagonalPeriodPair.lattice ↔ sixthRootOmega * z ∈ hexagonalPeriodPair.lattice := by
  have h := hexagonalPeriodPair.mul_mem_lattice_smul_iff
    (Units.mk0 sixthRootOmega sixthRootOmega_ne_zero) (x := z)
  rw [hexagonalPeriodPair_omega_smul_lattice, Units.val_mk0] at h; exact h.symm

/-- The Weierstrass `℘`-function associated with the hexagonal lattice `ℤ + ℤ ω`. -/
def hexagonalWeierstrassP : ℂ → ℂ := ℘[hexagonalPeriodPair]
theorem hexagonalWeierstrassP_def : hexagonalWeierstrassP = ℘[hexagonalPeriodPair] := by rfl
@[simp] theorem hexagonalWeierstrassP_apply (z : ℂ) :
    hexagonalWeierstrassP z = ℘[hexagonalPeriodPair] z := by rfl
theorem hexagonalWeierstrassP_add_one (z : ℂ) :
    hexagonalWeierstrassP (z + 1) = hexagonalWeierstrassP z := by
  simpa only [hexagonalWeierstrassP_apply] using hexagonalPeriodPair.weierstrassP_add_coe z
    ⟨1, hexagonalPeriodPair_ω₁ ▸ hexagonalPeriodPair.ω₁_mem_lattice⟩
theorem hexagonalWeierstrassP_add_omega (z : ℂ) :
    hexagonalWeierstrassP (z + sixthRootOmega) = hexagonalWeierstrassP z := by
  simpa only [hexagonalWeierstrassP_apply] using hexagonalPeriodPair.weierstrassP_add_coe z
    ⟨sixthRootOmega, hexagonalPeriodPair_ω₂ ▸ hexagonalPeriodPair.ω₂_mem_lattice⟩
theorem hexagonalWeierstrassP_neg (z : ℂ) :
    hexagonalWeierstrassP (-z) = hexagonalWeierstrassP z := by
  simpa only [hexagonalWeierstrassP_apply] using hexagonalPeriodPair.weierstrassP_neg z
theorem hexagonalWeierstrassP_omega_mul (z : ℂ) :
    hexagonalWeierstrassP (sixthRootOmega * z) =
      sixthRootOmega⁻¹ ^ 2 * hexagonalWeierstrassP z := by
  have h := hexagonalPeriodPair.weierstrassP_smul
    (Units.mk0 sixthRootOmega sixthRootOmega_ne_zero) z
  rw [PeriodPair.weierstrassP_eq_of_lattice_eq hexagonalPeriodPair_omega_smul_lattice,
    Units.val_mk0] at h
  rw [hexagonalWeierstrassP_apply, hexagonalWeierstrassP_apply, h, div_eq_inv_mul, inv_pow]
theorem derivHexagonalWeierstrassP_omega_mul (z : ℂ) :
    ℘'[hexagonalPeriodPair] (sixthRootOmega * z) = -℘'[hexagonalPeriodPair] z := by
  have h := hexagonalPeriodPair.derivWeierstrassP_smul
    (Units.mk0 sixthRootOmega sixthRootOmega_ne_zero) z
  rw [PeriodPair.derivWeierstrassP_eq_of_lattice_eq hexagonalPeriodPair_omega_smul_lattice,
    Units.val_mk0, sixthRootOmega_pow_three, div_neg, div_one] at h; exact h
theorem hexagonalPeriodPair_g₂ : hexagonalPeriodPair.g₂ = 0 := by
  have h := hexagonalPeriodPair.g₂_smul (Units.mk0 sixthRootOmega sixthRootOmega_ne_zero)
  rw [(PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hexagonalPeriodPair_omega_smul_lattice).1,
    Units.val_mk0] at h
  have hne : sixthRootOmega ^ 4 ≠ 1 := fun heq ↦ by
    rw [show sixthRootOmega ^ 4 = sixthRootOmega ^ 3 * sixthRootOmega by ring,
      sixthRootOmega_pow_three, neg_one_mul] at heq
    have him := congrArg Complex.im heq
    simp only [Complex.neg_im, Complex.one_im, sixthRootOmega_re_im.2] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have h' := congrArg (· * sixthRootOmega ^ 4) h
  rw [div_mul_cancel₀ _ (pow_ne_zero 4 sixthRootOmega_ne_zero)] at h'
  exact (mul_eq_zero.mp (show hexagonalPeriodPair.g₂ * (sixthRootOmega ^ 4 - 1) = 0 by
    linear_combination h')).resolve_right (sub_ne_zero.mpr hne)
theorem hexagonalPeriodPair_g₃_ne_zero : hexagonalPeriodPair.g₃ ≠ 0 := fun hg₃ ↦
  hexagonalPeriodPair.weierstrassCurve_Δ_ne_zero (by
    rw [hexagonalPeriodPair.weierstrassCurve_Δ, hexagonalPeriodPair_g₂, hg₃]; ring)

/-! ### Normalized Weierstrass functions and all four Lattès rational maps -/

private lemma unit_smul_mul_div (c : ℂˣ) (a u : ℂ) : a * u = c * (a * (u / c)) := by
  linear_combination a * (mul_div_cancel₀ u c.ne_zero).symm

private lemma weierstrassP_two_mul_and_deriv (L : PeriodPair) {u : ℂ} (h2u : 2 * u ∉ L.lattice) :
    let ℓ := (6 * ℘[L] u ^ 2 - L.g₂ / 2) / (2 * ℘'[L] u)
    ℘[L] (2 * u) = ℓ ^ 2 - 2 * ℘[L] u ∧
      ℘'[L] (2 * u) = -2 * ℓ * (℘[L] (2 * u) - ℘[L] u) - ℘'[L] u := by
  have hu : u ∉ L.lattice := fun hm ↦ h2u (by rw [two_mul]; exact add_mem hm hm)
  have hdu : ℘'[L] u ≠ 0 := fun h0 ↦
    h2u ((L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hu).mp h0)
  let W := L.weierstrassCurve.toAffine
  have hpt : L.weierstrassPoint (2 * u) = L.weierstrassPoint u + L.weierstrassPoint u := by
    rw [two_mul, L.weierstrassPoint_add]
  rw [L.weierstrassPoint_of_notMem h2u, L.weierstrassPoint_of_notMem hu] at hpt
  have hy_ne : ℘'[L] u / 2 ≠ W.negY (℘[L] u) (℘'[L] u / 2) := by
    simp only [W, WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁, L.weierstrassCurve_a₃,
      zero_mul, sub_zero]
    exact fun heq ↦ hdu (by linear_combination heq)
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne] at hpt
  injection hpt with hx hy
  have hslope : W.slope (℘[L] u) (℘[L] u) (℘'[L] u / 2) (℘'[L] u / 2) =
      (6 * ℘[L] u ^ 2 - L.g₂ / 2) / (2 * ℘'[L] u) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp only [W, WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁, L.weierstrassCurve_a₂,
      L.weierstrassCurve_a₃, L.weierstrassCurve_a₄, zero_mul, mul_zero, add_zero, sub_zero,
      sub_neg_eq_add]
    rw [show ℘'[L] u / 2 + ℘'[L] u / 2 = 2 * ℘'[L] u / 2 by ring,
      mul_div_cancel_left₀ _ two_ne_zero]; ring
  refine ⟨by rw [hx, WeierstrassCurve.Affine.addX, hslope,
      show W.a₁ = 0 from L.weierstrassCurve_a₁, show W.a₂ = 0 from L.weierstrassCurve_a₂]; ring, ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, ← hx, hslope, show W.a₁ = 0 from L.weierstrassCurve_a₁,
    show W.a₃ = 0 from L.weierstrassCurve_a₃] at hy
  linear_combination 2 * hy

/-- Rescaling unit `c ∈ ℂˣ` satisfying `c ^ 2 = PeriodPair.lemniscatic.e₁`. -/
def normalizedSquareScale : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.log PeriodPair.lemniscatic.e₁ / 2)) (Complex.exp_ne_zero _)
theorem normalizedSquareScale_sq :
    (normalizedSquareScale : ℂ) ^ 2 = PeriodPair.lemniscatic.e₁ := by
  change Complex.exp (Complex.log PeriodPair.lemniscatic.e₁ / 2) ^ 2 = PeriodPair.lemniscatic.e₁
  rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log PeriodPair.lemniscatic.e₁ / 2) =
    Complex.log PeriodPair.lemniscatic.e₁ by push_cast; ring,
    Complex.exp_log PeriodPair.lemniscatic_e₁_ne_zero]

/-- Normalized square-lattice period pair with `g₂ = 4` and `g₃ = 0`. -/
def normalizedSquarePeriodPair : PeriodPair := normalizedSquareScale • PeriodPair.lemniscatic
theorem normalizedSquarePeriodPair_def :
    normalizedSquarePeriodPair = normalizedSquareScale • PeriodPair.lemniscatic := by rfl
@[simp] theorem normalizedSquarePeriodPair_g₂ : normalizedSquarePeriodPair.g₂ = 4 := by
  rw [normalizedSquarePeriodPair_def, PeriodPair.g₂_smul,
    PeriodPair.lemniscatic_g₂_eq_four_mul_e₁_sq, ← normalizedSquareScale_sq,
    show ((normalizedSquareScale : ℂ) ^ 2) ^ 2 = (normalizedSquareScale : ℂ) ^ 4 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 4 normalizedSquareScale.ne_zero)]
@[simp] theorem normalizedSquarePeriodPair_g₃ : normalizedSquarePeriodPair.g₃ = 0 := by
  rw [normalizedSquarePeriodPair_def, PeriodPair.g₃_smul, PeriodPair.lemniscatic_g₃, zero_div]
theorem weierstrassP_normalizedSquare_half_scale :
    ℘[normalizedSquarePeriodPair] ((normalizedSquareScale : ℂ) / 2) = 1 := by
  rw [normalizedSquarePeriodPair_def, show ((normalizedSquareScale : ℂ) / 2) =
      (normalizedSquareScale : ℂ) * PeriodPair.lemniscatic.halfPeriod₁ by
      rw [PeriodPair.halfPeriod₁_def, PeriodPair.lemniscatic_ω₁]; ring,
    PeriodPair.lemniscatic.weierstrassP_smul, normalizedSquareScale_sq, ← PeriodPair.e₁_def,
    div_self PeriodPair.lemniscatic_e₁_ne_zero]
theorem normalizedSquarePeriodPair_I_mul_mem_lattice (u : ℂ) :
    u ∈ normalizedSquarePeriodPair.lattice ↔
      Complex.I * u ∈ normalizedSquarePeriodPair.lattice := by
  rw [normalizedSquarePeriodPair_def, unit_smul_mul_div normalizedSquareScale Complex.I u,
    PeriodPair.mul_mem_lattice_smul_iff]
  conv_lhs => rw [(mul_div_cancel₀ u normalizedSquareScale.ne_zero).symm,
    PeriodPair.mul_mem_lattice_smul_iff]
  exact PeriodPair.lemniscatic_I_mul_mem_lattice _
theorem weierstrassP_normalizedSquare_I_mul (u : ℂ) :
    ℘[normalizedSquarePeriodPair] (Complex.I * u) = -℘[normalizedSquarePeriodPair] u := by
  rw [normalizedSquarePeriodPair_def, unit_smul_mul_div normalizedSquareScale Complex.I u,
    PeriodPair.lemniscatic.weierstrassP_smul, PeriodPair.weierstrassP_lemniscatic_I_mul, neg_div]
  conv_rhs => rw [(mul_div_cancel₀ u normalizedSquareScale.ne_zero).symm,
    PeriodPair.lemniscatic.weierstrassP_smul]
theorem derivWeierstrassP_normalizedSquare_I_mul (u : ℂ) :
    ℘'[normalizedSquarePeriodPair] (Complex.I * u) =
      Complex.I * ℘'[normalizedSquarePeriodPair] u := by
  rw [normalizedSquarePeriodPair_def, unit_smul_mul_div normalizedSquareScale Complex.I u,
    PeriodPair.lemniscatic.derivWeierstrassP_smul, PeriodPair.derivWeierstrassP_lemniscatic_I_mul,
    mul_div_assoc]
  conv_rhs => rw [(mul_div_cancel₀ u normalizedSquareScale.ne_zero).symm,
    PeriodPair.lemniscatic.derivWeierstrassP_smul]
theorem derivWeierstrassP_normalizedSquare_sq {u : ℂ}
    (hu : u ∉ normalizedSquarePeriodPair.lattice) :
    ℘'[normalizedSquarePeriodPair] u ^ 2 =
      4 * ℘[normalizedSquarePeriodPair] u * (℘[normalizedSquarePeriodPair] u ^ 2 - 1) := by
  rw [normalizedSquarePeriodPair.derivWeierstrassP_sq u hu, normalizedSquarePeriodPair_g₂,
    normalizedSquarePeriodPair_g₃]; ring

/-- The degree-`2` square Lattès rational map `z ↦ (i / 2) (-z + 1 / z)`. -/
def lattesSquareOnePlusI (z : ℂ) : ℂ := (Complex.I / 2) * (-z + 1 / z)
theorem lattesSquareOnePlusI_def :
    lattesSquareOnePlusI = fun z : ℂ ↦ (Complex.I / 2) * (-z + 1 / z) := by rfl
@[simp] theorem lattesSquareOnePlusI_apply (z : ℂ) :
    lattesSquareOnePlusI z = (Complex.I / 2) * (-z + 1 / z) := by rfl
/-- Extension of `lattesSquareOnePlusI` to `OnePoint ℂ`. -/
def lattesSquareOnePlusISphere (p : OnePoint ℂ) : OnePoint ℂ :=
  p.rec ∞ fun z ↦ by classical exact if z = 0 then ∞ else (lattesSquareOnePlusI z : OnePoint ℂ)
/-- The degree-`4` square Lattès duplication map `z ↦ (z ^ 2 + 1) ^ 2 / (4 z (z ^ 2 - 1))`. -/
def lattesSquareTwo (z : ℂ) : ℂ := (z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1))
theorem lattesSquareTwo_def :
    lattesSquareTwo = fun z : ℂ ↦ (z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) := by rfl
@[simp] theorem lattesSquareTwo_apply (z : ℂ) :
    lattesSquareTwo z = (z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) := by rfl
/-- Extension of `lattesSquareTwo` to `OnePoint ℂ`. -/
def lattesSquareTwoSphere (p : OnePoint ℂ) : OnePoint ℂ :=
  p.rec ∞ fun z ↦ by
    classical exact if 4 * z * (z ^ 2 - 1) = 0 then ∞ else (lattesSquareTwo z : OnePoint ℂ)
/-- The degree-`5` square Lattès map `z ↦ z (-1 + 2 i + z ^ 2) ^ 2 / (-i + (2 + i) z ^ 2) ^ 2`. -/
def lattesSquareTwoPlusI (z : ℂ) : ℂ :=
  z * (-1 + 2 * Complex.I + z ^ 2) ^ 2 / (-Complex.I + (2 + Complex.I) * z ^ 2) ^ 2
theorem lattesSquareTwoPlusI_def :
    lattesSquareTwoPlusI = fun z : ℂ ↦
      z * (-1 + 2 * Complex.I + z ^ 2) ^ 2 / (-Complex.I + (2 + Complex.I) * z ^ 2) ^ 2 := by rfl
@[simp] theorem lattesSquareTwoPlusI_apply (z : ℂ) :
    lattesSquareTwoPlusI z =
      z * (-1 + 2 * Complex.I + z ^ 2) ^ 2 / (-Complex.I + (2 + Complex.I) * z ^ 2) ^ 2 := by rfl
/-- Extension of `lattesSquareTwoPlusI` to `OnePoint ℂ`. -/
def lattesSquareTwoPlusISphere (p : OnePoint ℂ) : OnePoint ℂ :=
  p.rec ∞ fun z ↦ by
    classical exact if -Complex.I + (2 + Complex.I) * z ^ 2 = 0 then ∞
      else (lattesSquareTwoPlusI z : OnePoint ℂ)
private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num

/-- Exact Lattès semiconjugacy `℘((1 + i) u) = lattesSquareOnePlusI (℘(u))`. -/
theorem weierstrassP_normalizedSquare_one_add_I_mul {u : ℂ}
    (hu1I : (1 + Complex.I) * u ∉ normalizedSquarePeriodPair.lattice) :
    ℘[normalizedSquarePeriodPair] ((1 + Complex.I) * u) =
      lattesSquareOnePlusI (℘[normalizedSquarePeriodPair] u) := by
  have hu : u ∉ normalizedSquarePeriodPair.lattice := fun hm ↦ hu1I (by
    convert add_mem hm ((normalizedSquarePeriodPair_I_mul_mem_lattice u).mp hm) using 1; ring)
  have hIu : Complex.I * u ∉ normalizedSquarePeriodPair.lattice :=
    fun h ↦ hu ((normalizedSquarePeriodPair_I_mul_mem_lattice u).mpr h)
  set z := ℘[normalizedSquarePeriodPair] u; set w := ℘'[normalizedSquarePeriodPair] u
  have hz0 : z ≠ 0 := fun hz ↦ hu1I (by
    have hEq : ℘[normalizedSquarePeriodPair] u = ℘[normalizedSquarePeriodPair] (Complex.I * u) := by
      rw [weierstrassP_normalizedSquare_I_mul]; change z = -z; rw [hz, neg_zero]
    rcases (weierstrassP_eq_iff_sub_or_add_mem _ hu hIu).mp hEq with hsub | hadd
    · convert (normalizedSquarePeriodPair_I_mul_mem_lattice _).mp hsub using 1
      ring_nf; rw [Complex.I_sq]; ring
    · convert hadd using 1; ring)
  have hne : ℘[normalizedSquarePeriodPair] u ≠ ℘[normalizedSquarePeriodPair] (Complex.I * u) := by
    rw [weierstrassP_normalizedSquare_I_mul]; exact fun heq ↦ hz0 (by linear_combination heq / 2)
  rw [show (1 + Complex.I) * u = u + Complex.I * u by ring,
    normalizedSquarePeriodPair.weierstrassP_add hu hIu hne, weierstrassP_normalizedSquare_I_mul,
    derivWeierstrassP_normalizedSquare_I_mul, lattesSquareOnePlusI_apply]
  change ((w - Complex.I * w) / (z - -z)) ^ 2 / 4 - z - -z = (Complex.I / 2) * (-z + 1 / z)
  rw [div_pow, show (w - Complex.I * w) ^ 2 = (1 - Complex.I) ^ 2 * w ^ 2 by ring,
    derivWeierstrassP_normalizedSquare_sq hu]
  field_simp [hz0]; ring_nf; rw [Complex.I_sq]; ring

/-- Exact Lattès duplication formula `℘(2 u) = lattesSquareTwo (℘(u))`. -/
theorem weierstrassP_normalizedSquare_two_mul {u : ℂ}
    (h2u : 2 * u ∉ normalizedSquarePeriodPair.lattice) :
    ℘[normalizedSquarePeriodPair] (2 * u) = lattesSquareTwo (℘[normalizedSquarePeriodPair] u) := by
  have hu : u ∉ normalizedSquarePeriodPair.lattice :=
    fun hm ↦ h2u (by rw [two_mul]; exact add_mem hm hm)
  have hdu : ℘'[normalizedSquarePeriodPair] u ≠ 0 := fun h0 ↦
    h2u ((normalizedSquarePeriodPair.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hu).mp h0)
  have hdup := (weierstrassP_two_mul_and_deriv normalizedSquarePeriodPair h2u).1
  rw [normalizedSquarePeriodPair_g₂] at hdup
  set z := ℘[normalizedSquarePeriodPair] u; set w := ℘'[normalizedSquarePeriodPair] u
  have hw2 : w ^ 2 = 4 * z * (z ^ 2 - 1) := derivWeierstrassP_normalizedSquare_sq hu
  have hden : 4 * z * (z ^ 2 - 1) ≠ 0 := hw2 ▸ pow_ne_zero 2 hdu
  rw [hdup, lattesSquareTwo_apply]
  change ((6 * z ^ 2 - 4 / 2) / (2 * w)) ^ 2 - 2 * z = (z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1))
  rw [div_pow, show (2 * w) ^ 2 = 4 * w ^ 2 by ring, hw2]
  field_simp [show z ≠ 0 from fun h ↦ hden (by simp [h]),
    show z ^ 2 - 1 ≠ 0 from fun h ↦ hden (by simp [h])]; ring
private lemma normalizedSquare_two_add_I_den_ne_zero {u : ℂ}
    (hu : u ∉ normalizedSquarePeriodPair.lattice)
    (hu2I : (2 + Complex.I) * u ∉ normalizedSquarePeriodPair.lattice) :
    -Complex.I + (2 + Complex.I) * ℘[normalizedSquarePeriodPair] u ^ 2 ≠ 0 := fun hden ↦ by
  have hz2_val : ℘[normalizedSquarePeriodPair] u ^ 2 = (1 + 2 * Complex.I) / 5 := by
    have hm := congrArg ((2 - Complex.I) * ·) hden
    ring_nf at hm; rw [Complex.I_sq] at hm; linear_combination hm / 5
  have hw2 := derivWeierstrassP_normalizedSquare_sq hu
  have hz_ne : ℘[normalizedSquarePeriodPair] u ≠ 0 := fun hz0 ↦ by
    have him := congrArg Complex.im hz2_val; rw [hz0] at him; norm_num at him
  have hz2_m1 : ℘[normalizedSquarePeriodPair] u ^ 2 - 1 ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im hz2_val; rw [sub_eq_zero.mp h0] at him; norm_num at him
  have h4z := mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hz_ne) hz2_m1
  have hw_ne : ℘'[normalizedSquarePeriodPair] u ≠ 0 := fun hw0 ↦ h4z (by rw [← hw2, hw0]; ring)
  have h2u : 2 * u ∉ normalizedSquarePeriodPair.lattice := fun hm ↦
    hw_ne ((normalizedSquarePeriodPair.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hu).mpr hm)
  have hIu : Complex.I * u ∉ normalizedSquarePeriodPair.lattice :=
    fun h ↦ hu ((normalizedSquarePeriodPair_I_mul_mem_lattice u).mpr h)
  obtain ⟨_, hy2⟩ := weierstrassP_two_mul_and_deriv normalizedSquarePeriodPair h2u
  rw [normalizedSquarePeriodPair_g₂] at hy2
  have hx_eq : ℘[normalizedSquarePeriodPair] (2 * u) = -℘[normalizedSquarePeriodPair] u := by
    rw [weierstrassP_normalizedSquare_two_mul h2u, lattesSquareTwo_apply, div_eq_iff h4z,
      show -℘[normalizedSquarePeriodPair] u * (4 * ℘[normalizedSquarePeriodPair] u *
        (℘[normalizedSquarePeriodPair] u ^ 2 - 1)) = -4 * ℘[normalizedSquarePeriodPair] u ^ 2 *
          (℘[normalizedSquarePeriodPair] u ^ 2 - 1) by ring, hz2_val]
    ring_nf; rw [Complex.I_sq]; ring
  have hy_eq : ℘'[normalizedSquarePeriodPair] (2 * u) =
      -Complex.I * ℘'[normalizedSquarePeriodPair] u := by
    rw [hy2, hx_eq]; field_simp [hw_ne]; rw [hw2, hz2_val]; ring_nf; rw [Complex.I_sq]; ring
  have hsub := sub_mem_lattice_of_weierstrassP_and_deriv_eq normalizedSquarePeriodPair h2u
    (fun h ↦ hIu (neg_neg (Complex.I * u) ▸ neg_mem h))
    (by rw [normalizedSquarePeriodPair.weierstrassP_neg, weierstrassP_normalizedSquare_I_mul,
      hx_eq])
    (by rw [normalizedSquarePeriodPair.derivWeierstrassP_neg,
      derivWeierstrassP_normalizedSquare_I_mul, hy_eq, neg_mul])
  exact hu2I (by convert hsub using 1; ring)

/-- Exact Lattès semiconjugacy `℘((2 + i) u) = lattesSquareTwoPlusI (℘(u))` on
`normalizedSquarePeriodPair`. -/
theorem weierstrassP_normalizedSquare_two_add_I_mul {u : ℂ}
    (hu2I : (2 + Complex.I) * u ∉ normalizedSquarePeriodPair.lattice) :
    ℘[normalizedSquarePeriodPair] ((2 + Complex.I) * u) =
      lattesSquareTwoPlusI (℘[normalizedSquarePeriodPair] u) := by
  have hu : u ∉ normalizedSquarePeriodPair.lattice := fun hm ↦ hu2I (by
    convert add_mem (add_mem hm hm) ((normalizedSquarePeriodPair_I_mul_mem_lattice u).mp hm)
      using 1; ring)
  have hIu : Complex.I * u ∉ normalizedSquarePeriodPair.lattice :=
    fun h ↦ hu ((normalizedSquarePeriodPair_I_mul_mem_lattice u).mpr h)
  set z := ℘[normalizedSquarePeriodPair] u; set w := ℘'[normalizedSquarePeriodPair] u
  have hden := normalizedSquare_two_add_I_den_ne_zero hu hu2I
  by_cases h2u : 2 * u ∈ normalizedSquarePeriodPair.lattice
  · rw [show (2 + Complex.I) * u = Complex.I * u + 2 * u by ring,
      normalizedSquarePeriodPair.weierstrassP_add_coe (Complex.I * u) ⟨2 * u, h2u⟩,
      weierstrassP_normalizedSquare_I_mul]
    have hw2 := derivWeierstrassP_normalizedSquare_sq hu
    rw [(normalizedSquarePeriodPair.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hu).mpr h2u,
      zero_pow two_ne_zero] at hw2
    change -z = lattesSquareTwoPlusI z; rw [lattesSquareTwoPlusI_apply]
    rcases mul_eq_zero.mp hw2.symm with h4z | hz1
    · have hz0 : z = 0 := (mul_eq_zero.mp h4z).resolve_left (by norm_num); simp [hz0]
    · rw [sub_eq_zero.mp hz1]; ring_nf; rw [Complex.I_sq]; ring
  · have hdu : w ≠ 0 := fun h0 ↦ h2u
      ((normalizedSquarePeriodPair.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hu).mp h0)
    have hw2 : w ^ 2 = 4 * z * (z ^ 2 - 1) := derivWeierstrassP_normalizedSquare_sq hu
    have h4z : 4 * z * (z ^ 2 - 1) ≠ 0 := hw2 ▸ pow_ne_zero 2 hdu
    by_cases hpeq : ℘[normalizedSquarePeriodPair] (2 * u) =
        ℘[normalizedSquarePeriodPair] (Complex.I * u)
    · have h2mI : 2 * u - Complex.I * u ∈ normalizedSquarePeriodPair.lattice :=
        ((weierstrassP_eq_iff_sub_or_add_mem _ h2u hIu).mp hpeq).resolve_right
          fun hadd ↦ hu2I (by convert hadd using 1; ring)
      rw [show (2 + Complex.I) * u = Complex.I * (2 * u) + (2 * u - Complex.I * u) by ring,
        normalizedSquarePeriodPair.weierstrassP_add_coe (Complex.I * (2 * u)) ⟨_, h2mI⟩,
        weierstrassP_normalizedSquare_I_mul, hpeq, weierstrassP_normalizedSquare_I_mul, neg_neg]
      have hx2 : (z ^ 2 + 1) ^ 2 = -z * (4 * z * (z ^ 2 - 1)) := (div_eq_iff h4z).mp (by
        rw [← lattesSquareTwo_apply, ← weierstrassP_normalizedSquare_two_mul h2u, hpeq,
          weierstrassP_normalizedSquare_I_mul])
      have hfac : (-Complex.I + (2 + Complex.I) * z ^ 2) *
          (Complex.I + (2 - Complex.I) * z ^ 2) = 0 := by
        calc (-Complex.I + (2 + Complex.I) * z ^ 2) * (Complex.I + (2 - Complex.I) * z ^ 2)
            = 5 * z ^ 4 - 2 * z ^ 2 + 1 := by ring_nf; rw [Complex.I_sq]; ring
          _ = 0 := by linear_combination hx2
      have hz2_val : z ^ 2 = (1 - 2 * Complex.I) / 5 := by
        have hm := congrArg ((2 + Complex.I) * ·) ((mul_eq_zero.mp hfac).resolve_left hden)
        ring_nf at hm; rw [Complex.I_sq] at hm; linear_combination hm / 5
      change z = lattesSquareTwoPlusI z
      rw [lattesSquareTwoPlusI_apply, eq_div_iff (pow_ne_zero 2 hden), hz2_val]
      ring_nf; simp only [I_pow_four, I_pow_three, Complex.I_sq]; ring
    · obtain ⟨_, hy2⟩ := weierstrassP_two_mul_and_deriv normalizedSquarePeriodPair h2u
      rw [normalizedSquarePeriodPair_g₂] at hy2
      rw [show (2 + Complex.I) * u = 2 * u + Complex.I * u by ring,
        normalizedSquarePeriodPair.weierstrassP_add h2u hIu hpeq,
        weierstrassP_normalizedSquare_I_mul, derivWeierstrassP_normalizedSquare_I_mul]
      have hz_ne : z ≠ 0 := fun h0 ↦ h4z (by simp [h0])
      have hz2_m1 : z ^ 2 - 1 ≠ 0 := fun h0 ↦ h4z (by simp [h0])
      have hx2_rat : ℘[normalizedSquarePeriodPair] (2 * u) =
          (z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) := by
        rw [weierstrassP_normalizedSquare_two_mul h2u, lattesSquareTwo_apply]
      have h5poly : (z ^ 2 + 1) ^ 2 + 4 * z ^ 2 * (z ^ 2 - 1) ≠ 0 := fun h0 ↦ hpeq (by
        rw [hx2_rat, weierstrassP_normalizedSquare_I_mul, div_eq_iff h4z]; linear_combination h0)
      have hnum_w : -2 * ((6 * z ^ 2 - 4 / 2) / (2 * w)) *
          ((z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) - z) - w - Complex.I * w =
          w * ((2 - 6 * z ^ 2) * ((z ^ 2 + 1) ^ 2 - 4 * z ^ 2 * (z ^ 2 - 1)) /
            (4 * z * (z ^ 2 - 1)) ^ 2 - 1 - Complex.I) := by
        have hw_div : 1 / w = w / w ^ 2 := by field_simp [hdu]
        calc -2 * ((6 * z ^ 2 - 4 / 2) / (2 * w)) *
              ((z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) - z) - w - Complex.I * w
            = (1 / w) * ((2 - 6 * z ^ 2) * ((z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) - z)) -
                w - Complex.I * w := by field_simp [hdu]; ring
          _ = w * ((2 - 6 * z ^ 2) * ((z ^ 2 + 1) ^ 2 - 4 * z ^ 2 * (z ^ 2 - 1)) /
                (4 * z * (z ^ 2 - 1)) ^ 2 - 1 - Complex.I) := by
                rw [hw_div, hw2]; field_simp [hz_ne, hz2_m1]
      rw [hy2, hx2_rat, lattesSquareTwoPlusI_apply]
      change ((-2 * ((6 * z ^ 2 - 4 / 2) / (2 * w)) *
          ((z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) - z) - w - Complex.I * w) /
          ((z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) - -z)) ^ 2 / 4 -
          (z ^ 2 + 1) ^ 2 / (4 * z * (z ^ 2 - 1)) - -z =
        z * (-1 + 2 * Complex.I + z ^ 2) ^ 2 / (-Complex.I + (2 + Complex.I) * z ^ 2) ^ 2
      rw [eq_div_iff (pow_ne_zero 2 hden), hnum_w, div_pow, mul_pow, hw2]
      field_simp [hz_ne, hz2_m1, h5poly]
      ring_nf; simp only [I_pow_four, I_pow_three, Complex.I_sq]; ring

/-- Rescaling unit `c_hex ∈ ℂˣ` satisfying `c_hex ^ 6 = -hexagonalPeriodPair.g₃ / √2`. -/
def normalizedHexScale : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.log (-hexagonalPeriodPair.g₃ / Real.sqrt 2) / 6))
    (Complex.exp_ne_zero _)
theorem normalizedHexScale_pow_six :
    (normalizedHexScale : ℂ) ^ 6 = -hexagonalPeriodPair.g₃ / Real.sqrt 2 := by
  change Complex.exp (Complex.log (-hexagonalPeriodPair.g₃ / Real.sqrt 2) / 6) ^ 6 = _
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [← Complex.exp_nat_mul,
    show (6 : ℕ) * (Complex.log (-hexagonalPeriodPair.g₃ / Real.sqrt 2) / 6) =
      Complex.log (-hexagonalPeriodPair.g₃ / Real.sqrt 2) by push_cast; ring,
    Complex.exp_log (div_ne_zero (neg_ne_zero.mpr hexagonalPeriodPair_g₃_ne_zero) hsqrt2)]

/-- Normalized hexagonal-lattice period pair with `g₂ = 0` and `g₃ = -√2`. -/
def normalizedHexPeriodPair : PeriodPair := normalizedHexScale • hexagonalPeriodPair
theorem normalizedHexPeriodPair_def :
    normalizedHexPeriodPair = normalizedHexScale • hexagonalPeriodPair := by rfl
@[simp] theorem normalizedHexPeriodPair_g₂ : normalizedHexPeriodPair.g₂ = 0 := by
  rw [normalizedHexPeriodPair_def, PeriodPair.g₂_smul, hexagonalPeriodPair_g₂, zero_div]
@[simp] theorem normalizedHexPeriodPair_g₃ : normalizedHexPeriodPair.g₃ = -Real.sqrt 2 := by
  rw [normalizedHexPeriodPair_def, PeriodPair.g₃_smul, normalizedHexScale_pow_six]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hexagonalPeriodPair_g₃_ne_zero, hsqrt2]
theorem derivWeierstrassP_normalizedHex_sq {u : ℂ} (hu : u ∉ normalizedHexPeriodPair.lattice) :
    ℘'[normalizedHexPeriodPair] u ^ 2 = 4 * ℘[normalizedHexPeriodPair] u ^ 3 + Real.sqrt 2 := by
  rw [normalizedHexPeriodPair.derivWeierstrassP_sq u hu, normalizedHexPeriodPair_g₂,
    normalizedHexPeriodPair_g₃]; ring
theorem normalizedHexPeriodPair_omega_mul_mem_lattice (u : ℂ) :
    u ∈ normalizedHexPeriodPair.lattice ↔
      sixthRootOmega * u ∈ normalizedHexPeriodPair.lattice := by
  rw [normalizedHexPeriodPair_def, unit_smul_mul_div normalizedHexScale sixthRootOmega u,
    PeriodPair.mul_mem_lattice_smul_iff]
  conv_lhs => rw [(mul_div_cancel₀ u normalizedHexScale.ne_zero).symm,
    PeriodPair.mul_mem_lattice_smul_iff]
  exact hexagonalPeriodPair_omega_mul_mem_lattice _
theorem weierstrassP_normalizedHex_omega_mul (u : ℂ) :
    ℘[normalizedHexPeriodPair] (sixthRootOmega * u) =
      sixthRootOmega⁻¹ ^ 2 * ℘[normalizedHexPeriodPair] u := by
  rw [normalizedHexPeriodPair_def, unit_smul_mul_div normalizedHexScale sixthRootOmega u,
    hexagonalPeriodPair.weierstrassP_smul, ← hexagonalWeierstrassP_apply,
    hexagonalWeierstrassP_omega_mul, hexagonalWeierstrassP_apply, mul_div_assoc]
  conv_rhs => rw [(mul_div_cancel₀ u normalizedHexScale.ne_zero).symm,
    hexagonalPeriodPair.weierstrassP_smul]
theorem derivWeierstrassP_normalizedHex_omega_mul (u : ℂ) :
    ℘'[normalizedHexPeriodPair] (sixthRootOmega * u) = -℘'[normalizedHexPeriodPair] u := by
  rw [normalizedHexPeriodPair_def, unit_smul_mul_div normalizedHexScale sixthRootOmega u,
    hexagonalPeriodPair.derivWeierstrassP_smul, derivHexagonalWeierstrassP_omega_mul, neg_div]
  conv_rhs => rw [(mul_div_cancel₀ u normalizedHexScale.ne_zero).symm,
    hexagonalPeriodPair.derivWeierstrassP_smul]

/-- The degree-`3` hexagonal Lattès rational map `z ↦ (z ^ 3 + √2) / (3 ω z ^ 2)`. -/
def lattesHexOnePlusOmega (z : ℂ) : ℂ := (z ^ 3 + Real.sqrt 2) / (3 * sixthRootOmega * z ^ 2)
theorem lattesHexOnePlusOmega_def :
    lattesHexOnePlusOmega = fun z : ℂ ↦
      (z ^ 3 + Real.sqrt 2) / (3 * sixthRootOmega * z ^ 2) := by rfl
@[simp] theorem lattesHexOnePlusOmega_apply (z : ℂ) :
    lattesHexOnePlusOmega z = (z ^ 3 + Real.sqrt 2) / (3 * sixthRootOmega * z ^ 2) := by rfl
/-- Extension of `lattesHexOnePlusOmega` to `OnePoint ℂ`. -/
def lattesHexOnePlusOmegaSphere (p : OnePoint ℂ) : OnePoint ℂ :=
  p.rec ∞ fun z ↦ by classical exact if z = 0 then ∞ else (lattesHexOnePlusOmega z : OnePoint ℂ)

/-- Exact Lattès semiconjugacy `℘((1 + ω) u) = lattesHexOnePlusOmega (℘(u))`. -/
theorem weierstrassP_normalizedHex_one_add_omega_mul {u : ℂ}
    (hu1ω : (1 + sixthRootOmega) * u ∉ normalizedHexPeriodPair.lattice) :
    ℘[normalizedHexPeriodPair] ((1 + sixthRootOmega) * u) =
      lattesHexOnePlusOmega (℘[normalizedHexPeriodPair] u) := by
  have hu : u ∉ normalizedHexPeriodPair.lattice := fun hm ↦ hu1ω (by
    convert add_mem hm ((normalizedHexPeriodPair_omega_mul_mem_lattice u).mp hm) using 1; ring)
  have hωu : sixthRootOmega * u ∉ normalizedHexPeriodPair.lattice :=
    fun h ↦ hu ((normalizedHexPeriodPair_omega_mul_mem_lattice u).mpr h)
  set z := ℘[normalizedHexPeriodPair] u; set w := ℘'[normalizedHexPeriodPair] u
  have hz0 : z ≠ 0 := fun hz ↦ hu1ω (by
    have hsub := sub_mem_lattice_of_weierstrassP_and_deriv_eq normalizedHexPeriodPair hu
      (fun h ↦ hωu (neg_neg (sixthRootOmega * u) ▸ neg_mem h))
      (by rw [normalizedHexPeriodPair.weierstrassP_neg, weierstrassP_normalizedHex_omega_mul]
          change z = _ * z; rw [hz, mul_zero])
      (by rw [normalizedHexPeriodPair.derivWeierstrassP_neg,
        derivWeierstrassP_normalizedHex_omega_mul, neg_neg])
    convert hsub using 1; ring)
  have hω2_ne_one : sixthRootOmega ^ 2 ≠ 1 := fun heq ↦ by
    rw [sixthRootOmega_sq] at heq; have him := congrArg Complex.im heq
    simp only [Complex.sub_im, Complex.one_im, sixthRootOmega_re_im.2, sub_zero] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hω_ne := sixthRootOmega_ne_zero
  have hne : ℘[normalizedHexPeriodPair] u ≠ ℘[normalizedHexPeriodPair] (sixthRootOmega * u) := by
    rw [weierstrassP_normalizedHex_omega_mul]; intro heq
    have hmul := congrArg (sixthRootOmega ^ 2 * ·) heq
    rw [show sixthRootOmega ^ 2 * (sixthRootOmega⁻¹ ^ 2 * z) = z by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, one_mul]] at hmul
    exact hz0 ((mul_eq_zero.mp (show (sixthRootOmega ^ 2 - 1) * z = 0 by
      linear_combination hmul)).resolve_left (sub_ne_zero.mpr hω2_ne_one))
  rw [show (1 + sixthRootOmega) * u = u + sixthRootOmega * u by ring,
    normalizedHexPeriodPair.weierstrassP_add hu hωu hne, weierstrassP_normalizedHex_omega_mul,
    derivWeierstrassP_normalizedHex_omega_mul, lattesHexOnePlusOmega_apply]
  change ((w - -w) / (z - sixthRootOmega⁻¹ ^ 2 * z)) ^ 2 / 4 - z - sixthRootOmega⁻¹ ^ 2 * z =
    (z ^ 3 + Real.sqrt 2) / (3 * sixthRootOmega * z ^ 2)
  have hω4 : sixthRootOmega ^ 4 = -sixthRootOmega := by
    linear_combination sixthRootOmega * sixthRootOmega_pow_three
  have hω5 : sixthRootOmega ^ 5 = -sixthRootOmega ^ 2 := by
    linear_combination sixthRootOmega ^ 2 * sixthRootOmega_pow_three
  rw [div_pow, show (w - -w) ^ 2 = 4 * w ^ 2 by ring, derivWeierstrassP_normalizedHex_sq hu]
  field_simp [hz0, hω_ne, sub_ne_zero.mpr hω2_ne_one]
  ring_nf; rw [sixthRootOmega_pow_six, hω5, hω4, sixthRootOmega_pow_three, sixthRootOmega_sq]; ring

/-! ### Regular `n`-gon Schwarz–Christoffel hypergeometric map -/
/-- Regular `n`-gon Schwarz–Christoffel map `z · ₂F₁(1 / n, 2 / n; 1 + 1 / n; z ^ n)`. -/
def schwarzChristoffelPoly (n : ℕ) (z : ℂ) : ℂ :=
  z * ordinaryHypergeometric (1 / (n : ℂ)) (2 / (n : ℂ)) (1 + 1 / (n : ℂ)) (z ^ n)
theorem schwarzChristoffelPoly_def (n : ℕ) :
    schwarzChristoffelPoly n = fun z : ℂ ↦
      z * ordinaryHypergeometric (1 / (n : ℂ)) (2 / (n : ℂ)) (1 + 1 / (n : ℂ)) (z ^ n) := by rfl
@[simp] theorem schwarzChristoffelPoly_apply (n : ℕ) (z : ℂ) :
    schwarzChristoffelPoly n z =
      z * ordinaryHypergeometric (1 / (n : ℂ)) (2 / (n : ℂ)) (1 + 1 / (n : ℂ)) (z ^ n) := by rfl
theorem schwarzChristoffelPoly_zero (n : ℕ) : schwarzChristoffelPoly n 0 = 0 := by
  simp [schwarzChristoffelPoly_apply]
theorem schwarzChristoffelPoly_zeta_mul {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) (z : ℂ) :
    schwarzChristoffelPoly n (ζ * z) = ζ * schwarzChristoffelPoly n z := by
  rw [schwarzChristoffelPoly_apply, schwarzChristoffelPoly_apply, mul_pow, hζ, one_mul, mul_assoc]

private lemma natCast_ne_neg_of_re_pos {x : ℂ} (hx : 0 < x.re) (k : ℕ) : (k : ℂ) ≠ -x := fun h ↦ by
  have hre := congrArg Complex.re h; rw [Complex.natCast_re, Complex.neg_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]
private lemma ascPochhammer_eval_ne_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) (k : ℕ) :
    (ascPochhammer ℂ k).eval x ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; refine mul_ne_zero ih fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- For `n ≥ 3`, the hypergeometric series in `schwarzChristoffelPoly n` has radius `1`. -/
theorem schwarzChristoffelHypergeometric_radius_eq_one {n : ℕ} (hn : 3 ≤ n) :
    (ordinaryHypergeometricSeries ℂ (1 / (n : ℂ)) (2 / (n : ℂ)) (1 + 1 / (n : ℂ))).radius = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < (1 / (n : ℂ)).re := by
    rw [show 1 / (n : ℂ) = ((1 / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity
  have h2 : 0 < (2 / (n : ℂ)).re := by
    rw [show 2 / (n : ℂ) = ((2 / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity
  have h3 : 0 < (1 + 1 / (n : ℂ)).re := by rw [Complex.add_re, Complex.one_re]; linarith
  exact ordinaryHypergeometricSeries_radius_eq_one ℂ _ _ _ fun k ↦
    ⟨natCast_ne_neg_of_re_pos h1 k, natCast_ne_neg_of_re_pos h2 k, natCast_ne_neg_of_re_pos h3 k⟩
private lemma ascPochhammer_eval_mul_add_eq (a : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval a * (a + k) = a * (ascPochhammer ℂ k).eval (a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← mul_assoc, ih]; push_cast; ring
private lemma schwarzChristoffel_coeff_mul_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ordinaryHypergeometricCoefficient (1 / (n : ℂ)) (2 / (n : ℂ)) (1 + 1 / (n : ℂ)) k *
        (n * k + 1 : ℂ) =
      (Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (2 / (n : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_re : 0 < (1 + 1 / (n : ℂ)).re := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Complex.add_re, Complex.one_re,
      show 1 / (n : ℂ) = ((1 / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity
  have hc_ne := ascPochhammer_eval_ne_zero_of_re_pos hc_re k
  have hpoch := ascPochhammer_eval_mul_add_eq (1 / (n : ℂ)) k
  rw [add_comm (1 / (n : ℂ)) 1] at hpoch
  rw [ordinaryHypergeometricCoefficient,
    show (n * k + 1 : ℂ) = (n : ℂ) * (1 / (n : ℂ) + k) by field_simp [hn0]; ring]
  calc (Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (1 / (n : ℂ)) *
          (ascPochhammer ℂ k).eval (2 / (n : ℂ)) *
          ((ascPochhammer ℂ k).eval (1 + 1 / (n : ℂ)))⁻¹ * ((n : ℂ) * (1 / (n : ℂ) + k))
      = (Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (2 / (n : ℂ)) *
          ((n : ℂ) * ((ascPochhammer ℂ k).eval (1 / (n : ℂ)) * (1 / (n : ℂ) + k)) *
            ((ascPochhammer ℂ k).eval (1 + 1 / (n : ℂ)))⁻¹) := by ring
    _ = (Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (2 / (n : ℂ)) *
          (((n : ℂ) * (1 / (n : ℂ))) * ((ascPochhammer ℂ k).eval (1 + 1 / (n : ℂ)) *
            ((ascPochhammer ℂ k).eval (1 + 1 / (n : ℂ)))⁻¹)) := by rw [hpoch]; ring
    _ = (Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (2 / (n : ℂ)) := by
          rw [mul_one_div_cancel hn0, mul_inv_cancel₀ hc_ne, mul_one, mul_one]
private lemma hasSum_one_sub_cpow_neg (b : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval b * w ^ k)
      ((1 - w) ^ (-b)) := by
  have hball : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; simpa using hw
  have h1 := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hball
  have hser := binomialSeries_eq_ordinaryHypergeometricSeries (𝔸 := ℂ) (a := -b) (b := (1 : ℂ))
    (natCast_ne_neg_of_re_pos (by simp))
  rw [neg_neg] at hser
  have hp1 := ascPochhammer_eval_ne_zero_of_re_pos (x := (1 : ℂ)) (by simp)
  convert h1.congr_fun fun k ↦ ?_ using 1
  · congr 1; ring
  · rw [hser, FormalMultilinearSeries.compContinuousLinearMap_apply,
      show (⇑(-ContinuousLinearMap.id ℂ ℂ) ∘ fun _ : Fin k ↦ -w) = fun _ ↦ w by ext; simp,
      ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, mul_inv_cancel_right₀ (hp1 k)]

/-- On `‖z‖ < 1` (`n ≥ 3`), `schwarzChristoffelPoly n` has complex derivative
`(1 - z ^ n) ^ (-2 / n)`. -/
theorem hasDerivAt_schwarzChristoffelPoly {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (schwarzChristoffelPoly n) ((1 - z ^ n) ^ (-(2 / (n : ℂ)))) z := by
  set a : ℂ := 1 / (n : ℂ); set b : ℂ := 2 / (n : ℂ); set c : ℂ := 1 + 1 / (n : ℂ)
  set ρ : ℝ := (‖z‖ + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hz_mem : z ∈ Metric.ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; dsimp [ρ]; linarith
  let g : ℕ → ℂ → ℂ := fun k w ↦ ordinaryHypergeometricCoefficient a b c k * w ^ (n * k + 1)
  let g' : ℕ → ℂ → ℂ := fun k w ↦
    (Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval b * w ^ (n * k)
  let u : ℕ → ℝ := fun k ↦
    ‖(Nat.factorial k : ℂ)⁻¹ * (ascPochhammer ℂ k).eval b * ((ρ : ℂ) ^ n) ^ k‖
  have hρn_lt : ‖(ρ : ℂ) ^ n‖ < 1 := by
    rw [norm_pow, Complex.norm_of_nonneg hρ_pos.le]; exact pow_lt_one₀ hρ_pos.le hρ_lt (by omega)
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt (g k) (g' k y) y :=
    fun k y _ ↦ ((hasDerivAt_pow (n * k + 1) y).const_mul
      (ordinaryHypergeometricCoefficient a b c k)).congr_deriv <| by
      rw [Nat.add_sub_cancel, show ordinaryHypergeometricCoefficient a b c k *
          (↑(n * k + 1) * y ^ (n * k)) =
          (ordinaryHypergeometricCoefficient a b c k * (n * k + 1 : ℂ)) * y ^ (n * k) by
          push_cast; ring]
      dsimp [g', a, b, c]; rw [schwarzChristoffel_coeff_mul_eq (by omega) k]
  have hg_bound : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) ρ, ‖g' k y‖ ≤ u k := fun k y hy ↦ by
    simp only [g', u, norm_mul, norm_pow, Complex.norm_of_nonneg hρ_pos.le, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le
      _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hg0 : Summable fun k ↦ g k 0 :=
    (summable_zero (α := ℂ) (β := ℕ)).congr fun k ↦ by simp [g, zero_pow (by omega : n * k + 1 ≠ 0)]
  have htsum_eq : ∀ w : ℂ, ∑' k : ℕ, g k w = schwarzChristoffelPoly n w := fun w ↦ by
    rw [schwarzChristoffelPoly_apply, ordinaryHypergeometric,
      ordinaryHypergeometric_sum_eq a b c (w ^ n), ← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      dsimp [g, ordinaryHypergeometricCoefficient]; rw [← pow_mul, pow_add, pow_one]; ring
  have hmain := hasDerivAt_tsum_of_isPreconnected (hasSum_one_sub_cpow_neg b hρn_lt).summable.norm
    Metric.isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hρ_pos) hg0 hz_mem
  have hzn_lt : ‖z ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hsum_z : (∑' k : ℕ, g' k z) = (1 - z ^ n) ^ (-b) := by
    rw [← (hasSum_one_sub_cpow_neg b hzn_lt).tsum_eq]
    exact tsum_congr fun k ↦ by dsimp [g']; rw [← pow_mul]
  rw [funext htsum_eq, hsum_z] at hmain; exact hmain

/-- Radial path-integral representation of `schwarzChristoffelPoly n z` on `‖z‖ < 1` (`n ≥ 3`). -/
theorem integral_schwarzChristoffelPoly {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ t in (0 : ℝ)..1, (1 - (t • z) ^ n) ^ (-(2 / (n : ℂ))) • z) =
      schwarzChristoffelPoly n z := by
  have hnorm_lt : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖(t • z : ℂ)‖ < 1 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)).trans_lt (by simpa using hz)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ schwarzChristoffelPoly n (s • z))
      ((1 - (t • z) ^ n) ^ (-(2 / (n : ℂ))) • z) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s • z : ℂ)) z t := by
      simpa only [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    simpa only [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_schwarzChristoffelPoly hn (hnorm_lt t ht)).comp t hlin
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (t • z) ^ n) ^ (-(2 / (n : ℂ))) • z)
      (Set.uIcc (0 : ℝ) 1) := by
    simp only [smul_eq_mul]
    refine (ContinuousOn.cpow ?_ continuousOn_const fun t ht ↦ ?_).mul continuousOn_const
    · exact continuousOn_const.sub ((continuous_ofReal.smul continuous_const).pow n).continuousOn
    · have htn : ‖-(t • z : ℂ) ^ n‖ < 1 := by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hnorm_lt t ht) (by omega)
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one htn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    one_smul, zero_smul, schwarzChristoffelPoly_zero, sub_zero]

/-! ### Rational interpolation linear system -/

/-- The `m × (2 (n + 1))` sample matrix for degree-`n` rational interpolation at `(z_j, w_j)`,
whose `j`-th row is `(z_j ^ n, ..., 1, -w_j z_j ^ n, ..., -w_j)`. -/
def rationalInterpMatrix {m : ℕ} (n : ℕ) (z w : Fin m → ℂ) :
    Matrix (Fin m) (Fin (2 * (n + 1))) ℂ :=
  Matrix.of fun j k ↦
    if k.val < n + 1 then z j ^ (n - k.val) else -w j * z j ^ (n - (k.val - (n + 1)))
@[simp] theorem rationalInterpMatrix_apply {m : ℕ} (n : ℕ) (z w : Fin m → ℂ)
    (j : Fin m) (k : Fin (2 * (n + 1))) :
    rationalInterpMatrix n z w j k =
      if k.val < n + 1 then z j ^ (n - k.val) else -w j * z j ^ (n - (k.val - (n + 1))) := by rfl
/-- Numerator polynomial `∑_{i=0}^n v_i X^{n-i}` decoded from `v : Fin (2 * (n + 1)) → ℂ`. -/
def rationalInterpNumerator (n : ℕ) (v : Fin (2 * (n + 1)) → ℂ) : ℂ[X] :=
  ∑ i : Fin (n + 1), Polynomial.monomial (n - i.val) (v ⟨i.val, by omega⟩)
/-- Denominator polynomial `∑_{i=0}^n v_{n + 1 + i} X^{n-i}` decoded from `v`. -/
def rationalInterpDenominator (n : ℕ) (v : Fin (2 * (n + 1)) → ℂ) : ℂ[X] :=
  ∑ i : Fin (n + 1), Polynomial.monomial (n - i.val) (v ⟨n + 1 + i.val, by omega⟩)
/-- Coefficient vector `(a_n, ..., a_0, b_n, ..., b_0)` encoding `(P, Q)`. -/
def rationalInterpCoeffVec (n : ℕ) (P Q : ℂ[X]) : Fin (2 * (n + 1)) → ℂ :=
  fun k ↦ if k.val < n + 1 then P.coeff (n - k.val) else Q.coeff (n - (k.val - (n + 1)))
theorem natDegree_rationalInterpNumerator_le (n : ℕ) (v : Fin (2 * (n + 1)) → ℂ) :
    (rationalInterpNumerator n v).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le _ _)
theorem natDegree_rationalInterpDenominator_le (n : ℕ) (v : Fin (2 * (n + 1)) → ℂ) :
    (rationalInterpDenominator n v).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le _ _)

private lemma sum_monomial_coeff_eq (n : ℕ) (f : Fin (n + 1) → ℂ) (d : ℕ) :
    (∑ i : Fin (n + 1), Polynomial.monomial (n - i.val) (f i)).coeff d =
      if hd : d ≤ n then f ⟨n - d, by omega⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]; split_ifs with hd
  · rw [Finset.sum_eq_single ⟨n - d, by omega⟩]
    · simp [show n - (n - d) = d by omega]
    · exact fun b _ hne ↦ by
        have := b.isLt
        simp [Polynomial.coeff_monomial, show n - b.val ≠ d from fun _ ↦ hne (by ext; dsimp; omega)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun i _ ↦ by
      simp [Polynomial.coeff_monomial, show n - i.val ≠ d by omega]
private lemma rationalInterpNumerator_coeffVec (n : ℕ) {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (Q : ℂ[X]) : rationalInterpNumerator n (rationalInterpCoeffVec n P Q) = P := by
  ext d; rw [rationalInterpNumerator, sum_monomial_coeff_eq]; split_ifs with hd
  · simp [rationalInterpCoeffVec, show n - d < n + 1 by omega, show n - (n - d) = d by omega]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
private lemma rationalInterpDenominator_coeffVec (n : ℕ) (P : ℂ[X]) {Q : ℂ[X]}
    (hQ : Q.natDegree ≤ n) : rationalInterpDenominator n (rationalInterpCoeffVec n P Q) = Q := by
  ext d; rw [rationalInterpDenominator, sum_monomial_coeff_eq]; split_ifs with hd
  · simp [rationalInterpCoeffVec, show ¬(n + 1 + (n - d) < n + 1) by omega,
      show n + 1 + (n - d) - (n + 1) = n - d by omega, show n - (n - d) = d by omega]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
private lemma coeffVec_numerator_denominator (n : ℕ) (v : Fin (2 * (n + 1)) → ℂ) :
    rationalInterpCoeffVec n (rationalInterpNumerator n v) (rationalInterpDenominator n v) = v := by
  ext k; have := k.isLt; dsimp [rationalInterpCoeffVec]; split_ifs with hk
  · rw [rationalInterpNumerator, sum_monomial_coeff_eq]; simp only [Nat.sub_le, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  · rw [rationalInterpDenominator, sum_monomial_coeff_eq]; simp only [Nat.sub_le, ↓reduceDIte]
    congr 1; ext; dsimp; omega

/-- A vector `v` lies in the kernel of `rationalInterpMatrix n z w` iff its decoded polynomials
satisfy `P(z_j) = w_j Q(z_j)` for every sample `j`. -/
theorem mulVec_rationalInterpMatrix_eq_zero_iff {m : ℕ} (n : ℕ) (z w : Fin m → ℂ)
    (v : Fin (2 * (n + 1)) → ℂ) :
    Matrix.mulVec (rationalInterpMatrix n z w) v = 0 ↔
      ∀ j : Fin m, (rationalInterpNumerator n v).eval (z j) =
        w j * (rationalInterpDenominator n v).eval (z j) := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, rationalInterpMatrix_apply,
    rationalInterpNumerator, rationalInterpDenominator, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  let e : Fin ((n + 1) + (n + 1)) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_add]
  have h1 : (∑ i : Fin (n + 1), (if (e (Fin.castAdd (n + 1) i)).val < n + 1 then
      z j ^ (n - (e (Fin.castAdd (n + 1) i)).val) else
      -w j * z j ^ (n - ((e (Fin.castAdd (n + 1) i)).val - (n + 1)))) *
      v (e (Fin.castAdd (n + 1) i))) =
      ∑ i : Fin (n + 1), v ⟨i.val, by omega⟩ * z j ^ (n - i.val) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : e (Fin.castAdd (n + 1) i) = ⟨i.val, by omega⟩ := rfl; simp [hi, i.isLt, mul_comm]
  have h2 : (∑ i : Fin (n + 1), (if (e (Fin.natAdd (n + 1) i)).val < n + 1 then
      z j ^ (n - (e (Fin.natAdd (n + 1) i)).val) else
      -w j * z j ^ (n - ((e (Fin.natAdd (n + 1) i)).val - (n + 1)))) *
      v (e (Fin.natAdd (n + 1) i))) =
      -(w j * ∑ i : Fin (n + 1), v ⟨n + 1 + i.val, by omega⟩ * z j ^ (n - i.val)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : e (Fin.natAdd (n + 1) i) = ⟨n + 1 + i.val, by omega⟩ := rfl
    simp only [hi, show ¬(n + 1 + i.val < n + 1) by omega, ↓reduceIte,
      show n + 1 + i.val - (n + 1) = i.val by omega]; ring
  rw [h1, h2, ← sub_eq_add_neg, sub_eq_zero]

/-- Uniqueness up to scalar of coprime degree-`n` rational interpolants from `≥ 2 n + 1` distinct
sample points. -/
theorem eq_smul_of_mem_ker_rationalInterpMatrix {m n : ℕ} {P Q P' Q' : ℂ[X]}
    (hcop : IsCoprime P Q) (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hdeg : P.natDegree = n ∨ Q.natDegree = n)
    (hP' : P'.natDegree ≤ n) (hQ' : Q'.natDegree ≤ n)
    {z w : Fin m → ℂ} (hm : 2 * n + 1 ≤ m) (hz : Function.Injective z)
    (hQ_ne : ∀ j : Fin m, Q.eval (z j) ≠ 0)
    (hw : ∀ j : Fin m, w j = P.eval (z j) / Q.eval (z j)) :
    Matrix.mulVec (rationalInterpMatrix n z w) (rationalInterpCoeffVec n P' Q') = 0 ↔
      ∃ c : ℂ, P' = c • P ∧ Q' = c • Q := by
  rw [mulVec_rationalInterpMatrix_eq_zero_iff, rationalInterpNumerator_coeffVec n hP' Q',
    rationalInterpDenominator_coeffVec n P' hQ']
  refine ⟨fun hinterp ↦ ?_, fun ⟨c, hp, hq⟩ j ↦ by
    subst hp hq; simp only [Polynomial.eval_smul, smul_eq_mul, hw j]; field_simp [hQ_ne j]⟩
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ_ne ⟨0, by omega⟩ (by simp [h0])
  set R : ℂ[X] := P' * Q - P * Q'
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hR_deg : R.natDegree ≤ 2 * n := (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by omega))
        (Polynomial.natDegree_mul_le.trans (by omega)))
    have hsub : (Finset.univ.image z).val ≤ R.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      rintro x hx; simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨j, rfl⟩
      rw [Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]; dsimp [R]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      have hj := hinterp j; rw [hw j, div_mul_eq_mul_div, eq_div_iff (hQ_ne j)] at hj
      linear_combination hj
    have hcard : (Finset.univ.image z).card = m := by
      rw [Finset.card_image_of_injective _ hz, Finset.card_fin]
    have hle1 : m ≤ R.roots.card := hcard ▸ Multiset.card_le_card hsub
    have hle2 : R.roots.card ≤ 2 * n := (Polynomial.card_roots' R).trans hR_deg
    omega
  have heq : P' * Q = P * Q' := sub_eq_zero.mp hR_zero
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_mul] at heq
    have hP'0 : P' = 0 := (mul_eq_zero.mp heq).resolve_right hQ0
    rcases hcop with ⟨a, b, hab⟩; rw [mul_zero, zero_add] at hab
    have hQ_deg0 : Q.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit ⟨⟨Q, b, mul_comm b Q ▸ hab, hab⟩, rfl⟩
    have hn0 : n = 0 := hdeg.elim (fun h ↦ by simpa using h.symm) fun h ↦ by omega
    subst hn0; rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0] at hQ0 ⊢
    rw [Polynomial.eq_C_of_natDegree_le_zero hQ']
    refine ⟨Q'.coeff 0 / Q.coeff 0, by simp [hP'0], ?_⟩
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, ← map_mul,
      div_mul_cancel₀ _ (fun h ↦ hQ0 (by simp [h]))]
  · obtain ⟨S, rfl⟩ : P ∣ P' := hcop.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right P Q')
    have hSQ : Q' = S * Q := ((mul_right_inj' hP0).mp (by linear_combination heq)).symm
    by_cases hS0 : S = 0
    · exact ⟨0, by simp [hS0], by simp [hSQ, hS0]⟩
    · have hS_deg : S.natDegree = 0 := hdeg.elim
        (fun _ ↦ by have := Polynomial.natDegree_mul hP0 hS0; omega)
        (fun _ ↦ by have hd := Polynomial.natDegree_mul hS0 hQ0; rw [← hSQ] at hd; omega)
      refine ⟨S.coeff 0, ?_, ?_⟩
      · conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hS_deg]
        rw [Algebra.smul_def, Polynomial.algebraMap_eq, mul_comm]
      · rw [hSQ]; conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hS_deg]
        rw [Algebra.smul_def, Polynomial.algebraMap_eq]

/-- With `≥ 2 n + 1` distinct sample points avoiding poles of a coprime degree-`n` rational
function `P / Q`, the kernel of `rationalInterpMatrix n z w` has dimension `1`. -/
theorem finrank_ker_rationalInterpMatrix_eq_one {m n : ℕ} {P Q : ℂ[X]}
    (hcop : IsCoprime P Q) (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hdeg : P.natDegree = n ∨ Q.natDegree = n)
    {z w : Fin m → ℂ} (hm : 2 * n + 1 ≤ m) (hz : Function.Injective z)
    (hQ_ne : ∀ j : Fin m, Q.eval (z j) ≠ 0)
    (hw : ∀ j : Fin m, w j = P.eval (z j) / Q.eval (z j)) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (rationalInterpMatrix n z w))) = 1 := by
  set v₀ : Fin (2 * (n + 1)) → ℂ := rationalInterpCoeffVec n P Q
  have hsmul : ∀ c : ℂ, rationalInterpCoeffVec n (c • P) (c • Q) = c • v₀ := fun c ↦ by
    ext k; simp only [v₀, Pi.smul_apply, smul_eq_mul, rationalInterpCoeffVec,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]; split_ifs <;> rfl
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hQ_ne ⟨0, by omega⟩ (by
    have h := rationalInterpDenominator_coeffVec n P hQ
    change rationalInterpDenominator n v₀ = Q at h
    rw [← h, h0]; simp [rationalInterpDenominator])
  have hker_eq : LinearMap.ker (Matrix.mulVecLin (rationalInterpMatrix n z w)) =
      Submodule.span ℂ {v₀} := by
    ext v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    have hv_enc := coeffVec_numerator_denominator n v
    conv_lhs => rw [← hv_enc]
    rw [eq_smul_of_mem_ker_rationalInterpMatrix hcop hP hQ hdeg
      (natDegree_rationalInterpNumerator_le n v) (natDegree_rationalInterpDenominator_le n v)
      hm hz hQ_ne hw]
    exact ⟨fun ⟨c, hPv, hQv⟩ ↦ ⟨c, by rw [← hv_enc, hPv, hQv, hsmul c]⟩, fun ⟨c, hcv⟩ ↦ ⟨c,
      by rw [← hcv, ← hsmul c, rationalInterpNumerator_coeffVec n
        ((Polynomial.natDegree_smul_le c P).trans hP)],
      by rw [← hcv, ← hsmul c, rationalInterpDenominator_coeffVec n (c • P)
        ((Polynomial.natDegree_smul_le c Q).trans hQ)]⟩⟩
  rw [hker_eq]; exact finrank_span_singleton hv₀_ne

end Papers.arxiv_1605_01396
