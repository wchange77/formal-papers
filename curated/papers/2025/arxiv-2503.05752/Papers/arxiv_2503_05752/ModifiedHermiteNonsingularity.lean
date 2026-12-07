module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Fashamiha, David Salac, "A
   Modified Hermite Radial Basis Function for Accurate Interpolation", arXiv:2503.05752,
   https://arxiv.org/abs/2503.05752. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05752.ModifiedHermite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Structural Degeneracy and Nonsingularity Witnesses for 2D MHRBF

Formalization of the structural singularity results and non-degeneracy witnesses for the 2D
Gaussian Modified Hermite Radial Basis Function (MHRBF) collocation system from Section 2.3 of
Fashamiha and Salac (`arXiv:2503.05752`, `ANM.tex`):

1. **Structural singularities**: vanishing of diagonal entries across all nine blocks for $n \ge 1$
   (`mhrbf2dNoPolyGaussianMatrix_diag_zero`), 1-node singularity
   (`not_isUnit_mhrbf2dNoPolyGaussianMatrix_one`), 2-node singularity via Euler homogeneity
   (`not_isUnit_mhrbf2dNoPolyGaussianMatrix_two`), and axis-aligned horizontal/vertical
   singularity (`not_isUnit_mhrbf2dNoPolyGaussianMatrix_axisAligned`).
2. **Non-degeneracy witnesses**: explicit 3-node polynomial-unisolvent configuration
   `mhrbfWitnessNodes3` with $n = 4, \varepsilon = 1$ proving invertibility and unique
   solvability of the $9 \times 9$ unaugmented system
   (`isUnit_mhrbf2dNoPolyGaussianMatrix_three_witness`,
   `existsUnique_mhrbf2dNoPoly_three_witness`) as well as invertibility of the constant-augmented
   $10 \times 10$ system (`isUnit_mhrbf2dGaussianMatrix_zero_three_witness`).

## Main declarations

* `mhrbf2dNoPolyGaussianMatrix_diag_zero`, `mhrbf2dNoPolyGaussianMatrix_one_eq_zero`,
  `not_isUnit_mhrbf2dNoPolyGaussianMatrix_one`, `not_isUnit_mhrbf2dNoPolyGaussianMatrix_two`,
  `not_isUnit_mhrbf2dNoPolyGaussianMatrix_of_const_coord`,
  `not_isUnit_mhrbf2dNoPolyGaussianMatrix_axisAligned`.
* `mhrbfWitnessNodes3`, `isPolyUnisolventOn_mhrbfWitnessNodes3`,
  `isUnit_mhrbf2dNoPolyGaussianMatrix_three_witness`, `existsUnique_mhrbf2dNoPoly_three_witness`,
  `isUnit_mhrbf2dGaussianMatrix_zero_three_witness`.

## Source correspondence (`ANM.tex`)
* Section 2.3: collocation matrix invertibility and
  structural degeneracy analysis.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Matrix

namespace Papers.arxiv_2503_05752

section DegeneracyAndWitnesses

/-- Vanishing of every diagonal $(p, p)$ entry across all nine blocks for $n \ge 1$. -/
theorem mhrbf2dNoPolyGaussianMatrix_diag_zero {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p : ι) : ∀ a b : ι ⊕ ι ⊕ ι,
      (a = Sum.inl p ∨ a = Sum.inr (Sum.inl p) ∨ a = Sum.inr (Sum.inr p)) →
      (b = Sum.inl p ∨ b = Sum.inr (Sum.inl p) ∨ b = Sum.inr (Sum.inr p)) →
      mhrbf2dNoPolyGaussianMatrix n ε x a b = 0 := by
  intro a b ha hb
  have hn0 : n ≠ 0 := by omega
  have h2n0 : 2 * n ≠ 0 := by omega
  have h2n1 : 2 * n - 1 ≠ 0 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [sub_self, zero_pow hn0, zero_pow h2n0, zero_pow h2n1]

/-- For a single node (`ι = Fin 1`) and $n \ge 1$, `mhrbf2dNoPolyGaussianMatrix n ε x = 0`. -/
theorem mhrbf2dNoPolyGaussianMatrix_one_eq_zero {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (x : Fin 1 → EuclideanSpace ℝ (Fin 2)) : mhrbf2dNoPolyGaussianMatrix n ε x = 0 := by
  ext a b
  exact mhrbf2dNoPolyGaussianMatrix_diag_zero hn ε x 0 a b
    (by rcases a with p | p | p <;> simp [Fin.eq_zero p])
    (by rcases b with i | i | i <;> simp [Fin.eq_zero i])

/-- Singularity of the unaugmented MHRBF collocation matrix at a single node (`ι = Fin 1`). -/
theorem not_isUnit_mhrbf2dNoPolyGaussianMatrix_one {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (x : Fin 1 → EuclideanSpace ℝ (Fin 2)) : ¬ IsUnit (mhrbf2dNoPolyGaussianMatrix n ε x) := by
  rw [mhrbf2dNoPolyGaussianMatrix_one_eq_zero hn ε x]
  intro hunit
  have h01 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (by ext k; simp : (0 : Matrix (Fin 1 ⊕ Fin 1 ⊕ Fin 1) _ ℝ) *ᵥ 0 = 0 *ᵥ fun _ ↦ (1 : ℝ))
  have h0 := congrFun h01 (Sum.inl 0)
  norm_num at h0

/-- **Two-node structural singularity**: for `ι = Fin 2`, $n \ge 1$, $\varepsilon \in \mathbb{R}$,
and any configuration $x$, `mhrbf2dNoPolyGaussianMatrix n ε x` is singular via Euler homogeneity. -/
theorem not_isUnit_mhrbf2dNoPolyGaussianMatrix_two {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) : ¬ IsUnit (mhrbf2dNoPolyGaussianMatrix n ε x) := by
  intro hunit
  have hinjT := Matrix.vecMul_injective_iff_isUnit.mpr hunit
  let dx : ℝ := x 0 0 - x 1 0
  let dy : ℝ := x 0 1 - x 1 1
  let c₀ : ℝ := -(2 * (n : ℝ) - 2 * ε ^ 2 * (dx ^ 2 + dy ^ 2))
  let r : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ℝ := fun a ↦
    match a with
    | Sum.inl 0 => c₀
    | Sum.inr (Sum.inl 0) => dx
    | Sum.inr (Sum.inr 0) => dy
    | _ => 0
  have hpow : ∀ (d : ℝ) {k : ℕ}, 1 ≤ k → d * d ^ (k - 1) = d ^ k := fun d k hk ↦ by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hfin1 : ∀ {h : 1 < 2}, (⟨1, h⟩ : Fin 2) = 1 := rfl
  have hdiag := mhrbf2dNoPolyGaussianMatrix_diag_zero hn ε x 0
  have hr_ker : r ᵥ* mhrbf2dNoPolyGaussianMatrix n ε x = 0 := by
    ext col
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.zero_apply]
    rcases col with i | i | i <;> fin_cases i
    · simp [r, hdiag _ _ (Or.inl rfl) (Or.inl rfl), hdiag _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl),
        hdiag _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl)]
    · dsimp only [r]
      simp only [hfin1, zero_mul, add_zero, mhrbf2dNoPolyGaussianMatrix_inl_inl,
        mhrbf2dNoPolyGaussianMatrix_inr_inl_inl, mhrbf2dNoPolyGaussianMatrix_inr_inr_inl,
        mhrbfM_apply, mhrbfMx_apply, mhrbfMy_apply, gauss2dDx_def, gauss2dDy_def, ptX_def, ptY_def]
      rw [← add_assoc]
      trans ((n : ℝ) * (dx * dx ^ (n - 1)) * dy ^ n + (n : ℝ) * dx ^ n * (dy * dy ^ (n - 1)) +
          dx ^ n * dy ^ n * (c₀ - 2 * ε ^ 2 * (dx ^ 2 + dy ^ 2))) *
          gaussianProfile ε ‖x 0 - x 1‖
      · dsimp only [dx, dy]
        ring
      · rw [hpow dx hn, hpow dy hn]
        dsimp only [c₀]
        ring
    · simp [r, hdiag _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)),
        hdiag _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)),
        hdiag _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))]
    · dsimp only [r]
      simp only [hfin1, zero_mul, add_zero,
        mhrbf2dNoPolyGaussianMatrix_inl_inr_inl, mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inl,
        mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inl, mhrbfN_apply, mhrbfNx_apply, gauss2dDx_def,
        gauss2dDy_def, ptX_def, ptY_def]
      rw [← add_assoc]
      trans ((2 * (n : ℝ)) * (dx * dx ^ (2 * n - 1)) +
          dx ^ (2 * n) * (c₀ - 2 * ε ^ 2 * (dx ^ 2 + dy ^ 2))) * gaussianProfile ε ‖x 0 - x 1‖
      · dsimp only [dx, dy]
        ring
      · rw [hpow dx (by omega : 1 ≤ 2 * n)]
        dsimp only [c₀]
        ring
    · simp [r, hdiag _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)),
        hdiag _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
        hdiag _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))]
    · dsimp only [r]
      simp only [hfin1, zero_mul, add_zero,
        mhrbf2dNoPolyGaussianMatrix_inl_inr_inr, mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inr,
        mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inr, mhrbfQ_apply, mhrbfQy_apply, gauss2dDx_def,
        gauss2dDy_def, ptX_def, ptY_def]
      rw [← add_assoc]
      trans ((2 * (n : ℝ)) * (dy * dy ^ (2 * n - 1)) +
          dy ^ (2 * n) * (c₀ - 2 * ε ^ 2 * (dx ^ 2 + dy ^ 2))) * gaussianProfile ε ‖x 0 - x 1‖
      · dsimp only [dx, dy]
        ring
      · rw [hpow dy (by omega : 1 ≤ 2 * n)]
        dsimp only [c₀]
        ring
  have hr0 : r = 0 := hinjT (by simpa using hr_ker)
  have hdx0 : dx = 0 := congrFun hr0 (Sum.inr (Sum.inl 0))
  have hdy0 : dy = 0 := congrFun hr0 (Sum.inr (Sum.inr 0))
  have hc0 : c₀ = 0 := congrFun hr0 (Sum.inl 0)
  dsimp only [c₀] at hc0
  rw [hdx0, hdy0] at hc0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  linarith

/-- Axis-aligned degeneracy for $n \ge 1$: if all nodes share a common $y$- or $x$-coordinate
(with `Nonempty ι`), then `mhrbf2dNoPolyGaussianMatrix n ε x` is singular. -/
theorem not_isUnit_mhrbf2dNoPolyGaussianMatrix_of_const_coord {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {x : ι → EuclideanSpace ℝ (Fin 2)}
    (halign : (∃ y₀, ∀ p, x p 1 = y₀) ∨ (∃ x₀, ∀ p, x p 0 = x₀)) :
    ¬ IsUnit (mhrbf2dNoPolyGaussianMatrix n ε x) := by
  intro hunit
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  have h2n0 : 2 * n ≠ 0 := by omega
  have h2n1 : 2 * n - 1 ≠ 0 := by omega
  rcases halign with ⟨y₀, hy⟩ | ⟨x₀, hx⟩
  · have hv0 : (Pi.single (Sum.inr (Sum.inr p₀)) 1 : ι ⊕ ι ⊕ ι → ℝ) = 0 := hinj (by
      ext a
      simp only [Matrix.mulVec, dotProduct, mul_boole, Pi.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      rcases a with p | p | p <;> simp [hy p, hy p₀, sub_self, zero_pow h2n0, zero_pow h2n1])
    have h1 := congrFun hv0 (Sum.inr (Sum.inr p₀))
    simp at h1
  · have hv0 : (Pi.single (Sum.inr (Sum.inl p₀)) 1 : ι ⊕ ι ⊕ ι → ℝ) = 0 := hinj (by
      ext a
      simp only [Matrix.mulVec, dotProduct, mul_boole, Pi.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      rcases a with p | p | p <;> simp [hx p, hx p₀, sub_self, zero_pow h2n0, zero_pow h2n1])
    have h1 := congrFun hv0 (Sum.inr (Sum.inl p₀))
    simp at h1

/-- **Axis-aligned structural singularity**: for $n \ge 2$ and nonempty finite `ι`, nodes on a
common horizontal or vertical line give a singular `mhrbf2dNoPolyGaussianMatrix n ε x`. -/
theorem not_isUnit_mhrbf2dNoPolyGaussianMatrix_axisAligned {n : ℕ} (hn : 2 ≤ n) (ε : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {x : ι → EuclideanSpace ℝ (Fin 2)}
    (halign : (∃ y₀, ∀ p, x p 1 = y₀) ∨ (∃ x₀, ∀ p, x p 0 = x₀)) :
    ¬ IsUnit (mhrbf2dNoPolyGaussianMatrix n ε x) :=
  not_isUnit_mhrbf2dNoPolyGaussianMatrix_of_const_coord (by omega) ε halign

/-- Explicit three-node non-degenerate configuration $(0, 0), (1, 2), (2, 1)$ in $\mathbb{R}^2$. -/
noncomputable def mhrbfWitnessNodes3 : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1]

/-- Definitional formula for `mhrbfWitnessNodes3`. -/
theorem mhrbfWitnessNodes3_def :
    mhrbfWitnessNodes3 =
      ![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1]] := by
  ext i
  fin_cases i <;> rfl

/-- First node of `mhrbfWitnessNodes3`. -/
@[simp, grind =]
theorem mhrbfWitnessNodes3_zero :
    mhrbfWitnessNodes3 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0] := rfl

/-- Second node of `mhrbfWitnessNodes3`. -/
@[simp, grind =]
theorem mhrbfWitnessNodes3_one :
    mhrbfWitnessNodes3 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2] := rfl

/-- Third node of `mhrbfWitnessNodes3`. -/
@[simp, grind =]
theorem mhrbfWitnessNodes3_two :
    mhrbfWitnessNodes3 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1] := rfl

/-- Explicit coordinate values of `mhrbfWitnessNodes3`. -/
theorem mhrbfWitnessNodes3_coords :
    mhrbfWitnessNodes3 0 0 = 0 ∧ mhrbfWitnessNodes3 0 1 = 0 ∧
      mhrbfWitnessNodes3 1 0 = 1 ∧ mhrbfWitnessNodes3 1 1 = 2 ∧
      mhrbfWitnessNodes3 2 0 = 2 ∧ mhrbfWitnessNodes3 2 1 = 1 := by
  simp

/-- Polynomial unisolvency of `mhrbfWitnessNodes3` for linear bivariate polynomials
$\Pi_1(\mathbb{R}^2)$. -/
theorem isPolyUnisolventOn_mhrbfWitnessNodes3 :
    RadialBasis.IsPolyUnisolventOn 2 1 mhrbfWitnessNodes3 := by
  intro p hp hvan
  let c := (RadialBasis.euclideanPolyBasis 2 1).repr ⟨p, hp⟩
  have hp_eq : ∀ z, p z = ∑ γ : MvPolynomial.PrincipalLattice 2 1,
      c γ * RadialBasis.euclideanMonomial 2 γ.1 z := fun z ↦ by
    have h := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace 2 1))
      ((RadialBasis.euclideanPolyBasis 2 1).sum_repr ⟨p, hp⟩)
    have hfun : (∑ γ : MvPolynomial.PrincipalLattice 2 1,
        c γ • RadialBasis.euclideanMonomial 2 γ.1) = p := by
      simpa only [Submodule.subtype_apply, map_sum, map_smul,
        RadialBasis.coe_euclideanPolyBasis] using h
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hfun z).symm
  let γ00 : MvPolynomial.PrincipalLattice 2 1 := ⟨![0, 0], by simp⟩
  let γ10 : MvPolynomial.PrincipalLattice 2 1 := ⟨![1, 0], by simp⟩
  let γ01 : MvPolynomial.PrincipalLattice 2 1 := ⟨![0, 1], by simp⟩
  have hlat : ∀ γ : MvPolynomial.PrincipalLattice 2 1, γ = γ00 ∨ γ = γ10 ∨ γ = γ01 := fun γ ↦ by
    have hsum := γ.2
    rw [Fin.sum_univ_two] at hsum
    rcases (by omega : (γ.1 0 = 0 ∧ γ.1 1 = 0) ∨ (γ.1 0 = 1 ∧ γ.1 1 = 0) ∨
        (γ.1 0 = 0 ∧ γ.1 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext j
      fin_cases j <;> simp [γ00, h0, h1]
    · right
      left
      ext j
      fin_cases j <;> simp [γ10, h0, h1]
    · right
      right
      ext j
      fin_cases j <;> simp [γ01, h0, h1]
  have h10 : γ10 ≠ γ00 := fun h ↦ by simpa [γ10, γ00] using congrFun (congrArg Subtype.val h) 0
  have h01 : γ01 ≠ γ00 := fun h ↦ by simpa [γ01, γ00] using congrFun (congrArg Subtype.val h) 1
  have h21 : γ01 ≠ γ10 := fun h ↦ by simpa [γ01, γ10] using congrFun (congrArg Subtype.val h) 0
  have huniv : (Finset.univ : Finset (MvPolynomial.PrincipalLattice 2 1)) = {γ00, γ10, γ01} := by
    ext γ
    simp [hlat γ]
  have hexpand : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = c γ00 + c γ10 * z 0 + c γ01 * z 1 := fun z ↦ by
    rw [hp_eq z, huniv, Finset.sum_insert (by simp [h10.symm, h01.symm]),
      Finset.sum_insert (by simp [h21.symm]), Finset.sum_singleton]
    simp [γ00, γ10, γ01, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two]
    ring
  have hc := mhrbfWitnessNodes3_coords
  have e0 : c γ00 = 0 := by
    have h := hvan 0
    rw [hexpand, hc.1, hc.2.1] at h
    linarith
  have e1 : c γ00 + c γ10 + 2 * c γ01 = 0 := by
    have h := hvan 1
    rw [hexpand, hc.2.2.1, hc.2.2.2.1] at h
    linarith
  have e2 : c γ00 + 2 * c γ10 + c γ01 = 0 := by
    have h := hvan 2
    rw [hexpand, hc.2.2.2.2.1, hc.2.2.2.2.2] at h
    linarith
  ext z
  rw [hexpand z]
  have hc1 : c γ10 = 0 := by linarith
  have hc2 : c γ01 = 0 := by linarith
  simp [e0, hc1, hc2]

private lemma fin9_sum (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  norm_num [add_assoc]

private def witness3BInt : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of
  ![![0, 0, 0, 16, 1, 256, 16, 256, 1], ![0, 0, 0, -32, -6, 512, 32, 0, 4],
    ![0, 0, 0, 32, 4, 0, -32, 512, -6], ![16, 1, 256, 0, 0, 0, 1, 1, 1],
    ![32, 6, -512, 0, 0, 0, -2, -6, 2], ![-32, -4, 0, 0, 0, 0, 2, -2, 6],
    ![16, 256, 1, 1, 1, 1, 0, 0, 0], ![-32, 0, -4, 2, 6, -2, 0, 0, 0],
    ![32, -512, 6, -2, 2, -6, 0, 0, 0]]

private def witness3BAdj : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of
  ![![8942, -3945, -3945, 197744, 100984, -69424, 197744, -69424, 100984],
    ![-2822, 1245, 1245, -67184, -33064, 23104, 112336, -21776, 11816],
    ![-2822, 1245, 1245, 112336, 11816, -21776, -67184, 23104, -33064],
    ![593782, -327269, -268837, 11473072, 5617560, -3934320, -11770544, 3636848, -5766296],
    ![-4648, 3071, 2158, -67888, -33240, 23280, 142256, 51088, 70424],
    ![-1162, 65819, 7387, 2783408, 1362840, -954480, -2764816, 973072, -1353544],
    ![593782, -268837, -327269, -11770544, -5766296, 3636848, 11473072, -3934320, 5617560],
    ![-1162, 7387, 65819, -2764816, -1353544, 973072, 2783408, -954480, 1362840],
    ![-4648, 2158, 3071, 142256, 70424, 51088, -67888, 23280, -33240]]

private def witness3Scales : Fin 9 → ℤ :=
  ![17233920, 22350240, 22350240, 18406080, 575190, 36812160, 18406080, 36812160, 575190]

private lemma witness3BAdj_mul_witness3BInt :
    witness3BAdj * witness3BInt = Matrix.diagonal witness3Scales := by
  ext i j
  change (∑ k : Fin 9, witness3BAdj i k * witness3BInt k j) =
    if i = j then witness3Scales i else 0
  revert i j
  decide

private lemma gaussianProfile_witnessNodes3 :
    gaussianProfile 1 ‖mhrbfWitnessNodes3 0 - mhrbfWitnessNodes3 1‖ = Real.exp (-5) ∧
      gaussianProfile 1 ‖mhrbfWitnessNodes3 0 - mhrbfWitnessNodes3 2‖ = Real.exp (-5) ∧
      gaussianProfile 1 ‖mhrbfWitnessNodes3 1 - mhrbfWitnessNodes3 0‖ = Real.exp (-5) ∧
      gaussianProfile 1 ‖mhrbfWitnessNodes3 1 - mhrbfWitnessNodes3 2‖ = Real.exp (-2) ∧
      gaussianProfile 1 ‖mhrbfWitnessNodes3 2 - mhrbfWitnessNodes3 0‖ = Real.exp (-5) ∧
      gaussianProfile 1 ‖mhrbfWitnessNodes3 2 - mhrbfWitnessNodes3 1‖ = Real.exp (-2) := by
  have hc := mhrbfWitnessNodes3_coords
  have hsq : ∀ i j : Fin 3, ‖mhrbfWitnessNodes3 i - mhrbfWitnessNodes3 j‖ ^ 2 =
      (mhrbfWitnessNodes3 i 0 - mhrbfWitnessNodes3 j 0) ^ 2 +
        (mhrbfWitnessNodes3 i 1 - mhrbfWitnessNodes3 j 1) ^ 2 := fun i j ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [gaussianProfile_def, one_mul, hsq, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
        hc.2.2.2.2.1, hc.2.2.2.2.2]
      norm_num

private lemma witness3_nopoly_solve (v rhs : Fin 3 ⊕ Fin 3 ⊕ Fin 3 → ℝ)
    (hv : mhrbf2dNoPolyGaussianMatrix 4 1 mhrbfWitnessNodes3 *ᵥ v = rhs) :
    let a : ℝ := Real.exp (-5)
    let c : ℝ := Real.exp (-2)
    let u : Fin 9 → ℝ := ![v (Sum.inl 0) / c, v (Sum.inr (Sum.inl 0)) / c,
      v (Sum.inr (Sum.inr 0)) / c, v (Sum.inl 1) / a, v (Sum.inr (Sum.inl 1)) / a,
      v (Sum.inr (Sum.inr 1)) / a, v (Sum.inl 2) / a, v (Sum.inr (Sum.inl 2)) / a,
      v (Sum.inr (Sum.inr 2)) / a]
    let r : Fin 9 → ℝ := ![rhs (Sum.inl 0) / (a * a),
      rhs (Sum.inr (Sum.inl 0)) / (a * a), rhs (Sum.inr (Sum.inr 0)) / (a * a),
      rhs (Sum.inl 1) / (a * c), rhs (Sum.inr (Sum.inl 1)) / (a * c),
      rhs (Sum.inr (Sum.inr 1)) / (a * c), rhs (Sum.inl 2) / (a * c),
      rhs (Sum.inr (Sum.inl 2)) / (a * c), rhs (Sum.inr (Sum.inr 2)) / (a * c)]
    ∀ i : Fin 9, (witness3Scales i : ℝ) * u i = (witness3BAdj.map Int.cast *ᵥ r) i := by
  intro a c u r
  have ha0 : a ≠ 0 := (Real.exp_pos (-5)).ne'
  have hc0 : c ≠ 0 := (Real.exp_pos (-2)).ne'
  have hgauss := gaussianProfile_witnessNodes3
  have hcoords := mhrbfWitnessNodes3_coords
  have hB : witness3BInt.map Int.cast *ᵥ u = r := by
    have hr0 := congrFun hv (Sum.inl 0)
    have hr1 := congrFun hv (Sum.inr (Sum.inl 0))
    have hr2 := congrFun hv (Sum.inr (Sum.inr 0))
    have hr3 := congrFun hv (Sum.inl 1)
    have hr4 := congrFun hv (Sum.inr (Sum.inl 1))
    have hr5 := congrFun hv (Sum.inr (Sum.inr 1))
    have hr6 := congrFun hv (Sum.inl 2)
    have hr7 := congrFun hv (Sum.inr (Sum.inl 2))
    have hr8 := congrFun hv (Sum.inr (Sum.inr 2))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      mhrbf2dNoPolyGaussianMatrix_inl_inl, mhrbf2dNoPolyGaussianMatrix_inl_inr_inl,
      mhrbf2dNoPolyGaussianMatrix_inl_inr_inr, mhrbf2dNoPolyGaussianMatrix_inr_inl_inl,
      mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inl, mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inr,
      mhrbf2dNoPolyGaussianMatrix_inr_inr_inl, mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inl,
      mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inr, mhrbfM_apply, mhrbfN_apply, mhrbfQ_apply,
      mhrbfMx_apply, mhrbfMy_apply, mhrbfNx_apply, mhrbfQy_apply, gauss2dDx_def, gauss2dDy_def,
      ptX_def, ptY_def, hgauss.1, hgauss.2.1, hgauss.2.2.1, hgauss.2.2.2.1, hgauss.2.2.2.2.1,
      hgauss.2.2.2.2.2, hcoords.1, hcoords.2.1, hcoords.2.2.1, hcoords.2.2.2.1, hcoords.2.2.2.2.1,
      hcoords.2.2.2.2.2] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    ext i
    simp only [Matrix.mulVec, dotProduct, fin9_sum, Matrix.map_apply, witness3BInt,
      Matrix.of_apply, u, r, a, c]
    clear hv hgauss hcoords
    fin_cases i <;>
      dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · norm_num at hr0 ⊢
      field_simp [ha0]
      linarith [hr0]
    · norm_num at hr1 ⊢
      field_simp [ha0]
      linarith [hr1]
    · norm_num at hr2 ⊢
      field_simp [ha0]
      linarith [hr2]
    · norm_num at hr3 ⊢
      field_simp [ha0, hc0]
      linarith [hr3]
    · norm_num at hr4 ⊢
      field_simp [ha0, hc0]
      linarith [hr4]
    · norm_num at hr5 ⊢
      field_simp [ha0, hc0]
      linarith [hr5]
    · norm_num at hr6 ⊢
      field_simp [ha0, hc0]
      linarith [hr6]
    · norm_num at hr7 ⊢
      field_simp [ha0, hc0]
      linarith [hr7]
    · norm_num at hr8 ⊢
      field_simp [ha0, hc0]
      linarith [hr8]
  intro i
  have hmul := congrArg (witness3BAdj.map (Int.cast : ℤ → ℝ) *ᵥ ·) hB
  rw [Matrix.mulVec_mulVec] at hmul
  have hmap : witness3BAdj.map (Int.cast : ℤ → ℝ) * witness3BInt.map Int.cast =
      Matrix.diagonal (fun k : Fin 9 ↦ (witness3Scales k : ℝ)) := by
    ext p q
    have hpq := congrFun (congrFun witness3BAdj_mul_witness3BInt p) q
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply] at hpq ⊢
    exact_mod_cast hpq
  rw [hmap] at hmul
  simpa [Matrix.mulVec_diagonal] using congrFun hmul i

/-- **Three-node MHRBF invertibility witness**: at `mhrbfWitnessNodes3` with $n = 4$ and
$\varepsilon = 1$, the $9 \times 9$ unaugmented 2D Gaussian MHRBF matrix is invertible. -/
theorem isUnit_mhrbf2dNoPolyGaussianMatrix_three_witness :
    IsUnit (mhrbf2dNoPolyGaussianMatrix 4 1 mhrbfWitnessNodes3) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot
    (f := Matrix.mulVecLin (mhrbf2dNoPolyGaussianMatrix 4 1 mhrbfWitnessNodes3))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hsolve := witness3_nopoly_solve v 0 (LinearMap.mem_ker.mp hv)
  have ha0 : Real.exp (-5) ≠ 0 := (Real.exp_pos (-5)).ne'
  have hc0 : Real.exp (-2) ≠ 0 := (Real.exp_pos (-2)).ne'
  have hu : ∀ i : Fin 9,
      (![v (Sum.inl 0) / Real.exp (-2), v (Sum.inr (Sum.inl 0)) / Real.exp (-2),
        v (Sum.inr (Sum.inr 0)) / Real.exp (-2), v (Sum.inl 1) / Real.exp (-5),
        v (Sum.inr (Sum.inl 1)) / Real.exp (-5), v (Sum.inr (Sum.inr 1)) / Real.exp (-5),
        v (Sum.inl 2) / Real.exp (-5), v (Sum.inr (Sum.inl 2)) / Real.exp (-5),
        v (Sum.inr (Sum.inr 2)) / Real.exp (-5)] : Fin 9 → ℝ) i = 0 := fun i ↦ by
    have hi := hsolve i
    simp only [Pi.zero_apply, zero_div] at hi
    rw [show (![0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → ℝ) = 0 from
      funext fun j ↦ by fin_cases j <;> rfl, Matrix.mulVec_zero, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by fin_cases i <;> norm_num [witness3Scales])
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have h8 := hu 8
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_eq_zero_iff, hc0,
    ha0, or_false] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  ext k
  rcases k with p | p | p <;> fin_cases p <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- **Unique solvability of the 3-node unaugmented MHRBF witness**: for any Hermite data
`(f, fx, fy)` at `mhrbfWitnessNodes3`, there exists a unique weight triple `(w, α, β)` whose
unaugmented 2D Gaussian MHRBF interpolant with $n = 4, \varepsilon = 1$ matches `(f, fx, fy)`. -/
theorem existsUnique_mhrbf2dNoPoly_three_witness (f fx fy : Fin 3 → ℝ) :
    ∃! wαβ : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ),
      (∀ p, mhrbf2dInterpolant (l := 0) 4 (gaussianProfile 1) mhrbfWitnessNodes3
          wαβ.1 wαβ.2.1 wαβ.2.2 0 (mhrbfWitnessNodes3 p) = f p) ∧
        (∀ p, deriv (fun t : ℝ ↦ mhrbf2dInterpolant (l := 0) 4 (gaussianProfile 1)
          mhrbfWitnessNodes3 wαβ.1 wαβ.2.1 wαβ.2.2 0
          (mhrbfWitnessNodes3 p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 = fx p) ∧
        (∀ p, deriv (fun t : ℝ ↦ mhrbf2dInterpolant (l := 0) 4 (gaussianProfile 1)
          mhrbfWitnessNodes3 wαβ.1 wαβ.2.1 wαβ.2.2 0
          (mhrbfWitnessNodes3 p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 = fy p) := by
  let M := mhrbf2dNoPolyGaussianMatrix 4 1 mhrbfWitnessNodes3
  have hunit := isUnit_mhrbf2dNoPolyGaussianMatrix_three_witness
  let rhs : Fin 3 ⊕ Fin 3 ⊕ Fin 3 → ℝ := Sum.elim f (Sum.elim fx fy)
  let v := M⁻¹ *ᵥ rhs
  have hv_elim : v = Sum.elim (fun i ↦ v (Sum.inl i))
      (Sum.elim (fun i ↦ v (Sum.inr (Sum.inl i))) (fun i ↦ v (Sum.inr (Sum.inr i)))) := by
    ext k
    rcases k with i | i | i <;> rfl
  refine ⟨(fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr (Sum.inl i)),
      fun i ↦ v (Sum.inr (Sum.inr i))), ?_, fun wαβ' hwαβ' ↦ ?_⟩
  · refine (mhrbf2dNoPolyGaussianMatrix_mulVec_iff 4 1 mhrbfWitnessNodes3 _ _ _ f fx fy).mp ?_
    rw [← hv_elim, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  · have hmul := (mhrbf2dNoPolyGaussianMatrix_mulVec_iff 4 1 mhrbfWitnessNodes3
      wαβ'.1 wαβ'.2.1 wαβ'.2.2 f fx fy).mpr hwαβ'
    have hsol : Sum.elim wαβ'.1 (Sum.elim wαβ'.2.1 wαβ'.2.2) = v := by
      have hm := congrArg (M⁻¹ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
        Matrix.one_mulVec] at hm
    ext p
    · exact congrFun hsol (Sum.inl p)
    · exact congrFun hsol (Sum.inr (Sum.inl p))
    · exact congrFun hsol (Sum.inr (Sum.inr p))

/-- **Three-node constant-augmented MHRBF invertibility witness**: at `mhrbfWitnessNodes3` with
$n = 4, \varepsilon = 1$, and $l = 0$, `mhrbf2dGaussianMatrix 0 4 1 mhrbfWitnessNodes3` is
invertible. -/
theorem isUnit_mhrbf2dGaussianMatrix_zero_three_witness :
    IsUnit (mhrbf2dGaussianMatrix 0 4 1 mhrbfWitnessNodes3) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot
    (f := Matrix.mulVecLin (mhrbf2dGaussianMatrix 0 4 1 mhrbfWitnessNodes3))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro V hV
  have hV0 : mhrbf2dGaussianMatrix 0 4 1 mhrbfWitnessNodes3 *ᵥ V = 0 := LinearMap.mem_ker.mp hV
  let v : Fin 3 ⊕ Fin 3 ⊕ Fin 3 → ℝ := fun k ↦ V (Sum.inl k)
  let γ₀ : MvPolynomial.PrincipalLattice 2 0 := ⟨0, by simp⟩
  let lam0 : ℝ := V (Sum.inr γ₀)
  have hlat0 : ∀ γ : MvPolynomial.PrincipalLattice 2 0, γ = γ₀ := fun γ ↦ by
    ext j
    exact Nat.eq_zero_of_le_zero (γ.apply_le j)
  have huniv0 : (Finset.univ : Finset (MvPolynomial.PrincipalLattice 2 0)) = {γ₀} := by
    ext γ
    simp [hlat0 γ]
  let rhs : Fin 3 ⊕ Fin 3 ⊕ Fin 3 → ℝ := fun k ↦ match k with | Sum.inl _ => -lam0 | _ => 0
  have hM_mul : mhrbf2dNoPolyGaussianMatrix 4 1 mhrbfWitnessNodes3 *ᵥ v = rhs := by
    ext k
    have hk := congrFun hV0 (Sum.inl k)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hk
    change (mhrbf2dNoPolyGaussianMatrix 4 1 mhrbfWitnessNodes3 *ᵥ v) k +
        ∑ γ : MvPolynomial.PrincipalLattice 2 0,
          mhrbf2dGaussianMatrix 0 4 1 mhrbfWitnessNodes3 (Sum.inl k) (Sum.inr γ) *
            V (Sum.inr γ) = 0 at hk
    rw [huniv0, Finset.sum_singleton] at hk
    rcases k with p | p | p <;> simp only [γ₀, mhrbf2dGaussianMatrix_inl_inr,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, RadialBasis.polyEvalMatrix_apply,
        polyDxMatrix_zero, polyDyMatrix_zero, Matrix.zero_apply,
        RadialBasis.euclideanMonomial_zero_index, one_mul] at hk
    · simpa [rhs, lam0] using eq_neg_of_add_eq_zero_left hk
    · simpa [rhs] using hk
    · simpa [rhs] using hk
  have hw_sum : v (Sum.inl 0) + v (Sum.inl 1) + v (Sum.inl 2) = 0 := by
    have hγ := congrFun hV0 (Sum.inr γ₀)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mhrbf2dGaussianMatrix_inr_inl,
      mhrbf2dGaussianMatrix_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_three,
      Pi.zero_apply, γ₀, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      RadialBasis.polyEvalMatrix_apply, polyDxMatrix_zero, polyDyMatrix_zero, Matrix.zero_apply,
      RadialBasis.euclideanMonomial_zero_index, one_mul] at hγ
    simpa [v, add_assoc] using hγ
  have hsolve := witness3_nopoly_solve v rhs hM_mul
  have hs0 := hsolve 0
  have hs3 := hsolve 3
  have hs6 := hsolve 6
  simp only [witness3Scales, Matrix.cons_val_zero, Matrix.cons_val, Matrix.mulVec, dotProduct,
    fin9_sum, Matrix.map_apply, witness3BAdj, Matrix.of_apply, rhs] at hs0 hs3 hs6
  norm_num at hs0 hs3 hs6
  let a := Real.exp (-5)
  let c := Real.exp (-2)
  have ha0 : a ≠ 0 := (Real.exp_pos (-5)).ne'
  have hc0 : c ≠ 0 := (Real.exp_pos (-2)).ne'
  have hw0 : v (Sum.inl 0) =
      -lam0 * ((8942 : ℝ) / 17233920 * (c / (a * a)) + 395488 / 17233920 * (1 / a)) := by
    calc v (Sum.inl 0) = v (Sum.inl 0) * (c / c) := by rw [div_self hc0, mul_one]
      _ = c / 17233920 * (17233920 * (v (Sum.inl 0) / c)) := by ring
      _ = -lam0 * ((8942 : ℝ) / 17233920 * (c / (a * a)) + (395488 / 17233920 / a) * (c / c)) := by
        rw [congrArg (c / 17233920 * ·) hs0]
        ring
      _ = _ := by
        rw [div_self hc0]
        ring
  have hw12 : v (Sum.inl 1) + v (Sum.inl 2) =
      -lam0 * (1187564 / 18406080 * (1 / a) - 594944 / 18406080 * (1 / c)) := by
    calc v (Sum.inl 1) + v (Sum.inl 2) =
          (v (Sum.inl 1) + v (Sum.inl 2)) * (a / a) := by rw [div_self ha0, mul_one]
      _ = a / 18406080 * (18406080 * (v (Sum.inl 1) / a) + 18406080 * (v (Sum.inl 2) / a)) := by
        ring
      _ = -lam0 * ((1187564 / 18406080 / a) * (a / a) - (594944 / 18406080 / c) * (a / a)) := by
        rw [congrArg (a / 18406080 * ·) (congrArg₂ (· + ·) hs3 hs6)]
        ring
      _ = _ := by
        rw [div_self ha0]
        ring
  have hlam_eq : lam0 * ((8942 : ℝ) / 17233920 * (c / (a * a)) +
      (395488 / 17233920 + 1187564 / 18406080) * (1 / a) - (594944 / 18406080) * (1 / c)) = 0 := by
    have hcomb := hw_sum
    rw [hw0, add_assoc, hw12] at hcomb
    linarith
  have ha_inv : (32 : ℝ) < 1 / a := by
    rw [show 1 / a = (Real.exp 1) ^ 5 by
      simp only [a, one_div, Real.exp_neg, inv_inv]
      rw [show (5 : ℝ) = (5 : ℕ) • (1 : ℝ) by norm_num, Real.exp_nsmul]]
    linarith [pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 5 ≠ 0)]
  have hc_inv : 1 / c < 9 := by
    rw [show 1 / c = (Real.exp 1) ^ 2 by
      simp only [c, one_div, Real.exp_neg, inv_inv]
      rw [show (2 : ℝ) = (2 : ℕ) • (1 : ℝ) by norm_num, Real.exp_nsmul]]
    linarith [pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 2 ≠ 0)]
  have hS_pos : 0 < (8942 : ℝ) / 17233920 * (c / (a * a)) +
      (395488 / 17233920 + 1187564 / 18406080) * (1 / a) - (594944 / 18406080) * (1 / c) := by
    have ht1 : 0 < (8942 : ℝ) / 17233920 * (c / (a * a)) := by
      have := Real.exp_pos (-5)
      have := Real.exp_pos (-2)
      positivity
    nlinarith
  have hlam0 : lam0 = 0 := (mul_eq_zero.mp hlam_eq).resolve_right hS_pos.ne'
  have hv_inj : v = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr
    isUnit_mhrbf2dNoPolyGaussianMatrix_three_witness) (by
      rw [hM_mul]
      ext k
      rcases k with p | p | p <;> simp [rhs, hlam0])
  ext xk
  rcases xk with k | γ
  · exact congrFun hv_inj k
  · rw [hlat0 γ]
    exact hlam0

end DegeneracyAndWitnesses

end Papers.arxiv_2503_05752
