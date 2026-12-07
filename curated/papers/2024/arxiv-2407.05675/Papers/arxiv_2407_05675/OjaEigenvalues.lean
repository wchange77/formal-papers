module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05675.OjaFlow

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Eigenvalue Preservation and Orthogonal Gauge Uniqueness on Principal Oja Equilibria

This module formalizes Proposition 3 (Section 2.2) of Daiki Tsuzuki and Kentaro Ohki, *Low-rank
approximated Kalman filter using Oja's principal component flow for discrete-time linear systems*
(`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- **Eigenvalue preservation (Proposition 3)**:
  `roots_charpoly_eq_dominant_of_mem_ojaPrincipalSet`,
  `charpoly_conj_eq_of_mem_ojaPrincipalSet`, and `charpoly_eq_of_mem_ojaPrincipalSet`, proving
  that for every $\bar{U} \in \mathcal{U}(A, r)$, $(\bar{U}^\top A \bar{U})$ has characteristic
  polynomial equal to the dominant real-part spectral factor of $A$ and preserves the top $r$
  eigenvalues $\lambda_1(A), \dots, \lambda_r(A)$ with algebraic multiplicity.
- **Orthogonal gauge uniqueness and compactness of $\mathcal{U}(A, r)$**:
  `exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet`, `range_eq_of_mem_ojaPrincipalSet`, and
  `isCompact_ojaPrincipalSet`.

## Source correspondence

Corresponds to `SICE24.tex`:
- Proposition 3 (`prop.eigenvalue_preservation`, Section 2.2, lines 169–172):
  `roots_charpoly_eq_dominant_of_mem_ojaPrincipalSet`,
  `charpoly_conj_eq_of_mem_ojaPrincipalSet`, `charpoly_eq_of_mem_ojaPrincipalSet`,
  `exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology

/-! ### Eigenvalue Preservation and Orthogonal Gauge Uniqueness (Proposition 3) -/

section EigenvaluePreservation

private lemma roots_map_eq_filter_of_split {p f₁ f₂ : ℝ[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hp : p = f₁ * f₂) {θ : ℝ} (hf₁_re : ∀ z : ℂ, aeval z f₁ = 0 → θ < z.re)
    (hf₂_re : ∀ z : ℂ, aeval z f₂ = 0 → z.re ≤ θ) :
    (f₁.map (algebraMap ℝ ℂ)).roots =
      (p.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re) := by
  have hf1C := hf₁.map (algebraMap ℝ ℂ)
  have hf2C := hf₂.map (algebraMap ℝ ℂ)
  rw [hp, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hf1C.ne_zero hf2C.ne_zero),
    Multiset.filter_add,
    Multiset.filter_eq_self.mpr fun z hz ↦ by
      rw [Polynomial.mem_roots hf1C.ne_zero, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def] at hz
      exact hf₁_re z hz,
    Multiset.filter_eq_nil.mpr fun z hz ↦ by
      rw [Polynomial.mem_roots hf2C.ne_zero, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def] at hz
      exact not_lt.mpr (hf₂_re z hz), add_zero]

private lemma eq_of_monic_roots_map_eq {f g : ℝ[X]} (hf : f.Monic) (hg : g.Monic)
    (hroots : (f.map (algebraMap ℝ ℂ)).roots = (g.map (algebraMap ℝ ℂ)).roots) : f = g :=
  Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective <| by
    rw [(IsAlgClosed.splits (f.map (algebraMap ℝ ℂ))).eq_prod_roots_of_monic (hf.map _),
      (IsAlgClosed.splits (g.map (algebraMap ℝ ℂ))).eq_prod_roots_of_monic (hg.map _), hroots]

private lemma multiset_filter_le_of_imp {α : Type*} (s : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x → q x) : s.filter p ≤ s.filter q := by
  classical
  rw [Multiset.le_iff_count]
  intro x
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hpq x h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

private lemma algebraMap_eq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) :
    algebraMap ℝ (Matrix ι ι ℝ) a = a • (1 : Matrix ι ι ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij]

private lemma isUnit_right_of_mul_eq_one {r : Type*} [Fintype r] [DecidableEq r]
    {M N : Matrix r r ℝ} (h : M * N = 1) : IsUnit N := by
  have hdet : M.det * N.det = 1 := by simpa [Matrix.det_mul] using congrArg Matrix.det h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  simp [h0] at hdet

/-- **Dominant complex root multiset preservation (Proposition 3)**: for every
`U ∈ ojaPrincipalSet A` and any spectral-gap threshold `θ` separating the `r` dominant
eigenvalues of `A`, the complex root multiset of `(Uᵀ * A * U).charpoly` equals the multiset of
complex eigenvalues of `A` with real part strictly greater than `θ`. -/
theorem roots_charpoly_eq_dominant_of_mem_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ}
    (hU : U ∈ ojaPrincipalSet A) {θ : ℝ}
    (hθ : ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card =
      Fintype.card r) :
    ((Uᵀ * A * U).charpoly.map (algebraMap ℝ ℂ)).roots =
      (A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re) := by
  rcases hU.2 with ⟨θ₀, hθ₀, hdom₀, q₀, hmul₀, htail₀⟩
  have hroots₀ := roots_map_eq_filter_of_split (Matrix.charpoly_monic _)
    ((Matrix.charpoly_monic _).of_mul_monic_left (hmul₀ ▸ Matrix.charpoly_monic A))
    hmul₀ hdom₀ htail₀
  have hcard₀ : ((Uᵀ * A * U).charpoly.map (algebraMap ℝ ℂ)).roots.card = Fintype.card r := by
    rw [hroots₀, hθ₀]
  rcases le_or_gt θ θ₀ with hle | hgt
  · exact Multiset.eq_of_le_of_card_le
      (hroots₀ ▸ multiset_filter_le_of_imp _ _ _ fun z hz ↦ lt_of_le_of_lt hle hz)
      (by rw [hcard₀, hθ])
  · exact (Multiset.eq_of_le_of_card_le
      (hroots₀ ▸ multiset_filter_le_of_imp _ _ _ fun z hz ↦ hgt.trans hz)
      (by rw [hcard₀, hθ])).symm

/-- **Characteristic polynomial preservation across $\mathcal{U}(A, r)$ (Proposition 3)**:
for any two principal equilibria `U₁, U₂ ∈ ojaPrincipalSet A`,
`(U₁ᵀ * A * U₁).charpoly = (U₂ᵀ * A * U₂).charpoly`. -/
theorem charpoly_conj_eq_of_mem_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U₁ U₂ : Matrix n r ℝ}
    (hU₁ : U₁ ∈ ojaPrincipalSet A) (hU₂ : U₂ ∈ ojaPrincipalSet A) :
    (U₁ᵀ * A * U₁).charpoly = (U₂ᵀ * A * U₂).charpoly := by
  rcases hU₁.2 with ⟨θ, hθ, _⟩
  exact eq_of_monic_roots_map_eq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    ((roots_charpoly_eq_dominant_of_mem_ojaPrincipalSet hU₁ hθ).trans
      (roots_charpoly_eq_dominant_of_mem_ojaPrincipalSet hU₂ hθ).symm)

/-- **Identification of `(Uᵀ * A * U).charpoly` with the dominant spectral factor**:
for any `U ∈ ojaPrincipalSet A` and any monic factorization `A.charpoly = f₁ * f₂` separated at
threshold `θ` with `r` dominant eigenvalues, `(Uᵀ * A * U).charpoly = f₁`. -/
theorem charpoly_eq_of_mem_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ}
    (hU : U ∈ ojaPrincipalSet A) {θ : ℝ}
    (hθ : ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ θ < z.re)).card =
      Fintype.card r)
    {f₁ f₂ : ℝ[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hchar : A.charpoly = f₁ * f₂)
    (hf₁_re : ∀ z : ℂ, aeval z f₁ = 0 → θ < z.re)
    (hf₂_re : ∀ z : ℂ, aeval z f₂ = 0 → z.re ≤ θ) :
    (Uᵀ * A * U).charpoly = f₁ :=
  eq_of_monic_roots_map_eq (Matrix.charpoly_monic _) hf₁
    ((roots_charpoly_eq_dominant_of_mem_ojaPrincipalSet hU hθ).trans
      (roots_map_eq_filter_of_split hf₁ hf₂ hchar hf₁_re hf₂_re).symm)

private lemma isUnit_aeval_of_disjoint_roots {s : Type*} [Fintype s] [DecidableEq s]
    {B : Matrix s s ℝ} {f : ℝ[X]} {θ : ℝ} (hB : ∀ z : ℂ, aeval z B.charpoly = 0 → z.re ≤ θ)
    (hf : ∀ z : ℂ, aeval z f = 0 → θ < z.re) : IsUnit (aeval B f) := by
  have hcopC : IsCoprime (f.map (algebraMap ℝ ℂ)) (B.charpoly.map (algebraMap ℝ ℂ)) := by
    refine isCoprime_of_dvd _ _ (fun h ↦ (Matrix.charpoly_monic B |>.map _).ne_zero h.2) ?_
    intro d hd_nu _ hdf hdB
    obtain ⟨z, hz⟩ := (IsAlgClosed.splits d).exists_eval_eq_zero
      (fun h0 ↦ hd_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr h0))
    exact (not_lt.mpr (hB z (by
        rw [aeval_def, eval₂_eq_eval_map]; exact eval_eq_zero_of_dvd_of_eval_eq_zero hdB hz)))
      (hf z (by
        rw [aeval_def, eval₂_eq_eval_map]; exact eval_eq_zero_of_dvd_of_eval_eq_zero hdf hz))
  obtain ⟨u, v, huv⟩ := (Polynomial.isCoprime_map (algebraMap ℝ ℂ)).mp hcopC
  exact isUnit_right_of_mul_eq_one (by
    have h := congrArg (aeval B) huv
    rwa [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, add_zero, map_one] at h)

private lemma mul_aeval_eq_zero_of_mem_ojaEquilibriumSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U : Matrix n r ℝ}
    (hU : U ∈ ojaEquilibriumSet A) (p : ℝ[X]) : aeval A p * U = U * aeval (Uᵀ * A * U) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [Matrix.add_mul, Matrix.mul_add, ha, hb]
  | monomial k a =>
    simp only [aeval_monomial, algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, Matrix.mul_assoc, mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hU,
        ← Matrix.mul_assoc, ihk, Matrix.mul_assoc, ← pow_succ]

/-- **Orthogonal gauge uniqueness of principal Stiefel equilibria**: any two principal
equilibria `U₁, U₂ ∈ ojaPrincipalSet A` are related by a unique orthogonal matrix
`W ∈ Matrix.orthogonalGroup r ℝ` (`W = U₁ᵀ * U₂`) such that `U₂ = U₁ * W`. -/
theorem exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U₁ U₂ : Matrix n r ℝ}
    (hU₁ : U₁ ∈ ojaPrincipalSet A) (hU₂ : U₂ ∈ ojaPrincipalSet A) :
    ∃ W ∈ Matrix.orthogonalGroup r ℝ, U₂ = U₁ * W := by
  obtain ⟨Up, hUp, horth, hsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype
    (Matrix.mem_stiefelMatrixSet_iff.mp hU₁.1.1)
  have hUpU₁ : Upᵀ * U₁ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have hUpA : Upᵀ * A = (Upᵀ * A * Up) * Upᵀ := by
    have hUpAU₁ : Upᵀ * A * U₁ = 0 := by
      rw [Matrix.mul_assoc, mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hU₁.1,
        ← Matrix.mul_assoc Upᵀ U₁, hUpU₁, Matrix.zero_mul]
    have h0 : Upᵀ * A * (U₁ * U₁ᵀ + Up * Upᵀ) = (Upᵀ * A * Up) * Upᵀ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc (Upᵀ * A) U₁, hUpAU₁, Matrix.zero_mul, zero_add,
        ← Matrix.mul_assoc (Upᵀ * A) Up]
    rwa [hsum, Matrix.mul_one] at h0
  have hUp_poly : ∀ p : ℝ[X], Upᵀ * aeval A p = aeval (Upᵀ * A * Up) p * Upᵀ := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [Matrix.mul_add, Matrix.add_mul, ha, hb]
    | monomial k a =>
      simp only [aeval_monomial, algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      induction k with
      | zero => simp
      | succ k ihk =>
        calc Upᵀ * A ^ (k + 1)
            = Upᵀ * (A * A ^ k) := by rw [pow_succ']
          _ = (Upᵀ * A) * A ^ k := by rw [Matrix.mul_assoc]
          _ = ((Upᵀ * A * Up) * Upᵀ) * A ^ k := congrArg (· * A ^ k) hUpA
          _ = (Upᵀ * A * Up) * (Upᵀ * A ^ k) := by rw [Matrix.mul_assoc]
          _ = (Upᵀ * A * Up) * ((Upᵀ * A * Up) ^ k * Upᵀ) := by rw [ihk]
          _ = (Upᵀ * A * Up) ^ (k + 1) * Upᵀ := by
            rw [← Matrix.mul_assoc (Upᵀ * A * Up), ← pow_succ']
  let f₁ : ℝ[X] := (U₁ᵀ * A * U₁).charpoly
  have hUp_ann : aeval (Upᵀ * A * Up) f₁ * (Upᵀ * U₂) = 0 := by
    rw [← Matrix.mul_assoc, ← hUp_poly f₁, Matrix.mul_assoc,
      mul_aeval_eq_zero_of_mem_ojaEquilibriumSet hU₂.1 f₁,
      show aeval (U₂ᵀ * A * U₂) f₁ = 0 by
        dsimp [f₁]
        rw [charpoly_conj_eq_of_mem_ojaPrincipalSet hU₁ hU₂]
        exact Matrix.aeval_self_charpoly _,
      Matrix.mul_zero, Matrix.mul_zero]
  rcases hU₁.2 with ⟨θ, _, hdom, q, hmul, htail⟩
  have hB₂_char : (Upᵀ * A * Up).charpoly = q := mul_left_cancel₀ (Matrix.charpoly_monic _).ne_zero
    ((charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet hU₁.1 hUp horth hsum).symm.trans hmul)
  obtain ⟨u, hu⟩ := isUnit_aeval_of_disjoint_roots (fun z hz ↦ htail z (hB₂_char ▸ hz)) hdom
  let s := Fin (Fintype.card n - Fintype.card r)
  have hUpU₂ : Upᵀ * U₂ = 0 := by
    have hmul_u : (u : Matrix s s ℝ) * (Upᵀ * U₂) = 0 := by rwa [hu]
    simpa [← Matrix.mul_assoc] using
      congrArg (((u⁻¹ : Units (Matrix s s ℝ)) : Matrix s s ℝ) * ·) hmul_u
  refine ⟨U₁ᵀ * U₂, ?_, ?_⟩
  · have hUU : U₁ * U₁ᵀ = 1 - Up * Upᵀ := eq_sub_of_add_eq hsum
    rw [Matrix.mem_orthogonalGroup_iff' r ℝ, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U₁ᵀᵀ, Matrix.transpose_transpose, hUU, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc Up Upᵀ U₂, hUpU₂, Matrix.mul_zero, sub_zero,
      (Matrix.isOrthonormalCols_iff).mp (Matrix.mem_stiefelMatrixSet_iff.mp hU₂.1.1)]
  · have h0 : (U₁ * U₁ᵀ + Up * Upᵀ) * U₂ = U₁ * (U₁ᵀ * U₂) := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hUpU₂, Matrix.mul_zero, add_zero]
    rwa [hsum, Matrix.one_mul] at h0

/-- **Column-space uniqueness of principal equilibria**: any two `U₁, U₂ ∈ ojaPrincipalSet A`
span the exact same `r`-dimensional dominant invariant subspace of `ℝ^n`. -/
theorem range_eq_of_mem_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {U₁ U₂ : Matrix n r ℝ}
    (hU₁ : U₁ ∈ ojaPrincipalSet A) (hU₂ : U₂ ∈ ojaPrincipalSet A) :
    LinearMap.range U₁.mulVecLin = LinearMap.range U₂.mulVecLin := by
  obtain ⟨W, hW, rfl⟩ := exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet hU₁ hU₂
  ext x
  refine ⟨?_, fun ⟨y, hy⟩ ↦ ⟨W *ᵥ y, by simpa [Matrix.mulVec_mulVec] using hy⟩⟩
  rintro ⟨y, rfl⟩
  refine ⟨Wᵀ *ᵥ y, ?_⟩
  change (U₁ * W) *ᵥ (Wᵀ *ᵥ y) = U₁ *ᵥ y
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW,
    Matrix.mul_one]

/-- Compactness of the principal equilibrium set $\mathcal{U}(A, r)$. -/
theorem isCompact_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix n n ℝ) : IsCompact (ojaPrincipalSet (r := r) A) := by
  by_cases hne : (ojaPrincipalSet (r := r) A).Nonempty
  · obtain ⟨Ustar, hUstar⟩ := hne
    rw [show ojaPrincipalSet (r := r) A =
        (fun W : Matrix r r ℝ ↦ Ustar * W) '' Matrix.stiefelMatrixSet r r by
      ext U
      simp only [Set.mem_image, Matrix.mem_stiefelMatrixSet_iff,
        Matrix.isOrthonormalCols_iff, ← Matrix.mem_orthogonalGroup_iff' r ℝ]
      exact ⟨fun hU ↦ by
          obtain ⟨W, hW, rfl⟩ := exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet hUstar hU
          exact ⟨W, hW, rfl⟩,
        fun ⟨W, hW, h⟩ ↦ h ▸ mul_mem_ojaPrincipalSet hUstar hW⟩]
    exact (Matrix.isCompact_stiefelMatrixSet r r).image (continuous_const.matrix_mul continuous_id)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isCompact_empty

end EigenvaluePreservation

end Papers.arxiv_2407_05675
